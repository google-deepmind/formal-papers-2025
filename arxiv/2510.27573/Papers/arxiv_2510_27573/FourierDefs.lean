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

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier Analysis in $\mathbf{F}_2[x]$ and $\mathbf{F}_2((x^{-1}))$

This module formalizes Section 2 (`\label{section_fourier}`) of Aleksandra Kowalska,
*"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`):

1. **Polynomial degree slices and $\mathbf{F}_2[x]$ arithmetic**:
   - `polyDegreeLt` ($G_N = \{f \in \mathbf{F}_2[x] : \deg f < N\}$) with cardinality $2^N$,
     additive subgroup closure, monotonicity, and divisor closure;
   - `monic_of_ne_zero` and `eq_of_associated` for $\mathbf{F}_2[x]$;
   - `vonMangoldtDeg` ($\Lambda'(f) = \deg f$ for irreducible $f$ and $0$ otherwise);
   - Möbius identities (`abs_moebius_le_one`, `sum_moebius_dvd_of_field`, and
     `sum_moebius_dvd`) for Mathlib's `UniqueFactorizationMonoid.moebius`, including
     $\sum_{d \mid f} \mu(d) = \mathbf{1}_{f = 1}$.
2. **Completion at infinity $\mathbf{K}_\infty$, torus $\mathbf{T}$, and additive character $e$**:
   - `polyToLaurentInf`, `ratToLaurentInf`, and `fracToLaurentInf` built on
     `RatFunc.toLaurentInf (ZMod 2)`;
   - `torusInf` ($\mathbf{T} = \{\alpha \in \mathbf{K}_\infty : \ord(\alpha) \le -1\}$);
   - `addCharInf` ($e(\alpha) = (-1)^{a_{-1}}$) with additivity, periodicity modulo
     $\mathbf{F}_2[x]$, and congruence invariance modulo $h$.
3. **Fourier analysis modulo $h$ and on $G_N$**:
   - `sum_addCharInf_polyDegreeLt_mul_inv_eq` and `sum_addCharInf_quotient_eq`
     (`\label{indicator_mod_r}`): orthogonality of additive characters modulo $h$;
   - `fourierMod` and `fourierMod_inversion`: Fourier transform and inversion on
     $\mathbf{F}_2[x]/(h) \to \mathbf{C}$;
   - `sum_polyDegreeLt_addCharInf` (`\label{exponnents_monic}`): orthogonality of additive
     characters on $G_N$.
4. **Reduced denominators and Diophantine separation**:
   - `ratDenom` ($\denom(\lambda)$) and `infNorm_frac_sub_ge_of_ne`: lower bound
     $|\{u_1/s_1 - u_2/s_2\}|_\infty \ge 2^{-\deg s_1 - \deg s_2}$ for distinct fractions
     modulo $\mathbf{F}_2[x]$.
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

/-! ### 1. Polynomial degree slices $G_N$ and $\mathbf{F}_2[x]$ structure -/

section PolyDegreeLt

/-- The finite set $G_N = \{f \in \mathbf{F}_2[x] : \deg f < N\}$ of polynomials of degree
strictly less than $N$ (with $\deg 0 = -\infty < N$). -/
noncomputable def polyDegreeLt (N : ℕ) : Finset (ZMod 2)[X] :=
  Finset.univ.image fun v : Fin N → ZMod 2 ↦
    ((Polynomial.degreeLTEquiv (ZMod 2) N).symm v).1

lemma polyDegreeLt_def (N : ℕ) :
    polyDegreeLt N = Finset.univ.image fun v : Fin N → ZMod 2 ↦
      ((Polynomial.degreeLTEquiv (ZMod 2) N).symm v).1 := rfl

/-- Membership in `polyDegreeLt N` is equivalent to `f.degree < (N : WithBot ℕ)`. -/
@[simp] theorem mem_polyDegreeLt {N : ℕ} {f : (ZMod 2)[X]} :
    f ∈ polyDegreeLt N ↔ f.degree < (N : WithBot ℕ) := by
  rw [polyDegreeLt_def, Finset.mem_image]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨v, _, rfl⟩
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv (ZMod 2) N).symm v).2
  · refine ⟨Polynomial.degreeLTEquiv (ZMod 2) N ⟨f, Polynomial.mem_degreeLT.mpr hf⟩,
      Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((Polynomial.degreeLTEquiv (ZMod 2) N).symm_apply_apply _)

/-- For nonzero $f \in \mathbf{F}_2[x]$, `f ∈ polyDegreeLt N` iff `f.natDegree < N`. -/
theorem mem_polyDegreeLt_iff_natDegree_lt {N : ℕ} {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    f ∈ polyDegreeLt N ↔ f.natDegree < N := by
  rw [mem_polyDegreeLt, Polynomial.degree_eq_natDegree hf, Nat.cast_lt]

/-- Cardinality of $G_N$: $|G_N| = 2^N$. -/
@[simp] theorem card_polyDegreeLt (N : ℕ) : (polyDegreeLt N).card = 2 ^ N := by
  have hinj : Function.Injective fun v : Fin N → ZMod 2 ↦
      ((Polynomial.degreeLTEquiv (ZMod 2) N).symm v).1 :=
    Subtype.val_injective.comp (Polynomial.degreeLTEquiv (ZMod 2) N).symm.injective
  rw [polyDegreeLt_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Zero belongs to $G_N$ for every $N \in \mathbb{N}$. -/
theorem zero_mem_polyDegreeLt (N : ℕ) : (0 : (ZMod 2)[X]) ∈ polyDegreeLt N := by
  rw [mem_polyDegreeLt, Polynomial.degree_zero]
  exact WithBot.bot_lt_coe N

/-- $G_N$ is closed under addition. -/
theorem add_mem_polyDegreeLt {N : ℕ} {f g : (ZMod 2)[X]}
    (hf : f ∈ polyDegreeLt N) (hg : g ∈ polyDegreeLt N) : f + g ∈ polyDegreeLt N := by
  rw [mem_polyDegreeLt] at hf hg ⊢
  exact (Polynomial.degree_add_le f g).trans_lt (max_lt hf hg)

/-- $G_N$ is closed under subtraction. -/
theorem sub_mem_polyDegreeLt {N : ℕ} {f g : (ZMod 2)[X]}
    (hf : f ∈ polyDegreeLt N) (hg : g ∈ polyDegreeLt N) : f - g ∈ polyDegreeLt N := by
  rw [mem_polyDegreeLt] at hf hg ⊢
  exact (Polynomial.degree_sub_le f g).trans_lt (max_lt hf hg)

/-- Monotonicity of $G_N$ in $N$. -/
theorem polyDegreeLt_mono {M N : ℕ} (hMN : M ≤ N) : polyDegreeLt M ⊆ polyDegreeLt N := by
  intro f hf
  rw [mem_polyDegreeLt] at hf ⊢
  exact hf.trans_le (WithBot.coe_le_coe.mpr hMN)

/-- Any divisor of a nonzero element of $G_N$ also lies in $G_N$. -/
theorem dvd_mem_polyDegreeLt_of_mem {N : ℕ} {d f : (ZMod 2)[X]}
    (hf0 : f ≠ 0) (hf : f ∈ polyDegreeLt N) (hd : d ∣ f) : d ∈ polyDegreeLt N := by
  rw [mem_polyDegreeLt] at hf ⊢
  exact (Polynomial.degree_le_of_dvd hd hf0).trans_lt hf

private theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- Every nonzero polynomial over $\mathbf{F}_2$ is monic. -/
theorem monic_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  rw [Polynomial.Monic.def]
  rcases zmod2_cases f.leadingCoeff with h | h
  · exact absurd h hlc
  · exact h

/-- Associated polynomials in $\mathbf{F}_2[x]$ are equal. -/
theorem eq_of_associated {f g : (ZMod 2)[X]} (h : Associated f g) : f = g := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact (h.eq_zero_iff.mp rfl).symm
  · have hg : g ≠ 0 := fun hg0 ↦ hf (h.eq_zero_iff.mpr hg0)
    exact Polynomial.eq_of_monic_of_associated (monic_of_ne_zero hf) (monic_of_ne_zero hg) h

/-- Over $\mathbf{F}_2$, the only unit polynomial is $1$. -/
theorem isUnit_iff_eq_one {f : (ZMod 2)[X]} : IsUnit f ↔ f = 1 :=
  ⟨fun hu ↦ eq_of_associated (associated_one_iff_isUnit.mpr hu), fun h ↦ h ▸ isUnit_one⟩

end PolyDegreeLt

/-! ### 2. Arithmetic functions $\Lambda'$ and $\mu$ on $\mathbf{F}_2[x]$ -/

section ArithFuncs

/-- The polynomial von Mangoldt-type function $\Lambda'(f) = \deg f$ if $f$ is irreducible and
$0$ otherwise. -/
noncomputable def vonMangoldtDeg (f : (ZMod 2)[X]) : ℕ := by
  classical exact if Irreducible f then f.natDegree else 0

lemma vonMangoldtDeg_def (f : (ZMod 2)[X]) [Decidable (Irreducible f)] :
    vonMangoldtDeg f = if Irreducible f then f.natDegree else 0 := by
  unfold vonMangoldtDeg; split_ifs <;> rfl

theorem vonMangoldtDeg_zero : vonMangoldtDeg 0 = 0 := by
  classical simp [vonMangoldtDeg_def]

theorem vonMangoldtDeg_one : vonMangoldtDeg 1 = 0 := by
  classical simp [vonMangoldtDeg_def]

@[simp] theorem vonMangoldtDeg_of_irreducible {f : (ZMod 2)[X]} (hf : Irreducible f) :
    vonMangoldtDeg f = f.natDegree := by
  classical simp [vonMangoldtDeg_def, hf]

@[simp] theorem vonMangoldtDeg_of_not_irreducible {f : (ZMod 2)[X]} (hf : ¬ Irreducible f) :
    vonMangoldtDeg f = 0 := by
  classical simp [vonMangoldtDeg_def, hf]

/-- Pointwise upper bound $\Lambda'(f) \le \deg f$. -/
theorem vonMangoldtDeg_le_natDegree (f : (ZMod 2)[X]) : vonMangoldtDeg f ≤ f.natDegree := by
  classical
  rw [vonMangoldtDeg_def]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Pointwise bound $|\mu(a)| \le 1$ on any unique factorization monoid. -/
theorem abs_moebius_le_one {α : Type*} [CommMonoidWithZero α] [UniqueFactorizationMonoid α]
    (a : α) : |UniqueFactorizationMonoid.moebius a| ≤ 1 := by
  classical
  by_cases ha : Squarefree a
  · rw [ha.moebius_eq, abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree ha, abs_zero]
    exact zero_le_one

private theorem monicAssociate_spec {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (Polynomial.C f.leadingCoeff⁻¹ * f).Monic ∧
      Associated f (Polynomial.C f.leadingCoeff⁻¹ * f) := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨?_, (associated_unit_mul_left f _
    ((IsUnit.mk0 _ (inv_ne_zero hlc)).map Polynomial.C)).symm⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ hlc]

private theorem monicDivisors_prime_pow_of_field {F : Type*} [Field F] [DecidableEq F]
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (k : ℕ) :
    Polynomial.monicDivisors (P ^ k) = (Finset.range (k + 1)).image (fun j ↦ P ^ j) := by
  ext g
  rw [Polynomial.mem_monicDivisors_iff, and_iff_right (pow_ne_zero k hPm.ne_zero),
    Finset.mem_image]
  refine ⟨fun ⟨hgm, hdvd⟩ ↦ ?_, fun ⟨j, hj, heq⟩ ↦
    heq ▸ ⟨hPm.pow j, pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩⟩
  obtain ⟨j, _, hassoc⟩ := (dvd_prime_pow hPi.prime k).mp hdvd
  exact ⟨j, Finset.mem_range.mpr (by omega),
    Polynomial.eq_of_monic_of_associated (hPm.pow j) hgm hassoc.symm⟩

private theorem injOn_mul_monicDivisors_of_field {F : Type*} [Field F] {f g : F[X]}
    (hfg : IsCoprime f g) :
    Set.InjOn (fun p : F[X] × F[X] ↦ p.1 * p.2)
      ↑(Polynomial.monicDivisors f ×ˢ Polynomial.monicDivisors g) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ * b₁ = a₂ * b₂)
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
    Polynomial.mem_monicDivisors_iff] at h₁ h₂
  have hcop₁ : IsCoprime a₁ b₂ :=
    (hfg.of_isCoprime_of_dvd_left h₁.1.2.2).of_isCoprime_of_dvd_right h₂.2.2.2
  have hcop₂ : IsCoprime a₂ b₁ :=
    (hfg.of_isCoprime_of_dvd_left h₂.1.2.2).of_isCoprime_of_dvd_right h₁.2.2.2
  obtain rfl : a₁ = a₂ := Polynomial.eq_of_monic_of_associated h₁.1.2.1 h₂.1.2.1
    (associated_of_dvd_dvd
      (hcop₁.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
      (hcop₂.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂)))
  exact Prod.ext rfl (mul_left_cancel₀ h₁.1.2.1.ne_zero heq)

private theorem monicDivisors_mul_of_field {F : Type*} [Field F] [DecidableEq F]
    {f g : F[X]} (hfg : IsCoprime f g) :
    Polynomial.monicDivisors (f * g) =
      (Polynomial.monicDivisors f ×ˢ Polynomial.monicDivisors g).image (fun p ↦ p.1 * p.2) := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rcases eq_or_ne g 0 with rfl | hg; · simp
  ext d
  simp only [Polynomial.mem_monicDivisors_iff, mul_ne_zero hf hg, hf, hg, ne_eq,
    not_false_eq_true, true_and, Finset.mem_image, Finset.mem_product, Prod.exists]
  refine ⟨fun ⟨hdm, hd⟩ ↦ ?_, fun ⟨a, b, ⟨⟨ham, ha⟩, ⟨hbm, hb⟩⟩, heq⟩ ↦
    heq ▸ ⟨ham.mul hbm, mul_dvd_mul ha hb⟩⟩
  let a₀ := EuclideanDomain.gcd d f
  let b₀ := EuclideanDomain.gcd d g
  have ⟨ham, ha_assoc⟩ := monicAssociate_spec
    (fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1 : a₀ ≠ 0)
  have ⟨hbm, hb_assoc⟩ := monicAssociate_spec
    (fun h0 ↦ hdm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1 : b₀ ≠ 0)
  have ha_d := ha_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d f)
  have ha_f := ha_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d f)
  have hb_d := hb_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left d g)
  have hb_g := hb_assoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right d g)
  have hab_d : (Polynomial.C a₀.leadingCoeff⁻¹ * a₀) *
      (Polynomial.C b₀.leadingCoeff⁻¹ * b₀) ∣ d :=
    ((hfg.of_isCoprime_of_dvd_left ha_f).of_isCoprime_of_dvd_right hb_g).mul_dvd ha_d hb_d
  have hd_ab : d ∣ a₀ * b₀ := by
    obtain ⟨q, hq⟩ := hd
    have h1 : a₀ = d * EuclideanDomain.gcdA d f + f * EuclideanDomain.gcdB d f :=
      EuclideanDomain.gcd_eq_gcd_ab d f
    have h2 : b₀ = d * EuclideanDomain.gcdA d g + g * EuclideanDomain.gcdB d g :=
      EuclideanDomain.gcd_eq_gcd_ab d g
    refine ⟨d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
      EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
      f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g +
      q * EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g, ?_⟩
    calc a₀ * b₀ = d * (d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
        EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
        f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g) +
        (f * g) * (EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g) := by rw [h1, h2]; ring
      _ = d * (d * EuclideanDomain.gcdA d f * EuclideanDomain.gcdA d g +
        EuclideanDomain.gcdA d f * g * EuclideanDomain.gcdB d g +
        f * EuclideanDomain.gcdB d f * EuclideanDomain.gcdA d g +
        q * EuclideanDomain.gcdB d f * EuclideanDomain.gcdB d g) := by rw [hq]; ring
  exact ⟨_, _, ⟨⟨ham, ha_f⟩, ⟨hbm, hb_g⟩⟩,
    Polynomial.eq_of_monic_of_associated (ham.mul hbm) hdm
      (associated_of_dvd_dvd hab_d ((ha_assoc.mul_mul hb_assoc).dvd_iff_dvd_right.mp hd_ab))⟩

/-- Möbius inversion divisor-sum identity over any field $F$:
$\sum_{d \mid f,\, d\text{ monic}} \mu(d) = \mathbf{1}_{f \in F^\times}$. -/
theorem sum_moebius_dvd_of_field {F : Type*} [Field F] (f : F[X]) [Decidable (IsUnit f)] :
    ∑ d ∈ Polynomial.monicDivisors f, UniqueFactorizationMonoid.moebius d =
      if IsUnit f then 1 else 0 := by
  classical
  have hcl : ∑ d ∈ Polynomial.monicDivisors f, UniqueFactorizationMonoid.moebius d =
      @ite ℤ (IsUnit f) (Classical.propDecidable _) 1 0 := by
    refine UniqueFactorizationMonoid.induction_on_coprime
      (P := fun q : F[X] ↦ ∑ d ∈ Polynomial.monicDivisors q,
        UniqueFactorizationMonoid.moebius d = @ite ℤ (IsUnit q) (Classical.propDecidable _) 1 0)
      f (by simp) ?_ ?_ ?_
    · intro u hu
      rw [Polynomial.monicDivisors_of_isUnit hu, Finset.sum_singleton,
        UniqueFactorizationMonoid.moebius_one, ite_eq_left hu]
    · intro P k hPp
      have hPi : Irreducible P := hPp.irreducible
      obtain ⟨hPm, hassoc⟩ := monicAssociate_spec hPi.ne_zero
      let P₀ : F[X] := Polynomial.C P.leadingCoeff⁻¹ * P
      have hP₀i : Irreducible P₀ := hassoc.irreducible_iff.mp hPi
      have hassoc_pow : Associated (P ^ k) (P₀ ^ k) := by
        obtain ⟨u, hu⟩ := hassoc
        exact ⟨u ^ k, by change P ^ k * (u : F[X]) ^ k = P₀ ^ k; rw [← mul_pow, hu]⟩
      have hinj : Function.Injective (fun j : ℕ ↦ P₀ ^ j) := fun i j hij ↦ by
        have hdeg := congrArg Polynomial.natDegree hij
        rw [hPm.natDegree_pow, hPm.natDegree_pow] at hdeg
        exact Nat.eq_of_mul_eq_mul_right hP₀i.natDegree_pos hdeg
      rw [Polynomial.monicDivisors_associated hassoc_pow,
        monicDivisors_prime_pow_of_field hPm hP₀i k, Finset.sum_image hinj.injOn]
      rcases k with _ | _ | m
      · simp
      · have hnotu : ¬ IsUnit (P ^ 1) := by rw [pow_one]; exact hPi.not_isUnit
        rw [ite_eq_right hnotu, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
          UniqueFactorizationMonoid.moebius_one, hP₀i.moebius_eq, add_neg_cancel]
      · have hnotu : ¬ IsUnit (P ^ (m + 2)) := fun hu ↦
          hPi.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self P (by omega)).trans hu.dvd))
        have hmoeb_pow : ∀ j : ℕ, 2 ≤ j →
            UniqueFactorizationMonoid.moebius (P₀ ^ j) = 0 := fun j hj ↦ by
          apply UniqueFactorizationMonoid.moebius_of_not_squarefree
          intro hsq
          exact hP₀i.not_isUnit
            (hsq P₀ ⟨P₀ ^ (j - 2), by rw [← pow_two, ← pow_add, Nat.add_sub_of_le hj]⟩)
        rw [ite_eq_right hnotu]
        clear hnotu hassoc_pow
        induction m with
        | zero =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
            pow_zero, pow_one, UniqueFactorizationMonoid.moebius_one, hP₀i.moebius_eq,
            hmoeb_pow 2 le_rfl]
          norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, hmoeb_pow (m + 3) (by omega), add_zero]
    · intro a b hrel ha hb
      have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
      rw [monicDivisors_mul_of_field hcop,
        Finset.sum_image (injOn_mul_monicDivisors_of_field hcop), Finset.sum_product]
      have hmul : ∑ x ∈ Polynomial.monicDivisors a, ∑ y ∈ Polynomial.monicDivisors b,
          UniqueFactorizationMonoid.moebius (x * y) =
          (∑ x ∈ Polynomial.monicDivisors a, UniqueFactorizationMonoid.moebius x) *
            (∑ y ∈ Polynomial.monicDivisors b, UniqueFactorizationMonoid.moebius y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        exact isRelPrime_iff_isCoprime.mpr
          ((hcop.of_isCoprime_of_dvd_left
              (Polynomial.mem_monicDivisors_iff.mp hx).2.2).of_isCoprime_of_dvd_right
            (Polynomial.mem_monicDivisors_iff.mp hy).2.2) |>.moebius_mul
      rw [hmul, ha, hb, IsUnit.mul_iff]
      split_ifs <;> simp_all
  rw [hcl]; split_ifs <;> rfl

/-- Möbius inversion divisor-sum identity on $\mathbf{F}_2[x]$:
$\sum_{d \mid f} \mu(d) = \mathbf{1}_{f = 1}$. -/
theorem sum_moebius_dvd (f : (ZMod 2)[X]) [Decidable (f = 1)] :
    ∑ d ∈ Polynomial.monicDivisors f, UniqueFactorizationMonoid.moebius d =
      if f = 1 then 1 else 0 := by
  classical
  have h := sum_moebius_dvd_of_field f
  rw [h]
  by_cases hf : f = 1
  · rw [ite_eq_left (isUnit_iff_eq_one.mpr hf), ite_eq_left hf]
  · rw [ite_eq_right (fun hu ↦ hf (isUnit_iff_eq_one.mp hu)), ite_eq_right hf]

end ArithFuncs

/-! ### 3. Completion $\mathbf{K}_\infty$, torus $\mathbf{T}$, and additive character $e(\alpha)$ -/

section CompletionAndChar

/-- Canonical ring embedding $\mathbf{F}_2[x] \hookrightarrow \mathbf{K}_\infty =
\mathbf{F}_2((x^{-1}))$ at infinity. -/
noncomputable def polyToLaurentInf : (ZMod 2)[X] →+* LaurentSeries (ZMod 2) :=
  (RatFunc.toLaurentInf (ZMod 2)).toRingHom.comp
    (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)))

theorem polyToLaurentInf_apply (f : (ZMod 2)[X]) :
    polyToLaurentInf f =
      RatFunc.toLaurentInf (ZMod 2) (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) f) := rfl

theorem polyToLaurentInf_injective : Function.Injective polyToLaurentInf :=
  (RatFunc.toLaurentInf_injective (ZMod 2)).comp
    (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))

theorem polyToLaurentInf_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    polyToLaurentInf f ≠ 0 :=
  (map_ne_zero_iff polyToLaurentInf polyToLaurentInf_injective).mpr hf

@[simp] theorem polyToLaurentInf_eq_zero_iff {f : (ZMod 2)[X]} :
    polyToLaurentInf f = 0 ↔ f = 0 :=
  map_eq_zero_iff polyToLaurentInf polyToLaurentInf_injective

@[simp] theorem coeff_polyToLaurentInf (f : (ZMod 2)[X]) (n : ℤ) :
    (polyToLaurentInf f).coeff n = if n ≤ 0 then f.coeff (-n).toNat else 0 :=
  RatFunc.coeff_toLaurentInf_poly (ZMod 2) f n

@[simp] theorem infDeg_polyToLaurentInf (f : (ZMod 2)[X]) :
    LaurentSeries.infDeg (polyToLaurentInf f) = f.natDegree :=
  LaurentSeries.infDeg_toLaurentInf_poly f

theorem infNorm_polyToLaurentInf {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    LaurentSeries.infNorm 2 (polyToLaurentInf f) = (2 : ℝ) ^ f.natDegree :=
  LaurentSeries.infNorm_toLaurentInf_poly 2 hf

@[simp] theorem infFracPart_polyToLaurentInf (f : (ZMod 2)[X]) :
    LaurentSeries.infFracPart (ZMod 2) (polyToLaurentInf f) = 0 :=
  LaurentSeries.infFracPart_toLaurentInf_poly f

@[simp] theorem infPolyPart_polyToLaurentInf (f : (ZMod 2)[X]) :
    LaurentSeries.infPolyPart (ZMod 2) (polyToLaurentInf f) = f :=
  LaurentSeries.infPolyPart_toLaurentInf_poly f

/-- Canonical field embedding $\mathbf{F}_2(x) \hookrightarrow \mathbf{K}_\infty$ at infinity. -/
noncomputable def ratToLaurentInf : RatFunc (ZMod 2) →+* LaurentSeries (ZMod 2) :=
  (RatFunc.toLaurentInf (ZMod 2)).toRingHom

theorem ratToLaurentInf_apply (q : RatFunc (ZMod 2)) :
    ratToLaurentInf q = RatFunc.toLaurentInf (ZMod 2) q := rfl

theorem ratToLaurentInf_injective : Function.Injective ratToLaurentInf :=
  RatFunc.toLaurentInf_injective (ZMod 2)

@[simp] theorem ratToLaurentInf_algebraMap (f : (ZMod 2)[X]) :
    ratToLaurentInf (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) f) = polyToLaurentInf f := rfl

/-- Embedding of a polynomial fraction $u / s$ into $\mathbf{K}_\infty$. -/
noncomputable def fracToLaurentInf (u s : (ZMod 2)[X]) : LaurentSeries (ZMod 2) :=
  polyToLaurentInf u / polyToLaurentInf s

lemma fracToLaurentInf_def (u s : (ZMod 2)[X]) :
    fracToLaurentInf u s = polyToLaurentInf u / polyToLaurentInf s := rfl

theorem fracToLaurentInf_eq_ratToLaurentInf (u s : (ZMod 2)[X]) :
    fracToLaurentInf u s =
      ratToLaurentInf (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u /
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s) := by
  rw [fracToLaurentInf_def, map_div₀, ratToLaurentInf_algebraMap, ratToLaurentInf_algebraMap]

@[simp] theorem fracToLaurentInf_zero_left (s : (ZMod 2)[X]) :
    fracToLaurentInf 0 s = 0 := by
  rw [fracToLaurentInf_def, map_zero, zero_div]

@[simp] theorem fracToLaurentInf_zero_right (u : (ZMod 2)[X]) :
    fracToLaurentInf u 0 = 0 := by
  rw [fracToLaurentInf_def, map_zero, div_zero]

@[simp] theorem fracToLaurentInf_one_right (u : (ZMod 2)[X]) :
    fracToLaurentInf u 1 = polyToLaurentInf u := by
  rw [fracToLaurentInf_def, map_one, div_one]

theorem fracToLaurentInf_add_left (u₁ u₂ s : (ZMod 2)[X]) :
    fracToLaurentInf (u₁ + u₂) s = fracToLaurentInf u₁ s + fracToLaurentInf u₂ s := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, fracToLaurentInf_def, map_add, add_div]

theorem fracToLaurentInf_sub_left (u₁ u₂ s : (ZMod 2)[X]) :
    fracToLaurentInf (u₁ - u₂) s = fracToLaurentInf u₁ s - fracToLaurentInf u₂ s := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, fracToLaurentInf_def, map_sub, sub_div]

theorem fracToLaurentInf_mul_left (a u s : (ZMod 2)[X]) :
    polyToLaurentInf a * fracToLaurentInf u s = fracToLaurentInf (a * u) s := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, map_mul, mul_div_assoc]

theorem fracToLaurentInf_mul_right (u a s : (ZMod 2)[X]) :
    fracToLaurentInf u s * polyToLaurentInf a = fracToLaurentInf (u * a) s := by
  rw [mul_comm, fracToLaurentInf_mul_left, mul_comm]

theorem fracToLaurentInf_mul_cancel {c u s : (ZMod 2)[X]} (hc : c ≠ 0) :
    fracToLaurentInf (c * u) (c * s) = fracToLaurentInf u s := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, map_mul, map_mul,
    mul_div_mul_left _ _ (polyToLaurentInf_ne_zero hc)]

theorem fracToLaurentInf_add_fracToLaurentInf {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    fracToLaurentInf u₁ s₁ + fracToLaurentInf u₂ s₂ =
      fracToLaurentInf (u₁ * s₂ + u₂ * s₁) (s₁ * s₂) := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, fracToLaurentInf_def,
    div_add_div _ _ (polyToLaurentInf_ne_zero hs₁) (polyToLaurentInf_ne_zero hs₂),
    map_add, map_mul, map_mul, map_mul]
  ring

theorem fracToLaurentInf_sub_fracToLaurentInf {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    fracToLaurentInf u₁ s₁ - fracToLaurentInf u₂ s₂ =
      fracToLaurentInf (u₁ * s₂ - u₂ * s₁) (s₁ * s₂) := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, fracToLaurentInf_def,
    div_sub_div _ _ (polyToLaurentInf_ne_zero hs₁) (polyToLaurentInf_ne_zero hs₂),
    map_sub, map_mul, map_mul, map_mul]
  ring

/-- The function-field torus $\mathbf{T} = \{\alpha \in \mathbf{K}_\infty : \ord(\alpha) \le -1\}$,
consisting of Laurent series with vanishing polynomial part. -/
def torusInf : Set (LaurentSeries (ZMod 2)) :=
  {α : LaurentSeries (ZMod 2) | ∀ n ≤ 0, α.coeff n = 0}

theorem mem_torusInf_iff {α : LaurentSeries (ZMod 2)} :
    α ∈ torusInf ↔ ∀ n ≤ 0, α.coeff n = 0 := Iff.rfl

/-- Membership in $\mathbf{T}$ is equivalent to $\{\alpha\} = \alpha$. -/
theorem mem_torusInf_iff_infFracPart {α : LaurentSeries (ZMod 2)} :
    α ∈ torusInf ↔ LaurentSeries.infFracPart (ZMod 2) α = α := by
  rw [mem_torusInf_iff]
  refine ⟨fun h ↦ ?_, fun h n hn ↦ ?_⟩
  · ext n
    rw [LaurentSeries.coeff_infFracPart]
    split_ifs with hn
    · rfl
    · exact (h n (by omega)).symm
  · have hn' := congrArg (fun s : LaurentSeries (ZMod 2) ↦ s.coeff n) h
    rw [LaurentSeries.coeff_infFracPart, ite_eq_right (by omega)] at hn'
    exact hn'.symm

/-- Membership in $\mathbf{T}$ is equivalent to $|\alpha|_\infty < 1$. -/
theorem mem_torusInf_iff_infNorm_lt_one {α : LaurentSeries (ZMod 2)} :
    α ∈ torusInf ↔ LaurentSeries.infNorm 2 α < 1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hiff : LaurentSeries.infNorm 2 α < 1 ↔
      LaurentSeries.infNorm 2 α ≤ (2 : ℝ) ^ (-1 : ℤ) := by
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    · rw [LaurentSeries.infNorm_of_ne_zero 2 hα]
      have h0 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := (zpow_zero 2).symm
      rw [h0, zpow_lt_zpow_iff_right₀ h2, zpow_le_zpow_iff_right₀ h2]
      omega
  rw [hiff, LaurentSeries.infNorm_le_zpow_iff_forall_coeff_eq_zero h2, mem_torusInf_iff]
  refine ⟨fun h n hn ↦ h n (by omega), fun h n hn ↦ h n (by omega)⟩

@[simp] theorem infFracPart_mem_torusInf (α : LaurentSeries (ZMod 2)) :
    LaurentSeries.infFracPart (ZMod 2) α ∈ torusInf :=
  mem_torusInf_iff_infFracPart.mpr (LaurentSeries.infFracPart_infFracPart α)

@[simp] theorem zero_mem_torusInf : (0 : LaurentSeries (ZMod 2)) ∈ torusInf :=
  fun _ _ ↦ rfl

theorem add_mem_torusInf {α β : LaurentSeries (ZMod 2)}
    (hα : α ∈ torusInf) (hβ : β ∈ torusInf) : α + β ∈ torusInf := fun n hn ↦ by
  rw [HahnSeries.coeff_add, hα n hn, hβ n hn, add_zero]

theorem neg_mem_torusInf {α : LaurentSeries (ZMod 2)}
    (hα : α ∈ torusInf) : -α ∈ torusInf := fun n hn ↦ by
  rw [HahnSeries.coeff_neg, hα n hn, neg_zero]

theorem sub_mem_torusInf {α β : LaurentSeries (ZMod 2)}
    (hα : α ∈ torusInf) (hβ : β ∈ torusInf) : α - β ∈ torusInf := by
  rw [sub_eq_add_neg]; exact add_mem_torusInf hα (neg_mem_torusInf hβ)

/-- The canonical additive character $e(\alpha) = (-1)^{a_{-1}}$ on $\mathbf{K}_\infty$,
where $a_{-1}$ is the coefficient of $x^{-1}$ (i.e. `α.coeff 1`). -/
noncomputable def addCharInf (α : LaurentSeries (ZMod 2)) : ℝ :=
  if α.coeff 1 = 0 then 1 else -1

lemma addCharInf_def (α : LaurentSeries (ZMod 2)) :
    addCharInf α = if α.coeff 1 = 0 then 1 else -1 := rfl

@[simp] theorem addCharInf_zero : addCharInf 0 = 1 := by
  rw [addCharInf_def, HahnSeries.coeff_zero, ite_eq_left rfl]

/-- Additivity of $e$: $e(\alpha + \beta) = e(\alpha) e(\beta)$. -/
theorem addCharInf_add (α β : LaurentSeries (ZMod 2)) :
    addCharInf (α + β) = addCharInf α * addCharInf β := by
  rw [addCharInf_def, addCharInf_def, addCharInf_def, HahnSeries.coeff_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (α.coeff 1) with ha | ha <;>
    rcases zmod2_cases (β.coeff 1) with hb | hb <;>
    simp [ha, hb, h11]

@[simp] theorem addCharInf_neg (α : LaurentSeries (ZMod 2)) :
    addCharInf (-α) = addCharInf α := by
  rw [addCharInf_def, addCharInf_def, HahnSeries.coeff_neg]
  rcases zmod2_cases (α.coeff 1) with ha | ha <;> simp [ha]

theorem addCharInf_sub (α β : LaurentSeries (ZMod 2)) :
    addCharInf (α - β) = addCharInf α * addCharInf β := by
  rw [sub_eq_add_neg, addCharInf_add, addCharInf_neg]

@[simp] theorem addCharInf_mul_self (α : LaurentSeries (ZMod 2)) :
    addCharInf α * addCharInf α = 1 := by
  rw [← addCharInf_add, addCharInf_def, HahnSeries.coeff_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (α.coeff 1) with ha | ha <;> simp [ha, h11]

@[simp] theorem abs_addCharInf (α : LaurentSeries (ZMod 2)) :
    |addCharInf α| = 1 := by
  rw [addCharInf_def]; split_ifs <;> norm_num

/-- Periodicity of $e$ modulo $\mathbf{F}_2[x]$: $e(f) = 1$ for $f \in \mathbf{F}_2[x]$. -/
@[simp] theorem addCharInf_polyToLaurentInf (f : (ZMod 2)[X]) :
    addCharInf (polyToLaurentInf f) = 1 := by
  rw [addCharInf_def, coeff_polyToLaurentInf, ite_eq_right (by decide : ¬ ((1 : ℤ) ≤ 0)),
    ite_eq_left rfl]

/-- $e(\{\alpha\}) = e(\alpha)$ for all $\alpha \in \mathbf{K}_\infty$. -/
@[simp] theorem addCharInf_infFracPart (α : LaurentSeries (ZMod 2)) :
    addCharInf (LaurentSeries.infFracPart (ZMod 2) α) = addCharInf α := by
  rw [addCharInf_def, addCharInf_def, LaurentSeries.coeff_infFracPart, ite_eq_left le_rfl]

/-- Congruence invariance of $e(f / h)$ modulo $h$. -/
theorem addCharInf_fracToLaurentInf_congr {f₁ f₂ h : (ZMod 2)[X]} (hcongr : h ∣ f₁ - f₂) :
    addCharInf (fracToLaurentInf f₁ h) = addCharInf (fracToLaurentInf f₂ h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · obtain ⟨q, hq⟩ := hcongr
    rw [zero_mul, sub_eq_zero] at hq
    rw [hq]
  · obtain ⟨q, hq⟩ := hcongr
    have hf₁ : f₁ = f₂ + h * q := by linear_combination hq
    rw [hf₁, fracToLaurentInf_add_left, fracToLaurentInf_def (h * q), map_mul,
      mul_div_cancel_left₀ _ (polyToLaurentInf_ne_zero hh), addCharInf_add,
      addCharInf_polyToLaurentInf, mul_one]

end CompletionAndChar

/-! ### 4. Orthogonality and Fourier inversion modulo $h$ (`\label{indicator_mod_r}`) -/

section FourierMod

/-- Canonical bijection between $G_{\deg h}$ and $\mathbf{F}_2[x] / (h)$ for nonzero $h$. -/
noncomputable def polyDegreeLtEquivQuotient {h : (ZMod 2)[X]} (hh : h ≠ 0) :
    polyDegreeLt h.natDegree ≃ ((ZMod 2)[X] ⧸ Ideal.span {h}) := by
  have hm : h.Monic := monic_of_ne_zero hh
  refine Equiv.ofBijective (fun g ↦ Ideal.Quotient.mk (Ideal.span {h}) g.1) ⟨?_, ?_⟩
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    apply Subtype.ext
    by_contra hne
    have hlt : (g₁ - g₂).degree < h.degree := by
      rw [Polynomial.degree_eq_natDegree hh]
      exact mem_polyDegreeLt.mp (sub_mem_polyDegreeLt hg₁ hg₂)
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd heq (sub_ne_zero.mpr hne)) hlt
  · intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdeg : (f %ₘ h).degree < (h.natDegree : WithBot ℕ) := by
      rw [← Polynomial.degree_eq_natDegree hh]
      exact Polynomial.degree_modByMonic_lt f hm
    refine ⟨⟨f %ₘ h, mem_polyDegreeLt.mpr hdeg⟩, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv := Polynomial.modByMonic_add_div f h
    exact ⟨-(f /ₘ h), by
      calc f %ₘ h - f = (f %ₘ h + h * (f /ₘ h)) - f - h * (f /ₘ h) := by ring
        _ = h * -(f /ₘ h) := by rw [hdiv]; ring⟩

/-- Cardinality of the quotient ring $\mathbf{F}_2[x] / (h)$ for nonzero $h$. -/
theorem fintypeCard_quotient_span_eq {h : (ZMod 2)[X]} (hh : h ≠ 0)
    [Fintype ((ZMod 2)[X] ⧸ Ideal.span {h})] :
    Fintype.card ((ZMod 2)[X] ⧸ Ideal.span {h}) = 2 ^ h.natDegree := by
  rw [← Fintype.card_congr (polyDegreeLtEquivQuotient hh), Fintype.card_coe, card_polyDegreeLt]

/-- The additive character $x \mapsto e(x / h)$ descended to $\mathbf{F}_2[x] / (h)$. -/
noncomputable def addCharMod (h : (ZMod 2)[X]) (x : (ZMod 2)[X] ⧸ Ideal.span {h}) : ℝ :=
  Quotient.liftOn' x (fun f ↦ addCharInf (fracToLaurentInf f h)) fun _ _ hab ↦
    addCharInf_fracToLaurentInf_congr
      (Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab))

@[simp] theorem addCharMod_mk (h f : (ZMod 2)[X]) :
    addCharMod h (Ideal.Quotient.mk (Ideal.span {h}) f) =
      addCharInf (fracToLaurentInf f h) := rfl

@[simp] theorem addCharMod_zero (h : (ZMod 2)[X]) : addCharMod h 0 = 1 := by
  change addCharMod h (Ideal.Quotient.mk (Ideal.span {h}) 0) = 1
  rw [addCharMod_mk, fracToLaurentInf_zero_left, addCharInf_zero]

theorem addCharMod_add (h : (ZMod 2)[X]) (x y : (ZMod 2)[X] ⧸ Ideal.span {h}) :
    addCharMod h (x + y) = addCharMod h x * addCharMod h y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, addCharMod_mk, addCharMod_mk, addCharMod_mk,
    fracToLaurentInf_add_left, addCharInf_add]

@[simp] theorem addCharMod_neg (h : (ZMod 2)[X]) (x : (ZMod 2)[X] ⧸ Ideal.span {h}) :
    addCharMod h (-x) = addCharMod h x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_neg, addCharMod_mk, addCharMod_mk]
  have hneg : (-a : (ZMod 2)[X]) = a := CharTwo.neg_eq a
  rw [hneg]

theorem addCharMod_sub (h : (ZMod 2)[X]) (x y : (ZMod 2)[X] ⧸ Ideal.span {h}) :
    addCharMod h (x - y) = addCharMod h x * addCharMod h y := by
  rw [sub_eq_add_neg, addCharMod_add, addCharMod_neg]

private theorem coeff_one_fracToLaurentInf_monomial_mul {d h : (ZMod 2)[X]}
    (hd : d ≠ 0) (hh : h ≠ 0) (hdlt : d.natDegree < h.natDegree) :
    (fracToLaurentInf (Polynomial.X ^ ((h.natDegree - 1) - d.natDegree) * d) h).coeff 1 = 1 := by
  set m := (h.natDegree - 1) - d.natDegree
  set p := Polynomial.X ^ m * d
  have hp0 : p ≠ 0 := mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) hd
  have hpdeg : p.natDegree = h.natDegree - 1 := by
    rw [Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hd,
      Polynomial.natDegree_X_pow]
    omega
  set A := polyToLaurentInf p
  set B := (polyToLaurentInf h)⁻¹
  have hAord : A.order = -(h.natDegree - 1 : ℤ) := by
    have h1 : LaurentSeries.infDeg A = p.natDegree := infDeg_polyToLaurentInf p
    rw [LaurentSeries.infDeg_def, hpdeg] at h1
    omega
  have hBord : B.order = (h.natDegree : ℤ) := by
    have h1 : LaurentSeries.infDeg (polyToLaurentInf h) = h.natDegree := infDeg_polyToLaurentInf h
    have h2 : LaurentSeries.infDeg B = -LaurentSeries.infDeg (polyToLaurentInf h) :=
      LaurentSeries.infDeg_inv (polyToLaurentInf h)
    rw [LaurentSeries.infDeg_def] at h1
    rw [LaurentSeries.infDeg_def, LaurentSeries.infDeg_def] at h2
    omega
  have hAcoeff : A.coeff A.order = 1 := by
    have hsgn := LaurentSeries.infSgn_toLaurentInf_poly (k := ZMod 2) p
    rw [LaurentSeries.infSgn_def, (monic_of_ne_zero hp0).leadingCoeff] at hsgn
    exact hsgn
  have hBcoeff : B.coeff B.order = 1 := by
    have hsgn := LaurentSeries.infSgn_inv (polyToLaurentInf h)
    have hhsgn := LaurentSeries.infSgn_toLaurentInf_poly (k := ZMod 2) h
    rw [LaurentSeries.infSgn_def, (monic_of_ne_zero hh).leadingCoeff] at hhsgn
    rw [LaurentSeries.infSgn_def, LaurentSeries.infSgn_def, polyToLaurentInf_apply, hhsgn,
      inv_one] at hsgn
    exact hsgn
  have hsum_ord : A.order + B.order = 1 := by omega
  have hmul := HahnSeries.coeff_mul_order_add_order A B
  rw [hsum_ord, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hAcoeff, hBcoeff,
    mul_one] at hmul
  exact hmul

/-- Lemma `\label{indicator_mod_r}` over $G_{\deg h}$: for $h \neq 0$,
$\sum_{g \in G_{\deg h}} e(f g h^{-1}) = 2^{\deg h}$ if $h \mid f$ and $0$ otherwise. -/
theorem sum_addCharInf_polyDegreeLt_mul_inv_eq {h : (ZMod 2)[X]} (hh : h ≠ 0) (f : (ZMod 2)[X])
    [Decidable (h ∣ f)] :
    ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h) =
      if h ∣ f then (2 : ℝ) ^ h.natDegree else 0 := by
  classical
  have hcl : ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h) =
      @ite ℝ (h ∣ f) (Classical.propDecidable _) ((2 : ℝ) ^ h.natDegree) 0 := by
    by_cases hdvd : h ∣ f
    · rw [ite_eq_left hdvd]
      have hterm : ∀ g ∈ polyDegreeLt h.natDegree,
          addCharInf (fracToLaurentInf (f * g) h) = 1 := fun g _ ↦ by
        have hdvd' : h ∣ f * g - 0 := by
          rw [sub_zero]; exact dvd_mul_of_dvd_left hdvd g
        rw [addCharInf_fracToLaurentInf_congr hdvd', fracToLaurentInf_zero_left, addCharInf_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_polyDegreeLt, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    · rw [ite_eq_right hdvd]
      set d := EuclideanDomain.gcd f h
      have hd0 : d ≠ 0 := fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hdh : d ∣ h := EuclideanDomain.gcd_dvd_right f h
      have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f h
      have hdle : d.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hdh hh
      have hdlt : d.natDegree < h.natDegree := by
        refine lt_of_le_of_ne hdle fun heq ↦ hdvd ?_
        obtain ⟨q, hq⟩ := hdh
        have hq0 : q ≠ 0 := fun hq0 ↦ hh (by rw [hq, hq0, mul_zero])
        have hqdeg : q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hq
          rw [Polynomial.natDegree_mul hd0 hq0] at this
          omega
        have hq1 : q = 1 := by
          have hc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
          have hm := monic_of_ne_zero hq0
          rw [hc, Polynomial.Monic.def, Polynomial.leadingCoeff_C] at hm
          rw [hc, hm, Polynomial.C_1]
        rw [hq, hq1, mul_one]; exact hdf
      set m := (h.natDegree - 1) - d.natDegree
      set g₀ := (Polynomial.X ^ m * EuclideanDomain.gcdA f h) %ₘ h
      have hg₀_mem : g₀ ∈ polyDegreeLt h.natDegree := by
        rw [mem_polyDegreeLt, ← Polynomial.degree_eq_natDegree hh]
        exact Polynomial.degree_modByMonic_lt _ (monic_of_ne_zero hh)
      have hcongr_g₀ : h ∣ f * g₀ - Polynomial.X ^ m * d := by
        have hmod : h ∣ g₀ - Polynomial.X ^ m * EuclideanDomain.gcdA f h := by
          have hdiv := Polynomial.modByMonic_add_div
            (Polynomial.X ^ m * EuclideanDomain.gcdA f h) h
          exact ⟨-((Polynomial.X ^ m * EuclideanDomain.gcdA f h) /ₘ h), by
            calc g₀ - Polynomial.X ^ m * EuclideanDomain.gcdA f h
                = (g₀ + h * ((Polynomial.X ^ m * EuclideanDomain.gcdA f h) /ₘ h)) -
                    Polynomial.X ^ m * EuclideanDomain.gcdA f h -
                    h * ((Polynomial.X ^ m * EuclideanDomain.gcdA f h) /ₘ h) := by ring
              _ = h * -((Polynomial.X ^ m * EuclideanDomain.gcdA f h) /ₘ h) := by rw [hdiv]; ring⟩
        have hbez : d = f * EuclideanDomain.gcdA f h + h * EuclideanDomain.gcdB f h :=
          EuclideanDomain.gcd_eq_gcd_ab f h
        obtain ⟨q₁, hq₁⟩ := hmod
        refine ⟨f * q₁ - Polynomial.X ^ m * EuclideanDomain.gcdB f h, ?_⟩
        calc f * g₀ - Polynomial.X ^ m * d
            = f * (g₀ - Polynomial.X ^ m * EuclideanDomain.gcdA f h) +
                Polynomial.X ^ m * (f * EuclideanDomain.gcdA f h - d) := by ring
          _ = f * (h * q₁) + Polynomial.X ^ m * (-(h * EuclideanDomain.gcdB f h)) := by
              rw [hq₁, hbez]; ring
          _ = h * (f * q₁ - Polynomial.X ^ m * EuclideanDomain.gcdB f h) := by ring
      have he_g₀ : addCharInf (fracToLaurentInf (f * g₀) h) = -1 := by
        rw [addCharInf_fracToLaurentInf_congr hcongr_g₀, addCharInf_def,
          coeff_one_fracToLaurentInf_monomial_mul hd0 hh hdlt]
        simp
      have hbij : ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * (g + g₀)) h) =
          ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h) := by
        refine Finset.sum_bij (fun g _ ↦ g + g₀) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro g hg; exact add_mem_polyDegreeLt hg hg₀_mem
        · intro g₁ _ g₂ _ heq; exact add_right_cancel heq
        · intro g hg
          refine ⟨g - g₀, sub_mem_polyDegreeLt hg hg₀_mem, sub_add_cancel g g₀⟩
      have hneg : ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h) =
          -∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h) := by
        calc ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h)
            = ∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * (g + g₀)) h) :=
              hbij.symm
          _ = ∑ g ∈ polyDegreeLt h.natDegree,
                addCharInf (fracToLaurentInf (f * g) h) * (-1) := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              rw [mul_add, fracToLaurentInf_add_left, addCharInf_add, he_g₀]
          _ = -∑ g ∈ polyDegreeLt h.natDegree, addCharInf (fracToLaurentInf (f * g) h) := by
              simp
      linarith
  rw [hcl]; split_ifs <;> rfl

/-- Lemma `\label{indicator_mod_r}` over $\mathbf{F}_2[x] / (h)$: for $h \neq 0$ and
$f \in \mathbf{F}_2[x] / (h)$,
$\sum_{g \in \mathbf{F}_2[x] / (h)} e(f g h^{-1}) = 2^{\deg h}$ if $f = 0$ and $0$ otherwise. -/
theorem sum_addCharInf_quotient_eq {h : (ZMod 2)[X]} (hh : h ≠ 0)
    [Fintype ((ZMod 2)[X] ⧸ Ideal.span {h})]
    (f : (ZMod 2)[X] ⧸ Ideal.span {h}) [Decidable (f = 0)] :
    ∑ g : (ZMod 2)[X] ⧸ Ideal.span {h}, addCharMod h (f * g) =
      if f = 0 then (2 : ℝ) ^ h.natDegree else 0 := by
  classical
  have hcl : ∑ g : (ZMod 2)[X] ⧸ Ideal.span {h}, addCharMod h (f * g) =
      @ite ℝ (f = 0) (Classical.propDecidable _) ((2 : ℝ) ^ h.natDegree) 0 := by
    obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective f
    rw [← Equiv.sum_comp (polyDegreeLtEquivQuotient hh)]
    have hterm : ∀ g : polyDegreeLt h.natDegree,
        addCharMod h (Ideal.Quotient.mk (Ideal.span {h}) f₀ * polyDegreeLtEquivQuotient hh g) =
          addCharInf (fracToLaurentInf (f₀ * g.1) h) := fun g ↦ by
      change addCharMod h (Ideal.Quotient.mk (Ideal.span {h}) f₀ *
        Ideal.Quotient.mk (Ideal.span {h}) g.1) = _
      rw [← map_mul, addCharMod_mk]
    simp_rw [hterm]
    rw [Finset.univ_eq_attach, Finset.sum_attach (polyDegreeLt h.natDegree)
      (fun g ↦ addCharInf (fracToLaurentInf (f₀ * g) h)),
      sum_addCharInf_polyDegreeLt_mul_inv_eq hh f₀, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  rw [hcl]; split_ifs <;> rfl

/-- Fourier transform $\widehat{F}(g) = 2^{-\deg h} \sum_{f \in \mathbf{F}_2[x]/(h)}
F(f) e(-f g h^{-1})$ on $\mathbf{F}_2[x] / (h) \to \mathbf{C}$. -/
noncomputable def fourierMod (h : (ZMod 2)[X]) [Fintype ((ZMod 2)[X] ⧸ Ideal.span {h})]
    (F : ((ZMod 2)[X] ⧸ Ideal.span {h}) → ℂ)
    (g : (ZMod 2)[X] ⧸ Ideal.span {h}) : ℂ :=
  ((2 : ℂ) ^ h.natDegree)⁻¹ *
    ∑ f : (ZMod 2)[X] ⧸ Ideal.span {h}, F f * (addCharMod h (-(f * g)) : ℂ)

lemma fourierMod_def (h : (ZMod 2)[X]) [Fintype ((ZMod 2)[X] ⧸ Ideal.span {h})]
    (F : ((ZMod 2)[X] ⧸ Ideal.span {h}) → ℂ)
    (g : (ZMod 2)[X] ⧸ Ideal.span {h}) :
    fourierMod h F g = ((2 : ℂ) ^ h.natDegree)⁻¹ *
      ∑ f : (ZMod 2)[X] ⧸ Ideal.span {h}, F f * (addCharMod h (-(f * g)) : ℂ) := rfl

/-- Fourier inversion formula on $\mathbf{F}_2[x] / (h)$ for complex-valued functions:
$F(f) = \sum_{g \in \mathbf{F}_2[x]/(h)} \widehat{F}(g) e(f g h^{-1})$. -/
theorem fourierMod_inversion {h : (ZMod 2)[X]} (hh : h ≠ 0)
    [Fintype ((ZMod 2)[X] ⧸ Ideal.span {h})]
    (F : ((ZMod 2)[X] ⧸ Ideal.span {h}) → ℂ)
    (f : (ZMod 2)[X] ⧸ Ideal.span {h}) :
    ∑ g : (ZMod 2)[X] ⧸ Ideal.span {h}, fourierMod h F g * (addCharMod h (f * g) : ℂ) = F f := by
  classical
  simp_rw [fourierMod_def, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u : (ZMod 2)[X] ⧸ Ideal.span {h},
      ∑ g : (ZMod 2)[X] ⧸ Ideal.span {h},
        ((2 : ℂ) ^ h.natDegree)⁻¹ *
          (F u * ((addCharMod h (-(u * g)) : ℂ) * (addCharMod h (f * g) : ℂ))) =
      @ite ℂ (u = f) (Classical.propDecidable _) (F f) 0 := by
    intro u
    have hprod : ∀ g : (ZMod 2)[X] ⧸ Ideal.span {h},
        (addCharMod h (-(u * g)) : ℂ) * (addCharMod h (f * g) : ℂ) =
          (addCharMod h ((f - u) * g) : ℂ) := fun g ↦ by
      rw [← Complex.ofReal_mul, ← addCharMod_add, show -(u * g) + f * g = (f - u) * g by ring]
    have hcoe_sum : ∀ s : Finset ((ZMod 2)[X] ⧸ Ideal.span {h}),
        (∑ g ∈ s, (addCharMod h ((f - u) * g) : ℂ)) =
          ((∑ g ∈ s, addCharMod h ((f - u) * g) : ℝ) : ℂ) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp_rw [hprod, ← Finset.mul_sum, hcoe_sum, sum_addCharInf_quotient_eq hh (f - u)]
    by_cases huf : u = f
    · subst huf
      rw [sub_self, ite_eq_left rfl, ite_eq_left rfl]
      push_cast
      rw [mul_comm (F u), inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num))]
    · have hsub : f - u ≠ 0 := fun h0 ↦ huf (sub_eq_zero.mp h0).symm
      rw [ite_eq_right hsub, ite_eq_right huf, Complex.ofReal_zero, mul_zero, mul_zero]
  simp_rw [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl fun u _ ↦ hinner u, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ f)]

end FourierMod

/-! ### 5. Exponential sums over $G_N$ (`\label{exponnents_monic}`) -/

section ExpSumPolyDegreeLt

private theorem coeff_one_single_neg_mul (m : ℕ) (c : ZMod 2) (θ : LaurentSeries (ZMod 2)) :
    (HahnSeries.single (-(m : ℤ)) c * θ).coeff 1 = c * θ.coeff ((m : ℤ) + 1) := by
  classical
  rw [HahnSeries.coeff_mul]
  have hsub : ∀ p ∈ Finset.antidiagonal (HahnSeries.single (-(m : ℤ)) c).isPWO_support
      θ.isPWO_support (1 : ℤ),
      (HahnSeries.single (-(m : ℤ)) c).coeff p.1 * θ.coeff p.2 =
        if p = (-(m : ℤ), (m : ℤ) + 1) then c * θ.coeff ((m : ℤ) + 1) else 0 := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [HahnSeries.coeff_single]
    split_ifs with ha hp hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hp; rfl
    · exfalso; apply hp; ext <;> dsimp <;> omega
    · exfalso; apply ha; exact (Prod.mk.injEq _ _ _ _ ▸ hp).1
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_antidiagonal] at hmem
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · by_cases hθ : θ.coeff ((m : ℤ) + 1) = 0
      · simp [hθ]
      · exfalso; apply hmem
        refine ⟨?_, ?_, by ring⟩
        · rw [HahnSeries.mem_support, HahnSeries.coeff_single, ite_eq_left rfl]; exact hc
        · rw [HahnSeries.mem_support]; exact hθ

/-- Coefficient of $x^{-1}$ in $f \theta$:
$(f \theta)_{-1} = \sum_{j < N} f_j \theta_{-1 - j}$ whenever $\deg f < N$. -/
theorem coeff_one_polyToLaurentInf_mul {N : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ polyDegreeLt N)
    (θ : LaurentSeries (ZMod 2)) :
    (polyToLaurentInf f * θ).coeff 1 =
      ∑ j ∈ Finset.range N, f.coeff j * θ.coeff ((j : ℤ) + 1) := by
  have hgen : ∀ g : (ZMod 2)[X],
      (polyToLaurentInf g * θ).coeff 1 =
        ∑ j ∈ Finset.range N, g.coeff j * θ.coeff ((j : ℤ) + 1) +
          ∑ j ∈ g.support \ Finset.range N, g.coeff j * θ.coeff ((j : ℤ) + 1) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, add_mul, HahnSeries.coeff_add, ih₁, ih₂]
      have hsupp : ∀ h : (ZMod 2)[X],
          ∑ j ∈ Finset.range N, h.coeff j * θ.coeff ((j : ℤ) + 1) +
            ∑ j ∈ h.support \ Finset.range N, h.coeff j * θ.coeff ((j : ℤ) + 1) =
          ∑ j ∈ h.support ∪ Finset.range N, h.coeff j * θ.coeff ((j : ℤ) + 1) := fun h ↦ by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
          Finset.union_comm]
      rw [hsupp g₁, hsupp g₂, hsupp (g₁ + g₂)]
      let U := (g₁ + g₂).support ∪ g₁.support ∪ g₂.support ∪ Finset.range N
      have hext : ∀ h : (ZMod 2)[X], h.support ∪ Finset.range N ⊆ U →
          ∑ j ∈ h.support ∪ Finset.range N, h.coeff j * θ.coeff ((j : ℤ) + 1) =
            ∑ j ∈ U, h.coeff j * θ.coeff ((j : ℤ) + 1) := fun h hsub ↦
        Finset.sum_subset hsub fun j _ hjnot ↦ by
          rw [Finset.mem_union, Polynomial.mem_support_iff, not_or, not_not] at hjnot
          rw [hjnot.1, zero_mul]
      rw [hext (g₁ + g₂) (by intro x hx; simp [U] at hx ⊢; tauto),
        hext g₁ (by intro x hx; simp [U] at hx ⊢; tauto),
        hext g₂ (by intro x hx; simp [U] at hx ⊢; tauto), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_add, add_mul]
    | monomial m c =>
      have hmon : polyToLaurentInf (Polynomial.monomial m c) = HahnSeries.single (-(m : ℤ)) c := by
        rw [polyToLaurentInf_apply, RatFunc.toLaurentInf_algebraMap_monomial]
      rw [hmon, coeff_one_single_neg_mul m c θ]
      by_cases hm : m < N
      · have hsdiff : (Polynomial.monomial m c).support \ Finset.range N = ∅ := by
          ext j
          simp only [Finset.mem_sdiff, Polynomial.mem_support_iff, Polynomial.coeff_monomial,
            Finset.mem_range]
          by_cases hmj : m = j
          · subst hmj; simp [hm]
          · simp [hmj]
        rw [hsdiff, Finset.sum_empty, add_zero,
          Finset.sum_eq_single m (fun j _ hjm ↦ by simp [Polynomial.coeff_monomial, hjm.symm])
            (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot)]
        simp
      · have hsdiff : ∑ j ∈ (Polynomial.monomial m c).support \ Finset.range N,
            (Polynomial.monomial m c).coeff j * θ.coeff ((j : ℤ) + 1) =
            c * θ.coeff ((m : ℤ) + 1) := by
          by_cases hc : c = 0
          · simp [hc]
          · have hsupp : (Polynomial.monomial m c).support \ Finset.range N = {m} := by
              ext j
              simp only [Finset.mem_sdiff, Polynomial.mem_support_iff, Polynomial.coeff_monomial,
                Finset.mem_range, Finset.mem_singleton]
              by_cases hmj : m = j
              · subst hmj; simp [hc, hm]
              · simp [Ne.symm hmj]
            rw [hsupp, Finset.sum_singleton, Polynomial.coeff_monomial_same]
        rw [hsdiff, Finset.sum_eq_zero (fun j hj ↦ ?_), zero_add]
        have hjm : m ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hjm]
  have hvanish : f.support \ Finset.range N = ∅ := by
    ext j
    simp only [Finset.mem_sdiff, Polynomial.mem_support_iff, Finset.mem_range, not_lt]
    refine ⟨fun ⟨hc, hjN⟩ ↦ absurd ?_ hc, by simp⟩
    exact Polynomial.coeff_eq_zero_of_degree_lt
      ((mem_polyDegreeLt.mp hf).trans_le (WithBot.coe_le_coe.mpr hjN))
  rw [hgen f, hvanish, Finset.sum_empty, add_zero]

/-- Lemma `\label{exponnents_monic}`: for any $N \in \mathbb{N}$ and $\theta \in \mathbf{K}_\infty$,
$\sum_{f \in G_N} e(f \theta) = 2^N$ if $|\{\theta\}|_\infty < 2^{-N}$ and $0$ otherwise. -/
theorem sum_polyDegreeLt_addCharInf (N : ℕ) (θ : LaurentSeries (ZMod 2)) :
    ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) =
      if LaurentSeries.infNorm 2 (LaurentSeries.infFracPart (ZMod 2) θ) < (2 : ℝ) ^ (-(N : ℤ))
      then (2 : ℝ) ^ N else 0 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hcond_iff :
      LaurentSeries.infNorm 2 (LaurentSeries.infFracPart (ZMod 2) θ) < (2 : ℝ) ^ (-(N : ℤ)) ↔
        ∀ j < N, θ.coeff ((j : ℤ) + 1) = 0 := by
    have hlt_le :
        LaurentSeries.infNorm 2 (LaurentSeries.infFracPart (ZMod 2) θ) < (2 : ℝ) ^ (-(N : ℤ)) ↔
          LaurentSeries.infNorm 2 (LaurentSeries.infFracPart (ZMod 2) θ) ≤
            (2 : ℝ) ^ (-(N : ℤ) - 1) := by
      set r := LaurentSeries.infFracPart (ZMod 2) θ
      rcases eq_or_ne r 0 with hr | hr
      · rw [hr, LaurentSeries.infNorm_zero]
        exact ⟨fun _ ↦ zpow_nonneg (by norm_num) _, fun _ ↦ zpow_pos (by norm_num) _⟩
      · rw [LaurentSeries.infNorm_of_ne_zero 2 hr,
          zpow_lt_zpow_iff_right₀ h2, zpow_le_zpow_iff_right₀ h2]
        omega
    rw [hlt_le, ← LaurentSeries.infTailCoords_eq_zero_iff h2 N θ]
    refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congrFun h ⟨j, hj⟩
      simpa only [LaurentSeries.infTailCoords_apply, Pi.zero_apply] using h0
    · ext ⟨j, hj⟩
      simpa only [LaurentSeries.infTailCoords_apply, Pi.zero_apply] using h j hj
  split_ifs with hnorm
  · have hzero := hcond_iff.mp hnorm
    have hterm : ∀ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) = 1 := fun f hf ↦ by
      rw [addCharInf_def, coeff_one_polyToLaurentInf_mul hf θ]
      have hs0 : ∑ j ∈ Finset.range N, f.coeff j * θ.coeff ((j : ℤ) + 1) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_range.mp hj), mul_zero]
      rw [hs0, ite_eq_left rfl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_polyDegreeLt, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · have hex : ∃ j < N, θ.coeff ((j : ℤ) + 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnorm (hcond_iff.mpr hall)
    obtain ⟨j₀, hj₀, hθj₀⟩ := hex
    set f₀ : (ZMod 2)[X] := Polynomial.X ^ j₀
    have hf₀_mem : f₀ ∈ polyDegreeLt N := by
      rw [mem_polyDegreeLt, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hj₀
    have he_f₀ : addCharInf (polyToLaurentInf f₀ * θ) = -1 := by
      rw [addCharInf_def, coeff_one_polyToLaurentInf_mul hf₀_mem θ]
      have hs : ∑ j ∈ Finset.range N, f₀.coeff j * θ.coeff ((j : ℤ) + 1) =
          θ.coeff ((j₀ : ℤ) + 1) := by
        rw [Finset.sum_eq_single j₀ (fun j _ hjm ↦ ?_)
          (fun hnot ↦ absurd (Finset.mem_range.mpr hj₀) hnot)]
        · simp [f₀]
        · simp [f₀, Polynomial.coeff_X_pow, hjm]
      rw [hs, ite_eq_right hθj₀]
    have hbij : ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf (f + f₀) * θ) =
        ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) := by
      refine Finset.sum_bij (fun f _ ↦ f + f₀) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro f hf; exact add_mem_polyDegreeLt hf hf₀_mem
      · intro f₁ _ f₂ _ heq; exact add_right_cancel heq
      · intro f hf; refine ⟨f - f₀, sub_mem_polyDegreeLt hf hf₀_mem, sub_add_cancel f f₀⟩
    have hneg : ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) =
        -∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) := by
      calc ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ)
          = ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf (f + f₀) * θ) := hbij.symm
        _ = ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) * (-1) := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [map_add, add_mul, addCharInf_add, he_f₀]
        _ = -∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * θ) := by
            simp
    linarith

end ExpSumPolyDegreeLt

/-! ### 6. Reduced denominators and separation lower bound -/

section RatDenomSeparation

/-- The monic denominator $\denom(q) \in \mathbf{F}_2[x]$ of a rational function
$q \in \mathbf{F}_2(x)$ in lowest terms (equal to $1$ at $q = 0$). -/
noncomputable def ratDenom (q : RatFunc (ZMod 2)) : (ZMod 2)[X] := q.denom

lemma ratDenom_def (q : RatFunc (ZMod 2)) : ratDenom q = q.denom := rfl

/-- The numerator of $q \in \mathbf{F}_2(x)$ in lowest terms. -/
noncomputable def ratNum (q : RatFunc (ZMod 2)) : (ZMod 2)[X] := q.num

lemma ratNum_def (q : RatFunc (ZMod 2)) : ratNum q = q.num := rfl

@[simp] theorem ratDenom_zero : ratDenom 0 = 1 := RatFunc.denom_zero

@[simp] theorem ratNum_zero : ratNum 0 = 0 := RatFunc.num_zero

@[simp] theorem ratDenom_algebraMap (f : (ZMod 2)[X]) :
    ratDenom (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) f) = 1 :=
  RatFunc.denom_algebraMap f

@[simp] theorem ratNum_algebraMap (f : (ZMod 2)[X]) :
    ratNum (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) f) = f :=
  RatFunc.num_algebraMap f

theorem ratDenom_ne_zero (q : RatFunc (ZMod 2)) : ratDenom q ≠ 0 :=
  RatFunc.denom_ne_zero q

theorem ratDenom_monic (q : RatFunc (ZMod 2)) : (ratDenom q).Monic :=
  RatFunc.monic_denom q

theorem isCoprime_ratNum_ratDenom (q : RatFunc (ZMod 2)) :
    IsCoprime (ratNum q) (ratDenom q) :=
  RatFunc.isCoprime_num_denom q

theorem fracToLaurentInf_ratNum_ratDenom (q : RatFunc (ZMod 2)) :
    fracToLaurentInf (ratNum q) (ratDenom q) = ratToLaurentInf q := by
  rw [fracToLaurentInf_eq_ratToLaurentInf, ratNum_def, ratDenom_def, RatFunc.num_div_denom]

/-- The denominator of a fraction $u / s$ divides $s$ whenever $s \neq 0$. -/
theorem ratDenom_div_dvd {u s : (ZMod 2)[X]} (hs : s ≠ 0) :
    ratDenom (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u /
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s) ∣ s := by
  set q := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u /
    algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s
  have hq := RatFunc.num_div_denom q
  have hqd0 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr
      (RatFunc.denom_ne_zero q)
  have hs0 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs
  have heq : q.num * s = u * q.denom :=
    IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2))
      (by rw [map_mul, map_mul]; exact (div_eq_div_iff hqd0 hs0).mp hq)
  exact (RatFunc.isCoprime_num_denom q).symm.dvd_of_dvd_mul_left
    ⟨u, by rw [heq, mul_comm]⟩

/-- For coprime $u, s$ with $s \neq 0$, $\denom(u / s) = s$. -/
theorem ratDenom_div_of_isCoprime {u s : (ZMod 2)[X]} (hs : s ≠ 0) (hcop : IsCoprime u s) :
    ratDenom (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u /
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s) = s := by
  set q := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u /
    algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s
  have hq := RatFunc.num_div_denom q
  have hqd0 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr
      (RatFunc.denom_ne_zero q)
  have hs0 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs
  have heq : q.num * s = u * q.denom :=
    IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2))
      (by rw [map_mul, map_mul]; exact (div_eq_div_iff hqd0 hs0).mp hq)
  exact eq_of_associated (associated_of_dvd_dvd (ratDenom_div_dvd hs)
    (hcop.symm.dvd_of_dvd_mul_left ⟨q.num, by rw [ratDenom_def, ← heq, mul_comm]⟩))

/-- Denominator divisibility under addition: $\denom(q_1 + q_2) \mid \denom(q_1) \denom(q_2)$. -/
theorem ratDenom_add_dvd (q₁ q₂ : RatFunc (ZMod 2)) :
    ratDenom (q₁ + q₂) ∣ ratDenom q₁ * ratDenom q₂ := by
  have hd₁ : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q₁.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr
      (RatFunc.denom_ne_zero q₁)
  have hd₂ : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q₂.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr
      (RatFunc.denom_ne_zero q₂)
  have hsum : q₁ + q₂ =
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (q₁.num * q₂.denom + q₂.num * q₁.denom) /
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (q₁.denom * q₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom q₁, ← RatFunc.num_div_denom q₂]
    rw [div_add_div _ _ hd₁ hd₂, map_add, map_mul, map_mul, map_mul]
    ring
  rw [hsum]
  exact ratDenom_div_dvd (mul_ne_zero (RatFunc.denom_ne_zero q₁) (RatFunc.denom_ne_zero q₂))

/-- Denominator divisibility under subtraction: $\denom(q_1 - q_2) \mid \denom(q_1) \denom(q_2)$. -/
theorem ratDenom_sub_dvd (q₁ q₂ : RatFunc (ZMod 2)) :
    ratDenom (q₁ - q₂) ∣ ratDenom q₁ * ratDenom q₂ := by
  have hd₁ : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q₁.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr
      (RatFunc.denom_ne_zero q₁)
  have hd₂ : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q₂.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr
      (RatFunc.denom_ne_zero q₂)
  have hsub : q₁ - q₂ =
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (q₁.num * q₂.denom - q₂.num * q₁.denom) /
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (q₁.denom * q₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom q₁, ← RatFunc.num_div_denom q₂]
    rw [div_sub_div _ _ hd₁ hd₂, map_sub, map_mul, map_mul, map_mul]
    ring
  rw [hsub]
  exact ratDenom_div_dvd (mul_ne_zero (RatFunc.denom_ne_zero q₁) (RatFunc.denom_ne_zero q₂))

/-- $\denom(q) = 1$ if and only if $q$ is a polynomial. -/
theorem ratDenom_eq_one_iff_mem_range_algebraMap (q : RatFunc (ZMod 2)) :
    ratDenom q = 1 ↔ q ∈ Set.range (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))) := by
  refine ⟨fun h1 ↦ ⟨q.num, ?_⟩, ?_⟩
  · have hq := RatFunc.num_div_denom q
    rw [ratDenom_def] at h1
    rw [h1, map_one, div_one] at hq
    exact hq
  · rintro ⟨f, rfl⟩
    exact ratDenom_algebraMap f

/-- Diophantine separation lower bound: when $s_1, s_2 \neq 0$ and
$u_1/s_1 - u_2/s_2 \notin \mathbf{F}_2[x]$, we have
$|\{u_1/s_1 - u_2/s_2\}|_\infty \ge 2^{-\deg s_1 - \deg s_2}$. -/
theorem infNorm_frac_sub_ge_of_ne {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hne : fracToLaurentInf u₁ s₁ - fracToLaurentInf u₂ s₂ ∉ Set.range polyToLaurentInf) :
    (2 : ℝ) ^ (-((s₁.natDegree : ℤ) + (s₂.natDegree : ℤ))) ≤
      LaurentSeries.infNorm 2
        (LaurentSeries.infFracPart (ZMod 2)
          (fracToLaurentInf u₁ s₁ - fracToLaurentInf u₂ s₂)) := by
  set w := fracToLaurentInf u₁ s₁ - fracToLaurentInf u₂ s₂
  set a := LaurentSeries.infPolyPart (ZMod 2) w
  set r := LaurentSeries.infFracPart (ZMod 2) w
  have hsplit : polyToLaurentInf a + r = w :=
    LaurentSeries.toLaurentInf_infPolyPart_add_infFracPart w
  have hr0 : r ≠ 0 := by
    intro hr
    apply hne
    refine ⟨a, ?_⟩
    rw [← hsplit, hr, add_zero]
  have hs₁₂ : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  set num := (u₁ * s₂ - u₂ * s₁) - a * (s₁ * s₂)
  have hr_eq : r = fracToLaurentInf num (s₁ * s₂) := by
    have hw : w = fracToLaurentInf (u₁ * s₂ - u₂ * s₁) (s₁ * s₂) :=
      fracToLaurentInf_sub_fracToLaurentInf hs₁ hs₂
    calc r = w - polyToLaurentInf a := eq_sub_of_add_eq' hsplit
      _ = fracToLaurentInf (u₁ * s₂ - u₂ * s₁) (s₁ * s₂) -
            polyToLaurentInf a * polyToLaurentInf (s₁ * s₂) / polyToLaurentInf (s₁ * s₂) := by
          rw [hw, mul_div_cancel_right₀ _ (polyToLaurentInf_ne_zero hs₁₂)]
      _ = fracToLaurentInf num (s₁ * s₂) := by
          rw [fracToLaurentInf_def, fracToLaurentInf_def, ← sub_div, ← map_mul, ← map_sub]
  have hnum0 : num ≠ 0 := by
    intro h0
    apply hr0
    rw [hr_eq, h0, fracToLaurentInf_zero_left]
  rw [hr_eq, fracToLaurentInf_def, LaurentSeries.infNorm_div (by norm_num),
    infNorm_polyToLaurentInf hnum0, infNorm_polyToLaurentInf hs₁₂,
    Polynomial.natDegree_mul hs₁ hs₂, pow_add, zpow_neg, zpow_add₀ (by norm_num),
    zpow_natCast, zpow_natCast, ← one_div]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num))
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))

/-- Separation lower bound for distinct reduced fractions $u_1 / s_1 \neq u_2 / s_2$ in
$\mathbf{T}$ ($\deg u_i < \deg s_i$). -/
theorem infNorm_frac_sub_ge_of_ne' {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hu₁ : u₁.degree < s₁.degree) (hu₂ : u₂.degree < s₂.degree)
    (hne : fracToLaurentInf u₁ s₁ ≠ fracToLaurentInf u₂ s₂) :
    (2 : ℝ) ^ (-((s₁.natDegree : ℤ) + (s₂.natDegree : ℤ))) ≤
      LaurentSeries.infNorm 2 (fracToLaurentInf u₁ s₁ - fracToLaurentInf u₂ s₂) := by
  have htorus_of : ∀ {u s : (ZMod 2)[X]}, s ≠ 0 → u.degree < s.degree →
      fracToLaurentInf u s ∈ torusInf := by
    intro u s hs hu
    rw [mem_torusInf_iff_infNorm_lt_one, fracToLaurentInf_def,
      LaurentSeries.infNorm_div (by norm_num), infNorm_polyToLaurentInf hs]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rw [infNorm_polyToLaurentInf hu0, div_lt_one (pow_pos (by norm_num) _)]
      have hnat : u.natDegree < s.natDegree := by
        rw [Polynomial.degree_eq_natDegree hu0, Polynomial.degree_eq_natDegree hs,
          Nat.cast_lt] at hu
        exact hu
      exact pow_lt_pow_right₀ (by norm_num) hnat
  have hsub_torus : fracToLaurentInf u₁ s₁ - fracToLaurentInf u₂ s₂ ∈ torusInf :=
    sub_mem_torusInf (htorus_of hs₁ hu₁) (htorus_of hs₂ hu₂)
  rw [← mem_torusInf_iff_infFracPart.mp hsub_torus]
  refine infNorm_frac_sub_ge_of_ne hs₁ hs₂ ?_
  rintro ⟨a, ha⟩
  have ha0 : a = 0 := by
    have h0 := (LaurentSeries.infPolyPart_eq_and_infFracPart_eq_of_eq_add
      (a := 0) (by rw [← polyToLaurentInf_apply, map_zero, zero_add]) hsub_torus).1
    have := congrArg (LaurentSeries.infPolyPart (ZMod 2)) ha
    rwa [infPolyPart_polyToLaurentInf, h0] at this
  rw [ha0, map_zero] at ha
  exact hne (sub_eq_zero.mp ha.symm)

end RatDenomSeparation

end Papers.arxiv_2510_27573
