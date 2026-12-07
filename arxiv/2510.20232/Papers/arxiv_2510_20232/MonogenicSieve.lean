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

public import Papers.arxiv_2510_20232.SquarefreeAP
public import Papers.arxiv_2510_20232.SublatticeCongruence

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Papers.arxiv_2510_20232.LocalObstruction
import Papers.arxiv_2510_20232.PrimeAvoidanceSieve
import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Chebotarev and Prime-Avoidance Sieve for Exceptional Monogenic Pure Parameters

Proves that for every fixed degree $n \ge 3$ and every sublattice index $I > 1$ satisfying
$I^2 \mid n^n$, the obstruction parameter set `monogenicObstructionParamSet n I` has one-sided
natural density $0$ unconditionally under standard Lean axioms.

Combining the prime-power reduction and Frobenius bridge of `PrimeAvoidanceSieve`, we prove the
remaining non-cyclotomic Kummer obstructions (odd prime $p$, quadratic $B_0 \ne 2$, and quartic
$B = 2 s^2$) and dispatch all four cases:
1. Odd prime power $p^{r+1} \mid M = n(n - 1)/2$ failing to divide all prime exponents of $I$.
2. $r = 0, B_0 = 2$ via quadratic reciprocity on primes $q \equiv 5 \pmod 8$.
3. $B_0 \ne 2$ via quadratic Chebotarev in $\mathbb{Q}(\zeta_{2^{r+2}}, \sqrt{B_0})$.
4. $r \ge 1, B_0 = 2$ (where $I^2 \mid n^n$ forces $2^{r+2} \mid M$) via quartic Chebotarev in
   $\mathbb{Q}(\zeta_{2^{r+3}}, \sqrt[4]{B})$.

## Main declarations

* `Papers.«arxiv-2510.20232».hasOneSidedDensity_monogenicObstructionParamSet_zero`: one-sided
  density zero of `monogenicObstructionParamSet n I` for $n \ge 3$, $1 < I$, $I^2 \mid n^n$.

## Source correspondence

From `revised_IJNT_2.tex`, Section `\label{sec:intro}`:
* `\label{cor:intro-comparison}` (2) and (3) (sieve step):
  `hasOneSidedDensity_monogenicObstructionParamSet_zero`.
-/

public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter IsDedekindDomain NumberField Polynomial TauCeti.NumberField
open scoped NumberField Topology

/-! ### Section 1: Non-Cyclotomic Radical Obstructions and Galois Automorphisms -/

section NonCyclotomicKummer

private lemma not_mem_cyclotomic_of_pow_eq_prime_odd
    {L : Type*} [Field L] [CharZero L] {m₀ p B : ℕ}
    [NeZero m₀] (hp : p.Prime) (hp2 : p ≠ 2) (hB : B ≠ 0)
    (hfac_other : ∀ ℓ : ℕ, ℓ ≠ p → p ∣ B.factorization ℓ)
    (hfac_p : ¬ p ∣ B.factorization p)
    {ζ z : L} (hζ : IsPrimitiveRoot ζ m₀) (hz : z ^ p = (B : L)) :
    z ∉ IntermediateField.adjoin ℚ {ζ} := by
  classical
  intro hzF
  let F := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m₀} ℚ F := hζ.isCyclotomicExtension_adjoin_singleton
  have : NumberField F := IsCyclotomicExtension.numberField {m₀} ℚ F
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {m₀} ℚ F
  let zF : F := ⟨z, hzF⟩
  have hzF_pow : zF ^ p = (B : F) := Subtype.ext (by simpa [zF] using hz)
  let C₀ := ∏ ℓ ∈ B.primeFactors.erase p, ℓ ^ (B.factorization ℓ / p)
  have hC₀_pos : 0 < C₀ :=
    Finset.prod_pos fun ℓ hℓ ↦ pow_pos (Nat.prime_of_mem_primeFactors
      (Finset.mem_erase.mp hℓ).2).pos _
  let e := B.factorization p
  have hC₀_pow : C₀ ^ p = ∏ ℓ ∈ B.primeFactors.erase p, ℓ ^ (B.factorization ℓ) := by
    dsimp only [C₀]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    rw [← pow_mul, Nat.div_mul_cancel (hfac_other ℓ (Finset.mem_erase.mp hℓ).1)]
  have hB_decomp : B = p ^ e * C₀ ^ p := by
    have hprod := Nat.prod_factorization_pow_eq_self hB
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    rw [hC₀_pow]
    by_cases hp_mem : p ∈ B.primeFactors
    · rw [← Finset.mul_prod_erase B.primeFactors (fun ℓ ↦ ℓ ^ (B.factorization ℓ)) hp_mem]
        at hprod
      exact hprod.symm
    · have he0 : e = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd ↦ hp_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, hB⟩))
      rw [he0, pow_zero, one_mul, Finset.erase_eq_of_notMem hp_mem]
      exact hprod.symm
  have he_cop : Nat.Coprime e p := (hp.coprime_iff_not_dvd.mpr hfac_p).symm
  let u : ℤ := Nat.gcdA e p
  let v : ℤ := Nat.gcdB e p
  have hbez : (e : ℤ) * u + (p : ℤ) * v = 1 := by
    have hg := Nat.gcd_eq_gcd_ab e p
    rw [he_cop] at hg
    simpa [u, v] using hg.symm
  have hpF_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hC₀F_ne : (C₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hC₀_pos.ne'
  let y : F := (zF / (C₀ : F)) ^ u * (p : F) ^ v
  have hzC_pow : (zF / (C₀ : F)) ^ p = (p : F) ^ e := by
    have hB_F : (B : F) = (p : F) ^ e * (C₀ : F) ^ p := by exact_mod_cast hB_decomp
    rw [div_pow, hzF_pow, hB_F, mul_div_cancel_right₀ _ (pow_ne_zero p hC₀F_ne)]
  have hy_pow : y ^ p = (p : F) := by
    calc y ^ p
        = ((zF / (C₀ : F)) ^ u) ^ p * ((p : F) ^ v) ^ p := mul_pow _ _ _
      _ = ((zF / (C₀ : F)) ^ (p : ℤ)) ^ u * ((p : F) ^ v) ^ (p : ℤ) := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm u (p : ℤ), zpow_mul, ← zpow_natCast]
      _ = ((p : F) ^ (e : ℤ)) ^ u * (p : F) ^ ((p : ℤ) * v) := by
          rw [zpow_natCast, hzC_pow, ← zpow_mul, mul_comm v (p : ℤ), zpow_natCast]
      _ = (p : F) ^ ((e : ℤ) * u + (p : ℤ) * v) := by
          rw [← zpow_mul, ← zpow_add₀ hpF_ne]
      _ = (p : F) := by rw [hbez, zpow_one]
  let E := IntermediateField.adjoin ℚ {y}
  have : IsAbelianGalois ℚ E := inferInstance
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (p : ℚ)) := by
    have hpp2 : ¬ (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      intro h
      have hN : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp h
      have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hN
      nlinarith [hp.two_le]
    exact irreducible_X_pow_sub_C_of_prime_dvd_not_sq_dvd hp.pos hp (dvd_refl (p : ℤ)) hpp2
  have hmin : minpoly ℚ y = Polynomial.X ^ p - Polynomial.C (p : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_
      (Polynomial.monic_X_pow_sub_C (p : ℚ) hp.ne_zero)).symm
    simp [hy_pow]
  have hy_int : IsIntegral ℚ y :=
    IsIntegral.of_pow hp.pos (by rw [hy_pow]; exact isIntegral_natCast p)
  have hfinE : Module.finrank ℚ E = p := by
    rw [IntermediateField.adjoin.finrank hy_int, hmin, Polynomial.natDegree_X_pow_sub_C]
  let yE : E := ⟨y, IntermediateField.subset_adjoin _ _ (Set.mem_singleton y)⟩
  have hyE_pow : yE ^ p = (p : E) := Subtype.ext (by simpa [yE] using hy_pow)
  have hminE : minpoly ℚ yE = Polynomial.X ^ p - Polynomial.C (p : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_
      (Polynomial.monic_X_pow_sub_C (p : ℚ) hp.ne_zero)).symm
    simp [hyE_pow]
  have hsplitsE :
      ((Polynomial.X ^ p - Polynomial.C (p : ℚ) : ℚ[X]).map (algebraMap ℚ E)).Splits := by
    rw [← hminE]
    exact Normal.splits (inferInstance : Normal ℚ E) yE
  have hmapE : (Polynomial.X ^ p - Polynomial.C (p : ℚ) : ℚ[X]).map (algebraMap ℚ E) =
      Polynomial.X ^ p - Polynomial.C (p : E) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_natCast]
  rw [hmapE] at hsplitsE
  have hsepE : (Polynomial.X ^ p - Polynomial.C (p : E)).Separable :=
    Polynomial.separable_X_pow_sub_C (p : E) (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hroots_card : (Polynomial.X ^ p - Polynomial.C (p : E)).roots.card = p := by
    rw [← hsplitsE.natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_C]
  have hyE_mem : yE ∈ (Polynomial.X ^ p - Polynomial.C (p : E)).roots := by
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hp.pos (p : E)),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hyE_pow, sub_self]
  have herase_pos : 0 < ((Polynomial.X ^ p - Polynomial.C (p : E)).roots.erase yE).card := by
    rw [Multiset.card_erase_of_mem hyE_mem, hroots_card]
    change 0 < p - 1
    exact Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨y', hy'⟩ := Multiset.card_pos_iff_exists_mem.mp herase_pos
  have hy'_mem : y' ∈ (Polynomial.X ^ p - Polynomial.C (p : E)).roots :=
    Multiset.mem_of_mem_erase hy'
  have hy'_ne : y' ≠ yE := by
    intro heq
    have hnodup : (Polynomial.X ^ p - Polynomial.C (p : E)).roots.Nodup :=
      Polynomial.nodup_roots hsepE
    have hcount := Multiset.nodup_iff_count_le_one.mp hnodup yE
    have h1 : 1 ≤ ((Polynomial.X ^ p - Polynomial.C (p : E)).roots.erase yE).count yE :=
      Multiset.count_pos.mpr (heq ▸ hy')
    rw [Multiset.count_erase_self] at h1
    omega
  have hy'_pow : y' ^ p = (p : E) := by
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hp.pos (p : E)),
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hy'_mem
    exact hy'_mem
  let ξ₀ : E := y' / yE
  have hyE_ne : yE ≠ 0 := by
    intro h0
    have hp0 : (p : E) = 0 := by rw [← hyE_pow, h0, zero_pow hp.ne_zero]
    exact hp.ne_zero (by exact_mod_cast hp0)
  have hξ₀_pow : ξ₀ ^ p = 1 := by
    rw [div_pow, hy'_pow, hyE_pow, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
  have hξ₀_ne : ξ₀ ≠ 1 := by
    intro h1
    exact hy'_ne ((div_eq_one_iff_eq hyE_ne).mp h1)
  have hξ₀ : IsPrimitiveRoot ξ₀ p :=
    isPrimitiveRoot_of_mem_nthRootsFinset hp ((Polynomial.mem_nthRootsFinset hp.pos 1).mpr hξ₀_pow)
      hξ₀_ne
  let Kξ : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ξ₀}
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfinKξ : Module.finrank ℚ Kξ = p - 1 := by
    rw [hξ₀.finrank_adjoin_eq_totient, Nat.totient_prime hp]
  have hdvd_fin : p - 1 ∣ p := by
    rw [← hfinKξ, ← hfinE]
    simpa [IntermediateField.finrank_top'] using
      IntermediateField.finrank_dvd_of_le_right (le_top : Kξ ≤ ⊤)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases (Nat.dvd_prime hp).mp hdvd_fin with h1 | heq <;> omega

private lemma not_mem_cyclotomic_quartic_of_two_mul_sq
    {L : Type*} [Field L] [CharZero L] {m₀ B s : ℕ}
    [NeZero m₀] (hm₀_16 : 16 ∣ m₀) (hm₀_cop5 : Nat.Coprime 5 m₀)
    (hs : 1 ≤ s) (hB : B = 2 * s ^ 2)
    {ζ z : L} (hζ : IsPrimitiveRoot ζ m₀) (hz : z ^ 4 = (B : L)) :
    z ∉ IntermediateField.adjoin ℚ {ζ} := by
  intro hzF
  let F := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m₀} ℚ F := hζ.isCyclotomicExtension_adjoin_singleton
  have : NumberField F := IsCyclotomicExtension.numberField {m₀} ℚ F
  let zF : F := ⟨z, hzF⟩
  have hzF_pow : zF ^ 4 = (B : F) := Subtype.ext (by simpa [zF] using hz)
  have hzF_ne : zF ≠ 0 := by
    intro h0
    have hB0 : (B : F) = 0 := by rw [← hzF_pow, h0, zero_pow (by decide)]
    have hBN : B = 0 := by exact_mod_cast hB0
    have : 2 ≤ B := by
      have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
      omega
    omega
  let ζF : F := ⟨ζ, IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ)⟩
  have hζF : IsPrimitiveRoot ζF m₀ :=
    IsPrimitiveRoot.of_map_of_injective (by simpa [ζF] using hζ) F.val.injective
  have hm₀_pos : 0 < m₀ := NeZero.pos m₀
  have h8_dvd : 8 ∣ m₀ := dvd_trans (by decide : 8 ∣ 16) hm₀_16
  let η : F := ζF ^ (m₀ / 8)
  have hη_8 : η ^ 8 = 1 := by
    change (ζF ^ (m₀ / 8)) ^ 8 = 1
    rw [← pow_mul, Nat.div_mul_cancel h8_dvd, hζF.pow_eq_one]
  have hη_4_ne : η ^ 4 ≠ 1 := by
    intro h1
    have h4_eq : η ^ 4 = ζF ^ (m₀ / 2) := by
      change (ζF ^ (m₀ / 8)) ^ 4 = ζF ^ (m₀ / 2)
      rw [← pow_mul]
      congr 1
      obtain ⟨t, ht⟩ := h8_dvd
      rw [ht]
      omega
    rw [h4_eq] at h1
    have hdvd : m₀ ∣ m₀ / 2 := hζF.dvd_of_pow_eq_one _ h1
    have hhalf_pos : 0 < m₀ / 2 := by
      obtain ⟨t, ht⟩ := h8_dvd
      omega
    have := Nat.le_of_dvd hhalf_pos hdvd
    omega
  have hη_4 : η ^ 4 = -1 := by
    have hsq1 : (η ^ 4) ^ 2 = 1 := by rw [← pow_mul]; simpa using hη_8
    have hmul : (η ^ 4 - 1) * (η ^ 4 + 1) = 0 := by linear_combination hsq1
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (sub_eq_zero.mp h) hη_4_ne
    · exact eq_neg_of_add_eq_zero_left h
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hη_4; norm_num at hη_4
  have hη_m₀ : η ^ m₀ = 1 := by
    obtain ⟨t, ht⟩ := h8_dvd
    rw [ht, pow_mul, hη_8, one_pow]
  let i : F := η ^ 2
  have hi_sq : i ^ 2 = -1 := by rw [← pow_mul]; exact hη_4
  have hi_ne : i ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hi_sq; norm_num at hi_sq
  have hη_inv_sq : (η⁻¹) ^ 2 = -i := by
    have hi_inv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi_sq, neg_neg])
    rw [inv_pow, show η ^ 2 = i from rfl, hi_inv]
  let r₂ : F := η + η⁻¹
  have hr₂_sq : r₂ ^ 2 = 2 := by
    calc r₂ ^ 2 = η ^ 2 + 2 * (η * η⁻¹) + (η⁻¹) ^ 2 := by ring
      _ = i + 2 * 1 + (-i) := by rw [mul_inv_cancel₀ hη_ne, hη_inv_sq]
      _ = 2 := by ring
  have hz_sq_sq : (zF ^ 2) ^ 2 = (r₂ * (s : F)) ^ 2 := by
    rw [← pow_mul, hzF_pow, mul_pow, hr₂_sq, show (B : F) = 2 * (s : F) ^ 2 by exact_mod_cast hB]
  have hz_sq_eq : zF ^ 2 = r₂ * (s : F) ∨ zF ^ 2 = -(r₂ * (s : F)) := by
    have hmul : (zF ^ 2 - r₂ * (s : F)) * (zF ^ 2 + r₂ * (s : F)) = 0 := by
      linear_combination hz_sq_sq
    rcases mul_eq_zero.mp hmul with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  let u₅ : (ZMod m₀)ˣ := ZMod.unitOfCoprime 5 hm₀_cop5
  let τ₅ : F ≃ₐ[ℚ] F := (IsCyclotomicExtension.Rat.galEquivZMod m₀ F).symm u₅
  let τ_neg : F ≃ₐ[ℚ] F := (IsCyclotomicExtension.Rat.galEquivZMod m₀ F).symm (-1)
  have hcomm : τ_neg * τ₅ = τ₅ * τ_neg := by
    simp only [τ_neg, τ₅, ← map_mul, mul_comm]
  have h5_lt : 5 < m₀ := by
    have : 16 ≤ m₀ := Nat.le_of_dvd hm₀_pos hm₀_16
    omega
  have hτ₅_val : (IsCyclotomicExtension.Rat.galEquivZMod m₀ F τ₅).val.val = 5 := by
    have h1 : IsCyclotomicExtension.Rat.galEquivZMod m₀ F τ₅ = u₅ :=
      MulEquiv.apply_symm_apply _ _
    rw [h1]
    change (5 : ZMod m₀).val = 5
    exact ZMod.val_natCast_of_lt h5_lt
  have hτ₅_η : τ₅ η = -η := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m₀ F τ₅ hη_m₀, hτ₅_val]
    calc η ^ 5 = η ^ 4 * η := by ring
      _ = (-1) * η := by rw [hη_4]
      _ = -η := by ring
  have hτ₅_r₂ : τ₅ r₂ = -r₂ := by
    dsimp only [r₂]
    rw [map_add, map_inv₀, hτ₅_η, inv_neg]
    ring
  have hτ₅_i : τ₅ i = i := by
    dsimp only [i]
    rw [map_pow, hτ₅_η, neg_sq]
  have hτneg_η : τ_neg η = η⁻¹ := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m₀ F τ_neg hη_m₀]
    have h1 : IsCyclotomicExtension.Rat.galEquivZMod m₀ F τ_neg = (-1 : (ZMod m₀)ˣ) :=
      MulEquiv.apply_symm_apply _ _
    rw [h1]
    have hval_add : ((((-1 : (ZMod m₀)ˣ).val.val + 1 : ℕ) : ZMod m₀)) = 0 := by
      push_cast
      simp
    have hdvd : m₀ ∣ (-1 : (ZMod m₀)ˣ).val.val + 1 := (ZMod.natCast_eq_zero_iff _ m₀).mp hval_add
    have hmul : η ^ (-1 : (ZMod m₀)ˣ).val.val * η = 1 := by
      rw [← pow_succ]
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, pow_mul, hη_m₀, one_pow]
    exact eq_inv_of_mul_eq_one_left hmul
  have hτneg_r₂ : τ_neg r₂ = r₂ := by
    dsimp only [r₂]
    rw [map_add, map_inv₀, hτneg_η, inv_inv, add_comm]
  have hτneg_i : τ_neg i = -i := by
    dsimp only [i]
    rw [map_pow, hτneg_η, hη_inv_sq]
  have hτneg_sq : (τ_neg zF) ^ 2 = zF ^ 2 := by
    rw [← map_pow]
    rcases hz_sq_eq with h | h
    · rw [h, map_mul, hτneg_r₂, map_natCast]
    · rw [h, map_neg, map_mul, hτneg_r₂, map_natCast]
  have hε₁ : ∃ ε₁ : F, (ε₁ = 1 ∨ ε₁ = -1) ∧ τ_neg zF = ε₁ * zF := by
    have hmul : (τ_neg zF - zF) * (τ_neg zF + zF) = 0 := by linear_combination hτneg_sq
    rcases mul_eq_zero.mp hmul with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact sub_eq_zero.mp h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h⟩
  have hτ₅_sq : (τ₅ zF) ^ 2 = (i * zF) ^ 2 := by
    rw [← map_pow, mul_pow, hi_sq, neg_one_mul]
    rcases hz_sq_eq with h | h
    · rw [h, map_mul, hτ₅_r₂, map_natCast]; ring
    · rw [h, map_neg, map_mul, hτ₅_r₂, map_natCast]; ring
  have hε₂ : ∃ ε₂ : F, (ε₂ = 1 ∨ ε₂ = -1) ∧ τ₅ zF = ε₂ * (i * zF) := by
    have hmul : (τ₅ zF - i * zF) * (τ₅ zF + i * zF) = 0 := by linear_combination hτ₅_sq
    rcases mul_eq_zero.mp hmul with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact sub_eq_zero.mp h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h⟩
  obtain ⟨ε₁, hε₁_sign, hτneg_z⟩ := hε₁
  obtain ⟨ε₂, hε₂_sign, hτ₅_z⟩ := hε₂
  have hτneg_ε₂ : τ_neg ε₂ = ε₂ := by
    rcases hε₂_sign with rfl | rfl <;> simp
  have hτ₅_ε₁ : τ₅ ε₁ = ε₁ := by
    rcases hε₁_sign with rfl | rfl <;> simp
  have hact := DFunLike.congr_fun hcomm zF
  change τ_neg (τ₅ zF) = τ₅ (τ_neg zF) at hact
  rw [hτ₅_z, hτneg_z, map_mul, map_mul, hτneg_ε₂, hτneg_i, hτneg_z,
    map_mul, hτ₅_ε₁, hτ₅_z] at hact
  have hact' : ε₂ * (-i * (ε₁ * zF)) = ε₁ * (ε₂ * (i * zF)) := hact
  have hprod0 : (2 : F) * ε₁ * ε₂ * i * zF = 0 := by
    calc (2 : F) * ε₁ * ε₂ * i * zF
        = ε₁ * (ε₂ * (i * zF)) - ε₂ * (-i * (ε₁ * zF)) := by ring
      _ = 0 := sub_eq_zero.mpr hact'.symm
  have hε₁_ne : ε₁ ≠ 0 := by rcases hε₁_sign with rfl | rfl <;> norm_num
  have hε₂_ne : ε₂ ≠ 0 := by rcases hε₂_sign with rfl | rfl <;> norm_num
  have h2_ne : (2 : F) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp hprod0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact h2_ne h
        · exact hε₁_ne h
      · exact hε₂_ne h
    · exact hi_ne h
  · exact hzF_ne h

private lemma exists_gal_fix_zeta_ne_self
    {m₀ d B : ℕ} (hm₀ : 1 ≤ m₀) (hd : 1 ≤ d) (hB : 2 ≤ B)
    (ζ z : ((Polynomial.X ^ m₀ - 1 : ℚ[X]) *
      (Polynomial.X ^ d - Polynomial.C (B : ℚ))).SplittingField)
    (hz_not : z ∉ IntermediateField.adjoin ℚ {ζ}) :
    let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ d - Polynomial.C (B : ℚ))
    ∃ σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField, σ ζ = ζ ∧ σ z ≠ z := by
  intro f
  have hgal : IsGalois ℚ f.SplittingField :=
    IsGalois.of_separable_splitting_field (separable_cyclotomic_mul_X_pow_sub_C hm₀ hd hB)
  let F := IntermediateField.adjoin ℚ {ζ}
  have hfix : IntermediateField.fixedField F.fixingSubgroup = F :=
    IsGalois.fixedField_fixingSubgroup F
  have hz_not_fix : z ∉ IntermediateField.fixedField F.fixingSubgroup := by
    rwa [hfix]
  rw [IntermediateField.mem_fixedField_iff] at hz_not_fix
  push Not at hz_not_fix
  obtain ⟨σ, hσ_mem, hσ_ne⟩ := hz_not_fix
  refine ⟨σ, ?_, hσ_ne⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ_mem
  exact hσ_mem ζ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ))

private lemma exists_gal_prime_obstruction {m₀ p B : ℕ} (hm₀ : 1 ≤ m₀) (hp : p.Prime)
    (hB : 2 ≤ B)
    (ζ z : ((Polynomial.X ^ m₀ - 1 : ℚ[X]) *
      (Polynomial.X ^ p - Polynomial.C (B : ℚ))).SplittingField)
    (hz : z ^ p = (B : ((Polynomial.X ^ m₀ - 1 : ℚ[X]) *
      (Polynomial.X ^ p - Polynomial.C (B : ℚ))).SplittingField))
    (hz_not : z ∉ IntermediateField.adjoin ℚ {ζ}) :
    let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ p - Polynomial.C (B : ℚ))
    ∃ (τ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) (ξ : f.SplittingField),
      τ ζ = ζ ∧ τ z = ξ * z ∧ ξ ^ p = 1 ∧ ξ ≠ 1 := by
  intro f
  obtain ⟨σ, hσζ, hσz⟩ := exists_gal_fix_zeta_ne_self hm₀ hp.pos hB ζ z hz_not
  have hz_ne : z ≠ 0 := by
    intro h0
    have hB0 : (B : f.SplittingField) = 0 := by rw [← hz, h0, zero_pow hp.ne_zero]
    have hBN : B = 0 := by exact_mod_cast hB0
    omega
  let ξ := σ z / z
  refine ⟨σ, ξ, hσζ, ?_, ?_, ?_⟩
  · exact (div_mul_cancel₀ (σ z) hz_ne).symm
  · rw [div_pow, ← map_pow, hz, map_natCast, div_self (Nat.cast_ne_zero.mpr (by omega))]
  · intro h1
    exact hσz ((div_eq_one_iff_eq hz_ne).mp h1)

private lemma exists_gal_quartic_obstruction {m₀ B : ℕ} (hm₀ : 1 ≤ m₀) (hB : 2 ≤ B)
    (h4_dvd : 4 ∣ m₀)
    (ζ z : ((Polynomial.X ^ m₀ - 1 : ℚ[X]) *
      (Polynomial.X ^ 4 - Polynomial.C (B : ℚ))).SplittingField)
    (hζ : IsPrimitiveRoot ζ m₀)
    (hz : z ^ 4 = (B : ((Polynomial.X ^ m₀ - 1 : ℚ[X]) *
      (Polynomial.X ^ 4 - Polynomial.C (B : ℚ))).SplittingField))
    (hz_not : z ∉ IntermediateField.adjoin ℚ {ζ}) :
    let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ 4 - Polynomial.C (B : ℚ))
    ∃ τ : f.SplittingField ≃ₐ[ℚ] f.SplittingField, τ ζ = ζ ∧ τ z = (-1) * z := by
  intro f
  obtain ⟨σ, hσζ, hσz⟩ := exists_gal_fix_zeta_ne_self hm₀ (by decide : 1 ≤ 4) hB ζ z hz_not
  have hz_ne : z ≠ 0 := by
    intro h0
    have hB0 : (B : f.SplittingField) = 0 := by rw [← hz, h0, zero_pow (by decide)]
    have hBN : B = 0 := by exact_mod_cast hB0
    omega
  let ω := σ z / z
  have hω_4 : ω ^ 4 = 1 := by
    rw [div_pow, ← map_pow, hz]
    simp only [map_natCast]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  have hω_ne : ω ≠ 1 := fun h1 ↦ hσz ((div_eq_one_iff_eq hz_ne).mp h1)
  have hω_m₀ : ω ^ m₀ = 1 := by
    obtain ⟨t, ht⟩ := h4_dvd
    calc ω ^ m₀ = (fun k ↦ ω ^ k) m₀ := rfl
      _ = (fun k ↦ ω ^ k) (4 * t) := congrArg (fun k ↦ ω ^ k) ht
      _ = (ω ^ 4) ^ t := pow_mul ω 4 t
      _ = 1 := by rw [hω_4, one_pow]
  have : NeZero m₀ := ⟨by omega⟩
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hω_m₀
  have hσω : σ ω = ω := by
    rw [← hk, map_pow, hσζ]
  by_cases hω_neg : ω = -1
  · refine ⟨σ, hσζ, ?_⟩
    rw [← hω_neg]
    exact (div_mul_cancel₀ (σ z) hz_ne).symm
  · have hω2_ne : ω ^ 2 ≠ 1 := by
      intro hsq
      have hmul : (ω - 1) * (ω + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hmul with h | h
      · exact hω_ne (sub_eq_zero.mp h)
      · exact hω_neg (eq_neg_of_add_eq_zero_left h)
    have hω2_sq : (ω ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hω_4
    have hω2_neg : ω ^ 2 = -1 := by
      have hmul : (ω ^ 2 - 1) * (ω ^ 2 + 1) = 0 := by linear_combination hω2_sq
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd (sub_eq_zero.mp h) hω2_ne
      · exact eq_neg_of_add_eq_zero_left h
    refine ⟨σ ^ 2, ?_, ?_⟩
    · change σ (σ ζ) = ζ
      rw [hσζ, hσζ]
    · change σ (σ z) = (-1) * z
      have hσz_eq : σ z = ω * z := (div_mul_cancel₀ (σ z) hz_ne).symm
      rw [hσz_eq, map_mul, hσω, hσz_eq, ← mul_assoc, ← sq, hω2_neg]

end NonCyclotomicKummer

/-! ### Section 2: Density Zero for All Obstruction Index Cases -/

section SieveDispatch

private lemma case_odd_prime_density_zero {n I p r B : ℕ} (hn : 3 ≤ n) (hI1 : 1 < I)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpr1_dvd : p ^ (r + 1) ∣ n * (n - 1) / 2)
    (hI_eq : I = B ^ (p ^ r)) (hB_not : ¬ ∃ t : ℕ, B = t ^ p) :
    HasOneSidedDensity (monogenicObstructionParamSet n I) 0 := by
  set M := n * (n - 1) / 2
  have hB2 : 2 ≤ B := by
    by_contra hlt
    have : B = 0 ∨ B = 1 := by omega
    rcases this with rfl | rfl
    · simp only [zero_pow (pow_ne_zero r hp.ne_zero)] at hI_eq; omega
    · simp at hI_eq; omega
  have hB_ne : B ≠ 0 := by omega
  let m₀ := p ^ (r + 1)
  have hm₀_pos : 1 ≤ m₀ := Nat.one_le_pow _ _ hp.pos
  have : NeZero m₀ := ⟨by omega⟩
  let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ p - Polynomial.C (B : ℚ))
  let L := f.SplittingField
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field (separable_cyclotomic_mul_X_pow_sub_C hm₀_pos hp.pos hB2)
  obtain ⟨ζ, z, hζ, hz⟩ := exists_isPrimitiveRoot_and_root_splittingField hm₀_pos hp.pos B
  have hz_not : z ∉ IntermediateField.adjoin ℚ {ζ} := by
    by_cases h_other : ∀ ℓ : ℕ, ℓ ≠ p → p ∣ B.factorization ℓ
    · have h_p : ¬ p ∣ B.factorization p := by
        intro hpB
        apply hB_not
        refine exists_eq_pow_of_forall_factorization_dvd hB_ne fun ℓ ↦ ?_
        by_cases hℓp : ℓ = p
        · exact hℓp ▸ hpB
        · exact h_other ℓ hℓp
      exact not_mem_cyclotomic_of_pow_eq_prime_odd hp hp2 hB_ne h_other h_p hζ hz
    · push Not at h_other
      obtain ⟨ℓ, hℓp, hℓ_fac⟩ := h_other
      have hℓ_prime : ℓ.Prime := by
        by_contra hnp
        have : B.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_prime B hnp
        rw [this] at hℓ_fac
        exact hℓ_fac (dvd_zero p)
      have hℓ_ndvd : ¬ ℓ ∣ m₀ := by
        intro hdiv
        have := hℓ_prime.dvd_of_dvd_pow hdiv
        exact hℓp (((Nat.dvd_prime hp).mp this).resolve_left hℓ_prime.ne_one)
      exact not_mem_cyclotomic_of_pow_eq_of_not_dvd_factorization hp hℓ_prime hℓ_ndvd hB_ne
        hℓ_fac hζ hz
  obtain ⟨τ, ξ, hτζ, hτz, hξ_pow, hξ_ne⟩ :=
    exists_gal_prime_obstruction hm₀_pos hp hB2 ζ z hz hz_not
  let Bad := 2 * m₀ * B
  have hBad : Bad ≠ 0 := by positivity
  refine hasOneSidedDensity_zero_of_chebotarev τ hBad fun q hq hqBad hFrob m hm hqm ↦ ?_
  have hq2 : q ≠ 2 := fun h2 ↦ hqBad (h2 ▸ dvd_mul_of_dvd_left (dvd_mul_right 2 m₀) B)
  have hqm₀ : ¬ q ∣ m₀ := fun hd ↦ hqBad (dvd_trans hd (dvd_mul_of_dvd_left (dvd_mul_left m₀ 2) B))
  have hqB : ¬ q ∣ B := fun hd ↦ hqBad (dvd_trans hd (dvd_mul_left B (2 * m₀)))
  obtain ⟨_, w, hw_ne, hw_eq⟩ :=
    exists_pow_eq_or_neg_pow_of_mem_monogenicObstructionParamSet hn hq hm hqm
  obtain ⟨hm₀_dvd_q1, Q, _hQ_prime, hQ_over, hcong⟩ :=
    frobenius_cyclotomic_and_kummer_congruence hm₀_pos hp.pos
      (dvd_pow_self p (Nat.succ_ne_zero r)) hζ hz hξ_pow hτζ hτz hq hqm₀ hqB hFrob
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hm₀_dvd_q1
  obtain ⟨KM, hKM⟩ := hpr1_dvd
  have hqp_eq : (q - 1) / p = p ^ r * t := by
    have hmul : p * (p ^ r * t) = q - 1 := by
      calc p * (p ^ r * t) = (p ^ r * p) * t := by ring
        _ = p ^ (r + 1) * t := by rw [pow_succ]
        _ = q - 1 := ht.symm
    rw [← hmul, Nat.mul_div_cancel_left _ hp.pos]
  have hw_q1 : w ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne
  have hI_pow_t : (I : ZMod q) ^ t = 1 ∨ (I : ZMod q) ^ t = -1 := by
    have hwt : (w ^ M) ^ t = 1 := by
      calc (w ^ M) ^ t = w ^ (M * t) := (pow_mul w M t).symm
        _ = w ^ (m₀ * KM * t) := by rw [hKM]
        _ = (w ^ (m₀ * t)) ^ KM := by rw [← pow_mul]; congr 1; ring
        _ = (w ^ (q - 1)) ^ KM := by rw [← ht]
        _ = 1 := by rw [hw_q1, one_pow]
    rcases hw_eq with h | h
    · left; rw [h, hwt]
    · rw [h, neg_eq_neg_one_mul, mul_pow, hwt, mul_one]
      rcases Nat.even_or_odd t with ht_even | ht_odd
      · left; exact ht_even.neg_one_pow
      · right; exact ht_odd.neg_one_pow
  have hB_pow_eq : (B : ZMod q) ^ ((q - 1) / p) = (I : ZMod q) ^ t := by
    rw [hqp_eq, pow_mul]
    congr 1
    rw [← Nat.cast_pow, hI_eq]
  let ξ₀ : 𝓞 L := ⟨ξ, IsIntegral.of_pow hp.pos (by rw [hξ_pow]; exact isIntegral_one)⟩
  change ((B : ℤ) ^ ((q - 1) / p) : 𝓞 L) - ξ₀ ∈ Q at hcong
  have hξ₀_pow : ξ₀ ^ p = 1 := RingOfIntegers.ext (by push_cast; exact hξ_pow)
  have hξ₀_ne : ξ₀ ≠ 1 := fun h1 ↦ hξ_ne (congrArg Subtype.val h1)
  let π := Ideal.Quotient.mk Q
  rcases hB_pow_eq ▸ hI_pow_t with h1 | hneg1
  · have hz0 : (((B : ℤ) ^ ((q - 1) / p) - 1 : ℤ) : ZMod q) = 0 := by
      push_cast; rw [h1, sub_self]
    have hmem_sub : (((B : ℤ) ^ ((q - 1) / p) - 1 : ℤ) : 𝓞 L) ∈ Q :=
      mem_liesOver_of_intCast_zmod_eq_zero hQ_over hz0
    have hξ_sub : ξ₀ - 1 ∈ Q := by
      have heq : ξ₀ - 1 = (((B : ℤ) ^ ((q - 1) / p) - 1 : ℤ) : 𝓞 L) -
          (((B : ℤ) ^ ((q - 1) / p) : 𝓞 L) - ξ₀) := by push_cast; ring
      rw [heq]
      exact Q.sub_mem hmem_sub hcong
    have hπξ : π ξ₀ = 1 := sub_eq_zero.mp (by
      rw [← map_one π, ← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hξ_sub)
    have hsum0 : ∑ i ∈ Finset.range p, ξ₀ ^ i = 0 := by
      have hprod : (∑ i ∈ Finset.range p, ξ₀ ^ i) * (ξ₀ - 1) = 0 := by
        rw [geom_sum_mul, hξ₀_pow, sub_self]
      exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hξ₀_ne)
    have hp_mem : (p : 𝓞 L) ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      calc π (p : 𝓞 L) = ∑ _i ∈ Finset.range p, (1 : 𝓞 L ⧸ Q) := by
              simp only [map_natCast, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ = ∑ i ∈ Finset.range p, (π ξ₀) ^ i := by simp only [hπξ, one_pow]
        _ = π (∑ i ∈ Finset.range p, ξ₀ ^ i) := by rw [map_sum]; simp only [map_pow]
        _ = 0 := by rw [hsum0, map_zero]
    have hpZ : ((p : ℤ) : ZMod q) = 0 := intCast_zmod_eq_zero_of_mem_liesOver hQ_over hp_mem
    have hqp : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp (by simpa using hpZ)
    exact hqm₀ (hqp.trans (dvd_pow_self p (Nat.succ_ne_zero r)))
  · have hz0 : (((B : ℤ) ^ ((q - 1) / p) + 1 : ℤ) : ZMod q) = 0 := by
      push_cast; rw [hneg1, neg_add_cancel]
    have hmem_add : (((B : ℤ) ^ ((q - 1) / p) + 1 : ℤ) : 𝓞 L) ∈ Q :=
      mem_liesOver_of_intCast_zmod_eq_zero hQ_over hz0
    have hξ_add : ξ₀ + 1 ∈ Q := by
      have heq : ξ₀ + 1 = (((B : ℤ) ^ ((q - 1) / p) + 1 : ℤ) : 𝓞 L) -
          (((B : ℤ) ^ ((q - 1) / p) : 𝓞 L) - ξ₀) := by push_cast; ring
      rw [heq]
      exact Q.sub_mem hmem_add hcong
    have hπξ : π ξ₀ = -1 := eq_neg_of_add_eq_zero_left (by
      rw [← map_one π, ← map_add]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hξ_add)
    have h2_mem : ((2 : ℤ) : 𝓞 L) ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hpow_neg : (π ξ₀) ^ p = -1 := by
        rw [hπξ]
        exact (hp.odd_of_ne_two hp2).neg_one_pow
      have hpow_one : (π ξ₀) ^ p = 1 := by
        rw [← map_pow, hξ₀_pow, map_one]
      have h1neg : (1 : 𝓞 L ⧸ Q) = -1 := hpow_one.symm.trans hpow_neg
      calc π ((2 : ℤ) : 𝓞 L) = (1 : 𝓞 L ⧸ Q) + 1 := by rw [map_intCast]; norm_num
        _ = (1 : 𝓞 L ⧸ Q) - (-1) := by ring
        _ = 0 := by rw [← h1neg, sub_self]
    have h2Z : ((2 : ℤ) : ZMod q) = 0 := intCast_zmod_eq_zero_of_mem_liesOver hQ_over h2_mem
    exact hq2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp
      (by simpa using h2Z))).resolve_left hq.ne_one)

private lemma case_two_subcase_2a_density_zero {n I s : ℕ} (hn : 3 ≤ n)
    (h2_dvd : 2 ∣ n * (n - 1) / 2) (hI_eq : I = 2 * s ^ 2) :
    HasOneSidedDensity (monogenicObstructionParamSet n I) 0 := by
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 8 = 5}
  have hS : S.HasDirichletDensity (1 / (Nat.totient 8 : ℝ)) := by
    simpa [S] using NumberField.Chebotarev.hasDirichletDensity_primesCongruent 8 5 (by decide)
  have hδ : (0 : ℝ) < 1 / (Nat.totient 8 : ℝ) := by norm_num
  let Q : Set ℕ := {q : ℕ | q.Prime ∧ q % 8 = 5}
  refine hasOneSidedDensity_zero_of_subset_not_dvd_of_hasDirichletDensity
    (Q := Q) (fun q hq ↦ hq.1) (fun m hm q ⟨hq, hq8⟩ hqm ↦ ?_) hδ hS ?_
  · have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by omega
    have hq4 : q % 4 ≠ 3 := by omega
    have hsq_neg1 : IsSquare (-1 : ZMod q) := (ZMod.exists_sq_eq_neg_one_iff).mpr hq4
    have hnsq_2 : ¬ IsSquare (2 : ZMod q) := by
      rw [ZMod.exists_sq_eq_two_iff hq2]
      omega
    obtain ⟨hq_ndvd, w, _, hw_eq⟩ :=
      exists_pow_eq_or_neg_pow_of_mem_monogenicObstructionParamSet hn hq hm hqm
    have hs_ndvd : ¬ q ∣ s := by
      intro hqs
      apply hq_ndvd
      rw [hI_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hqs (by decide)) 2
    have hs_ne : (s : ZMod q) ≠ 0 := fun h0 ↦ hs_ndvd ((ZMod.natCast_eq_zero_iff s q).mp h0)
    have hI_sq : IsSquare (I : ZMod q) := by
      obtain ⟨KM, hKM⟩ := h2_dvd
      have hwM : IsSquare (w ^ (n * (n - 1) / 2)) :=
        ⟨w ^ KM, by rw [hKM, mul_comm 2 KM, pow_mul, sq]⟩
      rcases hw_eq with h | h
      · exact h ▸ hwM
      · rw [h, neg_eq_neg_one_mul]
        exact hsq_neg1.mul hwM
    have h2_sq : IsSquare (2 : ZMod q) := by
      obtain ⟨u, hu⟩ := hI_sq
      refine ⟨u * (s : ZMod q)⁻¹, ?_⟩
      have hIZ : (I : ZMod q) = 2 * (s : ZMod q) ^ 2 := by
        simpa using congrArg (Nat.cast : ℕ → ZMod q) hI_eq
      calc (2 : ZMod q)
          = 2 * (s : ZMod q) ^ 2 * ((s : ZMod q) ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs_ne), mul_one]
        _ = (I : ZMod q) * ((s : ZMod q)⁻¹) ^ 2 := by rw [← hIZ, inv_pow]
        _ = (u * u) * ((s : ZMod q)⁻¹) ^ 2 := by rw [hu]
        _ = u * (s : ZMod q)⁻¹ * (u * (s : ZMod q)⁻¹) := by ring
    exact hnsq_2 h2_sq
  · intro 𝔭 h𝔭
    refine ⟨?_, h𝔭⟩
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭

private lemma case_two_subcase_2b_density_zero {n I r B B₀ s : ℕ} (hn : 3 ≤ n) (hI1 : 1 < I)
    (h2r1_dvd : 2 ^ (r + 1) ∣ n * (n - 1) / 2) (hI_eq : I = B ^ (2 ^ r))
    (hB_eq : B = B₀ * s ^ 2) (hB₀_gt1 : 1 < B₀) (hB₀_sqf : Squarefree B₀) (hB₀_ne2 : B₀ ≠ 2) :
    HasOneSidedDensity (monogenicObstructionParamSet n I) 0 := by
  set M := n * (n - 1) / 2
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hB_eq
    rw [hB_eq, zero_pow (pow_ne_zero r two_ne_zero)] at hI_eq
    omega
  have hB_ge2 : 2 ≤ B := by
    have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs_pos
    nlinarith
  have hB₀_ge2 : 2 ≤ B₀ := by omega
  let m₀ := 2 ^ (r + 2)
  have hm₀_pos : 1 ≤ m₀ := Nat.one_le_pow _ _ zero_lt_two
  have : NeZero m₀ := ⟨by omega⟩
  let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ 2 - Polynomial.C (B₀ : ℚ))
  let L := f.SplittingField
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field
      (separable_cyclotomic_mul_X_pow_sub_C hm₀_pos (by decide : 1 ≤ 2) hB₀_ge2)
  obtain ⟨ζ, z, hζ, hz⟩ :=
    exists_isPrimitiveRoot_and_root_splittingField hm₀_pos (by decide : 1 ≤ 2) B₀
  have h_odd_prime : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ∣ B₀ := by
    by_contra hnone
    push Not at hnone
    have honly2 : ∀ ℓ ∈ B₀.primeFactors, ℓ = 2 := fun ℓ hℓ ↦ by
      by_contra hne2
      exact hnone ℓ (Nat.prime_of_mem_primeFactors hℓ) hne2 (Nat.dvd_of_mem_primeFactors hℓ)
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : B₀ ≠ 0)
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    have hsub : B₀.primeFactors ⊆ {2} := fun ℓ hℓ ↦ Finset.mem_singleton.mpr (honly2 ℓ hℓ)
    have h2_mem : 2 ∈ B₀.primeFactors := by
      obtain ⟨p, hp, hpB₀⟩ := Nat.exists_prime_and_dvd (by omega : B₀ ≠ 1)
      have hp2 : p = 2 := by
        by_contra hne2
        exact hnone p hp hne2 hpB₀
      subst hp2
      exact Nat.mem_primeFactors.mpr ⟨hp, hpB₀, by omega⟩
    have hpf_eq : B₀.primeFactors = {2} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2_mem)
    rw [hpf_eq, Finset.prod_singleton] at hprod
    have hfac_le : B₀.factorization 2 ≤ 1 := by
      by_contra hgt
      have h4_dvd : 2 ^ 2 ∣ B₀ := by
        rw [← hprod]
        exact Nat.pow_dvd_pow 2 (by omega)
      exact Nat.prime_two.not_isUnit (hB₀_sqf 2 (by simpa [sq] using h4_dvd))
    have hfac_pos : 0 < B₀.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega)
        (Nat.dvd_of_mem_primeFactors h2_mem)
    have hfac_eq1 : B₀.factorization 2 = 1 := by omega
    rw [hfac_eq1, pow_one] at hprod
    exact hB₀_ne2 hprod.symm
  obtain ⟨ℓ, hℓ_prime, hℓ_ne2, hℓ_dvd⟩ := h_odd_prime
  have hℓ_ndvd_m₀ : ¬ ℓ ∣ m₀ := fun hd ↦ hℓ_ne2
    (((Nat.dvd_prime Nat.prime_two).mp (hℓ_prime.dvd_of_dvd_pow hd)).resolve_left hℓ_prime.ne_one)
  have hℓ_fac1 : B₀.factorization ℓ = 1 := by
    have hle : B₀.factorization ℓ ≤ 1 := by
      by_contra hgt
      have hsq_dvd : ℓ * ℓ ∣ B₀ := by
        rw [← sq]
        exact (Nat.pow_dvd_pow ℓ (by omega : 2 ≤ B₀.factorization ℓ)).trans (Nat.ordProj_dvd B₀ ℓ)
      exact hℓ_prime.not_isUnit (hB₀_sqf ℓ hsq_dvd)
    have hpos : 0 < B₀.factorization ℓ :=
      Nat.Prime.factorization_pos_of_dvd hℓ_prime (by omega) hℓ_dvd
    omega
  have hz_not : z ∉ IntermediateField.adjoin ℚ {ζ} :=
    not_mem_cyclotomic_of_pow_eq_of_not_dvd_factorization Nat.prime_two hℓ_prime hℓ_ndvd_m₀
      (by omega) (by rw [hℓ_fac1]; decide) hζ hz
  obtain ⟨σ, hσζ, hσz⟩ := exists_gal_fix_zeta_ne_self hm₀_pos (by decide : 1 ≤ 2) hB₀_ge2 ζ z hz_not
  have hz_ne : z ≠ 0 := by
    intro h0
    have hB0 : (B₀ : L) = 0 := by rw [← hz, h0, zero_pow two_ne_zero]
    have hBN : B₀ = 0 := by exact_mod_cast hB0
    omega
  have hσz_neg : σ z = (-1) * z := by
    have hsq : (σ z) ^ 2 = z ^ 2 := by
      rw [← map_pow, hz]
      simp only [map_natCast]
    have hmul : (σ z - z) * (σ z + z) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (sub_eq_zero.mp h) hσz
    · rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h
  let Bad := 2 * m₀ * B
  have hBad : Bad ≠ 0 := by positivity
  refine hasOneSidedDensity_zero_of_chebotarev σ hBad fun q hq hqBad hFrob m hm hqm ↦ ?_
  have hq2 : q ≠ 2 := fun h2 ↦ hqBad (h2 ▸ dvd_mul_of_dvd_left (dvd_mul_right 2 m₀) B)
  have hqm₀ : ¬ q ∣ m₀ := fun hd ↦ hqBad (dvd_trans hd (dvd_mul_of_dvd_left (dvd_mul_left m₀ 2) B))
  have hqB : ¬ q ∣ B := fun hd ↦ hqBad (dvd_trans hd (dvd_mul_left B (2 * m₀)))
  have hqB₀ : ¬ q ∣ B₀ := fun hd ↦ hqB (hB_eq ▸ dvd_mul_of_dvd_left hd (s ^ 2))
  have hqs : ¬ q ∣ s := fun hd ↦ hqB (hB_eq ▸ dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) B₀)
  obtain ⟨_, w, hw_ne, hw_eq⟩ :=
    exists_pow_eq_or_neg_pow_of_mem_monogenicObstructionParamSet hn hq hm hqm
  obtain ⟨hm₀_dvd_q1, Q, _hQ_prime, hQ_over, hcong⟩ :=
    frobenius_cyclotomic_and_kummer_congruence hm₀_pos (by decide : 1 ≤ 2)
      (dvd_pow (dvd_refl 2) (by omega : r + 2 ≠ 0)) hζ hz (by norm_num : (-1 : L) ^ 2 = 1)
      hσζ hσz_neg hq hqm₀ hqB₀ hFrob
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hm₀_dvd_q1
  obtain ⟨KM, hKM⟩ := h2r1_dvd
  have hB₀_neg1 : (B₀ : ZMod q) ^ ((q - 1) / 2) = -1 := by
    have hneg : (((B₀ : ℤ) ^ ((q - 1) / 2) + 1 : ℤ) : 𝓞 L) ∈ Q := by
      have heq : (((B₀ : ℤ) ^ ((q - 1) / 2) + 1 : ℤ) : 𝓞 L) =
          ((B₀ : ℤ) ^ ((q - 1) / 2) : 𝓞 L) - (-1 : 𝓞 L) := by push_cast; ring
      rw [heq]
      exact hcong
    have hz0 : (((B₀ : ℤ) ^ ((q - 1) / 2) + 1 : ℤ) : ZMod q) = 0 :=
      intCast_zmod_eq_zero_of_mem_liesOver hQ_over hneg
    push_cast at hz0
    exact eq_neg_of_add_eq_zero_left hz0
  have hq_2t : (q - 1) / 2 = 2 ^ r * (2 * t) := by
    have hmul : 2 * (2 ^ r * (2 * t)) = q - 1 := by
      calc 2 * (2 ^ r * (2 * t)) = 2 ^ (r + 2) * t := by rw [pow_succ, pow_succ]; ring
        _ = q - 1 := ht.symm
    rw [← hmul, Nat.mul_div_cancel_left _ zero_lt_two]
  have hs_ne : (s : ZMod q) ≠ 0 := fun h0 ↦ hqs ((ZMod.natCast_eq_zero_iff s q).mp h0)
  have hw_q1 : w ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne
  have hs_q1 : (s : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hs_ne
  have hI_sq : (I : ZMod q) ^ 2 = w ^ (2 * M) := by
    rcases hw_eq with h | h
    · rw [h, ← pow_mul, mul_comm M 2]
    · rw [h, neg_sq, ← pow_mul, mul_comm M 2]
  have hB₀_one : (B₀ : ZMod q) ^ ((q - 1) / 2) = 1 := by
    have hs_sq_pow : ((s : ZMod q) ^ 2) ^ ((q - 1) / 2) = 1 := by
      have h2_dvd_q1 : 2 ∣ q - 1 := dvd_trans (dvd_pow (dvd_refl 2) (by omega)) ⟨t, ht⟩
      rw [← pow_mul, Nat.mul_div_cancel' h2_dvd_q1, hs_q1]
    have hB_pow : ((B₀ : ZMod q) * (s : ZMod q) ^ 2) ^ ((q - 1) / 2) =
        (B : ZMod q) ^ ((q - 1) / 2) := by
      exact_mod_cast congrArg (fun x : ℕ ↦ (x : ZMod q) ^ ((q - 1) / 2)) hB_eq.symm
    calc (B₀ : ZMod q) ^ ((q - 1) / 2)
        = (B₀ : ZMod q) ^ ((q - 1) / 2) * ((s : ZMod q) ^ 2) ^ ((q - 1) / 2) := by
            rw [hs_sq_pow, mul_one]
      _ = (B : ZMod q) ^ ((q - 1) / 2) := by rw [← mul_pow, hB_pow]
      _ = ((I : ZMod q) ^ 2) ^ t := by
            rw [hq_2t, pow_mul, pow_mul]
            congr 2
            rw [← Nat.cast_pow, hI_eq]
      _ = (w ^ (2 * M)) ^ t := by rw [hI_sq]
      _ = (w ^ (q - 1)) ^ KM := by
            rw [← pow_mul, hKM, ← pow_mul]
            congr 1
            rw [ht]
            dsimp only [m₀]
            have hpow_eq : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
            rw [hpow_eq]
            ring
      _ = 1 := by rw [hw_q1, one_pow]
  have h2_zero : (2 : ZMod q) = 0 := by
    have h1 : (-1 : ZMod q) = 1 := hB₀_neg1.symm.trans hB₀_one
    linear_combination -h1
  exact hq2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp
    (by simpa using h2_zero))).resolve_left hq.ne_one)

private lemma case_two_subcase_2c_density_zero {n I r B s : ℕ} (hn : 3 ≤ n) (hI1 : 1 < I)
    (hr1 : 1 ≤ r) (h2r2_dvd : 2 ^ (r + 2) ∣ n * (n - 1) / 2)
    (hI_eq : I = B ^ (2 ^ r)) (hB_eq : B = 2 * s ^ 2) :
    HasOneSidedDensity (monogenicObstructionParamSet n I) 0 := by
  set M := n * (n - 1) / 2
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hB_eq
    rw [hB_eq, zero_pow (pow_ne_zero r two_ne_zero)] at hI_eq
    omega
  have hB_ge2 : 2 ≤ B := by
    have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs_pos
    omega
  let m₀ := 2 ^ (r + 3)
  have hm₀_pos : 1 ≤ m₀ := Nat.one_le_pow _ _ zero_lt_two
  have : NeZero m₀ := ⟨by omega⟩
  have hm₀_16 : 16 ∣ m₀ := Nat.pow_dvd_pow 2 (by omega : 4 ≤ r + 3)
  have hm₀_4 : 4 ∣ m₀ := dvd_trans (by decide : 4 ∣ 16) hm₀_16
  have hm₀_cop5 : Nat.Coprime 5 m₀ := (by decide : Nat.Coprime 5 2).pow_right (r + 3)
  let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ 4 - Polynomial.C (B : ℚ))
  let L := f.SplittingField
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field
      (separable_cyclotomic_mul_X_pow_sub_C hm₀_pos (by decide : 1 ≤ 4) hB_ge2)
  obtain ⟨ζ, z, hζ, hz⟩ :=
    exists_isPrimitiveRoot_and_root_splittingField hm₀_pos (by decide : 1 ≤ 4) B
  have hz_not : z ∉ IntermediateField.adjoin ℚ {ζ} :=
    not_mem_cyclotomic_quartic_of_two_mul_sq hm₀_16 hm₀_cop5 hs_pos hB_eq hζ hz
  obtain ⟨τ, hτζ, hτz⟩ := exists_gal_quartic_obstruction hm₀_pos hB_ge2 hm₀_4 ζ z hζ hz hz_not
  let Bad := 2 * m₀ * B
  have hBad : Bad ≠ 0 := by positivity
  refine hasOneSidedDensity_zero_of_chebotarev τ hBad fun q hq hqBad hFrob m hm hqm ↦ ?_
  have hq2 : q ≠ 2 := fun h2 ↦ hqBad (h2 ▸ dvd_mul_of_dvd_left (dvd_mul_right 2 m₀) B)
  have hqm₀ : ¬ q ∣ m₀ := fun hd ↦ hqBad (dvd_trans hd (dvd_mul_of_dvd_left (dvd_mul_left m₀ 2) B))
  have hqB : ¬ q ∣ B := fun hd ↦ hqBad (dvd_trans hd (dvd_mul_left B (2 * m₀)))
  obtain ⟨_, w, hw_ne, hw_eq⟩ :=
    exists_pow_eq_or_neg_pow_of_mem_monogenicObstructionParamSet hn hq hm hqm
  obtain ⟨hm₀_dvd_q1, Q, _hQ_prime, hQ_over, hcong⟩ :=
    frobenius_cyclotomic_and_kummer_congruence hm₀_pos (by decide : 1 ≤ 4)
      hm₀_4 hζ hz (by norm_num : (-1 : L) ^ 4 = 1) hτζ hτz hq hqm₀ hqB hFrob
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hm₀_dvd_q1
  obtain ⟨KM, hKM⟩ := h2r2_dvd
  have hB_neg1 : (B : ZMod q) ^ ((q - 1) / 4) = -1 := by
    have hneg : (((B : ℤ) ^ ((q - 1) / 4) + 1 : ℤ) : 𝓞 L) ∈ Q := by
      have heq : (((B : ℤ) ^ ((q - 1) / 4) + 1 : ℤ) : 𝓞 L) =
          ((B : ℤ) ^ ((q - 1) / 4) : 𝓞 L) - (-1 : 𝓞 L) := by push_cast; ring
      rw [heq]
      exact hcong
    have hz0 : (((B : ℤ) ^ ((q - 1) / 4) + 1 : ℤ) : ZMod q) = 0 :=
      intCast_zmod_eq_zero_of_mem_liesOver hQ_over hneg
    push_cast at hz0
    exact eq_neg_of_add_eq_zero_left hz0
  have hq_4t : (q - 1) / 4 = 2 ^ r * (2 * t) := by
    have hmul : 4 * (2 ^ r * (2 * t)) = q - 1 := by
      calc 4 * (2 ^ r * (2 * t)) = 2 ^ (r + 3) * t := by rw [pow_succ, pow_succ, pow_succ]; ring
        _ = q - 1 := ht.symm
    rw [← hmul, Nat.mul_div_cancel_left _ (by decide)]
  have hw_q1 : w ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw_ne
  have hI_sq : (I : ZMod q) ^ 2 = w ^ (2 * M) := by
    rcases hw_eq with h | h
    · rw [h, ← pow_mul, mul_comm M 2]
    · rw [h, neg_sq, ← pow_mul, mul_comm M 2]
  have hB_one : (B : ZMod q) ^ ((q - 1) / 4) = 1 := by
    calc (B : ZMod q) ^ ((q - 1) / 4)
        = ((I : ZMod q) ^ 2) ^ t := by
            rw [hq_4t, pow_mul, pow_mul]
            congr 2
            rw [← Nat.cast_pow, hI_eq]
      _ = (w ^ (2 * M)) ^ t := by rw [hI_sq]
      _ = (w ^ (q - 1)) ^ KM := by
            rw [← pow_mul, hKM, ← pow_mul]
            congr 1
            rw [ht]
            dsimp only [m₀]
            have hpow_eq : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ']
            rw [hpow_eq]
            ring
      _ = 1 := by rw [hw_q1, one_pow]
  have h2_zero : (2 : ZMod q) = 0 := by
    have h1 : (-1 : ZMod q) = 1 := hB_neg1.symm.trans hB_one
    linear_combination -h1
  exact hq2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp
    (by simpa using h2_zero))).resolve_left hq.ne_one)

/-- For every fixed degree $n \ge 3$ and every index $I > 1$ satisfying $I^2 \mid n^n$, the
obstruction parameter set `monogenicObstructionParamSet n I` has one-sided natural density $0$. -/
theorem hasOneSidedDensity_monogenicObstructionParamSet_zero {n I : ℕ} (hn : 3 ≤ n)
    (hI1 : 1 < I) (hI_dvd : I ^ 2 ∣ n ^ n) :
    HasOneSidedDensity (monogenicObstructionParamSet n I) 0 := by
  rcases exists_prime_pow_obstruction hn hI1 hI_dvd with
    ⟨p, r, B, hp, hp2, hpr1_dvd, hI_eq, hB_not⟩ |
    ⟨r, B, B₀, s, h2r1_dvd, hI_eq, hB_eq, hB₀_gt1, hB₀_sqf, hcases⟩
  · exact case_odd_prime_density_zero hn hI1 hp hp2 hpr1_dvd hI_eq hB_not
  · rcases hcases with ⟨rfl, rfl⟩ | hB₀_ne2 | ⟨hr1, rfl, h2r2_dvd⟩
    · simp only [pow_zero, pow_one, zero_add] at hI_eq h2r1_dvd
      exact case_two_subcase_2a_density_zero hn h2r1_dvd (hI_eq.trans hB_eq)
    · exact case_two_subcase_2b_density_zero hn hI1 h2r1_dvd hI_eq hB_eq hB₀_gt1 hB₀_sqf hB₀_ne2
    · exact case_two_subcase_2c_density_zero hn hI1 hr1 h2r2_dvd hI_eq hB_eq

end SieveDispatch

end Papers.arxiv_2510_20232
