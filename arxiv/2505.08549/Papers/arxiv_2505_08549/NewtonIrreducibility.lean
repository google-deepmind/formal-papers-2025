module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, "A generalization of Dumas
   irreducibility criterion", arXiv:2505.08549, https://arxiv.org/abs/2505.08549, DOI:
   https://doi.org/10.1007/s00013-026-02249-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_08549.ConstantTermValuation
import Papers.arxiv_2505_08549.NewtonFactorization

/-!
# Integer Irreducibility and Factorization Criteria via Generalized Dumas Newton Polygons

This module formalizes the integer irreducibility criteria, root-location remarks, and bounded
prime-factorization theorems of Jitender Singh, *"A generalization of Dumas irreducibility
criterion"* (`arXiv:2505.08549v3`, Section 2 and Section 3).

## Main declarations

* **Main integer irreducibility criterion (`\label{th:2}`)**:
  `Papers.«arxiv-2505.08549».generalized_dumas_irreducible_int`,
  `Papers.«arxiv-2505.08549».theorem3_literal_counterexample`.
* **Root-location remarks (`\label{r1}`, `\label{r2}`)**:
  `Papers.«arxiv-2505.08549».norm_root_gt_of_constantCoeff_gt_sum`,
  `Papers.«arxiv-2505.08549».norm_root_ge_one_of_antitone_pos_coeffs`,
  `Papers.«arxiv-2505.08549».norm_root_gt_one_of_antitone_pos_coeffs_of_no_cyclotomic`.
* **Corollaries and explicit family (`\label{c:3}`, `\label{c:4}`)**:
  `Papers.«arxiv-2505.08549».generalized_dumas_irreducible_int_of_le`,
  `Papers.«arxiv-2505.08549».generalized_dumas_irreducible_int_block_divisibility`,
  `Papers.«arxiv-2505.08549».block_divisibility_family_irreducible`,
  `Papers.«arxiv-2505.08549».block_divisibility_family_reducible_of_k_eq_one_m_eq_one`.
* **Bounded number of irreducible factors and sharpness (`\label{th:5}`)**:
  `Papers.«arxiv-2505.08549».irreducible_factors_card_le_of_dumas_primes`,
  `Papers.«arxiv-2505.08549».sharpness_irreducible_factors_card_le`.

## Source correspondence

* Theorem 3 (`\label{th:2}`): `generalized_dumas_irreducible_int`,
  `theorem3_literal_counterexample`.
* Remark (1) (`\label{r1}`): `norm_root_gt_of_constantCoeff_gt_sum`.
* Remark (2)–(3) (`\label{r2}`): `norm_root_ge_one_of_antitone_pos_coeffs`,
  `norm_root_gt_one_of_antitone_pos_coeffs_of_no_cyclotomic`.
* Corollary 4 (`\label{c:3}`): `generalized_dumas_irreducible_int_of_le`.
* Corollary 5 (`\label{c:4}`): `generalized_dumas_irreducible_int_block_divisibility`.
* Example after Corollary 5: `block_divisibility_family_irreducible`,
  `block_divisibility_family_reducible_of_k_eq_one_m_eq_one`.
* Theorem 6 (`\label{th:5}`): `irreducible_factors_card_le_of_dumas_primes`.
* Remark after Theorem 6: `sharpness_irreducible_factors_card_le`.

-/

public section

open Polynomial

namespace Papers.arxiv_2505_08549

/-! ### Private Helpers -/

private theorem prod_roots_norm_eq_natAbs_coeff_zero (g : ℤ[X]) :
    ((g.leadingCoeff.natAbs : ℝ)) *
        ((g.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖)).prod =
      (g.coeff 0).natAbs := by
  set G := g.map (algebraMap ℤ ℂ)
  have hsplit : Splits G := IsAlgClosed.splits G
  have heq := hsplit.eq_prod_roots
  have hc0 : G.coeff 0 = (g.coeff 0 : ℂ) := by simp [G]
  have hlc : G.leadingCoeff = (g.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (f := algebraMap ℤ ℂ) Int.cast_injective g
  have h0_eval := congrArg (fun p : ℂ[X] ↦ p.coeff 0) heq
  rw [hc0, hlc, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
    ← Polynomial.coeff_zero_eq_eval_zero] at h0_eval
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map (fun z : ℂ ↦ ‖z‖)).prod := by
    intro s; induction s using Multiset.induction with
    | empty => simp
    | cons a t ih => simp [ih]
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h0_eval
  rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast, hnorm_prod,
    Multiset.map_map, Multiset.map_map] at hnorm
  have hmap_eq :
      Multiset.map (((fun z : ℂ ↦ ‖z‖) ∘ Polynomial.eval 0) ∘ (fun x : ℂ ↦ X - C x)) G.roots =
        Multiset.map (fun z : ℂ ↦ ‖z‖) G.roots :=
    Multiset.map_congr rfl fun z _ ↦ by simp
  rw [hmap_eq, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hnorm
  exact hnorm.symm

private theorem unit_complex_eq_one_of_re_eq_one {z : ℂ} (hnorm : ‖z‖ = 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow] at h1
    nlinarith
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him

private theorem exists_cyclotomic_dvd_of_pow_eq_one {g : ℤ[X]} {z : ℂ}
    (hz_root : Polynomial.aeval z g = 0) {N : ℕ} (hN : 0 < N) (hzN : z ^ N = 1) :
    ∃ m : ℕ, 0 < m ∧ Polynomial.cyclotomic m ℤ ∣ g := by
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hzN⟩
  have hprim_order : IsPrimitiveRoot z (orderOf z) := IsPrimitiveRoot.orderOf z
  have hpos_order : 0 < orderOf z := orderOf_pos_iff.mpr hfin
  have hNeZero_ord : NeZero (orderOf z) := ⟨hpos_order.ne'⟩
  refine ⟨orderOf z, hpos_order, ?_⟩
  have hmin : minpoly ℚ z = Polynomial.cyclotomic (orderOf z) ℚ :=
    (hprim_order.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hpos_order)).symm
  have haevalQ : Polynomial.aeval z (g.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hz_root
  have hdvdQ : Polynomial.cyclotomic (orderOf z) ℚ ∣ g.map (algebraMap ℤ ℚ) := by
    rw [← hmin]; exact minpoly.dvd ℚ z haevalQ
  have hdvd_map : (Polynomial.cyclotomic (orderOf z) ℤ).map (algebraMap ℤ ℚ) ∣
      g.map (algebraMap ℤ ℚ) := by
    simpa [Polynomial.map_cyclotomic] using hdvdQ
  have hprim_cyc := (Polynomial.cyclotomic.monic (orderOf z) ℤ).isPrimitive
  exact (hprim_cyc.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)).mpr hdvd_map

private theorem sum_Icc_coeff_diffs (f : ℤ[X]) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) =
      (f.coeff 0 : ℝ) - (f.coeff n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp

private theorem coeff_sum_eq {ι : Type*} (S : Finset ι) (g : ι → ℤ[X]) (n : ℕ) :
    (∑ i ∈ S, g i).coeff n = ∑ i ∈ S, (g i).coeff n := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha _ => simp [Finset.sum_insert ha]

private theorem list_prod_map_fin {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (l.map f).prod = ∏ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, Fin.prod_univ_succ, List.length_cons]
    exact congrArg (f hd * ·) ih

private theorem telescope_aeval_sub_one (f : ℤ[X]) (z : ℂ) :
    (z - 1) * Polynomial.aeval z f =
      -((f.coeff 0 : ℂ)) +
        (∑ i ∈ Finset.Icc 1 f.natDegree, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℂ) * z ^ i) +
        (f.coeff f.natDegree : ℂ) * z ^ (f.natDegree + 1) := by
  set n : ℕ := f.natDegree
  rw [Polynomial.aeval_eq_sum_range]; simp only [zsmul_eq_mul]
  have hsub : (z - 1) * ∑ i ∈ Finset.range (n + 1), (f.coeff i : ℂ) * z ^ i =
      (∑ i ∈ Finset.range (n + 1), (f.coeff i : ℂ) * z ^ (i + 1)) -
        (∑ i ∈ Finset.range (n + 1), (f.coeff i : ℂ) * z ^ i) := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ one_mul _
  rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ']
  have hshift : ∑ x ∈ Finset.range n, (f.coeff (x + 1) : ℂ) * z ^ (x + 1) =
      ∑ i ∈ Finset.Icc 1 n, (f.coeff i : ℂ) * z ^ i := by
    refine Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hx)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hb).1⟩)
      (fun _ _ ↦ rfl)
  have hshift0 : ∑ x ∈ Finset.range n, (f.coeff x : ℂ) * z ^ (x + 1) =
      ∑ i ∈ Finset.Icc 1 n, (f.coeff (i - 1) : ℂ) * z ^ i := by
    refine Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hx)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hb).1⟩)
      (fun _ _ ↦ by simp)
  rw [hshift, hshift0, pow_zero, mul_one, add_sub_add_comm, ← Finset.sum_sub_distrib]
  simp only [Int.cast_sub, sub_mul]; ring

/-! ### 1. Main Integer Irreducibility Criterion (`\label{th:2}`) -/

section Theorem2

/-- **Generalized Dumas irreducibility criterion over `ℤ`.** Let `f : ℤ[X]` be a
primitive polynomial, `p` a prime number, and `1 ≤ j ≤ f.natDegree` an index such that:
1. `¬ ((p : ℤ) ∣ f.coeff j)`,
2. `(j - i) * padicValInt p (f.coeff 0) < j * padicValInt p (f.coeff i)` for every `0 < i < j`
   with `f.coeff i ≠ 0`, and
3. `Nat.Coprime (padicValInt p (f.coeff 0)) j`.
Let `d := (f.coeff 0 / (p : ℤ) ^ padicValInt p (f.coeff 0)).natAbs`. If either `j = f.natDegree`,
or every complex root `θ` of `f` satisfies `(d : ℝ) < ‖θ‖`, then `f` is irreducible in `ℤ[X]`. -/
theorem generalized_dumas_irreducible_int (p : ℕ) [hp : Fact p.Prime] (f : ℤ[X])
    (hf : f.IsPrimitive) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : ¬ ((p : ℤ) ∣ f.coeff j))
    (hii : ∀ i, 0 < i → i < j → f.coeff i ≠ 0 →
      (j - i) * padicValInt p (f.coeff 0) < j * padicValInt p (f.coeff i))
    (hiii : Nat.Coprime (padicValInt p (f.coeff 0)) j)
    (hroot : j = f.natDegree ∨
      ∀ θ : ℂ, Polynomial.aeval θ f = 0 →
        (((f.coeff 0 / (p : ℤ) ^ padicValInt p (f.coeff 0)).natAbs : ℝ)) < ‖θ‖) :
    Irreducible f := by
  have hfj_ne : f.coeff j ≠ 0 := fun h0 ↦ hi (h0 ▸ dvd_zero _)
  have hf_ne : f ≠ 0 := fun h0 ↦ hfj_ne (by simp [h0])
  rcases hroot with hj_eq | hroots
  · let φ := algebraMap ℤ (IntLocalAtPrime p)
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hinj : Function.Injective φ :=
      IsLocalization.injective (IntLocalAtPrime p) P.primeCompl_le_nonZeroDivisors
    have hdeg : (f.map φ).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hinj f
    have hval_j : IsDiscreteValuationRing.addVal (IntLocalAtPrime p) ((f.map φ).coeff j) = 0 := by
      rw [Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap, ite_eq_right hfj_ne,
        Nat.cast_eq_zero, padicValInt.eq_zero_of_not_dvd hi]
    have hval_0 : IsDiscreteValuationRing.addVal (IntLocalAtPrime p) ((f.map φ).coeff 0) =
        if f.coeff 0 = 0 then ⊤ else (padicValInt p (f.coeff 0) : ℕ∞) := by
      rw [Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap]
    have hcop :
        Nat.Coprime
          (IsDiscreteValuationRing.addVal (IntLocalAtPrime p) ((f.map φ).coeff 0)).toNat j := by
      rw [hval_0]
      split_ifs with h0
      · simp only [h0, padicValInt.zero, Nat.coprime_zero_left] at hiii
        rw [hiii]; exact Nat.coprime_one_right 1
      · simpa using hiii
    refine (irreducible_iff_irreducible_map_intLocalAtPrime p hf).mpr ?_
    refine generalized_dumas_irreducible_of_eq (f.map φ) (isPrimitive_map_intLocalAtPrime p hf)
      (hdeg ▸ hj_eq ▸ hj1) (by rw [hdeg, ← hj_eq]; exact hval_j)
      (fun i hi_lt hi_ne ↦ by
        rw [hdeg, ← hj_eq] at hi_lt ⊢
        rw [Polynomial.coeff_map, Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap,
          addVal_intLocalAtPrime_algebraMap]
        split_ifs with h0 hfi0 hfi0
        · simp [h0] at hiii; omega
        · simp [h0] at hiii; omega
        · rw [ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))]; exact ENat.natCast_lt_top _
        · exact_mod_cast hii i (Nat.pos_of_ne_zero hi_ne) hi_lt hfi0)
      (by rw [hdeg, ← hj_eq]; exact hcop)
  · set d : ℕ := (f.coeff 0 / (p : ℤ) ^ padicValInt p (f.coeff 0)).natAbs
    have ha₀_ne : f.coeff 0 ≠ 0 := by
      intro ha₀0
      dsimp only [d] at hroots
      rw [ha₀0, Int.zero_ediv, Int.natAbs_zero, Nat.cast_zero] at hroots
      have h0root : Polynomial.aeval (0 : ℂ) f = 0 := by simp [Polynomial.aeval_def, ha₀0]
      have := hroots 0 h0root; simp at this
    set k : ℕ := padicValInt p (f.coeff 0)
    obtain ⟨q₀, hq₀⟩ := padicValInt_dvd (p := p) (f.coeff 0)
    have hp_pow_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    have hdiv_eq : f.coeff 0 / (p : ℤ) ^ k = q₀ := by
      rw [hq₀, Int.mul_ediv_cancel_left _ hp_pow_ne]
    have hd_eq : d = q₀.natAbs := by dsimp only [d, k]; rw [hdiv_eq]
    have hd_pos : 0 < d := by
      rw [hd_eq, Int.natAbs_pos]
      intro hq0; exact ha₀_ne (by rw [hq₀, hq0, mul_zero])
    have ha₀_natAbs : (f.coeff 0).natAbs = p ^ k * d := by
      rw [hq₀, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hd_eq]
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun f₁ f₂ hmul ↦ ?_⟩
    have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by simp [hmul, h0])
    have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf_ne (by simp [hmul, h0])
    have hprim₁ : f₁.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
      fun c hc ↦ Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hf c (dvd_trans hc ⟨f₂, hmul⟩)
    have hprim₂ : f₂.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
      fun c hc ↦ Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hf c
        (dvd_trans hc ⟨f₁, mul_comm f₁ f₂ ▸ hmul⟩)
    by_contra! hboth
    have hdeg₁ : 1 ≤ f₁.natDegree := by
      by_contra! h0; have hdeg0 : f₁.natDegree = 0 := by omega
      apply hboth.1; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hprim₁ ⊢
      exact Polynomial.isUnit_C.mpr
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim₁ (f₁.coeff 0) dvd_rfl)
    have hdeg₂ : 1 ≤ f₂.natDegree := by
      by_contra! h0; have hdeg0 : f₂.natDegree = 0 := by omega
      apply hboth.2; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hprim₂ ⊢
      exact Polynomial.isUnit_C.mpr
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim₂ (f₂.coeff 0) dvd_rfl)
    have hdich := dumas_constant_term_valuation_zero_int p f j hj1 hi hii hiii hmul
    have hmul0 : (f₁.coeff 0).natAbs * (f₂.coeff 0).natAbs = p ^ k * d := by
      rw [← Int.natAbs_mul, ← Polynomial.mul_coeff_zero, ← hmul, ha₀_natAbs]
    have hle_d_of_not_dvd : ∀ (g : ℤ[X]), g ≠ 0 → 1 ≤ g.natDegree →
        (g.coeff 0).natAbs ∣ (f₁.coeff 0).natAbs * (f₂.coeff 0).natAbs →
        (∀ θ : ℂ, Polynomial.aeval θ g = 0 → (d : ℝ) < ‖θ‖) →
        ¬ ((p : ℤ) ∣ g.coeff 0) → False := by
      intro g hg0 hgdeg hgdvd hgroots hnot_dvd
      have hcop_g : Nat.Coprime (p ^ k) (g.coeff 0).natAbs := by
        refine Nat.Coprime.pow_left k ?_
        rw [hp.out.coprime_iff_not_dvd, ← Int.natCast_dvd]
        exact hnot_dvd
      have hle_d : (g.coeff 0).natAbs ≤ d := by
        have hdvd_d : (g.coeff 0).natAbs ∣ d :=
          hcop_g.symm.dvd_of_dvd_mul_left (hmul0 ▸ hgdvd)
        exact Nat.le_of_dvd hd_pos hdvd_d
      have hprod := prod_roots_norm_eq_natAbs_coeff_zero g
      have hroots_card : (g.map (algebraMap ℤ ℂ)).roots.card = g.natDegree := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)]
        refine le_antisymm Polynomial.natDegree_map_le ?_
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map]
        exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg0)
      have hgt_one : ∀ r ∈ (g.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖),
          (d : ℝ) < r := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
        have hz0 : Polynomial.aeval z g = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact Polynomial.isRoot_of_mem_roots hz
        exact hgroots z hz0
      have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hprod_gt : (d : ℝ) <
          ((g.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖)).prod := by
        have hpos_card : 0 < ((g.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖)).card := by
          rw [Multiset.card_map, hroots_card]; omega
        obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_card
        obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hr₀
        rw [hS, Multiset.prod_cons]
        have hr₀_gt : (d : ℝ) < r₀ := hgt_one r₀ hr₀
        have hS_ge : (1 : ℝ) ≤ S.prod := Multiset.one_le_prod fun x hx ↦
          le_trans hd_ge_one (le_of_lt (hgt_one x (hS ▸ Multiset.mem_cons_of_mem hx)))
        nlinarith
      have hlc_ge : (1 : ℝ) ≤ (g.leadingCoeff.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg0)
      have hcontr : (d : ℝ) < (g.coeff 0).natAbs := by
        rw [← hprod]; nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
      have : d < (g.coeff 0).natAbs := by exact_mod_cast hcontr
      omega
    rcases hdich with h1 | h2
    · have hnot_dvd₂ : ¬ ((p : ℤ) ∣ f₂.coeff 0) := by
        intro hdvd2
        have hdvd2' : (p : ℤ) ^ 1 ∣ f₂.coeff 0 := by simpa using hdvd2
        have hval2 : 1 ≤ padicValInt p (f₂.coeff 0) :=
          ((padicValInt_dvd_iff (p := p) 1 (f₂.coeff 0)).mp hdvd2').resolve_left
            (fun h0 ↦ ha₀_ne (by rw [hmul, Polynomial.mul_coeff_zero, h0, mul_zero]))
        have hsum_val : padicValInt p (f.coeff 0) =
            padicValInt p (f₁.coeff 0) + padicValInt p (f₂.coeff 0) := by
          rw [hmul, Polynomial.mul_coeff_zero]
          exact padicValInt.mul
            (fun h0 ↦ ha₀_ne (by rw [hmul, Polynomial.mul_coeff_zero, h0, zero_mul]))
            (fun h0 ↦ ha₀_ne (by rw [hmul, Polynomial.mul_coeff_zero, h0, mul_zero]))
        omega
      exact hle_d_of_not_dvd f₂ hf₂_ne hdeg₂ (dvd_mul_left _ _)
        (fun θ hθ ↦ hroots θ (by rw [hmul, map_mul, hθ, mul_zero])) hnot_dvd₂
    · have hnot_dvd₁ : ¬ ((p : ℤ) ∣ f₁.coeff 0) := by
        intro hdvd1
        have hdvd1' : (p : ℤ) ^ 1 ∣ f₁.coeff 0 := by simpa using hdvd1
        have hval1 : 1 ≤ padicValInt p (f₁.coeff 0) :=
          ((padicValInt_dvd_iff (p := p) 1 (f₁.coeff 0)).mp hdvd1').resolve_left
            (fun h0 ↦ ha₀_ne (by rw [hmul, Polynomial.mul_coeff_zero, h0, zero_mul]))
        have hsum_val : padicValInt p (f.coeff 0) =
            padicValInt p (f₁.coeff 0) + padicValInt p (f₂.coeff 0) := by
          rw [hmul, Polynomial.mul_coeff_zero]
          exact padicValInt.mul
            (fun h0 ↦ ha₀_ne (by rw [hmul, Polynomial.mul_coeff_zero, h0, zero_mul]))
            (fun h0 ↦ ha₀_ne (by rw [hmul, Polynomial.mul_coeff_zero, h0, mul_zero]))
        omega
      exact hle_d_of_not_dvd f₁ hf₁_ne hdeg₁ (dvd_mul_right _ _)
        (fun θ hθ ↦ hroots θ (by rw [hmul, map_mul, hθ, zero_mul])) hnot_dvd₁

/-- **Counterexample to the literal signed-`d` statement of Theorem 3 (`\label{th:2}`) and
Corollary 4 (`\label{c:3}`).** For `p = 2` and `j = 2`, the primitive polynomial
`f = -2 + 4 * X - X ^ 2 - X ^ 3 = (-2 + 2 * X + X ^ 2) * (1 - X) ∈ ℤ[X]` satisfies
`¬ ((2 : ℤ) ∣ f.coeff 2)`, `(2 - 1) * padicValInt 2 (f.coeff 0) < 2 * padicValInt 2 (f.coeff 1)`,
`Nat.Coprime (padicValInt 2 (f.coeff 0)) 2`, and
`d = f.coeff 0 / 2 ^ padicValInt 2 (f.coeff 0) = -1 < 0` (so `(-1 : ℝ) < ‖θ‖` holds for every
complex root `θ`), yet `f` is reducible in `ℤ[X]`. -/
theorem theorem3_literal_counterexample :
    let f : ℤ[X] := -2 + 4 * X - X ^ 2 - X ^ 3
    f.natDegree = 3 ∧ f.IsPrimitive ∧
      ¬ ((2 : ℤ) ∣ f.coeff 2) ∧
      (2 - 1) * padicValInt 2 (f.coeff 0) < 2 * padicValInt 2 (f.coeff 1) ∧
      Nat.Coprime (padicValInt 2 (f.coeff 0)) 2 ∧
      f.coeff 0 / (2 : ℤ) ^ padicValInt 2 (f.coeff 0) = -1 ∧
      (∀ θ : ℂ, Polynomial.aeval θ f = 0 → (-1 : ℝ) < ‖θ‖) ∧
      f = (-2 + 2 * X + X ^ 2) * (1 - X) ∧ ¬ Irreducible f := by
  intro f
  have hfac : f = (-2 + 2 * X + X ^ 2) * (1 - X) := by dsimp only [f]; ring
  have hdeg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hc0 : f.coeff 0 = -2 := by
    dsimp only [f]; norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc1 : f.coeff 1 = 4 := by
    dsimp only [f]; norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc2 : f.coeff 2 = -1 := by
    dsimp only [f]; norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hv0 : padicValInt 2 (f.coeff 0) = 1 := by
    rw [hc0, padicValInt]; exact Nat.multiplicity_self (by norm_num)
  have hv1 : padicValInt 2 (f.coeff 1) = 2 := by
    rw [hc1, padicValInt, show (4 : ℤ).natAbs = 2 ^ 2 by rfl, Nat.multiplicity_prime_pow]
  have hprim : f.IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc ↦ ?_
    have hc2_dvd : c ∣ f.coeff 2 := (Polynomial.C_dvd_iff_dvd_coeff (r := c) (φ := f)).mp hc 2
    rw [hc2] at hc2_dvd
    exact isUnit_of_dvd_one (dvd_neg.mp hc2_dvd)
  refine ⟨hdeg, hprim, by rw [hc2]; norm_num, by rw [hv0, hv1]; omega,
    by rw [hv0]; exact Nat.coprime_one_left 2, by rw [hv0, hc0]; norm_num,
    fun θ _ ↦ by linarith [norm_nonneg θ], hfac, fun hirr ↦ ?_⟩
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
    have hdeg1' : (-2 + 2 * X + X ^ 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    omega
  · have hdeg2 := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hdeg2' : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
    omega

end Theorem2

/-! ### 2. Root-Location Bounds (Remarks (1)–(3)) -/

section RootBounds

/-- **Constant-term dominance implies all complex zeros have modulus `> d`.** If
`∑_{i=1}^n |a_i| d^i < |a_0|`, then every complex root `θ` of `f` satisfies `d < ‖θ‖`. -/
theorem norm_root_gt_of_constantCoeff_gt_sum (f : ℤ[X]) {d : ℝ}
    (hdom : ∑ i ∈ Finset.Icc 1 f.natDegree, |(f.coeff i : ℝ)| * d ^ i < |(f.coeff 0 : ℝ)|)
    {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) :
    d < ‖θ‖ := by
  by_contra! hle
  have haeval_eq : Polynomial.aeval θ f =
      (f.coeff 0 : ℂ) + ∑ i ∈ Finset.Icc 1 f.natDegree, (f.coeff i : ℂ) * θ ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
    simp only [zsmul_eq_mul, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hx)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hb).1⟩)
      (fun _ _ ↦ rfl)
  rw [hθ] at haeval_eq
  have hc0_eq : (f.coeff 0 : ℂ) =
      -(∑ i ∈ Finset.Icc 1 f.natDegree, (f.coeff i : ℂ) * θ ^ i) :=
    eq_neg_of_add_eq_zero_left haeval_eq.symm
  have hnorm_le : |(f.coeff 0 : ℝ)| ≤
      ∑ i ∈ Finset.Icc 1 f.natDegree, |(f.coeff i : ℝ)| * d ^ i := by
    calc |(f.coeff 0 : ℝ)| = ‖(f.coeff 0 : ℂ)‖ := by simp [Complex.norm_intCast]
      _ = ‖∑ i ∈ Finset.Icc 1 f.natDegree, (f.coeff i : ℂ) * θ ^ i‖ := by rw [hc0_eq, norm_neg]
      _ ≤ ∑ i ∈ Finset.Icc 1 f.natDegree, ‖(f.coeff i : ℂ) * θ ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 f.natDegree, |(f.coeff i : ℝ)| * d ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg θ) hle i) (abs_nonneg _)
  linarith

/-- **Kakeya–Eneström lower bound.** If `a_0 ≥ a_1 ≥ ... ≥ a_n ≥ 1`, then every complex root `θ`
of `f` satisfies `1 ≤ ‖θ‖`. -/
theorem norm_root_ge_one_of_antitone_pos_coeffs (f : ℤ[X])
    (hantitone : ∀ i < f.natDegree, f.coeff (i + 1) ≤ f.coeff i)
    (hlead : 1 ≤ f.coeff f.natDegree) {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) :
    1 ≤ ‖θ‖ := by
  by_contra! hlt
  set n : ℕ := f.natDegree
  have ha_ge : ∀ i ≤ n, (1 : ℤ) ≤ f.coeff i := by
    intro i hin
    have hstep (d : ℕ) (hd : i + d ≤ f.natDegree) : f.coeff (i + d) ≤ f.coeff i := by
      induction d with
      | zero => simp
      | succ d ih => exact (hantitone (i + d) (by omega)).trans (ih (by omega))
    have hle := hstep (f.natDegree - i) (by omega)
    rw [Nat.add_sub_cancel' hin] at hle
    exact hlead.trans hle
  have ha0_pos : (0 : ℝ) < (f.coeff 0 : ℝ) := by
    have : (1 : ℤ) ≤ f.coeff 0 := ha_ge 0 (Nat.zero_le n)
    exact_mod_cast (by omega : (0 : ℤ) < f.coeff 0)
  have htelescope := telescope_aeval_sub_one f θ
  rw [hθ, mul_zero] at htelescope
  have ha0_eq : (f.coeff 0 : ℂ) =
      (∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℂ) * θ ^ i) +
        (f.coeff n : ℂ) * θ ^ (n + 1) := by
    have h1 := congrArg (· + (f.coeff 0 : ℂ)) htelescope
    dsimp only [n]
    linear_combination h1
  have hsum_diffs := sum_Icc_coeff_diffs f n
  have hbound : (f.coeff 0 : ℝ) < (f.coeff 0 : ℝ) := by
    calc (f.coeff 0 : ℝ) = ‖(f.coeff 0 : ℂ)‖ := by rw [Complex.norm_intCast, abs_of_pos ha0_pos]
      _ = ‖(∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℂ) * θ ^ i) +
            (f.coeff n : ℂ) * θ ^ (n + 1)‖ := by rw [ha0_eq]
      _ ≤ ‖∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℂ) * θ ^ i‖ +
            ‖(f.coeff n : ℂ) * θ ^ (n + 1)‖ := norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.Icc 1 n, ‖((f.coeff (i - 1) - f.coeff i : ℤ) : ℂ) * θ ^ i‖) +
            ‖(f.coeff n : ℂ) * θ ^ (n + 1)‖ := add_le_add_left (norm_sum_le _ _) _
      _ ≤ (∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ)) +
            (f.coeff n : ℝ) * ‖θ‖ ^ (n + 1) := by
        refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_
        · obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
          have hdiff_nonneg : (0 : ℤ) ≤ f.coeff (i - 1) - f.coeff i := by
            have := hantitone (i - 1) (by omega); rw [Nat.sub_add_cancel hi1] at this; omega
          rw [norm_mul, norm_pow, Complex.norm_intCast,
            abs_of_nonneg (by exact_mod_cast hdiff_nonneg)]
          exact mul_le_of_le_one_right (by exact_mod_cast hdiff_nonneg)
            (pow_le_one₀ (norm_nonneg θ) hlt.le)
        · have hlead_pos : (0 : ℝ) < (f.coeff n : ℝ) := by
            exact_mod_cast (by omega : (0 : ℤ) < f.coeff n)
          rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_pos hlead_pos]
      _ < (∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ)) + (f.coeff n : ℝ) := by
        have hlead_pos : (0 : ℝ) < (f.coeff n : ℝ) := by
          exact_mod_cast (by omega : (0 : ℤ) < f.coeff n)
        have hpow_lt : ‖θ‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg θ) hlt (Nat.succ_ne_zero n)
        nlinarith
      _ = (f.coeff 0 : ℝ) := by rw [hsum_diffs]; ring
  exact lt_irrefl _ hbound

/-- **Strict unit-disk exclusion without cyclotomic factors.** If `a_0 ≥ a_1 ≥ ... ≥ a_n ≥ 1` and
`f` has no cyclotomic divisor in `ℤ[X]`, then every complex root `θ` of `f` satisfies
`1 < ‖θ‖`. -/
theorem norm_root_gt_one_of_antitone_pos_coeffs_of_no_cyclotomic (f : ℤ[X])
    (hantitone : ∀ i < f.natDegree, f.coeff (i + 1) ≤ f.coeff i)
    (hlead : 1 ≤ f.coeff f.natDegree)
    (hnocyc : ∀ m : ℕ, 0 < m → ¬ (Polynomial.cyclotomic m ℤ ∣ f))
    {θ : ℂ} (hθ : Polynomial.aeval θ f = 0) :
    1 < ‖θ‖ := by
  have hge := norm_root_ge_one_of_antitone_pos_coeffs f hantitone hlead hθ
  rcases lt_or_eq_of_le hge with hgt | heq
  · exact hgt
  · exfalso; set n : ℕ := f.natDegree
    have htelescope := telescope_aeval_sub_one f θ
    rw [hθ, mul_zero] at htelescope
    have ha0_re : (f.coeff 0 : ℝ) =
        (∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (θ ^ i).re) +
          (f.coeff n : ℝ) * (θ ^ (n + 1)).re := by
      have h1 := congrArg Complex.re htelescope
      simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.intCast_re,
        Complex.re_sum, Complex.mul_re, Complex.intCast_im, zero_mul, sub_zero] at h1
      linarith
    have hsum_diffs := sum_Icc_coeff_diffs f n
    have hsum_le : ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (θ ^ i).re ≤
        ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
      have hdiff_nonneg : (0 : ℤ) ≤ f.coeff (i - 1) - f.coeff i := by
        have := hantitone (i - 1) (by omega); rw [Nat.sub_add_cancel hi1] at this; omega
      have hre_le : (θ ^ i).re ≤ 1 := by
        calc (θ ^ i).re ≤ ‖θ ^ i‖ := Complex.re_le_norm _
          _ = ‖θ‖ ^ i := norm_pow _ _
          _ = 1 := by rw [← heq, one_pow]
      exact mul_le_of_le_one_right (by exact_mod_cast hdiff_nonneg) hre_le
    have hlead_pos : (0 : ℝ) < (f.coeff n : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < f.coeff n)
    have hre_n1 : (θ ^ (n + 1)).re = 1 := by
      have hle1 : (θ ^ (n + 1)).re ≤ 1 := by
        calc (θ ^ (n + 1)).re ≤ ‖θ ^ (n + 1)‖ := Complex.re_le_norm _
          _ = ‖θ‖ ^ (n + 1) := norm_pow _ _
          _ = 1 := by rw [← heq, one_pow]
      nlinarith
    have hθ_pow : θ ^ (n + 1) = 1 :=
      unit_complex_eq_one_of_re_eq_one (by rw [norm_pow, ← heq, one_pow]) hre_n1
    obtain ⟨m, hm_pos, hm_dvd⟩ := exists_cyclotomic_dvd_of_pow_eq_one hθ (Nat.succ_pos n) hθ_pow
    exact hnocyc m hm_pos hm_dvd

end RootBounds

/-! ### 3. Corollaries 3 & 4 and Explicit Family (`\label{c:3}`, `\label{c:4}`) -/

section Corollaries

/-- **Non-strict valuation bound over `ℤ`.** Replacing the strict slope inequality by
`padicValInt p (f.coeff 0) ≤ padicValInt p (f.coeff i)` for all `0 < i < j` with
`f.coeff i ≠ 0`, `f` is irreducible in `ℤ[X]` whenever `j = f.natDegree` or every complex zero
`θ` of `f` satisfies `((f.coeff 0 / (p : ℤ) ^ padicValInt p (f.coeff 0)).natAbs : ℝ) < ‖θ‖`. -/
theorem generalized_dumas_irreducible_int_of_le (p : ℕ) [hp : Fact p.Prime] (f : ℤ[X])
    (hf : f.IsPrimitive) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : ¬ ((p : ℤ) ∣ f.coeff j))
    (hii : ∀ i, 0 < i → i < j → f.coeff i ≠ 0 →
      padicValInt p (f.coeff 0) ≤ padicValInt p (f.coeff i))
    (hiii : Nat.Coprime (padicValInt p (f.coeff 0)) j)
    (hroot : j = f.natDegree ∨
      ∀ θ : ℂ, Polynomial.aeval θ f = 0 →
        (((f.coeff 0 / (p : ℤ) ^ padicValInt p (f.coeff 0)).natAbs : ℝ)) < ‖θ‖) :
    Irreducible f := by
  refine generalized_dumas_irreducible_int p f hf j hj1 hj hi (fun i hi_pos hi_lt hfi_ne ↦ ?_)
    hiii hroot
  have hle := hii i hi_pos hi_lt hfi_ne
  rcases Nat.eq_zero_or_pos (padicValInt p (f.coeff i)) with hvi0 | hvi_pos
  · rw [hvi0] at hle; have hv0 : padicValInt p (f.coeff 0) = 0 := by omega
    rw [hv0] at hiii; have hj_eq1 : j = 1 := (Nat.coprime_zero_left j).mp hiii; omega
  · rcases Nat.eq_zero_or_pos (padicValInt p (f.coeff 0)) with hv0 | hv0_pos
    · rw [hv0, mul_zero]; exact Nat.mul_pos (by omega) hvi_pos
    · have hsub_lt : j - i < j := by omega
      have h1 : (j - i) * padicValInt p (f.coeff 0) < j * padicValInt p (f.coeff 0) :=
        Nat.mul_lt_mul_of_pos_right hsub_lt hv0_pos
      have h2 : j * padicValInt p (f.coeff 0) ≤ j * padicValInt p (f.coeff i) :=
        Nat.mul_le_mul_left j hle
      omega

/-- **Block-divisibility irreducibility criterion over `ℤ`.** Let `f : ℤ[X]` be primitive, `p`
prime, and `d, k, m : ℕ` with `1 ≤ d`, `¬ ((p : ℤ) ∣ (d : ℤ))`, `1 ≤ m`,
`k * m + 1 ≤ f.natDegree`, `(f.coeff 0).natAbs = p ^ k * d`,
`(p : ℤ) ^ t ∣ f.coeff ((k - t) * m + s)` and `¬ ((p : ℤ) ^ (t + 1) ∣ f.coeff ((k - t) * m + s))`
for all `1 ≤ s ≤ m` and `1 ≤ t ≤ k`, and `¬ ((p : ℤ) ∣ f.coeff (k * m + 1))`. If either
`k * m + 1 = f.natDegree` or every complex root `θ` of `f` satisfies `(d : ℝ) < ‖θ‖`, then `f` is
irreducible in `ℤ[X]`. -/
theorem generalized_dumas_irreducible_int_block_divisibility (p : ℕ) [hp : Fact p.Prime]
    (f : ℤ[X]) (hf : f.IsPrimitive) (d k m : ℕ) (hd : 1 ≤ d)
    (hpd : ¬ ((p : ℤ) ∣ (d : ℤ))) (hm : 1 ≤ m) (hdeg : k * m + 1 ≤ f.natDegree)
    (ha₀ : (f.coeff 0).natAbs = p ^ k * d)
    (hblock : ∀ s ∈ Finset.Icc 1 m, ∀ t ∈ Finset.Icc 1 k,
      (p : ℤ) ^ t ∣ f.coeff ((k - t) * m + s) ∧
        ¬ ((p : ℤ) ^ (t + 1) ∣ f.coeff ((k - t) * m + s)))
    (hi : ¬ ((p : ℤ) ∣ f.coeff (k * m + 1)))
    (hroot : k * m + 1 = f.natDegree ∨
      ∀ θ : ℂ, Polynomial.aeval θ f = 0 → (d : ℝ) < ‖θ‖) :
    Irreducible f := by
  have ha₀_ne : f.coeff 0 ≠ 0 := fun h0 ↦ by
    rw [h0, Int.natAbs_zero] at ha₀; have : 0 < p ^ k * d := Nat.mul_pos (pow_pos hp.out.pos k) hd
    omega
  have hval0 : padicValInt p (f.coeff 0) = k := by
    have hdvd_k : (p : ℤ) ^ k ∣ f.coeff 0 := by
      have hdvd_nat : p ^ k ∣ (f.coeff 0).natAbs := ha₀ ▸ dvd_mul_right _ _
      exact Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hdvd_nat)
    have hnot_k1 : ¬ ((p : ℤ) ^ (k + 1) ∣ f.coeff 0) := by
      intro hdvd_z
      have hdvd_mul : p ^ (k + 1) ∣ p ^ k * d := ha₀ ▸ Int.natCast_dvd.mp (by exact_mod_cast hdvd_z)
      have hcop : Nat.Coprime (p ^ (k + 1)) d :=
        Nat.Coprime.pow_left (k + 1) (hp.out.coprime_iff_not_dvd.mpr (by exact_mod_cast hpd))
      exact mt (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (by omega)
        (hcop.dvd_of_dvd_mul_right hdvd_mul)
    have hge := ((padicValInt_dvd_iff (p := p) k (f.coeff 0)).mp hdvd_k).resolve_left ha₀_ne
    have hlt : ¬ (k + 1 ≤ padicValInt p (f.coeff 0)) := fun h1 ↦
      hnot_k1 ((padicValInt_dvd_iff (p := p) (k + 1) (f.coeff 0)).mpr (Or.inr h1))
    omega
  have hdiv_d : (f.coeff 0 / (p : ℤ) ^ padicValInt p (f.coeff 0)).natAbs = d := by
    rw [hval0]
    have hp_dvd_a0 : (p : ℤ) ^ k ∣ f.coeff 0 :=
      Int.dvd_natAbs.mp (Int.natCast_dvd.mpr (by rw [ha₀]; exact dvd_mul_right _ _))
    obtain ⟨q, hq⟩ := hp_dvd_a0
    have hp_pow_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    rw [hq, Int.mul_ediv_cancel_left _ hp_pow_ne]
    have hmul_abs : p ^ k * q.natAbs = p ^ k * d := by
      have h1 := congrArg Int.natAbs hq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1; exact h1.symm.trans ha₀
    exact Nat.mul_left_cancel (pow_pos hp.out.pos k) hmul_abs
  have hcop_k : Nat.Coprime k (k * m + 1) := by
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
    have hdvd1 : Nat.gcd k (k * m + 1) ∣ k * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left k (k * m + 1)) m
    have hdvd2 : Nat.gcd k (k * m + 1) ∣ k * m + 1 := Nat.gcd_dvd_right k (k * m + 1)
    exact (Nat.dvd_add_right hdvd1).mp hdvd2
  refine generalized_dumas_irreducible_int p f hf (k * m + 1) (by omega) hdeg hi
    (fun i hi_pos hi_lt hfi_ne ↦ ?_) (by rw [hval0]; exact hcop_k)
    (by rw [hdiv_d]; exact hroot)
  set q : ℕ := (i - 1) / m; set r : ℕ := (i - 1) % m
  have hqr : m * q + r = i - 1 := Nat.div_add_mod (i - 1) m
  have hr_lt : r < m := Nat.mod_lt (i - 1) hm
  have hq_lt_k : q < k := by
    by_contra! hkq
    have : k * m ≤ m * q := by rw [mul_comm k m]; exact Nat.mul_le_mul_left m hkq
    omega
  set t : ℕ := k - q; set s : ℕ := r + 1
  have ht_mem : t ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le k q⟩
  have hs_mem : s ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hi_eq : (k - t) * m + s = i := by
    dsimp only [t, s]; rw [Nat.sub_sub_self hq_lt_k.le, mul_comm q m]; omega
  obtain ⟨hdvd_t, hnot_dvd_t1⟩ := hblock s hs_mem t ht_mem
  rw [hi_eq] at hdvd_t hnot_dvd_t1
  have hval_i : padicValInt p (f.coeff i) = t := by
    have hge : t ≤ padicValInt p (f.coeff i) :=
      ((padicValInt_dvd_iff (p := p) t (f.coeff i)).mp hdvd_t).resolve_left hfi_ne
    have hlt_t1 : ¬ (t + 1 ≤ padicValInt p (f.coeff i)) := fun hge1 ↦
      hnot_dvd_t1 ((padicValInt_dvd_iff (p := p) (t + 1) (f.coeff i)).mpr (Or.inr hge1))
    omega
  rw [hval0, hval_i, ← hi_eq]
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  have hkt_le : t ≤ k := Nat.sub_le k q
  have hmul_sub : (k - t) * m = k * m - t * m := Nat.sub_mul k t m
  have htm_le : t * m ≤ k * m := Nat.mul_le_mul_right m hkt_le
  have hj_sub : k * m + 1 - ((k - t) * m + s) = t * m + 1 - s := by omega
  rw [hj_sub]
  have htm1 : 1 ≤ t * m := Nat.mul_pos ht1 hm
  have hsub_le : t * m + 1 - s ≤ t * m := by omega
  have hprod1 : k * (t * m + 1 - s) ≤ k * (t * m) := Nat.mul_le_mul_left k hsub_le
  have hprod2 : k * (t * m) = t * (k * m) := by ring
  have hprod3 : t * (k * m + 1) = t * (k * m) + t := by ring
  linarith

/-- **Explicit irreducible block-divisibility family with all roots outside the closed unit
disk.** For any prime `p` and positive integers `k, m : ℕ` (`1 ≤ k`, `1 ≤ m`) with
`2 ≤ k ∨ Even m` (excluding the reducible `k = 1`, `Odd m` cases where `X + 1` divides `f`), the
monic polynomial
`C ((p : ℤ) ^ k) + (∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m, C ((p : ℤ) ^ t) *`
`X ^ ((k - t) * m + s)) + X ^ (k * m + 1) + X ^ (k * m + 2)` is irreducible in `ℤ[X]` and has
all complex zeros strictly outside the closed unit disk. -/
theorem block_divisibility_family_irreducible (p : ℕ) [hp : Fact p.Prime] (k m : ℕ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hkm_parity : 2 ≤ k ∨ Even m) :
    let f : ℤ[X] := C ((p : ℤ) ^ k) +
      (∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m, C ((p : ℤ) ^ t) * X ^ ((k - t) * m + s)) +
      X ^ (k * m + 1) + X ^ (k * m + 2)
    Irreducible f ∧ ∀ θ : ℂ, Polynomial.aeval θ f = 0 → (1 : ℝ) < ‖θ‖ := by
  intro f
  have hcoeff_block : ∀ s ∈ Finset.Icc 1 m, ∀ t ∈ Finset.Icc 1 k,
      f.coeff ((k - t) * m + s) = (p : ℤ) ^ t := by
    intro s hs t ht
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    set idx : ℕ := (k - t) * m + s
    have hidx_pos : 0 < idx := by omega
    have hidx_le : idx ≤ k * m := by
      have hkm_decomp : k * m = (k - 1) * m + m := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        ring
      have hmul_le : (k - t) * m ≤ (k - 1) * m :=
        Nat.mul_le_mul_right m (Nat.sub_le_sub_left ht1 k)
      omega
    dsimp only [f]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
      coeff_sum_eq, Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right hidx_pos.ne', ite_eq_right (by omega : idx ≠ k * m + 1),
      ite_eq_right (by omega : idx ≠ k * m + 2), zero_add, add_zero, add_zero]
    rw [Finset.sum_eq_single t, Finset.sum_eq_single s]
    · simp [idx]
    · intro s' hs' hs'_ne; obtain ⟨hs'1, hs'm⟩ := Finset.mem_Icc.mp hs'
      rw [ite_eq_right]; intro heq
      have hmod : idx % m = ((k - t) * m + s') % m := congrArg (· % m) heq
      dsimp only [idx] at hmod
      rw [Nat.add_comm ((k - t) * m) s, Nat.add_comm ((k - t) * m) s',
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
      have hs_mod : (s - 1) % m = s - 1 := Nat.mod_eq_of_lt (by omega)
      have hs'_mod : (s' - 1) % m = s' - 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : (s - 1) % m = (s' - 1) % m := by
        have hadd := congrArg (fun x ↦ (x + (m - 1)) % m) hmod
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at hadd
        have h_s : (s + (m - 1)) % m = (s - 1) % m := by
          rw [show s + (m - 1) = (s - 1) + m by omega, Nat.add_mod_right]
        have h_s' : (s' + (m - 1)) % m = (s' - 1) % m := by
          rw [show s' + (m - 1) = (s' - 1) + m by omega, Nat.add_mod_right]
        rw [h_s, h_s'] at hadd; exact hadd
      omega
    · intro hnot; exact absurd hs hnot
    · intro t' ht' ht'_ne; obtain ⟨ht'1, ht'k⟩ := Finset.mem_Icc.mp ht'
      refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      obtain ⟨hs'1, hs'm⟩ := Finset.mem_Icc.mp hs'
      rw [ite_eq_right]; intro heq
      have hdiv : (idx - 1) / m = ((k - t') * m + s' - 1) / m := congrArg (fun x ↦ (x - 1) / m) heq
      have hq1 : (idx - 1) / m = k - t := by
        dsimp only [idx]
        rw [Nat.add_sub_assoc hs1, add_comm ((k - t) * m) (s - 1), mul_comm (k - t) m,
          Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega : s - 1 < m), zero_add]
      have hq2 : ((k - t') * m + s' - 1) / m = k - t' := by
        rw [Nat.add_sub_assoc hs'1, add_comm ((k - t') * m) (s' - 1), mul_comm (k - t') m,
          Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega : s' - 1 < m), zero_add]
      omega
    · intro hnot; exact absurd ht hnot
  have hc0 : f.coeff 0 = (p : ℤ) ^ k := by
    dsimp only [f]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
      coeff_sum_eq, Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right (by omega : (0 : ℕ) ≠ k * m + 1),
      ite_eq_right (by omega : (0 : ℕ) ≠ k * m + 2)]
    have h0 : ∑ x ∈ Finset.Icc 1 k, ∑ x_1 ∈ Finset.Icc 1 m,
        (if (0 : ℕ) = (k - x) * m + x_1 then (p : ℤ) ^ x else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s hs ↦ by
        have := (Finset.mem_Icc.mp hs).1; rw [ite_eq_right (by omega)]
    rw [h0]; simp
  have hckm1 : f.coeff (k * m + 1) = 1 := by
    dsimp only [f]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
      coeff_sum_eq, Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right (by omega : k * m + 1 ≠ 0),
      ite_eq_right (by omega : k * m + 1 ≠ k * m + 2)]
    have h0 : ∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m,
        (if k * m + 1 = (k - t) * m + s then (p : ℤ) ^ t else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun s hs ↦ by
        obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht; obtain ⟨_, hsm⟩ := Finset.mem_Icc.mp hs
        have hle : (k - t) * m + s ≤ k * m := by
          calc (k - t) * m + s ≤ (k - 1) * m + m :=
                Nat.add_le_add (Nat.mul_le_mul_right m (Nat.sub_le_sub_left ht1 k)) hsm
            _ = k * m := by conv_rhs => rw [← Nat.sub_add_cancel hk]; ring_nf
        rw [ite_eq_right (by omega)]
    rw [h0]; simp
  have hsum_deg :
      (∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m,
        C ((p : ℤ) ^ t) * X ^ ((k - t) * m + s)).natDegree ≤ k * m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦ ?_
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    obtain ⟨_, hsm⟩ := Finset.mem_Icc.mp hs
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    calc (k - t) * m + s ≤ (k - 1) * m + m :=
          Nat.add_le_add (Nat.mul_le_mul_right m (Nat.sub_le_sub_left ht1 k)) hsm
      _ = k * m := by conv_rhs => rw [← Nat.sub_add_cancel hk]; ring_nf
  have hfc2 : f.coeff (k * m + 2) = 1 := by
    dsimp only [f]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow,
      coeff_sum_eq, Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right (by omega : k * m + 2 ≠ 0), ite_eq_right (by omega : k * m + 2 ≠ k * m + 1)]
    have h0 : ∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m,
        (if k * m + 2 = (k - t) * m + s then (p : ℤ) ^ t else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun s hs ↦ by
        obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht; obtain ⟨_, hsm⟩ := Finset.mem_Icc.mp hs
        have hle : (k - t) * m + s ≤ k * m := by
          calc (k - t) * m + s ≤ (k - 1) * m + m :=
                Nat.add_le_add (Nat.mul_le_mul_right m (Nat.sub_le_sub_left ht1 k)) hsm
            _ = k * m := by conv_rhs => rw [← Nat.sub_add_cancel hk]; ring_nf
        rw [ite_eq_right (by omega)]
    rw [h0]; simp
  have hf_monic : f.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one (k * m + 2) ?_ hfc2
    dsimp only [f]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact hsum_deg.trans (by omega)
      · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
    · exact Polynomial.natDegree_X_pow_le _
  have hf_deg : f.natDegree = k * m + 2 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hfc2]; exact one_ne_zero))
    dsimp only [f]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact hsum_deg.trans (by omega)
      · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
    · exact Polynomial.natDegree_X_pow_le _
  have hcoeff_val (i : ℕ) (hi_pos : 0 < i) (hi_le : i ≤ k * m) :
      f.coeff i = (p : ℤ) ^ (k - (i - 1) / m) := by
    set q := (i - 1) / m; set r := (i - 1) % m
    have hqr : m * q + r = i - 1 := Nat.div_add_mod (i - 1) m
    have hr_lt : r < m := Nat.mod_lt (i - 1) hm
    have hq_lt : q < k := by
      by_contra! hkq; have : k * m ≤ m * q := by rw [mul_comm k m]; exact Nat.mul_le_mul_left m hkq
      omega
    have heq := hcoeff_block (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (k - q)
      (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le k q⟩)
    rw [Nat.sub_sub_self hq_lt.le, mul_comm q m, show m * q + (r + 1) = i by omega] at heq
    exact heq
  have hkm_pos : 1 ≤ k * m := Nat.mul_pos hk hm
  have hantitone : ∀ i < f.natDegree, f.coeff (i + 1) ≤ f.coeff i := by
    intro i hi_lt; rw [hf_deg] at hi_lt
    have hp_ge1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.one_lt.le
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [zero_add, hc0, hcoeff_val 1 (by omega) hkm_pos, Nat.sub_self, Nat.zero_div, Nat.sub_zero]
    · rcases lt_trichotomy i (k * m) with hikm | rfl | hikm
      · rw [hcoeff_val i hi_pos hikm.le, hcoeff_val (i + 1) (by omega) (by omega)]
        exact pow_le_pow_right₀ hp_ge1 (Nat.sub_le_sub_left (Nat.div_le_div_right (by omega)) k)
      · rw [hcoeff_val (k * m) hkm_pos le_rfl, hckm1]
        exact one_le_pow₀ hp_ge1
      · have hi1 : i = k * m + 1 := by omega
        subst hi1; rw [hckm1, ← hf_deg, hf_monic.coeff_natDegree]
  have hlead : 1 ≤ f.coeff f.natDegree := by rw [hf_monic.coeff_natDegree]
  have hnocyc : ∀ N : ℕ, 0 < N → ¬ (Polynomial.cyclotomic N ℤ ∣ f) := by
    intro N hN hdvd
    have hNeZeroN : NeZero N := ⟨hN.ne'⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hζ_prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
    have hζ_cyc : Polynomial.aeval ζ (Polynomial.cyclotomic N ℤ) = 0 := by
      have h1 : Polynomial.eval ζ (Polynomial.cyclotomic N ℂ) = 0 :=
        (Polynomial.isRoot_cyclotomic_iff (n := N) (μ := ζ)).mpr hζ_prim
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact h1
    have hζ_root : Polynomial.aeval ζ f = 0 := by
      obtain ⟨q, hq⟩ := hdvd; rw [hq, map_mul, hζ_cyc, zero_mul]
    have hζ_norm : ‖ζ‖ = 1 := by
      have hpow1 : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ_prim.pow_eq_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN.ne').mp hpow1
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; rw [h1] at hζ_root
      have hsum_pos : 0 < ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i := by
        rw [Finset.sum_range_succ']
        have h0 : 0 < f.coeff 0 := by rw [hc0]; exact pow_pos (by exact_mod_cast hp.out.pos) k
        have hrest : 0 ≤ ∑ x ∈ Finset.range f.natDegree, f.coeff (x + 1) := by
          refine Finset.sum_nonneg fun x hx ↦ ?_
          have hle : f.coeff f.natDegree ≤ f.coeff (x + 1) := by
            have := Finset.mem_range.mp hx
            have hstep (d : ℕ) (hd : x + 1 + d ≤ f.natDegree) :
                f.coeff (x + 1 + d) ≤ f.coeff (x + 1) := by
              induction d with
              | zero => simp
              | succ d ih =>
                exact (hantitone (x + 1 + d) (by omega)).trans (ih (by omega))
            simpa [Nat.add_sub_cancel' (by omega : x + 1 ≤ f.natDegree)] using
              hstep (f.natDegree - (x + 1)) (by omega)
          omega
        omega
      have heval1 : Polynomial.aeval (1 : ℂ) f =
          ((∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i : ℤ) : ℂ) := by
        simp [Polynomial.aeval_eq_sum_range]
      rw [heval1, Int.cast_eq_zero] at hζ_root; omega
    have htelescope := telescope_aeval_sub_one f ζ
    rw [hζ_root, mul_zero] at htelescope
    set n : ℕ := f.natDegree
    have ha0_re : (f.coeff 0 : ℝ) =
        (∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (ζ ^ i).re) +
          (f.coeff n : ℝ) * (ζ ^ (n + 1)).re := by
      have h1 := congrArg Complex.re htelescope
      simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.intCast_re,
        Complex.re_sum, Complex.mul_re, Complex.intCast_im, zero_mul, sub_zero] at h1
      linarith
    have hsum_diffs := sum_Icc_coeff_diffs f n
    have hkm1_mem : k * m + 1 ∈ Finset.Icc 1 n := by
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      rw [hf_deg]; omega
    have hdiff_km1_pos : (0 : ℝ) < ((f.coeff (k * m) - f.coeff (k * m + 1) : ℤ) : ℝ) := by
      rw [hcoeff_val (k * m) hkm_pos le_rfl, hckm1]
      have hpow_ge : 2 ≤ p ^ (k - (k * m - 1) / m) := by
        have hq_le : (k * m - 1) / m ≤ k - 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hm]
          have hkm_decomp : k * m = (k - 1) * m + m := by
            conv_lhs => rw [← Nat.sub_add_cancel hk]
            ring
          rw [hkm_decomp, Nat.add_sub_assoc hm, mul_comm (k - 1) m]
        calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp.out.two_le
          _ ≤ p ^ (k - (k * m - 1) / m) := Nat.pow_le_pow_right hp.out.pos (by omega)
      have hpow_geZ : (2 : ℤ) ≤ (p : ℤ) ^ (k - (k * m - 1) / m) := by exact_mod_cast hpow_ge
      exact_mod_cast (by omega : (0 : ℤ) < (p : ℤ) ^ (k - (k * m - 1) / m) - 1)
    have hζ_re_lt : ζ.re < 1 := by
      by_contra! hge1
      have hle1 : ζ.re ≤ 1 := by simpa [hζ_norm] using Complex.re_le_norm ζ
      exact hζ_ne1 (unit_complex_eq_one_of_re_eq_one hζ_norm (le_antisymm hle1 hge1))
    have hre_pow_le : ∀ d : ℕ, (ζ ^ d).re ≤ 1 := fun d ↦ by
      calc (ζ ^ d).re ≤ ‖ζ ^ d‖ := Complex.re_le_norm _
        _ = ‖ζ‖ ^ d := norm_pow _ _
        _ = 1 := by rw [hζ_norm, one_pow]
    have hsum_term_le : ∀ i ∈ Finset.Icc 1 n,
        ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (ζ ^ i).re ≤
          ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) := by
      intro i hi
      obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
      have hdiff_nonneg : (0 : ℤ) ≤ f.coeff (i - 1) - f.coeff i := by
        have := hantitone (i - 1) (by omega); rw [Nat.sub_add_cancel hi1] at this; omega
      exact mul_le_of_le_one_right (by exact_mod_cast hdiff_nonneg) (hre_pow_le i)
    have hsum_le : ∑ i ∈ Finset.Icc 1 n,
        ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (ζ ^ i).re ≤
        ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) :=
      Finset.sum_le_sum hsum_term_le
    have hlead_pos : (0 : ℝ) < (f.coeff n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < f.coeff n)
    have hsum_lt : ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (ζ ^ i).re <
        ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) := by
      refine Finset.sum_lt_sum hsum_term_le ⟨k * m + 1, hkm1_mem, ?_⟩
      rw [Nat.add_sub_cancel]
      have hre_lt : (ζ ^ (k * m + 1)).re < 1 := by
        by_contra! hge1
        have hpow_eq1 : ζ ^ (k * m + 1) = 1 :=
          unit_complex_eq_one_of_re_eq_one (by rw [norm_pow, hζ_norm, one_pow])
            (le_antisymm (hre_pow_le _) hge1)
        have hre_n1_le := hre_pow_le (n + 1)
        have hre_n1_eq : (ζ ^ (n + 1)).re = 1 := by nlinarith
        have hpow_n1 : ζ ^ (n + 1) = 1 :=
          unit_complex_eq_one_of_re_eq_one (by rw [norm_pow, hζ_norm, one_pow]) hre_n1_eq
        have hζ_sq : ζ ^ 2 = 1 := by
          have hn1_eq : n + 1 = (k * m + 1) + 2 := by rw [hf_deg]
          rw [hn1_eq, pow_add, hpow_eq1, one_mul] at hpow_n1; exact hpow_n1
        have hζ_neg1 : ζ = -1 := by
          have h0 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ_sq
          rcases mul_eq_zero.mp h0 with hsub1 | hadd1
          · exact absurd (sub_eq_zero.mp hsub1) hζ_ne1
          · exact eq_neg_of_add_eq_zero_left hadd1
        have heven_contra : Even m → False := by
          intro hm_even
          have hm1_mem : m + 1 ∈ Finset.Icc 1 n := by
            refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
            rw [hf_deg]
            have hm_le : m ≤ k * m := Nat.le_mul_of_pos_left m hk
            omega
          have hdiff_m1_pos : (0 : ℝ) < ((f.coeff m - f.coeff (m + 1) : ℤ) : ℝ) := by
            have hm_eq : f.coeff m = (p : ℤ) ^ k := by
              have h := hcoeff_block m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) k
                (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
              simpa using h
            have hm1_eq : f.coeff (m + 1) = (p : ℤ) ^ (k - 1) := by
              rcases lt_or_eq_of_le hk with hk_gt1 | rfl
              · have h := hcoeff_block 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) (k - 1)
                  (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                have hk_sub : k - (k - 1) = 1 := by omega
                rw [hk_sub, one_mul] at h; exact h
              · simpa using hckm1
            rw [hm_eq, hm1_eq]
            have hpow_lt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
            have hpow_ltZ : ((p ^ (k - 1) : ℕ) : ℤ) < ((p ^ k : ℕ) : ℤ) := by
              exact_mod_cast hpow_lt
            push_cast at hpow_ltZ
            exact_mod_cast sub_pos.mpr hpow_ltZ
          have hsum_lt_m1 :
              ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) * (ζ ^ i).re <
                ∑ i ∈ Finset.Icc 1 n, ((f.coeff (i - 1) - f.coeff i : ℤ) : ℝ) := by
            refine Finset.sum_lt_sum hsum_term_le ⟨m + 1, hm1_mem, ?_⟩
            rw [Nat.add_sub_cancel, hζ_neg1, (hm_even.add_odd odd_one).neg_one_pow]
            simp only [Complex.neg_re, Complex.one_re]; nlinarith
          nlinarith [ha0_re, hsum_diffs, hsum_lt_m1]
        rcases hkm_parity with hk2 | hm_even
        · by_cases hm_even : Even m
          · exact heven_contra hm_even
          · rw [Nat.not_even_iff_odd] at hm_even
            have hsum_s_odd : ∀ t : ℕ,
                ∑ s ∈ Finset.Icc 1 m, (-1 : ℂ) ^ ((k - t) * m + s) =
                  (-1 : ℂ) ^ (k - t + 1) := by
              intro t
              have hinner : ∑ s ∈ Finset.Icc 1 m, (-1 : ℂ) ^ s = -1 := by
                obtain ⟨u, hmu⟩ := hm_even
                have hgen (w : ℕ) : ∑ s ∈ Finset.Icc 1 (2 * w + 1), (-1 : ℂ) ^ s = -1 := by
                  induction w with
                  | zero => simp
                  | succ w ih =>
                    rw [show 2 * (w + 1) + 1 = (2 * w + 1 + 1) + 1 by ring,
                      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
                    have hodd_w : Odd (2 * w + 1) := ⟨w, rfl⟩
                    have heven_w : Even (2 * w + 1 + 1) := hodd_w.add_odd odd_one
                    have hodd_w2 : Odd ((2 * w + 1 + 1) + 1) := heven_w.add_odd odd_one
                    rw [heven_w.neg_one_pow, hodd_w2.neg_one_pow]; ring
                rw [hmu]; exact hgen u
              calc ∑ s ∈ Finset.Icc 1 m, (-1 : ℂ) ^ ((k - t) * m + s)
                  = ∑ s ∈ Finset.Icc 1 m, (-1 : ℂ) ^ ((k - t) * m) * (-1 : ℂ) ^ s := by
                    refine Finset.sum_congr rfl fun s _ ↦ pow_add _ _ _
                _ = (-1 : ℂ) ^ ((k - t) * m) * ∑ s ∈ Finset.Icc 1 m, (-1 : ℂ) ^ s := by
                    rw [← Finset.mul_sum]
                _ = ((-1 : ℂ) ^ m) ^ (k - t) * (-1 : ℂ) := by
                    rw [mul_comm (k - t) m, pow_mul, hinner]
                _ = (-1 : ℂ) ^ (k - t + 1) := by
                    rw [hm_even.neg_one_pow, ← pow_succ]
            have haeval_neg1 : Polynomial.aeval (-1 : ℂ) f =
                ∑ t ∈ Finset.Icc 1 (k - 1), ((p : ℂ) ^ t) * (-1 : ℂ) ^ (k - t + 1) := by
              dsimp only [f]; simp only [map_add, Polynomial.aeval_C, Polynomial.aeval_X_pow,
                map_sum, Polynomial.aeval_mul]
              have htail : (-1 : ℂ) ^ (k * m + 1) + (-1 : ℂ) ^ (k * m + 2) = 0 := by
                rw [pow_succ (-1 : ℂ) (k * m + 1)]; ring
              have hblocks :
                  (∑ t ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 m,
                    (algebraMap ℤ ℂ) ((p : ℤ) ^ t) * (-1 : ℂ) ^ ((k - t) * m + s)) =
                  ∑ t ∈ Finset.Icc 1 k, ((p : ℂ) ^ t) * (-1 : ℂ) ^ (k - t + 1) := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [← Finset.mul_sum, hsum_s_odd t]; simp
              rw [hblocks, show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm,
                Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
              simp only [Nat.sub_self, zero_add, pow_one, map_pow, map_natCast]
              rw [show k - 1 + 1 = k from Nat.sub_add_cancel hk]
              linear_combination htail
            have hgeom_bound : ∀ d : ℕ, 1 ≤ d →
                ∑ t ∈ Finset.Icc 1 d, (p : ℝ) ^ t < (p : ℝ) ^ (d + 1) := by
              intro d hd
              induction d with
              | zero => omega
              | succ d ih =>
                rcases Nat.eq_zero_or_pos d with rfl | hd_pos
                · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
                  rw [show 1 + 1 = 2 by rfl]
                  nlinarith [show (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) by ring]
                · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1)]
                  have hih := ih hd_pos
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
                  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (d + 1) := by positivity
                  calc (∑ t ∈ Finset.Icc 1 d, (p : ℝ) ^ t) + (p : ℝ) ^ (d + 1)
                      < (p : ℝ) ^ (d + 1) + (p : ℝ) ^ (d + 1) := by linarith
                    _ = (p : ℝ) ^ (d + 1) * 2 := by ring
                    _ ≤ (p : ℝ) ^ (d + 1) * (p : ℝ) :=
                        mul_le_mul_of_nonneg_left hp2 hp_pos.le
                    _ = (p : ℝ) ^ (d + 1 + 1) := (pow_succ _ _).symm
            have hpos_alt : ∀ k' : ℕ, 2 ≤ k' →
                (0 : ℝ) < (∑ t ∈ Finset.Icc 1 (k' - 1),
                  ((p : ℂ) ^ t * (-1 : ℂ) ^ (k' - t + 1))).re := by
              intro k' hk'
              induction k' with
              | zero => omega
              | succ k' ih =>
                rcases lt_or_eq_of_le hk' with hgt2 | heq2
                · have hk'2 : 2 ≤ k' := by omega
                  rw [Nat.add_sub_cancel,
                    show k' = (k' - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ k')).symm,
                    Finset.sum_Icc_succ_top (by omega : 1 ≤ (k' - 1) + 1)]
                  simp only [Complex.add_re, Complex.re_sum]
                  have htop : (((p : ℂ) ^ ((k' - 1) + 1)) *
                      (-1 : ℂ) ^ (((k' - 1) + 1) + 1 - ((k' - 1) + 1) + 1)).re =
                      (p : ℝ) ^ ((k' - 1) + 1) := by
                    have hexp : ((k' - 1) + 1) + 1 - ((k' - 1) + 1) + 1 = 2 := by omega
                    rw [hexp]; simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
                  have hrest_ge :
                      -(∑ i ∈ Finset.Icc 1 (k' - 1), (p : ℝ) ^ i) ≤
                      ∑ i ∈ Finset.Icc 1 (k' - 1),
                        ((p : ℂ) ^ i * (-1 : ℂ) ^ (((k' - 1) + 1) + 1 - i + 1)).re := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_le_sum fun i hi ↦ ?_
                    have hi_le := (Finset.mem_Icc.mp hi).2
                    have hpow_re : ((p : ℂ) ^ i).re = (p : ℝ) ^ i := by
                      simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
                    have hpow_im : ((p : ℂ) ^ i).im = 0 := by
                      simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
                    rw [Complex.mul_re, hpow_re, hpow_im, zero_mul, sub_zero]
                    have hneg_ge : (-1 : ℝ) ≤
                        ((-1 : ℂ) ^ (((k' - 1) + 1) + 1 - i + 1)).re := by
                      have habs : |((-1 : ℂ) ^ (((k' - 1) + 1) + 1 - i + 1)).re| ≤ 1 := by
                        simpa using Complex.abs_re_le_norm
                          ((-1 : ℂ) ^ (((k' - 1) + 1) + 1 - i + 1))
                      exact (abs_le.mp habs).1
                    have hmul := mul_le_mul_of_nonneg_left hneg_ge
                      (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ i)
                    linarith
                  have hg := hgeom_bound (k' - 1) (by omega)
                  rw [Nat.sub_add_cancel (by omega : 1 ≤ k')] at hg htop hrest_ge ⊢
                  linarith
                · injection heq2 with h1
                  subst h1
                  simp [hp.out.pos]
            rw [hζ_neg1] at hζ_root
            have hre0 := congrArg Complex.re hζ_root
            rw [haeval_neg1, Complex.zero_re] at hre0
            linarith [hpos_alt k hk2]
        · exact heven_contra hm_even
      have hdiff_km1_nonneg : (0 : ℝ) ≤ ((f.coeff (k * m) - f.coeff (k * m + 1) : ℤ) : ℝ) :=
        hdiff_km1_pos.le
      nlinarith [hdiff_km1_pos, hre_lt]
    have hterm_n : (f.coeff n : ℝ) * (ζ ^ (n + 1)).re ≤ (f.coeff n : ℝ) :=
      mul_le_of_le_one_right hlead_pos.le (hre_pow_le (n + 1))
    linarith [ha0_re, hsum_diffs, hsum_lt, hterm_n]
  have hroots_gt : ∀ θ : ℂ, Polynomial.aeval θ f = 0 → (1 : ℝ) < ‖θ‖ :=
    fun θ hθ ↦ norm_root_gt_one_of_antitone_pos_coeffs_of_no_cyclotomic f hantitone hlead hnocyc hθ
  refine ⟨?_, hroots_gt⟩
  refine generalized_dumas_irreducible_int_block_divisibility p f hf_monic.isPrimitive 1 k m
    le_rfl (by exact_mod_cast hp.out.not_dvd_one) hm (by omega)
    (by rw [hc0, Int.natAbs_pow, Int.natAbs_natCast, mul_one])
    (fun s hs t ht ↦ ?_)
    (by rw [hckm1]; exact_mod_cast hp.out.not_dvd_one)
    (Or.inr (by simpa using hroots_gt))
  rw [hcoeff_block s hs t ht]
  refine ⟨dvd_rfl, ?_⟩
  rw [← Int.natCast_pow, ← Int.natCast_pow, Int.natCast_dvd]
  exact mt (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (by omega)

/-- **Counterexample to the omitted `2 ≤ k ∨ Even m` parity condition in the block-divisibility
irreducible family.** For `k = 1` and `m = 1`,
`f = p + p * X + X ^ 2 + X ^ 3 = (X + 1) * (X ^ 2 + C (p : ℤ))` is reducible in `ℤ[X]` (and has
root `-1` on the unit circle). -/
theorem block_divisibility_family_reducible_of_k_eq_one_m_eq_one (p : ℕ) :
    let f : ℤ[X] := C ((p : ℤ) ^ 1) +
      (∑ t ∈ Finset.Icc 1 1, ∑ s ∈ Finset.Icc 1 1, C ((p : ℤ) ^ t) * X ^ ((1 - t) * 1 + s)) +
      X ^ (1 * 1 + 1) + X ^ (1 * 1 + 2)
    f = (X + 1) * (X ^ 2 + C (p : ℤ)) ∧ ¬ Irreducible f := by
  intro f
  have hfac : f = (X + 1) * (X ^ 2 + C (p : ℤ)) := by
    dsimp only [f]
    have hIcc : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
    rw [hIcc, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Nat.sub_self, zero_mul, zero_add, pow_one, one_mul]
    ring
  refine ⟨hfac, fun hirr ↦ ?_⟩
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu1
    have hdeg1 : (X + 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    omega
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hdeg2 : (X ^ 2 + C (p : ℤ) : ℤ[X]).natDegree = 2 := Polynomial.natDegree_X_pow_add_C
    omega

end Corollaries

/-! ### 4. Bounded Number of Irreducible Factors and Sharpness (`\label{th:5}`) -/

section Theorem5

/-- **Upper bound on the number of irreducible factors.** Let `f : ℤ[X]` have constant term
`(f.coeff 0).natAbs = ∏ i : Fin r, (p i) ^ (k i)` where `2 ≤ r`, `p` is injective into prime
numbers, and `1 ≤ k i` for every `i : Fin r`. Suppose that for each `i : Fin r` there exists
`1 ≤ j i ≤ f.natDegree` such that:
1. `¬ ((p i : ℤ) ∣ f.coeff (j i))`,
2. `(j i - t) * k i < j i * padicValInt (p i) (f.coeff t)` for every `0 < t < j i` with
   `f.coeff t ≠ 0`, and
3. `Nat.Coprime (k i) (j i)`.
If every complex zero `θ` of `f` satisfies `(1 : ℝ) < ‖θ‖`, then `f` is a product of at most `r`
irreducible polynomials in `ℤ[X]`. -/
theorem irreducible_factors_card_le_of_dumas_primes {r : ℕ} (hr : 2 ≤ r)
    (p : Fin r → ℕ) (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (k : Fin r → ℕ) (hk_pos : ∀ i, 1 ≤ k i)
    (f : ℤ[X]) (ha₀ : (f.coeff 0).natAbs = ∏ i : Fin r, p i ^ k i)
    (j : Fin r → ℕ) (hj1 : ∀ i, 1 ≤ j i)
    (hi : ∀ i, ¬ ((p i : ℤ) ∣ f.coeff (j i)))
    (hii : ∀ i, ∀ t, 0 < t → t < j i → f.coeff t ≠ 0 →
      (j i - t) * k i < j i * padicValInt (p i) (f.coeff t))
    (hiii : ∀ i, Nat.Coprime (k i) (j i))
    (hroots : ∀ θ : ℂ, Polynomial.aeval θ f = 0 → (1 : ℝ) < ‖θ‖) :
    ∃ (l : List ℤ[X]), l.length ≤ r ∧ (∀ g ∈ l, Irreducible g) ∧ f = l.prod := by
  have ha₀_ne : f.coeff 0 ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at ha₀
    have hprod_pos : 0 < ∏ i : Fin r, p i ^ k i :=
      Finset.prod_pos fun i _ ↦ pow_pos (hp_prime i).pos (k i)
    omega
  have hf_ne : f ≠ 0 := fun h0 ↦ ha₀_ne (by simp [h0])
  have hf_prim : f.IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc ↦ ?_
    by_contra hnot_unit
    have hcnat_ne1 : c.natAbs ≠ 1 := fun h1 ↦ hnot_unit (Int.natAbs_eq_iff.mp h1 |>.elim
      (fun h ↦ h ▸ isUnit_one) (fun h ↦ h ▸ isUnit_one.neg))
    obtain ⟨q, hq_prime, hq_dvd_nat⟩ := Nat.exists_prime_and_dvd hcnat_ne1
    have hq_dvd_c : (q : ℤ) ∣ c := Int.natCast_dvd.mpr hq_dvd_nat
    have hq_dvd_0 : (q : ℤ) ∣ f.coeff 0 :=
      dvd_trans hq_dvd_c ((Polynomial.C_dvd_iff_dvd_coeff (r := c) (φ := f)).mp hc 0)
    have hq_dvd_prod : q ∣ ∏ i : Fin r, p i ^ k i := by
      rw [← ha₀]; exact Int.natCast_dvd.mp hq_dvd_0
    obtain ⟨i₀, _, hi₀_dvd⟩ := Prime.exists_mem_finset_dvd hq_prime.prime hq_dvd_prod
    have hq_eq_pi : q = p i₀ :=
      (Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime i₀)).mp (hq_prime.dvd_of_dvd_pow hi₀_dvd)
    have hpi_dvd_ji : (p i₀ : ℤ) ∣ f.coeff (j i₀) := by
      rw [← hq_eq_pi]
      exact dvd_trans hq_dvd_c ((Polynomial.C_dvd_iff_dvd_coeff (r := c) (φ := f)).mp hc (j i₀))
    exact hi i₀ hpi_dvd_ji
  have hf_not_unit : ¬ IsUnit f := by
    intro hu; obtain ⟨u, hu_unit, hu_eq⟩ := Polynomial.isUnit_iff.mp hu
    have hc0 : (f.coeff 0).natAbs = 1 := by
      rw [← hu_eq, Polynomial.coeff_C_zero, Int.natAbs_eq_iff]
      rcases Int.isUnit_iff.mp hu_unit with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr hm1
    have h0 : Fin r := ⟨0, by omega⟩
    have hprod_ge2 : 2 ≤ ∏ i : Fin r, p i ^ k i := by
      calc 2 ≤ p h0 ^ 1 := by rw [pow_one]; exact (hp_prime h0).two_le
        _ ≤ p h0 ^ k h0 := Nat.pow_le_pow_right (hp_prime h0).pos (hk_pos h0)
        _ ≤ ∏ i : Fin r, p i ^ k i :=
          Finset.single_le_prod (fun i _ ↦ Nat.one_le_pow (k i) (p i) (hp_prime i).pos)
            (Finset.mem_univ h0)
    omega
  obtain ⟨factors, hfactors_irr, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors f hf_ne
  have hprim_factors : ∀ g ∈ factors, Irreducible g :=
    fun g hg ↦ (hfactors_irr g hg).irreducible
  obtain ⟨u, hu_mul⟩ := hassoc
  have hfactors_nonempty : factors ≠ 0 := by
    intro hemp; rw [hemp, Multiset.prod_zero, one_mul] at hu_mul
    exact hf_not_unit (hu_mul ▸ u.isUnit)
  obtain ⟨g₀, hg₀_mem⟩ := Multiset.exists_mem_of_ne_zero hfactors_nonempty
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hg₀_mem
  let l : List ℤ[X] := ((u : ℤ[X]) * g₀) :: rest.toList
  have hl_irr : ∀ g ∈ l, Irreducible g := by
    intro g hg; simp only [l, List.mem_cons, Multiset.mem_toList] at hg
    rcases hg with rfl | hmem
    · exact Associated.irreducible ⟨u, mul_comm g₀ _⟩ (hprim_factors g₀ hg₀_mem)
    · exact hprim_factors g (hrest ▸ Multiset.mem_cons_of_mem hmem)
  have hf_eq_prod : f = l.prod := by
    dsimp only [l]
    rw [List.prod_cons, Multiset.prod_toList, mul_comm (u : ℤ[X]) g₀,
      mul_right_comm g₀ (u : ℤ[X]) rest.prod, ← Multiset.prod_cons, ← hrest, hu_mul]
  refine ⟨l, ?_, hl_irr, hf_eq_prod⟩
  by_contra! hgt_r
  have hprod_coeff0 : (∏ t : Fin l.length, l[t].coeff 0) = f.coeff 0 := by
    have h1 : (l.map (fun g : ℤ[X] ↦ g.coeff 0)).prod = f.coeff 0 := by
      rw [hf_eq_prod]; induction l with
      | nil => simp
      | cons hd tl ih => simp [Polynomial.mul_coeff_zero, ih]
    rw [← h1, list_prod_map_fin]
  have hgt_one_each : ∀ t : Fin l.length, 1 < (l[t].coeff 0).natAbs := by
    intro t
    have hgt_irr : Irreducible l[t] := hl_irr l[t] (List.getElem_mem t.2)
    have hgt_dvd : l[t] ∣ f := by
      rw [hf_eq_prod]; exact List.dvd_prod (List.getElem_mem t.2)
    have hgt_ne : l[t] ≠ 0 := hgt_irr.ne_zero
    have hgt_prim : l[t].IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
      fun c hc ↦ Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim c (dvd_trans hc hgt_dvd)
    have hgt_deg : 1 ≤ l[t].natDegree := by
      by_contra! h0; have hdeg0 : l[t].natDegree = 0 := by omega
      apply hgt_irr.not_isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hgt_prim ⊢
      exact Polynomial.isUnit_C.mpr
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hgt_prim (l[t].coeff 0) dvd_rfl)
    have hprod := prod_roots_norm_eq_natAbs_coeff_zero l[t]
    have hroots_card : (l[t].map (algebraMap ℤ ℂ)).roots.card = l[t].natDegree := by
      rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)]
      refine le_antisymm Polynomial.natDegree_map_le ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map]
      exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hgt_ne)
    have hgt_roots : ∀ r_val ∈ (l[t].map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖),
        (1 : ℝ) < r_val := by
      intro r_val hr_val
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr_val
      have hz0 : Polynomial.aeval z l[t] = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        exact Polynomial.isRoot_of_mem_roots hz
      obtain ⟨q, hq⟩ := hgt_dvd
      exact hroots z (by rw [hq, map_mul, hz0, zero_mul])
    have hprod_gt : (1 : ℝ) <
        ((l[t].map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖)).prod := by
      have hpos_card : 0 < ((l[t].map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ ‖z‖)).card := by
        rw [Multiset.card_map, hroots_card]; omega
      obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hpos_card
      obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hr₀
      rw [hS, Multiset.prod_cons]
      have hr₀_gt : (1 : ℝ) < r₀ := hgt_roots r₀ hr₀
      have hS_ge : (1 : ℝ) ≤ S.prod := Multiset.one_le_prod fun x hx ↦
        le_of_lt (hgt_roots x (hS ▸ Multiset.mem_cons_of_mem hx))
      nlinarith
    have hlc_ge : (1 : ℝ) ≤ (l[t].leadingCoeff.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hgt_ne)
    have hcontr : (1 : ℝ) < (l[t].coeff 0).natAbs := by rw [← hprod]; nlinarith
    exact_mod_cast hcontr
  have hex_prime : ∀ t : Fin l.length, ∃ i : Fin r, (p i : ℤ) ∣ l[t].coeff 0 := by
    intro t
    obtain ⟨q, hq_prime, hq_dvd_nat⟩ := Nat.exists_prime_and_dvd (hgt_one_each t).ne'
    have hq_dvd_t : (q : ℤ) ∣ l[t].coeff 0 := Int.natCast_dvd.mpr hq_dvd_nat
    have hq_dvd_0 : (q : ℤ) ∣ f.coeff 0 := by
      rw [← hprod_coeff0]
      exact dvd_trans hq_dvd_t (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
    have hq_dvd_prod : q ∣ ∏ i : Fin r, p i ^ k i := by
      rw [← ha₀]; exact Int.natCast_dvd.mp hq_dvd_0
    obtain ⟨i₀, _, hi₀_dvd⟩ := Prime.exists_mem_finset_dvd hq_prime.prime hq_dvd_prod
    have hq_eq : q = p i₀ :=
      (Nat.prime_dvd_prime_iff_eq hq_prime (hp_prime i₀)).mp (hq_prime.dvd_of_dvd_pow hi₀_dvd)
    exact ⟨i₀, hq_eq ▸ hq_dvd_t⟩
  choose idx_map hidx_dvd using hex_prime
  obtain ⟨t₁, _, t₂, _, ht_ne, hsame⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ (α := Fin l.length)) (t := Finset.univ (α := Fin r))
    (f := idx_map) (by simp [hgt_r]) (fun t _ ↦ Finset.mem_univ _)
  set i₀ : Fin r := idx_map t₁
  have hpi₀_dvd₁ : (p i₀ : ℤ) ∣ l[t₁].coeff 0 := hidx_dvd t₁
  have hpi₀_dvd₂ : (p i₀ : ℤ) ∣ l[t₂].coeff 0 := hsame ▸ hidx_dvd t₂
  let A : Finset (Fin l.length) := {t₁}
  let B : Finset (Fin l.length) := Finset.univ \ A
  let f₁ : ℤ[X] := ∏ t ∈ A, l[t]
  let f₂ : ℤ[X] := ∏ t ∈ B, l[t]
  have hf_split : f = f₁ * f₂ := by
    have hprod_fin : (∏ t : Fin l.length, l[t]) = f := by
      have h1 : (∏ t : Fin l.length, l[t]) = (l.map (fun x : ℤ[X] ↦ x)).prod :=
        (list_prod_map_fin l (fun x ↦ x)).symm
      rw [List.map_id'] at h1
      rw [h1, hf_eq_prod]
    rw [← hprod_fin]; dsimp only [f₁, f₂, B]
    rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  have hf₁0 : f₁.coeff 0 = l[t₁].coeff 0 := by simp [f₁, A]
  have hf₂0 : f₂.coeff 0 = ∏ t ∈ B, l[t].coeff 0 := by
    have hprod_coeff (S : Finset (Fin l.length)) :
        (∏ t ∈ S, l[t]).coeff 0 = ∏ t ∈ S, l[t].coeff 0 := by
      induction S using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih, Finset.prod_insert ha]
    exact hprod_coeff B
  have hdvd_f₁0 : (p i₀ : ℤ) ∣ f₁.coeff 0 := by rw [hf₁0]; exact hpi₀_dvd₁
  have hdvd_f₂0 : (p i₀ : ℤ) ∣ f₂.coeff 0 := by
    rw [hf₂0]; refine dvd_trans hpi₀_dvd₂ (Finset.dvd_prod_of_mem _ ?_)
    simp [B, A, ht_ne.symm]
  have hfact_pi₀ : Fact (p i₀).Prime := ⟨hp_prime i₀⟩
  have hval_a₀ : padicValInt (p i₀) (f.coeff 0) = k i₀ := by
    have hdvd_k : (p i₀ : ℤ) ^ k i₀ ∣ f.coeff 0 := by
      have hdvd_nat : p i₀ ^ k i₀ ∣ (f.coeff 0).natAbs :=
        ha₀ ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
      exact_mod_cast Int.natCast_dvd.mpr hdvd_nat
    have hnot_dvd_k1 : ¬ ((p i₀ : ℤ) ^ (k i₀ + 1) ∣ f.coeff 0) := by
      intro hdvd_z
      have hdvd_mul : p i₀ ^ (k i₀ + 1) ∣ p i₀ ^ k i₀ * ∏ j ∈ Finset.univ.erase i₀, p j ^ k j := by
        rw [Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ k i) (Finset.mem_univ i₀), ← ha₀]
        exact Int.natCast_dvd.mp (by exact_mod_cast hdvd_z)
      have hcop : Nat.Coprime (p i₀) (∏ j ∈ Finset.univ.erase i₀, p j ^ k j) := by
        refine Nat.Coprime.prod_right fun j hj ↦ Nat.Coprime.pow_right _ ?_
        have hne_ij : p i₀ ≠ p j := fun heq ↦
          (Finset.mem_erase.mp hj).1 (hp_inj heq).symm
        exact (Nat.coprime_primes (hp_prime i₀) (hp_prime j)).mpr hne_ij
      have hdvd_pow : p i₀ ^ (k i₀ + 1) ∣ p i₀ ^ k i₀ :=
        (hcop.pow_left (k i₀ + 1)).dvd_of_dvd_mul_right hdvd_mul
      exact mt (Nat.pow_dvd_pow_iff_le_right (hp_prime i₀).one_lt).mp (by omega) hdvd_pow
    have hge := ((padicValInt_dvd_iff (p := p i₀) (k i₀) (f.coeff 0)).mp hdvd_k).resolve_left ha₀_ne
    have hlt : ¬ (k i₀ + 1 ≤ padicValInt (p i₀) (f.coeff 0)) := fun h1 ↦
      hnot_dvd_k1 ((padicValInt_dvd_iff (p := p i₀) (k i₀ + 1) (f.coeff 0)).mpr (Or.inr h1))
    omega
  have hdich := dumas_constant_term_valuation_zero_int (p i₀) f (j i₀) (hj1 i₀) (hi i₀)
    (fun t ht_pos ht_lt hft_ne ↦ by rw [hval_a₀]; exact hii i₀ t ht_pos ht_lt hft_ne)
    (by rw [hval_a₀]; exact hiii i₀) hf_split
  have hf₁0_ne : f₁.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀_ne (by rw [hf_split, Polynomial.mul_coeff_zero, h0, zero_mul])
  have hf₂0_ne : f₂.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀_ne (by rw [hf_split, Polynomial.mul_coeff_zero, h0, mul_zero])
  have hsum_val : padicValInt (p i₀) (f.coeff 0) =
      padicValInt (p i₀) (f₁.coeff 0) + padicValInt (p i₀) (f₂.coeff 0) := by
    rw [hf_split, Polynomial.mul_coeff_zero]; exact padicValInt.mul hf₁0_ne hf₂0_ne
  have hpos1 : 1 ≤ padicValInt (p i₀) (f₁.coeff 0) :=
    ((padicValInt_dvd_iff (p := p i₀) 1 (f₁.coeff 0)).mp (by simpa using hdvd_f₁0)).resolve_left
      hf₁0_ne
  have hpos2 : 1 ≤ padicValInt (p i₀) (f₂.coeff 0) :=
    ((padicValInt_dvd_iff (p := p i₀) 1 (f₂.coeff 0)).mp (by simpa using hdvd_f₂0)).resolve_left
      hf₂0_ne
  omega

/-- **Sharpness of the irreducible-factor upper bound.** For `2 ≤ r`, distinct primes
`p : Fin r → ℕ`, and exponents `k : Fin r → ℕ` with `1 ≤ k i`, the monic polynomial
`f = ∏ i : Fin r, (X + C ((p i : ℤ) ^ k i))` satisfies all hypotheses of
`irreducible_factors_card_le_of_dumas_primes` with `j i = 1` and factors into `r` irreducible
polynomials in `ℤ[X]`. -/
theorem sharpness_irreducible_factors_card_le {r : ℕ} (hr : 2 ≤ r)
    (p : Fin r → ℕ) (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (k : Fin r → ℕ) (hk_pos : ∀ i, 1 ≤ k i) :
    let f : ℤ[X] := ∏ i : Fin r, (X + C ((p i : ℤ) ^ k i))
    (f.coeff 0).natAbs = ∏ i : Fin r, p i ^ k i ∧
      (∀ i, 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ f.natDegree ∧
        ¬ ((p i : ℤ) ∣ f.coeff 1) ∧ Nat.Coprime (k i) 1) ∧
      (∀ θ : ℂ, Polynomial.aeval θ f = 0 → (1 : ℝ) < ‖θ‖) ∧
      ∃ (l : List ℤ[X]), l.length = r ∧ (∀ g ∈ l, Irreducible g) ∧ f = l.prod := by
  intro f
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦
    Polynomial.monic_X_add_C _
  have hf_deg : f.natDegree = r := by
    dsimp only [f]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C _]
    have hdeg_x (x : Fin r) : (X + C ((p x : ℤ) ^ k x)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    simp only [hdeg_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hc0 : f.coeff 0 = ∏ i : Fin r, (p i : ℤ) ^ k i := by
    have h0 (S : Finset (Fin r)) :
        (∏ i ∈ S, (X + C ((p i : ℤ) ^ k i))).coeff 0 = ∏ i ∈ S, (p i : ℤ) ^ k i := by
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih, Polynomial.coeff_add,
          Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add, Finset.prod_insert ha]
    exact h0 Finset.univ
  have hc0_abs : (f.coeff 0).natAbs = ∏ i : Fin r, p i ^ k i := by
    rw [hc0]; induction Finset.univ (α := Fin r) using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, ih,
        Finset.prod_insert ha]
  have hc1 : f.coeff 1 =
      ∑ i : Fin r, ∏ u ∈ Finset.univ.erase i, (p u : ℤ) ^ k u := by
    have hc0_S (S : Finset (Fin r)) :
        (∏ u ∈ S, (X + C ((p u : ℤ) ^ k u))).coeff 0 = ∏ u ∈ S, (p u : ℤ) ^ k u := by
      induction S using Finset.induction with
      | empty => simp
      | @insert b T hb ihT =>
        rw [Finset.prod_insert hb, Polynomial.mul_coeff_zero, ihT, Polynomial.coeff_add,
          Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add, Finset.prod_insert hb]
    have hcoeff1_prod (S : Finset (Fin r)) :
        (∏ i ∈ S, (X + C ((p i : ℤ) ^ k i))).coeff 1 =
          ∑ i ∈ S, ∏ u ∈ S.erase i, (p u : ℤ) ^ k u := by
      induction S using Finset.induction with
      | empty => simp [Polynomial.coeff_one]
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, hc0_S, ih, Finset.sum_insert ha, Finset.erase_insert ha,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
        have ha_er : a ∉ S.erase b := by simp [ha]
        rw [Finset.erase_insert_of_ne hba.symm]
        exact (Finset.prod_insert (f := fun u : Fin r ↦ (p u : ℤ) ^ k u) ha_er).symm
    exact hcoeff1_prod Finset.univ
  refine ⟨hc0_abs, fun i ↦ ⟨le_rfl, by rw [hf_deg]; omega, ?_, Nat.coprime_one_right _⟩,
    fun θ hθ ↦ ?_, ?_⟩
  · rw [hc1]; intro hdvd
    rw [← Finset.add_sum_erase Finset.univ
      (fun x : Fin r ↦ ∏ u ∈ Finset.univ.erase x, (p u : ℤ) ^ k u) (Finset.mem_univ i)] at hdvd
    have hdvd_rest : (p i : ℤ) ∣
        ∑ j ∈ Finset.univ.erase i, ∏ u ∈ Finset.univ.erase j, (p u : ℤ) ^ k u := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hdvd_self : (p i : ℤ) ∣ (p i : ℤ) ^ k i :=
        dvd_pow_self _ (Nat.ne_of_gt (hk_pos i))
      have hi_mem_er : i ∈ Finset.univ.erase j :=
        Finset.mem_erase_of_ne_of_mem hji.symm (Finset.mem_univ i)
      exact dvd_trans hdvd_self
        (Finset.dvd_prod_of_mem (fun u : Fin r ↦ (p u : ℤ) ^ k u) hi_mem_er)
    have hdvd_i : (p i : ℤ) ∣ ∏ u ∈ Finset.univ.erase i, (p u : ℤ) ^ k u :=
      (dvd_add_left hdvd_rest).mp hdvd
    obtain ⟨j₀, hj₀_mem, hj₀_dvd⟩ := Prime.exists_mem_finset_dvd
      (Nat.prime_iff_prime_int.mp (hp_prime i)) hdvd_i
    have hp_eq : p i = p j₀ :=
      (Nat.prime_dvd_prime_iff_eq (hp_prime i) (hp_prime j₀)).mp
        ((hp_prime i).dvd_of_dvd_pow (Int.natCast_dvd.mp hj₀_dvd))
    exact (Finset.mem_erase.mp hj₀_mem).1 (hp_inj hp_eq).symm
  · dsimp only [f] at hθ
    rw [map_prod, Finset.prod_eq_zero_iff] at hθ
    obtain ⟨i, _, hi0⟩ := hθ
    simp only [map_add, Polynomial.aeval_X, map_pow, map_natCast] at hi0
    have hθ_eq : θ = -((p i : ℂ) ^ k i) := eq_neg_of_add_eq_zero_left hi0
    rw [hθ_eq, norm_neg, norm_pow, Complex.norm_natCast]
    calc (1 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp_prime i).one_lt
      _ = (p i : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p i : ℝ) ^ k i := pow_le_pow_right₀ (by exact_mod_cast (hp_prime i).one_lt.le) (hk_pos i)
  · refine ⟨List.ofFn (fun i : Fin r ↦ X + C ((p i : ℤ) ^ k i)), by simp, ?_, ?_⟩
    · intro g hg; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact (Polynomial.monic_X_add_C _).irreducible_of_degree_eq_one (Polynomial.degree_X_add_C _)
    · dsimp only [f]; rw [Fin.prod_univ_def, List.ofFn_eq_map]

end Theorem5

end Papers.arxiv_2505_08549
