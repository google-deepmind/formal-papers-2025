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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2510_20232.SquarefreeAP

import PaperLib.NumberTheory.Polynomial.ModularRoots.SchmidtStewart
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Local Obstruction Classes, Frobenius Fixed Points, and Irreducibility Density

Formalizes the local obstruction lemmas of Section 3 under standard Lean axioms:

1. **Refining by a new $p^2$-coordinate**: uniform $O_{q,p}(X^{1/2})$ counts and densities for
   squarefree integers satisfying $m \equiv a \pmod q$ and $m \equiv b \pmod{p^2}$ with
   $b \ne 0$ and $p \nmid q$.
2. **Frobenius fixed points modulo $p^2$ and $p^k$**: `frobeniusFixedZMod`, `badLocalSet`,
   exact cardinality $p$ (`card_frobeniusFixedZMod`), $p - 1$ Teichmüller unit lifts
   (`card_erase_zero_frobeniusFixedZMod`, `isUnit_of_mem_erase_zero_frobeniusFixedZMod`,
   `mem_erase_zero_frobeniusFixedZMod_iff_pow_sub_one_eq_one`), and unique Hensel lifting modulo
   $p^k$ for $k \ge 1$ (`existsUnique_lift_frobenius_prime_pow`).
3. **One-prime local densities**: quantitative $O_p(X^{1/2})$ asymptotics, absolute densities, and
   relative densities $1/(p+1)$ and $p/(p+1)$ inside `squarefreeIntSet`.
4. **Density one of irreducible pure polynomials**: Eisenstein irreducibility of $X^n - m$ and
   squarefull counting bound showing `twoSidedCount (pureIrredSet n)ᶜ X = O(X^{1/2})`.

## Source correspondence

From `revised_IJNT_2.tex`, Section `\label{sec:density}`:
- `\label{lem:sf-new-p2}`: `oneSidedCount_squarefree_modEq_zmod_sq_sub_isBigO`,
  `twoSidedCount_squarefree_modEq_zmod_sq_sub_isBigO`,
  `hasTwoSidedDensity_squarefree_modEq_zmod_sq`, `hasOneSidedDensity_squarefree_modEq_zmod_sq`
- `\label{lem:fixedpoints}`: `frobeniusFixedZMod`, `existsUnique_lift_frobenius_prime_pow`,
  `card_frobeniusFixedZMod`, `card_erase_zero_frobeniusFixedZMod`,
  `isUnit_of_mem_erase_zero_frobeniusFixedZMod`,
  `mem_erase_zero_frobeniusFixedZMod_iff_pow_sub_one_eq_one`
- `\label{prop:local-density}`: `badLocalSet`, `squarefreeIntSet`,
  `hasTwoSidedDensity_squarefreeIntSet_inter_badLocalSet`,
  `hasTwoSidedDensity_squarefreeIntSet_sdiff_badLocalSet`,
  `hasRelTwoSidedDensity_squarefreeIntSet_inter_badLocalSet`,
  `hasRelTwoSidedDensity_squarefreeIntSet_sdiff_badLocalSet`
- `\label{lem:irr-density}`: `pureIrredSet`, `twoSidedCount_compl_pureIrredSet_isBigO`,
  `hasTwoSidedDensity_pureIrredSet`, `hasOneSidedDensity_pureIrredSet`
-/

@[expose] public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter
open scoped Topology symmDiff

/-! ### Refining by a New `p ^ 2`-Coordinate (`lem:sf-new-p2`) -/

section NewPrimeSquareCoord

private lemma isUnit_intCast_zmod_of_gcd_eq_one {q : ℕ} {a : ℤ} (hgcd : Int.gcd a q = 1) :
    IsUnit (a : ZMod q) := by
  obtain ⟨u, _, huv⟩ := Int.isCoprime_iff_nat_coprime.mpr hgcd
  refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod q), ?_⟩
  have huv' := congrArg (Int.cast : ℤ → ZMod q) huv
  push_cast at huv'; rwa [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at huv'

private lemma natAbs_coprime_of_isUnit_intCast {m : ℕ} {a : ℤ}
    (hu : IsUnit (a : ZMod m)) : a.natAbs.Coprime m := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases Int.natAbs_eq a with hpos | hneg
  · rwa [← Int.cast_natCast, ← hpos]
  · have hneg' : (a.natAbs : ZMod m) = -(a : ZMod m) := by
      rw [← Int.cast_natCast, ← neg_eq_iff_eq_neg.mpr hneg, Int.cast_neg]
    rw [hneg']; exact hu.neg

/-- Quantitative $O_{q,p}(X^{1/2})$ one-sided count asymptotic for squarefree integers satisfying
`m ≡ a [ZMOD q]` and `(m : ZMod (p ^ 2)) = b` (`b ≠ 0`, `p ∤ q`). -/
theorem oneSidedCount_squarefree_modEq_zmod_sq_sub_isBigO {q p : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) (hp : p.Prime) (hpq : ¬ p ∣ q) {b : ZMod (p ^ 2)}
    (hb : b ≠ 0) :
    (fun X : ℝ ↦
        (oneSidedCount {m : ℤ | m ≡ a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m} X : ℝ) -
          ((1 / ((p : ℝ) ^ 2 - 1)) * sfDensityCoeff q) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have h1p2 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1q : NeZero q := ⟨by omega⟩; have h1p : NeZero p := ⟨hp.ne_zero⟩
  by_cases hpb : p ∣ b.val
  · obtain ⟨b₁, hb₁_eq⟩ := hpb
    have hb_pos : 0 < b.val := ZMod.val_pos.mpr hb
    have hb₁_lt : b₁ < p :=
      Nat.lt_of_mul_lt_mul_left (by rw [← hb₁_eq, ← sq]; exact ZMod.val_lt b)
    have hb₁_pos : 0 < b₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb₁_eq; omega
    have hb₁_nd : ¬ p ∣ b₁ := Nat.not_dvd_of_pos_of_lt hb₁_pos hb₁_lt
    have hp_cop_q : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpq
    have hp_unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hp_cop_q
    let a₁ : ZMod q := hp_unit.unit⁻¹.1 * (a : ZMod q)
    obtain ⟨a'', ha''_q, ha''_p, ha''_iff⟩ :=
      exists_crt_int hq hp.pos hp_cop_q.symm a₁ (b₁ : ZMod p)
    have hgcd'' : Int.gcd a'' (q * p) = 1 := by
      change a''.natAbs.gcd (q * p) = 1
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_right]
      exact ⟨natAbs_coprime_of_isUnit_intCast
          (ha''_q.symm ▸ hp_unit.unit⁻¹.isUnit.mul (isUnit_intCast_zmod_of_gcd_eq_one hgcd)),
        natAbs_coprime_of_isUnit_intCast (ha''_p.symm ▸ (ZMod.isUnit_iff_coprime b₁ p).mpr
          (hp.coprime_iff_not_dvd.mpr hb₁_nd).symm)⟩
    let E : Set ℤ := {m : ℤ | m ≡ a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m}
    let F : Set ℤ := {u : ℤ | u ≡ a'' [ZMOD (q * p)] ∧ Squarefree u}
    have hb_eq : b = ((p * b₁ : ℕ) : ZMod (p ^ 2)) := by rw [← hb₁_eq, ZMod.natCast_zmod_val]
    have hp_dvd : ∀ m : ℤ, (m : ZMod (p ^ 2)) = b → (p : ℤ) ∣ m := fun m hm ↦ by
      rw [hb_eq, ← Int.cast_natCast (p * b₁), ZMod.intCast_eq_intCast_iff] at hm
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm.symm
      exact ⟨(p : ℤ) * t + (b₁ : ℤ), by push_cast at ht; linarith⟩
    have hequiv_set : ∀ X : ℝ, oneSidedCount E X = oneSidedCount F (X / (p : ℝ)) := fun X ↦ by
      rw [oneSidedCount_def, oneSidedCount_def]
      refine Set.ncard_congr (fun m _ ↦ m / (p : ℤ)) (fun m hm ↦ ?_)
        (fun m₁ m₂ hm₁ hm₂ h ↦ ?_) (fun u hu ↦ ?_)
      · rcases hm with ⟨⟨hm_q, hm_p2, hm_sqf⟩, hm1, hmX⟩
        obtain ⟨u, rfl⟩ := hp_dvd m hm_p2
        have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        rw [Int.mul_ediv_cancel_left _ hpZ]
        have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hu_q : (u : ZMod q) = a₁ := by
          have hmq := (ZMod.intCast_eq_intCast_iff ((p : ℤ) * u) a q).mpr hm_q
          rw [Int.cast_mul, Int.cast_natCast] at hmq
          calc (u : ZMod q) = (hp_unit.unit⁻¹ * hp_unit.unit : (ZMod q)ˣ).1 * (u : ZMod q) := by
                simp
            _ = hp_unit.unit⁻¹.1 * ((p : ZMod q) * (u : ZMod q)) := by
                rw [Units.val_mul, hp_unit.unit_spec, mul_assoc]
            _ = a₁ := by rw [hmq]
        have hu_p : (u : ZMod p) = (b₁ : ZMod p) := by
          rw [hb_eq, ← Int.cast_natCast (p * b₁), ZMod.intCast_eq_intCast_iff] at hm_p2
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm_p2.symm
          have hdiff : (p : ℤ) * (u - (b₁ : ℤ)) = (p : ℤ) ^ 2 * t := by push_cast at ht; linarith
          have hdvd_p : (p : ℤ) ∣ u - (b₁ : ℤ) :=
            ⟨t, mul_left_cancel₀ hpZ (by linear_combination hdiff)⟩
          rw [← Int.cast_natCast b₁, ZMod.intCast_eq_intCast_iff]
          exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd_p)
        have hu_qp : u ≡ a'' [ZMOD (q * p)] :=
          (ZMod.intCast_eq_intCast_iff u a'' (q * p)).mp ((ha''_iff u).mp ⟨hu_q, hu_p⟩)
        have huX : (u : ℝ) ≤ X / (p : ℝ) := by
          rw [le_div_iff₀ hp_posR]
          have : (((p : ℤ) * u : ℤ) : ℝ) = (u : ℝ) * (p : ℝ) := by push_cast; ring
          linarith
        exact ⟨⟨hu_qp, hm_sqf.of_mul_right⟩, by nlinarith, huX⟩
      · obtain ⟨u₁, rfl⟩ := hp_dvd m₁ hm₁.1.2.1; obtain ⟨u₂, rfl⟩ := hp_dvd m₂ hm₂.1.2.1
        have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        rw [Int.mul_ediv_cancel_left _ hpZ, Int.mul_ediv_cancel_left _ hpZ] at h; rw [h]
      · rcases hu with ⟨⟨hu_qp, hu_sqf⟩, hu1, huX⟩
        have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        obtain ⟨hu_q, hu_p⟩ := (ha''_iff u).mpr
          ((ZMod.intCast_eq_intCast_iff u a'' (q * p)).mpr hu_qp)
        have hm_q : (p : ℤ) * u ≡ a [ZMOD q] := by
          rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, hu_q]
          calc (p : ZMod q) * (hp_unit.unit⁻¹.1 * (a : ZMod q))
              = (hp_unit.unit * hp_unit.unit⁻¹ : (ZMod q)ˣ).1 * (a : ZMod q) := by
                rw [Units.val_mul, hp_unit.unit_spec, mul_assoc]
            _ = (a : ZMod q) := by simp
        have hm_p2 : (((p : ℤ) * u : ℤ) : ZMod (p ^ 2)) = b := by
          rw [hb_eq, ← Int.cast_natCast (p * b₁), ZMod.intCast_eq_intCast_iff]
          obtain ⟨t, ht⟩ : (p : ℤ) ∣ (b₁ : ℤ) - u := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hu_p, sub_self]
          exact Int.modEq_iff_dvd.mpr ⟨t, by
            rw [Nat.cast_mul, Nat.cast_pow]; linear_combination (p : ℤ) * ht⟩
        have hm_sqf : Squarefree ((p : ℤ) * u) := by
          rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
          refine (Nat.squarefree_mul ?_).mpr ⟨hp.squarefree, Int.squarefree_natAbs.mpr hu_sqf⟩
          refine hp.coprime_iff_not_dvd.mpr fun hpu ↦ hb₁_nd ?_
          exact Int.natCast_dvd_natCast.mp <| by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, ← hu_p,
              ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.natCast_dvd.mpr hpu
        have hmX : (((p : ℤ) * u : ℤ) : ℝ) ≤ X := by
          have : (((p : ℤ) * u : ℤ) : ℝ) = (u : ℝ) * (p : ℝ) := by push_cast; ring
          rw [this]; exact (le_div_iff₀ hp_posR).mp huX
        exact ⟨(p : ℤ) * u, ⟨⟨hm_q, hm_p2, hm_sqf⟩, by nlinarith, hmX⟩,
          Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)⟩
    have hcomp := (oneSidedCount_squarefree_modEq_sub_isBigO (Nat.mul_pos hq hp.pos)
      hgcd'').comp_tendsto
      (Tendsto.atTop_div_const (by exact_mod_cast hp.pos : (0 : ℝ) < (p : ℝ)) tendsto_id)
    have hpow_le : (fun X : ℝ ↦ (X / (p : ℝ)) ^ (1 / 2 : ℝ)) =O[atTop]
        fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
      refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (Real.rpow_nonneg hX _), one_mul]
      exact Real.rpow_le_rpow (by positivity) (div_le_self hX (by exact_mod_cast hp.one_le))
        (by norm_num)
    refine (hcomp.trans hpow_le).congr' ?_ EventuallyEq.rfl
    filter_upwards with X; dsimp only [Function.comp_apply]
    change (oneSidedCount F (X / (p : ℝ)) : ℝ) - sfDensityCoeff (q * p) * (X / (p : ℝ)) =
      (oneSidedCount E X : ℝ) - 1 / ((p : ℝ) ^ 2 - 1) * sfDensityCoeff q * X
    rw [← hequiv_set X, sfDensityCoeff_mul_prime hq hp hpq]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp2_sub : (p : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      nlinarith
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; field_simp [hp_ne, hp2_sub]
  · have hcop_qp2 : Nat.Coprime q (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpq).symm.pow_right 2
    obtain ⟨a', ha'_q, ha'_p2, ha'_iff⟩ :=
      exists_crt_int hq (Nat.succ_le_of_lt (pow_pos hp.pos 2)) hcop_qp2 (a : ZMod q) b
    have hgcd' : Int.gcd a' (q * p ^ 2) = 1 := by
      change a'.natAbs.gcd (q * p ^ 2) = 1
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_right]
      exact ⟨natAbs_coprime_of_isUnit_intCast (ha'_q.symm ▸ isUnit_intCast_zmod_of_gcd_eq_one hgcd),
        natAbs_coprime_of_isUnit_intCast (ha'_p2.symm ▸ by
          rw [← ZMod.natCast_zmod_val b, ZMod.isUnit_natCast_iff_not_dvd_pow hp two_pos]
          exact hpb)⟩
    have hset : {m : ℤ | m ≡ a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m} =
        {m : ℤ | m ≡ a' [ZMOD (q * p ^ 2)] ∧ Squarefree m} := by
      ext m; simp only [Set.mem_ofPred_eq]
      rw [← Int.natCast_pow, ← Int.natCast_mul, ← ZMod.intCast_eq_intCast_iff m a q,
        ← ZMod.intCast_eq_intCast_iff m a' (q * p ^ 2)]
      exact ⟨fun ⟨hmq, hmp2, hsq⟩ ↦ ⟨(ha'_iff m).mp ⟨hmq, hmp2⟩, hsq⟩,
        fun ⟨hmqp2, hsq⟩ ↦ let h := (ha'_iff m).mpr hmqp2; ⟨h.1, h.2, hsq⟩⟩
    rw [hset, ← sfDensityCoeff_mul_prime_sq hq hp hpq]
    exact oneSidedCount_squarefree_modEq_sub_isBigO (Nat.mul_pos hq (pow_pos hp.pos 2)) hgcd'

/-- Quantitative $O_{q,p}(X^{1/2})$ two-sided count asymptotic for squarefree integers satisfying
`m ≡ a [ZMOD q]` and `(m : ZMod (p ^ 2)) = b` (`b ≠ 0`, `p ∤ q`). -/
theorem twoSidedCount_squarefree_modEq_zmod_sq_sub_isBigO {q p : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) (hp : p.Prime) (hpq : ¬ p ∣ q) {b : ZMod (p ^ 2)}
    (hb : b ≠ 0) :
    (fun X : ℝ ↦
        (twoSidedCount {m : ℤ | m ≡ a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m} X : ℝ) -
          2 * ((1 / ((p : ℝ) ^ 2 - 1)) * sfDensityCoeff q) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hneg_gcd : Int.gcd (-a) q = 1 := by simpa using hgcd
  have hpos := oneSidedCount_squarefree_modEq_zmod_sq_sub_isBigO hq hgcd hp hpq hb
  have hneg := oneSidedCount_squarefree_modEq_zmod_sq_sub_isBigO hq hneg_gcd hp hpq
    (neg_ne_zero.mpr hb)
  have hset_neg :
      {m : ℤ | -m ∈ {k : ℤ | k ≡ a [ZMOD q] ∧ (k : ZMod (p ^ 2)) = b ∧ Squarefree k}} =
        {m : ℤ | m ≡ -a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = -b ∧ Squarefree m} := by
    ext m; simp only [Set.mem_ofPred_eq, Int.cast_neg, ← Int.squarefree_natAbs, Int.natAbs_neg]
    exact ⟨fun ⟨hmq, hmp, hsq⟩ ↦ ⟨by simpa using hmq.neg,
        by rw [neg_eq_iff_eq_neg] at hmp; exact hmp, hsq⟩,
      fun ⟨hmq, hmp, hsq⟩ ↦ ⟨by simpa using hmq.neg, by rw [hmp, neg_neg], hsq⟩⟩
  refine (hpos.add hneg).congr' ?_ EventuallyEq.rfl
  filter_upwards with X; rw [twoSidedCount_eq_oneSidedCount_add, hset_neg, Nat.cast_add]; ring

/-- Two-sided natural density for squarefree integers in `m ≡ a [ZMOD q]` and
`(m : ZMod (p ^ 2)) = b` (`b ≠ 0`, `p ∤ q`). -/
theorem hasTwoSidedDensity_squarefree_modEq_zmod_sq {q p : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) (hp : p.Prime) (hpq : ¬ p ∣ q) {b : ZMod (p ^ 2)}
    (hb : b ≠ 0) :
    HasTwoSidedDensity {m : ℤ | m ≡ a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m}
      ((1 / ((p : ℝ) ^ 2 - 1)) * sfDensityCoeff q) :=
  hasTwoSidedDensity_of_isBigO_rpow_half
    (twoSidedCount_squarefree_modEq_zmod_sq_sub_isBigO hq hgcd hp hpq hb)

/-- One-sided natural density for squarefree integers in `m ≡ a [ZMOD q]` and
`(m : ZMod (p ^ 2)) = b` (`b ≠ 0`, `p ∤ q`). -/
theorem hasOneSidedDensity_squarefree_modEq_zmod_sq {q p : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) (hp : p.Prime) (hpq : ¬ p ∣ q) {b : ZMod (p ^ 2)}
    (hb : b ≠ 0) :
    HasOneSidedDensity {m : ℤ | m ≡ a [ZMOD q] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m}
      ((1 / ((p : ℝ) ^ 2 - 1)) * sfDensityCoeff q) :=
  hasOneSidedDensity_of_isBigO_rpow_half
    (oneSidedCount_squarefree_modEq_zmod_sq_sub_isBigO hq hgcd hp hpq hb)

end NewPrimeSquareCoord

/-! ### Fixed Points of Frobenius Modulo `p ^ 2` and `p ^ k` (`lem:fixedpoints`) -/

section FrobeniusFixedPoints

/-- Finset of solutions `x : ZMod (p ^ 2)` to `x ^ p = x`, guarded to `∅` at `p = 0`. -/
def frobeniusFixedZMod (p : ℕ) : Finset (ZMod (p ^ 2)) :=
  if hp : p = 0 then ∅
  else
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp⟩
    Finset.univ.filter fun x : ZMod (p ^ 2) ↦ x ^ p = x

/-- Definitional unfolding of `frobeniusFixedZMod`. -/
theorem frobeniusFixedZMod_def (p : ℕ) :
    frobeniusFixedZMod p =
      if hp : p = 0 then ∅
      else
        have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp⟩
        Finset.univ.filter fun x : ZMod (p ^ 2) ↦ x ^ p = x := rfl

/-- Guard value `frobeniusFixedZMod 0 = ∅`. -/
@[simp, grind =]
theorem frobeniusFixedZMod_zero : frobeniusFixedZMod 0 = ∅ := by
  rw [frobeniusFixedZMod_def, dite_eq_left rfl]

/-- Membership characterization of `frobeniusFixedZMod p` for `p ≠ 0`. -/
@[simp, grind =]
theorem mem_frobeniusFixedZMod_iff {p : ℕ} (hp : p ≠ 0) {x : ZMod (p ^ 2)} :
    x ∈ frobeniusFixedZMod p ↔ x ^ p = x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp⟩
  rw [frobeniusFixedZMod_def, dite_eq_right hp]; simp

/-- The set of integers whose reduction modulo `p ^ 2` is a Frobenius fixed point. -/
def badLocalSet (p : ℕ) : Set ℤ :=
  {m : ℤ | (m : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p}

/-- Definitional unfolding of `badLocalSet`. -/
theorem badLocalSet_def (p : ℕ) :
    badLocalSet p = {m : ℤ | (m : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p} := rfl

/-- Membership characterization of `badLocalSet p` for `p ≠ 0`. -/
@[simp, grind =]
theorem mem_badLocalSet_iff {p : ℕ} (hp : p ≠ 0) {m : ℤ} :
    m ∈ badLocalSet p ↔ (m : ZMod (p ^ 2)) ^ p = (m : ZMod (p ^ 2)) := by
  rw [badLocalSet_def, Set.mem_ofPred_eq, mem_frobeniusFixedZMod_iff hp]

/-- Unique Hensel lifting of Frobenius fixed points: for every prime `p`, `k ≥ 1`, and
`a : ZMod p`, there is a unique `x : ZMod (p ^ k)` with `(ZMod.cast x : ZMod p) = a` and
`x ^ p = x`. -/
theorem existsUnique_lift_frobenius_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (a : ZMod p) :
    ∃! x : ZMod (p ^ k), (ZMod.cast x : ZMod p) = a ∧ x ^ p = x := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
    have hmod_p1 : ∀ u v : ℕ, (u : ZMod p) = (v : ZMod p) →
        (u : ZMod (p ^ 1)) = (v : ZMod (p ^ 1)) := fun u v huv ↦ by
      rw [ZMod.natCast_eq_natCast_iff] at huv ⊢; simpa [pow_one] using huv
    refine ⟨(a.val : ZMod (p ^ 1)), ⟨?_, ?_⟩, fun y ⟨hy, _⟩ ↦ ?_⟩
    · rw [ZMod.cast_eq_val, ZMod.val_natCast, show p ^ 1 = p by rw [pow_one],
        Nat.mod_eq_of_lt (ZMod.val_lt a), ZMod.natCast_zmod_val]
    · rw [← Nat.cast_pow]; apply hmod_p1; rw [Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.pow_card]
    · rw [← ZMod.natCast_zmod_val y]; apply hmod_p1
      rw [← ZMod.cast_eq_val y, hy, ZMod.natCast_zmod_val]
  | succ m hm ih =>
    obtain ⟨y, ⟨hy_cast, hy_pow⟩, hy_uniq⟩ := ih
    have hm0 : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    have hm1 : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
    let x₀ : ZMod (p ^ (m + 1)) := (y.val : ZMod (p ^ (m + 1)))
    have hx₀_cast : (ZMod.cast x₀ : ZMod (p ^ m)) = y := by
      dsimp only [x₀]
      rw [← ZMod.castHom_apply (h := pow_dvd_pow p (Nat.le_succ m)), map_natCast,
        ZMod.natCast_zmod_val]
    have hpow_eq_of_cast : ∀ w : ZMod (p ^ (m + 1)),
        (ZMod.cast w : ZMod (p ^ m)) = y → w ^ p = x₀ ^ p := by
      intro w hw
      have hcast_eq : (ZMod.cast w : ZMod (p ^ m)) = (ZMod.cast x₀ : ZMod (p ^ m)) :=
        hw.trans hx₀_cast.symm
      have hdvd : (p : ℤ) ^ m ∣ (w.val : ℤ) - (x₀.val : ℤ) := by
        rw [← Int.modEq_iff_dvd, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
          Int.cast_natCast, ← ZMod.cast_eq_val w, ← ZMod.cast_eq_val x₀]
        exact hcast_eq.symm
      obtain ⟨c, hc⟩ := hdvd
      have hw_eq : w = x₀ + (c : ZMod (p ^ (m + 1))) * (p : ZMod (p ^ (m + 1))) ^ m := by
        have hval : (w.val : ℤ) = (x₀.val : ℤ) + c * (p : ℤ) ^ m := by linarith
        have := congrArg (Int.cast : ℤ → ZMod (p ^ (m + 1))) hval
        push_cast at this
        simpa [ZMod.natCast_zmod_val] using this
      rw [hw_eq, add_pow, Finset.sum_eq_single p]
      · simp
      · intro j hj hjp
        have hj_lt : j < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjp
        have hpj1 : 1 ≤ p - j := Nat.sub_pos_of_lt hj_lt
        rcases eq_or_lt_of_le hpj1 with hpj_eq | hpj_gt
        · have hpj_eq' : p - j = 1 := hpj_eq.symm
          have hch : (p.choose j : ZMod (p ^ (m + 1))) = (p : ZMod (p ^ (m + 1))) := by
            rw [← Nat.choose_symm (by omega : j ≤ p), hpj_eq', Nat.choose_one_right]
          have hp_pow : (p : ZMod (p ^ (m + 1))) ^ m * (p : ZMod (p ^ (m + 1))) = 0 := by
            rw [← pow_succ, ← Nat.cast_pow, ZMod.natCast_self]
          rw [hpj_eq', pow_one, hch]
          calc x₀ ^ j * ((c : ZMod (p ^ (m + 1))) * (p : ZMod (p ^ (m + 1))) ^ m) *
                (p : ZMod (p ^ (m + 1)))
              = x₀ ^ j * (c : ZMod (p ^ (m + 1))) *
                  ((p : ZMod (p ^ (m + 1))) ^ m * (p : ZMod (p ^ (m + 1)))) := by ring
            _ = 0 := by rw [hp_pow, mul_zero]
        · have hpmj : (p : ZMod (p ^ (m + 1))) ^ (m * (p - j)) = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
            exact Nat.pow_dvd_pow p (by nlinarith)
          rw [mul_pow, ← pow_mul, hpmj, mul_zero, mul_zero, zero_mul]
      · intro hp_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) hp_mem
    let x : ZMod (p ^ (m + 1)) := x₀ ^ p
    have hx_cast_y : (ZMod.cast x : ZMod (p ^ m)) = y := by
      dsimp only [x]
      rw [← ZMod.castHom_apply (h := pow_dvd_pow p (Nat.le_succ m)), map_pow,
        ZMod.castHom_apply, hx₀_cast, hy_pow]
    have hx_pow : x ^ p = x := hpow_eq_of_cast x hx_cast_y
    have hcast_trans : ∀ w : ZMod (p ^ (m + 1)),
        (ZMod.cast w : ZMod p) = (ZMod.cast (ZMod.cast w : ZMod (p ^ m)) : ZMod p) := fun w ↦ by
      rw [ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.val_natCast,
        ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    refine ⟨x, ⟨by rw [hcast_trans x, hx_cast_y, hy_cast], hx_pow⟩, fun w ⟨hw_c, hw_p⟩ ↦ ?_⟩
    have hw_m : (ZMod.cast w : ZMod (p ^ m)) = y := hy_uniq _
      ⟨(hcast_trans w).symm.trans hw_c, by
        rw [← ZMod.castHom_apply (h := pow_dvd_pow p (Nat.le_succ m)), ← map_pow, hw_p]⟩
    exact hw_p.symm.trans (hpow_eq_of_cast w hw_m)

/-- For every prime `p`, `0 ∈ frobeniusFixedZMod p`. -/
@[simp]
theorem zero_mem_frobeniusFixedZMod {p : ℕ} (hp : p.Prime) :
    (0 : ZMod (p ^ 2)) ∈ frobeniusFixedZMod p := by
  rw [mem_frobeniusFixedZMod_iff hp.ne_zero, zero_pow hp.ne_zero]

/-- For every prime `p`, `(frobeniusFixedZMod p).card = p`. -/
theorem card_frobeniusFixedZMod {p : ℕ} (hp : p.Prime) : (frobeniusFixedZMod p).card = p := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hbij : (frobeniusFixedZMod p).card = (Finset.univ : Finset (ZMod p)).card := by
    refine Finset.card_bij (fun x _ ↦ (ZMod.cast x : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun a _ ↦ ?_)
    · rw [mem_frobeniusFixedZMod_iff hp.ne_zero] at hx₁ hx₂
      obtain ⟨_, _, hu⟩ :=
        existsUnique_lift_frobenius_prime_pow hp (by omega : 1 ≤ 2) (ZMod.cast x₁)
      exact (hu x₁ ⟨rfl, hx₁⟩).trans (hu x₂ ⟨h.symm, hx₂⟩).symm
    · obtain ⟨x, ⟨hx_cast, hx_pow⟩, _⟩ :=
        existsUnique_lift_frobenius_prime_pow hp (by omega : 1 ≤ 2) a
      exact ⟨x, (mem_frobeniusFixedZMod_iff hp.ne_zero).mpr hx_pow, hx_cast⟩
  rw [hbij, Finset.card_univ, ZMod.card]

/-- For every prime `p`, `((frobeniusFixedZMod p).erase 0).card = p - 1`. -/
theorem card_erase_zero_frobeniusFixedZMod {p : ℕ} (hp : p.Prime) :
    ((frobeniusFixedZMod p).erase 0).card = p - 1 := by
  rw [Finset.card_erase_of_mem (zero_mem_frobeniusFixedZMod hp), card_frobeniusFixedZMod hp]

/-- Every nonzero element of `frobeniusFixedZMod p` is a unit in `ZMod (p ^ 2)`. -/
theorem isUnit_of_mem_erase_zero_frobeniusFixedZMod {p : ℕ} (hp : p.Prime)
    {x : ZMod (p ^ 2)} (hx : x ∈ (frobeniusFixedZMod p).erase 0) : IsUnit x := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rcases Finset.mem_erase.mp hx with ⟨hx0, hxf⟩
  rw [mem_frobeniusFixedZMod_iff hp.ne_zero] at hxf
  have hnd : ¬ p ∣ x.val := fun ⟨t, ht⟩ ↦ by
    have hx_eq : x = (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      rw [← ZMod.natCast_zmod_val x, ht]; push_cast; rfl
    have hpp : (p : ZMod (p ^ 2)) ^ p = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hp.two_le
    exact hx0 (hxf.symm.trans (by rw [hx_eq, mul_pow, hpp, zero_mul]))
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp two_pos]; exact hnd

/-- Nonzero Frobenius fixed points in `ZMod (p ^ 2)` are precisely the Teichmüller `(p - 1)`-st
roots of unity (`x ^ (p - 1) = 1`). -/
theorem mem_erase_zero_frobeniusFixedZMod_iff_pow_sub_one_eq_one {p : ℕ} (hp : p.Prime)
    {x : ZMod (p ^ 2)} :
    x ∈ (frobeniusFixedZMod p).erase 0 ↔ x ^ (p - 1) = 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hpow : x ^ p = x ^ (p - 1) * x :=
    (congrArg (HPow.hPow x) (Nat.sub_add_cancel hp.one_le).symm).trans (pow_succ x (p - 1))
  constructor
  · intro hx
    have hu : IsUnit x := isUnit_of_mem_erase_zero_frobeniusFixedZMod hp hx
    have hxf : x ^ p = x := (mem_frobeniusFixedZMod_iff hp.ne_zero).mp (Finset.mem_erase.mp hx).2
    exact hu.mul_right_cancel (by rw [← hpow, hxf, one_mul])
  · intro h1
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, (mem_frobeniusFixedZMod_iff hp.ne_zero).mpr ?_⟩
    · rw [h0, zero_pow hp1] at h1
      have : Fact (1 < p ^ 2) := ⟨by have := hp.two_le; nlinarith⟩
      exact zero_ne_one h1
    · rw [hpow, h1, one_mul]

end FrobeniusFixedPoints

/-! ### One-Prime Local Density (`prop:local-density`) -/

section OnePrimeLocalDensity

private lemma count_squarefreeIntSet_inter_badLocalSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ)
    {p : ℕ} (hp : p.Prime)
    (hunion : ∀ (s : Finset (ZMod (p ^ 2))) (f : ZMod (p ^ 2) → Set ℤ),
      (s : Set (ZMod (p ^ 2))).PairwiseDisjoint f →
        ∀ X, cnt (⋃ i ∈ s, f i) X = ∑ i ∈ s, cnt (f i) X)
    (hterm_fn : ∀ b : ZMod (p ^ 2), b ≠ 0 →
      (fun X : ℝ ↦
          (cnt {m : ℤ | m ≡ (0 : ℤ) [ZMOD (1 : ℕ)] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m}
            X : ℝ) - k * ((1 / ((p : ℝ) ^ 2 - 1)) * (6 / Real.pi ^ 2)) * X) =O[atTop]
        fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    (fun X : ℝ ↦ (cnt (squarefreeIntSet ∩ badLocalSet p) X : ℝ) -
        k * ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let S : Finset (ZMod (p ^ 2)) := (frobeniusFixedZMod p).erase 0
  let F : ZMod (p ^ 2) → Set ℤ := fun b ↦
    {m : ℤ | m ≡ (0 : ℤ) [ZMOD (1 : ℕ)] ∧ (m : ZMod (p ^ 2)) = b ∧ Squarefree m}
  have hunion_set : squarefreeIntSet ∩ badLocalSet p = ⋃ b ∈ S, F b := by
    ext m
    simp only [Set.mem_inter_iff, mem_squarefreeIntSet_iff, mem_badLocalSet_iff hp.ne_zero,
      Set.mem_iUnion, Finset.mem_erase, mem_frobeniusFixedZMod_iff hp.ne_zero,
      Set.mem_ofPred_eq, F, S]
    constructor
    · rintro ⟨⟨_, hsq⟩, hpow⟩
      refine ⟨(m : ZMod (p ^ 2)), ⟨?_, hpow⟩, Int.modEq_one, rfl, hsq⟩
      intro hm0; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hm0
      exact (Int.squarefree_iff_prime_sq_not_dvd.mp hsq) p hp (by exact_mod_cast hm0)
    · rintro ⟨b, ⟨_, hpow⟩, _, rfl, hsq⟩; exact ⟨⟨hsq.ne_zero, hsq⟩, hpow⟩
  have hdisj : (S : Set (ZMod (p ^ 2))).PairwiseDisjoint F := fun b₁ _ b₂ _ hne ↦
    Set.disjoint_left.mpr fun m ⟨_, rfl, _⟩ ⟨_, h2, _⟩ ↦ hne h2
  have hsum := IsBigO.sum (s := S) fun b hb ↦ hterm_fn b (Finset.mem_erase.mp hb).1
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have halg : (S.card : ℝ) * (k * ((1 / ((p : ℝ) ^ 2 - 1)) * (6 / Real.pi ^ 2))) =
      k * ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) := by
    have hcard : (S.card : ℝ) = (p : ℝ) - 1 := by
      dsimp only [S]
      rw [card_erase_zero_frobeniusFixedZMod hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) + 1 ≠ 0 := by linarith
    rw [hcard, show (p : ℝ) ^ 2 - 1 = ((p : ℝ) - 1) * ((p : ℝ) + 1) by ring]; field_simp [hp1, hp2]
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with X
  rw [Finset.sum_apply, hunion_set, hunion S F hdisj X, Nat.cast_sum]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [show (S.card : ℝ) * (k * ((1 / ((p : ℝ) ^ 2 - 1)) * (6 / Real.pi ^ 2)) * X) =
      (S.card : ℝ) * (k * ((1 / ((p : ℝ) ^ 2 - 1)) * (6 / Real.pi ^ 2))) * X by ring, halg]

/-- Quantitative $O_p(X^{1/2})$ two-sided count asymptotic for
`squarefreeIntSet ∩ badLocalSet p`. -/
theorem twoSidedCount_squarefreeIntSet_inter_badLocalSet_sub_isBigO {p : ℕ} (hp : p.Prime) :
    (fun X : ℝ ↦ (twoSidedCount (squarefreeIntSet ∩ badLocalSet p) X : ℝ) -
        2 * ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_squarefreeIntSet_inter_badLocalSet_sub_isBigO_gen 2 hp
    (fun s f h X ↦ twoSidedCount_biUnion_finset s f h X) fun b hb ↦ by
      simpa [sfDensityCoeff_one] using twoSidedCount_squarefree_modEq_zmod_sq_sub_isBigO
        (q := 1) le_rfl (a := 0) (by simp) hp (fun h ↦ hp.not_dvd_one h) hb

/-- Quantitative $O_p(X^{1/2})$ one-sided count asymptotic for
`squarefreeIntSet ∩ badLocalSet p`. -/
theorem oneSidedCount_squarefreeIntSet_inter_badLocalSet_sub_isBigO {p : ℕ} (hp : p.Prime) :
    (fun X : ℝ ↦ (oneSidedCount (squarefreeIntSet ∩ badLocalSet p) X : ℝ) -
        ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  simpa only [one_mul] using count_squarefreeIntSet_inter_badLocalSet_sub_isBigO_gen 1 hp
    (fun s f h X ↦ oneSidedCount_biUnion_finset s f h X) fun b hb ↦ by
      simpa [sfDensityCoeff_one] using oneSidedCount_squarefree_modEq_zmod_sq_sub_isBigO
        (q := 1) le_rfl (a := 0) (by simp) hp (fun h ↦ hp.not_dvd_one h) hb

/-- Two-sided natural density `(6 / π ^ 2) * (1 / (p + 1))` of
`squarefreeIntSet ∩ badLocalSet p`. -/
theorem hasTwoSidedDensity_squarefreeIntSet_inter_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasTwoSidedDensity (squarefreeIntSet ∩ badLocalSet p)
      ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) :=
  hasTwoSidedDensity_of_isBigO_rpow_half
    (twoSidedCount_squarefreeIntSet_inter_badLocalSet_sub_isBigO hp)

/-- One-sided natural density `(6 / π ^ 2) * (1 / (p + 1))` of
`squarefreeIntSet ∩ badLocalSet p`. -/
theorem hasOneSidedDensity_squarefreeIntSet_inter_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasOneSidedDensity (squarefreeIntSet ∩ badLocalSet p)
      ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) :=
  hasOneSidedDensity_of_isBigO_rpow_half
    (oneSidedCount_squarefreeIntSet_inter_badLocalSet_sub_isBigO hp)

private lemma count_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ}
    (k : ℝ) (hsplit : ∀ A B X, cnt (A ∩ B) X + cnt (A \ B) X = cnt A X) {p : ℕ}
    (hall : (fun X : ℝ ↦ (cnt squarefreeIntSet X : ℝ) - k * (6 / Real.pi ^ 2) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    (hinter : (fun X : ℝ ↦ (cnt (squarefreeIntSet ∩ badLocalSet p) X : ℝ) -
        k * ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    (fun X : ℝ ↦ (cnt (squarefreeIntSet \ badLocalSet p) X : ℝ) -
        k * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  refine (hall.sub hinter).congr' ?_ EventuallyEq.rfl; filter_upwards with X
  have hspR : (cnt (squarefreeIntSet ∩ badLocalSet p) X : ℝ) +
      (cnt (squarefreeIntSet \ badLocalSet p) X : ℝ) = (cnt squarefreeIntSet X : ℝ) := by
    exact_mod_cast hsplit squarefreeIntSet (badLocalSet p) X
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have halg : k * (6 / Real.pi ^ 2) * X - k * ((6 / Real.pi ^ 2) * (1 / ((p : ℝ) + 1))) * X =
      k * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) * X := by field_simp [hp1]; ring
  linarith

/-- Quantitative $O_p(X^{1/2})$ two-sided count asymptotic for
`squarefreeIntSet \ badLocalSet p`. -/
theorem twoSidedCount_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO {p : ℕ} (hp : p.Prime) :
    (fun X : ℝ ↦ (twoSidedCount (squarefreeIntSet \ badLocalSet p) X : ℝ) -
        2 * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO_gen 2 twoSidedCount_inter_add_sdiff
    twoSidedCount_squarefreeIntSet_sub_isBigO
    (twoSidedCount_squarefreeIntSet_inter_badLocalSet_sub_isBigO hp)

/-- Quantitative $O_p(X^{1/2})$ one-sided count asymptotic for
`squarefreeIntSet \ badLocalSet p`. -/
theorem oneSidedCount_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO {p : ℕ} (hp : p.Prime) :
    (fun X : ℝ ↦ (oneSidedCount (squarefreeIntSet \ badLocalSet p) X : ℝ) -
        ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  simpa only [one_mul] using count_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO_gen 1
    oneSidedCount_inter_add_sdiff
    (by simpa only [one_mul] using oneSidedCount_squarefreeIntSet_sub_isBigO)
    (by simpa only [one_mul] using oneSidedCount_squarefreeIntSet_inter_badLocalSet_sub_isBigO hp)

/-- Two-sided natural density `(6 / π ^ 2) * (p / (p + 1))` of
`squarefreeIntSet \ badLocalSet p`. -/
theorem hasTwoSidedDensity_squarefreeIntSet_sdiff_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasTwoSidedDensity (squarefreeIntSet \ badLocalSet p)
      ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) :=
  hasTwoSidedDensity_of_isBigO_rpow_half
    (twoSidedCount_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO hp)

/-- One-sided natural density `(6 / π ^ 2) * (p / (p + 1))` of
`squarefreeIntSet \ badLocalSet p`. -/
theorem hasOneSidedDensity_squarefreeIntSet_sdiff_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasOneSidedDensity (squarefreeIntSet \ badLocalSet p)
      ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) :=
  hasOneSidedDensity_of_isBigO_rpow_half
    (oneSidedCount_squarefreeIntSet_sdiff_badLocalSet_sub_isBigO hp)

/-- Relative two-sided density `1 / (p + 1)` of `squarefreeIntSet ∩ badLocalSet p` inside
`squarefreeIntSet`. -/
theorem hasRelTwoSidedDensity_squarefreeIntSet_inter_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasRelTwoSidedDensity (squarefreeIntSet ∩ badLocalSet p) squarefreeIntSet
      (1 / ((p : ℝ) + 1)) := by
  have hpi : 6 / Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  simpa [mul_div_cancel_left₀ _ hpi] using hasRelTwoSidedDensity_of_hasTwoSidedDensity
    (hasTwoSidedDensity_squarefreeIntSet_inter_badLocalSet hp)
    hasTwoSidedDensity_squarefreeIntSet hpi

/-- Relative two-sided density `p / (p + 1)` of `squarefreeIntSet \ badLocalSet p` inside
`squarefreeIntSet`. -/
theorem hasRelTwoSidedDensity_squarefreeIntSet_sdiff_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasRelTwoSidedDensity (squarefreeIntSet \ badLocalSet p) squarefreeIntSet
      ((p : ℝ) / ((p : ℝ) + 1)) := by
  have hpi : 6 / Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  simpa [mul_div_cancel_left₀ _ hpi] using hasRelTwoSidedDensity_of_hasTwoSidedDensity
    (hasTwoSidedDensity_squarefreeIntSet_sdiff_badLocalSet hp)
    hasTwoSidedDensity_squarefreeIntSet hpi

/-- Relative one-sided density `1 / (p + 1)` of `squarefreeIntSet ∩ badLocalSet p` inside
`squarefreeIntSet`. -/
theorem hasRelOneSidedDensity_squarefreeIntSet_inter_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasRelOneSidedDensity (squarefreeIntSet ∩ badLocalSet p) squarefreeIntSet
      (1 / ((p : ℝ) + 1)) := by
  have hpi : 6 / Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  simpa [mul_div_cancel_left₀ _ hpi] using hasRelOneSidedDensity_of_hasOneSidedDensity
    (hasOneSidedDensity_squarefreeIntSet_inter_badLocalSet hp)
    hasOneSidedDensity_squarefreeIntSet hpi

/-- Relative one-sided density `p / (p + 1)` of `squarefreeIntSet \ badLocalSet p` inside
`squarefreeIntSet`. -/
theorem hasRelOneSidedDensity_squarefreeIntSet_sdiff_badLocalSet {p : ℕ} (hp : p.Prime) :
    HasRelOneSidedDensity (squarefreeIntSet \ badLocalSet p) squarefreeIntSet
      ((p : ℝ) / ((p : ℝ) + 1)) := by
  have hpi : 6 / Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  simpa [mul_div_cancel_left₀ _ hpi] using hasRelOneSidedDensity_of_hasOneSidedDensity
    (hasOneSidedDensity_squarefreeIntSet_sdiff_badLocalSet hp)
    hasOneSidedDensity_squarefreeIntSet hpi

end OnePrimeLocalDensity

/-! ### Density One of Irreducible Pure Polynomials (`lem:irr-density`) -/

section IrreducibilityDensity

/-- Set of nonzero integer parameters `m` for which `X ^ n - m` is irreducible over `ℚ`. -/
def pureIrredSet (n : ℕ) : Set ℤ :=
  {m : ℤ | m ≠ 0 ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))}

/-- Definitional unfolding of `pureIrredSet`. -/
theorem pureIrredSet_def (n : ℕ) :
    pureIrredSet n = {m : ℤ | m ≠ 0 ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ))} := rfl

/-- Membership characterization of `pureIrredSet`. -/
@[simp, grind =]
theorem mem_pureIrredSet_iff {n : ℕ} {m : ℤ} :
    m ∈ pureIrredSet n ↔ m ≠ 0 ∧ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) := Iff.rfl

/-- Eisenstein irreducibility for `X ^ n - m` over `ℚ` when `m` admits a prime divisor of exact
multiplicity `1` (`(p : ℤ) ∣ m ∧ ¬ (p : ℤ) ^ 2 ∣ m`). -/
theorem irreducible_X_pow_sub_C_of_prime_dvd_not_sq_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {m : ℤ} (hpm : (p : ℤ) ∣ m) (hp2m : ¬ (p : ℤ) ^ 2 ∣ m) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ n - Polynomial.C m
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hP : P.IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C m (by omega : n ≠ 0)
  have hf_deg : f.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, Polynomial.natDegree_X_pow_sub_C]
  have hf_lead : f.leadingCoeff ∉ P := fun h1 ↦
    hP.ne_top (Ideal.eq_top_of_isUnit_mem P (hf_monic.leadingCoeff ▸ h1) isUnit_one)
  have hf_mem : ∀ k : ℕ, (k : WithBot ℕ) < f.degree → f.coeff k ∈ P := fun k hk ↦ by
    rw [hf_deg] at hk; have hkn : k < n := WithBot.coe_lt_coe.mp hk
    dsimp only [f]; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [ite_eq_right (by omega), ite_eq_left rfl, zero_sub, Ideal.neg_mem_iff]
      exact Ideal.mem_span_singleton.mpr hpm
    · rw [ite_eq_right hkn.ne, ite_eq_right hk0, sub_zero]; exact P.zero_mem
  have hf_c0 : f.coeff 0 ∉ P ^ 2 := by
    dsimp only [f]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_left rfl, zero_sub, Ideal.span_singleton_pow,
      Ideal.neg_mem_iff, Ideal.mem_span_singleton]
    exact hp2m
  have hirr_int := Polynomial.irreducible_of_eisenstein_criterion hP hf_lead hf_mem
    (hf_deg ▸ WithBot.coe_pos.mpr hn) hf_c0 hf_monic.isPrimitive
  have hirr_rat := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hf_monic.isPrimitive).mp hirr_int
  simpa [f] using hirr_rat

private lemma exists_sq_mul_cube_of_squarefull {k : ℕ} (hk : 1 ≤ k)
    (hfull : ∀ p ∈ k.primeFactors, p ^ 2 ∣ k) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k = a ^ 2 * b ^ 3 := by
  obtain ⟨c, b, hcb, hb_sqf⟩ := _root_.exists_sq_mul_squarefree k
  have hc_ne : c ≠ 0 := by rintro rfl; simp at hcb; omega
  have hb_ne : b ≠ 0 := hb_sqf.ne_zero
  have hb_dvd_c : b ∣ c := by
    rw [← Nat.prod_primeFactors_of_squarefree hb_sqf, Nat.prod_primeFactors_dvd_iff hc_ne]
    intro p hp; have hprime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := (Nat.dvd_of_mem_primeFactors hp).trans ⟨c ^ 2, by rw [← hcb, mul_comm]⟩
    have hp2k : p ^ 2 ∣ k := hfull p (Nat.mem_primeFactors.mpr ⟨hprime, hpk, by omega⟩)
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hprime.ne_zero)
      (by omega : k ≠ 0)).mpr hp2k p
    rw [← hcb, Nat.factorization_mul (pow_ne_zero 2 hc_ne) hb_ne, Nat.factorization_pow,
      Nat.factorization_pow] at hle
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self hprime] at hle
    have hbp : b.factorization p ≤ 1 := hb_sqf.natFactorization_le_one p
    exact Nat.mem_primeFactors.mpr ⟨hprime,
      (hprime.dvd_iff_one_le_factorization hc_ne).mpr (by omega), hc_ne⟩
  rcases hb_dvd_c with ⟨a, rfl⟩
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc_ne
  exact ⟨a, b, ha1, Nat.pos_of_ne_zero hb_ne, by calc k = (b * a) ^ 2 * b := hcb.symm
    _ = a ^ 2 * b ^ 3 := by ring⟩

private lemma card_squarefull_Icc_le (X : ℝ) (hX : 0 ≤ X) :
    (Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ ⌊X⌋₊ ∧ ∀ p ∈ k.primeFactors, p ^ 2 ∣ k} : ℝ) ≤
      (∑' b : ℕ, 1 / (b : ℝ) ^ (3 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) := by
  classical
  let N := ⌊X⌋₊
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun k : ℕ ↦ ∀ p ∈ k.primeFactors, p ^ 2 ∣ k
  have hncard : Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ N ∧ ∀ p ∈ k.primeFactors, p ^ 2 ∣ k} = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S]; tauto
  rw [hncard]
  have hsub : S ⊆ (Finset.Icc 1 N).biUnion fun b ↦
      (Finset.Icc 1 (Nat.sqrt (N / b ^ 3))).image fun a ↦ a ^ 2 * b ^ 3 := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc, S] at hk
    obtain ⟨a, b, ha1, hb1, rfl⟩ := exists_sq_mul_cube_of_squarefull hk.1.1 hk.2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    have hb_le : b ≤ N := le_trans (Nat.le_self_pow (by omega) b)
      (le_trans (Nat.le_mul_of_pos_left _ (pow_pos ha1 2)) hk.1.2)
    have ha_le : a ≤ Nat.sqrt (N / b ^ 3) := by
      rw [Nat.le_sqrt, ← sq]; exact (Nat.le_div_iff_mul_le (pow_pos hb1 3)).mpr hk.1.2
    exact ⟨b, ⟨hb1, hb_le⟩, a, ⟨ha1, ha_le⟩, rfl⟩
  have hcard_le : S.card ≤ ∑ b ∈ Finset.Icc 1 N, Nat.sqrt (N / b ^ 3) :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq <|
        Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hterm : ∀ b ∈ Finset.Icc 1 N,
      (Nat.sqrt (N / b ^ 3) : ℝ) ≤ Real.sqrt X * (1 / (b : ℝ) ^ (3 / 2 : ℝ)) := fun b hb ↦ by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    have hsq : ((Nat.sqrt (N / b ^ 3) : ℕ) : ℝ) ^ 2 ≤ X / (b : ℝ) ^ 3 := by
      have h1 : (Nat.sqrt (N / b ^ 3) : ℝ) ^ 2 ≤ ((N / b ^ 3 : ℕ) : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le (N / b ^ 3)
      have h2 : ((N / b ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) ^ 3 := by
        rw [le_div_iff₀ (pow_pos hbpos 3)]; exact_mod_cast Nat.div_mul_le_self N (b ^ 3)
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right (Nat.floor_le hX) (by positivity)))
    have hsqrt_le : (Nat.sqrt (N / b ^ 3) : ℝ) ≤ Real.sqrt (X / (b : ℝ) ^ 3) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    refine hsqrt_le.trans_eq ?_
    rw [Real.sqrt_div hX, mul_one_div]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (b : ℝ) 3, ← Real.rpow_mul hbpos.le]; norm_num
  have hsumm : Summable fun b : ℕ ↦ 1 / (b : ℝ) ^ (3 / 2 : ℝ) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  calc (S.card : ℝ)
      ≤ ∑ b ∈ Finset.Icc 1 N, (Nat.sqrt (N / b ^ 3) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ b ∈ Finset.Icc 1 N, Real.sqrt X * (1 / (b : ℝ) ^ (3 / 2 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Real.sqrt X * ∑ b ∈ Finset.Icc 1 N, (1 / (b : ℝ) ^ (3 / 2 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt X * ∑' b : ℕ, 1 / (b : ℝ) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ by positivity)
          (Real.sqrt_nonneg X)
    _ = (∑' b : ℕ, 1 / (b : ℝ) ^ (3 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_comm]

private lemma oneSidedCount_sub_squarefull_le {n : ℕ} (hn : 2 ≤ n) (E : Set ℤ)
    (hE : ∀ m : ℤ, m ≠ 0 → m ∈ E → ¬ Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) ∨
      ¬ Irreducible (Polynomial.X ^ n - Polynomial.C ((-m : ℤ) : ℚ))) (X : ℝ) (hX : 0 ≤ X) :
    (oneSidedCount E X : ℝ) ≤ (∑' b : ℕ, 1 / (b : ℝ) ^ (3 / 2 : ℝ)) * X ^ (1 / 2 : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hfin : {k : ℕ | 1 ≤ k ∧ k ≤ ⌊X⌋₊ ∧ ∀ p ∈ k.primeFactors, p ^ 2 ∣ k}.Finite :=
    (Finset.finite_toSet (Finset.Icc 1 ⌊X⌋₊)).subset fun k hk ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hk.1, hk.2.1⟩
  have hncard_le : oneSidedCount E X ≤
      Set.ncard {k : ℕ | 1 ≤ k ∧ k ≤ ⌊X⌋₊ ∧ ∀ p ∈ k.primeFactors, p ^ 2 ∣ k} := by
    rw [oneSidedCount_eq_finset_card, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun k hk ↦ ?_) hfin
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
    refine ⟨hk.1.1, hk.1.2, fun p hpk ↦ ?_⟩
    by_contra hp2k
    have hpkZ : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpk)
    have hp2kZ : ¬ (p : ℤ) ^ 2 ∣ (k : ℤ) := fun h ↦ hp2k (by exact_mod_cast h)
    have hp := Nat.prime_of_mem_primeFactors hpk
    rcases hE (k : ℤ) (by omega) hk.2 with h1 | h2
    · exact h1 (irreducible_X_pow_sub_C_of_prime_dvd_not_sq_dvd hn1 hp hpkZ hp2kZ)
    · exact h2 (irreducible_X_pow_sub_C_of_prime_dvd_not_sq_dvd hn1 hp (dvd_neg.mpr hpkZ)
        (mt dvd_neg.mp hp2kZ))
  exact (by exact_mod_cast hncard_le : (oneSidedCount E X : ℝ) ≤ _).trans
    (card_squarefull_Icc_le X hX)

/-- One-sided count bound `(oneSidedCount (pureIrredSet n)ᶜ X : ℝ) = O(X ^ (1/2))` for
`2 ≤ n`. -/
theorem oneSidedCount_compl_pureIrredSet_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun X : ℝ ↦ (oneSidedCount (pureIrredSet n)ᶜ X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  refine IsBigO.of_bound (∑' b : ℕ, 1 / (b : ℝ) ^ (3 / 2 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hX _)]
  exact oneSidedCount_sub_squarefull_le hn (pureIrredSet n)ᶜ
    (fun _ hm0 hm ↦ Or.inl fun h ↦ hm ⟨hm0, h⟩) X hX

/-- Two-sided count bound `(twoSidedCount (pureIrredSet n)ᶜ X : ℝ) = O(X ^ (1/2))` for
`2 ≤ n`. -/
theorem twoSidedCount_compl_pureIrredSet_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun X : ℝ ↦ (twoSidedCount (pureIrredSet n)ᶜ X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hneg : (fun X : ℝ ↦ (oneSidedCount {m : ℤ | -m ∈ (pureIrredSet n)ᶜ} X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
    refine IsBigO.of_bound (∑' b : ℕ, 1 / (b : ℝ) ^ (3 / 2 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hX _)]
    exact oneSidedCount_sub_squarefull_le hn {m : ℤ | -m ∈ (pureIrredSet n)ᶜ}
      (fun _ hm0 hm ↦ Or.inr fun h ↦ hm ⟨neg_ne_zero.mpr hm0, h⟩) X hX
  refine ((oneSidedCount_compl_pureIrredSet_isBigO hn).add hneg).congr' ?_ EventuallyEq.rfl
  filter_upwards with X; rw [twoSidedCount_eq_oneSidedCount_add, Nat.cast_add]

/-- Asymptotic count of `pureIrredSet n`:
`twoSidedCount (pureIrredSet n) X - 2 * X = O(X ^ (1/2))`. -/
theorem twoSidedCount_pureIrredSet_sub_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun X : ℝ ↦ (twoSidedCount (pureIrredSet n) X : ℝ) - 2 * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hcompl : (fun X : ℝ ↦ (twoSidedCount (pureIrredSet n ∆ Set.univ) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
    have heq : pureIrredSet n ∆ Set.univ = (pureIrredSet n)ᶜ := by ext m; simp [Set.symmDiff_def]
    rw [heq]; exact twoSidedCount_compl_pureIrredSet_isBigO hn
  exact (isBigO_rpow_half_of_symmDiff_twoSided (A := pureIrredSet n) (B := Set.univ) (d := 1)
    (twoSidedCount_univ_sub_isBigO.congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)
    hcompl).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- Asymptotic one-sided count of `pureIrredSet n`:
`oneSidedCount (pureIrredSet n) X - X = O(X ^ (1/2))`. -/
theorem oneSidedCount_pureIrredSet_sub_isBigO {n : ℕ} (hn : 2 ≤ n) :
    (fun X : ℝ ↦ (oneSidedCount (pureIrredSet n) X : ℝ) - X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hsp : ∀ X : ℝ, (oneSidedCount (pureIrredSet n) X : ℝ) - X =
      ((oneSidedCount Set.univ X : ℝ) - X) - (oneSidedCount (pureIrredSet n)ᶜ X : ℝ) := fun X ↦ by
    have h := oneSidedCount_inter_add_sdiff Set.univ (pureIrredSet n) X
    have hdiff : Set.univ \ pureIrredSet n = (pureIrredSet n)ᶜ := by ext; simp
    rw [Set.univ_inter, hdiff] at h
    have hR : (oneSidedCount (pureIrredSet n) X : ℝ) +
        (oneSidedCount (pureIrredSet n)ᶜ X : ℝ) = (oneSidedCount Set.univ X : ℝ) := by
      exact_mod_cast h
    linarith
  simp_rw [hsp]
  exact oneSidedCount_univ_sub_isBigO.sub (oneSidedCount_compl_pureIrredSet_isBigO hn)

/-- For any `2 ≤ n`, `pureIrredSet n` has two-sided natural density `1`. -/
theorem hasTwoSidedDensity_pureIrredSet {n : ℕ} (hn : 2 ≤ n) :
    HasTwoSidedDensity (pureIrredSet n) 1 :=
  hasTwoSidedDensity_of_isBigO_rpow_half (by simpa using twoSidedCount_pureIrredSet_sub_isBigO hn)

/-- For any `2 ≤ n`, `pureIrredSet n` has one-sided natural density `1`. -/
theorem hasOneSidedDensity_pureIrredSet {n : ℕ} (hn : 2 ≤ n) :
    HasOneSidedDensity (pureIrredSet n) 1 :=
  hasOneSidedDensity_of_isBigO_rpow_half (by simpa using oneSidedCount_pureIrredSet_sub_isBigO hn)

private lemma count_inter_pureIrredSet_sub_isBigO_gen {cnt : Set ℤ → ℝ → ℕ}
    (hmono : ∀ A B X, A ⊆ B → cnt A X ≤ cnt B X)
    (hsplit : ∀ A B X, cnt (A ∩ B) X + cnt (A \ B) X = cnt A X)
    {n : ℕ} (hcompl : (fun X : ℝ ↦ (cnt (pureIrredSet n)ᶜ X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) (S : Set ℤ) :
    (fun X : ℝ ↦ (cnt S X : ℝ) - (cnt (S ∩ pureIrredSet n) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := hcompl.bound; refine IsBigO.of_bound C ?_
  filter_upwards [hC] with X hX
  have hspR : (cnt (S ∩ pureIrredSet n) X : ℝ) + (cnt (S \ pureIrredSet n) X : ℝ) =
      (cnt S X : ℝ) := by exact_mod_cast hsplit S (pureIrredSet n) X
  have hle : (cnt (S \ pureIrredSet n) X : ℝ) ≤ (cnt (pureIrredSet n)ᶜ X : ℝ) := by
    exact_mod_cast hmono _ _ X (fun _ (hm : _ ∈ S \ pureIrredSet n) ↦ hm.2)
  rw [show (cnt S X : ℝ) - (cnt (S ∩ pureIrredSet n) X : ℝ) = (cnt (S \ pureIrredSet n) X : ℝ) by
    linarith, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at hX; exact hle.trans hX

/-- Intersecting any set `S : Set ℤ` with `pureIrredSet n` (`2 ≤ n`) changes `twoSidedCount` by
at most `O(X ^ (1/2))`. -/
theorem twoSidedCount_inter_pureIrredSet_sub_isBigO {n : ℕ} (hn : 2 ≤ n) (S : Set ℤ) :
    (fun X : ℝ ↦ (twoSidedCount S X : ℝ) - (twoSidedCount (S ∩ pureIrredSet n) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_inter_pureIrredSet_sub_isBigO_gen (fun _ _ X h ↦ twoSidedCount_mono_set h X)
    twoSidedCount_inter_add_sdiff (twoSidedCount_compl_pureIrredSet_isBigO hn) S

/-- Intersecting any set `S : Set ℤ` with `pureIrredSet n` (`2 ≤ n`) changes `oneSidedCount` by
at most `O(X ^ (1/2))`. -/
theorem oneSidedCount_inter_pureIrredSet_sub_isBigO {n : ℕ} (hn : 2 ≤ n) (S : Set ℤ) :
    (fun X : ℝ ↦ (oneSidedCount S X : ℝ) - (oneSidedCount (S ∩ pureIrredSet n) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) :=
  count_inter_pureIrredSet_sub_isBigO_gen (fun _ _ X h ↦ oneSidedCount_mono_set h X)
    oneSidedCount_inter_add_sdiff (oneSidedCount_compl_pureIrredSet_isBigO hn) S

end IrreducibilityDensity

end Papers.arxiv_2510_20232
