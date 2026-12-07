module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696 (v2), https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11696.MinSpacing

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Minimum-Spacing Polynomial Coefficients, Leading-Balance Scalings, and Counterexamples

This module formalizes the exact coefficient evaluations (`d_0`, `d_{N-2}`, `c_0`, `c_2`, `c_4`,
`c_N`, `c_{N-1}`, `c_{N-2}`), leading-balance eigenvalue splitting scalings (`eqn:matche`,
`eqn:matcho`), and genuine-carrier algebraic discrepancy counterexamples from Appendix A.9
(`ap:min_spacing`) of Quillen, Skerrett, Sowinski, and Miakhel (arXiv:2507.11696v2). All proofs
use only standard Lean axioms.

## Main declarations

- Quadratic-in-`δ` and low-order `ε` coefficients: `minSpacingCoeffD_zero`,
  `prod_neg_cos_ne_pair`, `minSpacingCoeffD_sub_two_eq_zero`, `minSpacingCoeffC_zero_eq_zero`,
  `minSpacingCoeffC_two_eq_zero`.
- Quartic `c_4` factorization and cancellation factor `S`: `minSpacingFactorS`,
  `minSpacingFactorS_def`, `minSpacingFactorS_eq`, `minSpacingCoeffC_four_eq`.
- Top-degree coefficients and leading-balance scalings: `minSpacingCoeffC_self`,
  `minSpacingCoeffC_sub_one_odd`, `minSpacingCoeffC_sub_one_odd_eq_mul`,
  `minSpacingCoeffC_sub_two_even`, `minSpacing_even_balance_iff`, `cos_quarter_four_mul_add_two`,
  `minSpacing_odd_balance_iff`.
- Genuine-carrier counterexamples: `matC_pow_one_ne_matD_five`,
  `minSpacingCoeffC_four_seven_ne_paper_prefactor`,
  `minSpacingCoeffC_sub_two_six_ne_unordered_sum`.

## Source correspondence

Appendix A.9 (`ap:min_spacing`: `eqn:d0`, `d_{N-2} = 0`, `c_0 = c_2 = 0`, `eqn:c4_11` and
repaired `c_4`, `eqn:cN`, `eqn:cN1`, repaired `eqn:c2sum`, `eqn:matche`, `eqn:matcho`).
See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) for documented repairs.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2507_11696

/-! ### Exact Formulas for `d_0`, `d_{N-2}`, `c_0`, `c_2`, and `c_4` -/

private noncomputable abbrev fCos (N : ℕ) (j : Fin N) : ℝ :=
  Real.cos (2 * Real.pi * (j : ℝ) / N)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℝ k) f s

private lemma fin_val_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ((1 : Fin N) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private lemma coeff_C_mul_X_pow_self (a : ℝ) (n : ℕ) :
    (Polynomial.C a * Polynomial.X ^ n).coeff n = a := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]

private lemma minSpacingCoeffC_eq_sum_card {N : ℕ} [NeZero N] (jStar jStar' : Fin N) {k : ℕ}
    (hk : k < N) : minSpacingCoeffC N jStar jStar' k = ∑ S ∈ Finset.univ.filter
      (fun S : Finset (Fin N) ↦ S.card = N - k ∧ jStar ∉ S ∧ jStar' ∉ S),
      (∏ i ∈ S, (fCos N jStar - fCos N i)) * (unitTracePoly N S).coeff k := by
  rw [minSpacingCoeffC_apply, coeff_minSpacingTruncPoly_of_ne jStar jStar' 0 (by omega),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hc : S.card = N - k ∧ jStar ∉ S ∧ jStar' ∉ S
  · rw [ite_eq_left hc]; congr 1; exact Finset.prod_congr rfl fun i hi ↦
      ite_eq_right fun h ↦ h.elim (fun h1 ↦ hc.2.1 (h1 ▸ hi)) (fun h2 ↦ hc.2.2 (h2 ▸ hi))
  · rw [ite_eq_right hc]; by_cases ha : jStar ∉ S ∧ jStar' ∉ S
    · have hle : S.card ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      rw [coeff_unitTracePoly_eq_zero S (Or.inl (fun h ↦ hc ⟨by omega, ha.1, ha.2⟩)), mul_zero]
    · obtain ⟨x, hxS, hxor⟩ : ∃ x ∈ S, x = jStar ∨ x = jStar' := by
        by_cases h1 : jStar ∈ S <;>
          [exact ⟨jStar, h1, Or.inl rfl⟩; exact ⟨jStar', by tauto, Or.inr rfl⟩]
      rw [Finset.prod_eq_zero hxS (ite_eq_left (α := ℝ) hxor), zero_mul]

private lemma unitTracePoly_eq_zero_of_isolated {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S) (hprev : x - 1 ∈ S) (hnext : x + 1 ∈ S) :
    unitTracePoly N S = 0 := by
  let s₀ : Fin N := x - 1; let S' := Finset.univ.filter fun z : Fin N ↦ z + s₀ ∈ S
  have h0 : (0 : Fin N) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [s₀]⟩
  have h1v := fin_val_one (N := N) (by omega)
  have hz1 : (1 : Fin N) ∉ S' := by
    simpa only [S', Finset.mem_filter, Finset.mem_univ, true_and, s₀, add_sub_cancel] using hx
  have hz2 : (1 : Fin N) + 1 ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [show (1 : Fin N) + 1 + s₀ = x + 1 by dsimp [s₀]; abel]; exact hnext⟩
  have h2v : (((1 : Fin N) + 1 : Fin N) : ℕ) = 2 := by
    rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega)]
  have hcnt2 : countC S' 2 = 1 := by
    rw [countC_succ S' (by omega : 1 < N),
      show (⟨1, by omega⟩ : Fin N) = 1 from Fin.ext h1v.symm, ite_eq_right hz1,
      countC_succ S' (by omega : 0 < N),
      show (⟨0, by omega⟩ : Fin N) = 0 from rfl, ite_eq_left h0]
    simp [countC_def]
  rw [unitTracePoly_shift S s₀, show (Finset.univ.filter fun z : Fin N ↦ z + s₀ ∈ S) = S'
    from rfl, unitTracePoly_of_zero_mem h0]
  exact ite_eq_right fun ⟨hall, _⟩ ↦ by
    have := hall ((1 : Fin N) + 1) hz2; rw [h2v, hcnt2, Nat.even_iff] at this; omega

private lemma card_fin_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < m).card = m :=
  (Finset.card_bij (fun (x : Fin N) _ ↦ (x : ℕ))
    (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩).trans
    (Finset.card_range m)

private lemma eq_pair_of_card_two {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (hcard : S.card = 2) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) : S = {a, b} :=
  (Finset.eq_of_subset_of_card_le (fun x hx ↦ (Finset.mem_insert.mp hx).elim
    (· ▸ ha) (fun hx2 ↦ Finset.mem_singleton.mp hx2 ▸ hb))
    (by rw [hcard, Finset.card_pair hab])).symm

private lemma unitTracePoly_pair_of_even {N : ℕ} [NeZero N] (hEven : Even N) {a b : Fin N}
    (hab : a < b) : unitTracePoly N {a, b} = if Odd ((b : ℕ) - (a : ℕ)) then
      Polynomial.C ((-1 / 4 : ℝ) ^ ((N - 2) / 2)) * Polynomial.X ^ (N - 2) else 0 := by
  let S' := Finset.univ.filter fun x : Fin N ↦ x + a ∈ ({a, b} : Finset (Fin N))
  have h0 : (0 : Fin N) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩
  let d : Fin N := ⟨(b : ℕ) - (a : ℕ), by have := b.isLt; omega⟩
  have hd_mem : d ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ d, by
    rw [show d + a = b from Fin.ext (by
      rw [Fin.val_add]; dsimp [d]; rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]; omega)]
    simp⟩
  have hd_ne0 : (0 : Fin N) ≠ d := fun h ↦ by
    have := congrArg Fin.val h; simp [d] at this; have : (a : ℕ) < (b : ℕ) := hab; omega
  have hS'_card : S'.card = 2 := by rw [card_shift_filter, Finset.card_pair (Fin.ne_of_lt hab)]
  have hS'_eq : S' = {0, d} := eq_pair_of_card_two hS'_card hd_ne0 h0 hd_mem
  have hcnt_d : countC S' (d : ℕ) = (b : ℕ) - (a : ℕ) - 1 := by
    rw [countC_def, show (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < (d : ℕ) ∧ x ∉ S') =
        (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < (d : ℕ)).erase 0 from by
          ext x; simp only [hS'_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
          exact ⟨fun ⟨hlt, hx0, _⟩ ↦ ⟨hx0, hlt⟩,
            fun ⟨hx0, hlt⟩ ↦ ⟨hlt, hx0, fun hxd ↦ Nat.ne_of_lt hlt (congrArg Fin.val hxd)⟩⟩,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
        dsimp [d]; have : (a : ℕ) < (b : ℕ) := hab; omega⟩), card_fin_lt d.isLt.le]
  rw [unitTracePoly_shift _ a, show (Finset.univ.filter fun x : Fin N ↦
    x + a ∈ ({a, b} : Finset (Fin N))) = S' from rfl, unitTracePoly_of_zero_mem h0, hS'_card]
  by_cases hodd : Odd ((b : ℕ) - (a : ℕ))
  · obtain ⟨q, hq⟩ := hodd; obtain ⟨m, _⟩ := hEven
    rw [ite_eq_left ⟨fun i hi ↦ (Finset.mem_insert.mp (hS'_eq ▸ hi)).elim
          (fun h ↦ by simp [h, countC_def])
          (fun h ↦ by rw [Finset.mem_singleton.mp h, hcnt_d]; exact ⟨q, by omega⟩),
        ⟨m - 1, by omega⟩⟩, ite_eq_left ⟨q, hq⟩]
  · rw [ite_eq_right fun h ↦ by
      have := h.1 d hd_mem; rw [hcnt_d] at this; obtain ⟨q, _⟩ := this; exact hodd ⟨q, by omega⟩,
      ite_eq_right hodd]

/-- Exact formula for `d_0` (`jStar ≠ jStar'`): `minSpacingCoeffD N jStar jStar' 0` equals the
product of `λ_* - cos(2π k / N)` over all `k ∉ {jStar, jStar'}`. -/
theorem minSpacingCoeffD_zero {N : ℕ} {jStar jStar' : Fin N} (hne : jStar ≠ jStar') :
    minSpacingCoeffD N jStar jStar' 0 =
      ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ≠ jStar ∧ k ≠ jStar'),
        (Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (k : ℝ) / N)) := by
  have : NeZero N := ⟨Nat.ne_zero_of_lt jStar.isLt⟩; let U : Finset (Fin N) := Finset.univ
  rw [minSpacingCoeffD_apply, minSpacingPolyD_eq_sum_unitTracePoly hne, coeff_finset_sum,
    Finset.sum_eq_single U]
  · rw [Polynomial.coeff_C_mul, unitTracePoly_of_zero_mem (Finset.mem_univ (0 : Fin N))]
    have hcard : U.card = N := Fintype.card_fin N
    rw [ite_eq_left ⟨fun _ _ ↦ by simp [countC_def], by rw [hcard, Nat.sub_self]; exact Even.zero⟩]
    simp [U, hcard]
  · intro S _ hSne
    have := (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSne⟩)).trans_eq
      (Fintype.card_fin N)
    rw [Polynomial.coeff_C_mul, coeff_unitTracePoly_eq_zero S (Or.inl (by omega)), mul_zero]
  · exact fun h ↦ absurd (by simp [U]) h

private lemma two_le_of_ne {N : ℕ} {a b : Fin N} (hab : a ≠ b) : 2 ≤ N := by
  by_contra hlt; have := a.isLt; have := b.isLt; exact hab (Fin.ext (by omega))

private lemma filter_ne_pair_eq_erase {N : ℕ} (a b : Fin N) :
    (Finset.univ.filter fun k : Fin N ↦ k ≠ a ∧ k ≠ b) = (Finset.univ.erase a).erase b := by
  ext k; simp [and_comm]

private lemma card_erase_two {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = N - 2 := by
  have := two_le_of_ne hab
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega

private lemma neg_quarter_pow_eq (m : ℕ) :
    (-1 / 4 : ℝ) ^ m = (-1 : ℝ) ^ m * (2 : ℝ) ^ (-(2 * (m : ℤ))) := by
  rw [show (-1 / 4 : ℝ) = (-1 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) by norm_num, mul_pow,
    ← zpow_natCast ((2 : ℝ) ^ (-2 : ℤ)) m, ← zpow_mul, neg_mul]

/-- Closed-form evaluation of `∏_{k ≠ jStar, jStar'} (-cos(2π k / N))` when `¬ 4 ∣ N` (`N ≠ 0`)
and `jStar ≠ jStar'` share the same cosine `λ_* = cos(2π jStar / N) ≠ 0`. -/
theorem prod_neg_cos_ne_pair {N : ℕ} [NeZero N] (hN : ¬ 4 ∣ N) {jStar jStar' : Fin N}
    (hne : jStar ≠ jStar')
    (hcos : Real.cos (2 * Real.pi * (jStar : ℝ) / N) =
      Real.cos (2 * Real.pi * (jStar' : ℝ) / N)) :
    let lamStar := Real.cos (2 * Real.pi * (jStar : ℝ) / N)
    lamStar ≠ 0 ∧
      (∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ≠ jStar ∧ k ≠ jStar'),
          (-Real.cos (2 * Real.pi * (k : ℝ) / N))) =
        if N % 2 = 1 then -(2 : ℝ) ^ (1 - (N : ℤ)) / lamStar ^ 2
        else -(2 : ℝ) ^ (2 - (N : ℤ)) / lamStar ^ 2 := by
  intro lamStar; have hp_all := prod_cos_two_pi_mul_div N
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (Nat.dvd_of_mod_eq_zero h) hN] at hp_all
  have hp_ne : (∏ j : Fin N, fCos N j) ≠ 0 := by
    rw [hp_all]; split_ifs <;> [positivity; exact neg_ne_zero.mpr (by positivity)]
  have hlam_ne : lamStar ≠ 0 := fun h0 ↦ hp_ne (Finset.prod_eq_zero (Finset.mem_univ jStar) h0)
  refine ⟨hlam_ne, ?_⟩; let R := Finset.univ.filter fun k : Fin N ↦ k ≠ jStar ∧ k ≠ jStar'
  change (∏ k ∈ R, (-fCos N k)) = _
  have hR_eq : R = (Finset.univ.erase jStar).erase jStar' := filter_ne_pair_eq_erase jStar jStar'
  have hfull : lamStar ^ 2 * (∏ k ∈ R, fCos N k) = ∏ k : Fin N, fCos N k := by
    have h1 := Finset.mul_prod_erase Finset.univ (fCos N) (Finset.mem_univ jStar)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase jStar) (fCos N)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jStar'⟩)
    have hlam' : fCos N jStar' = lamStar := hcos.symm
    have hlam0 : fCos N jStar = lamStar := rfl
    rw [hR_eq, ← h1, ← h2, hlam', hlam0]; ring
  have hlam2_ne : lamStar ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
  rw [Finset.prod_neg, hR_eq, card_erase_two hne]; apply mul_left_cancel₀ hlam2_ne
  rw [← mul_assoc, mul_comm (lamStar ^ 2) ((-1 : ℝ) ^ (N - 2)), mul_assoc, ← hR_eq,
    hfull, hp_all]
  split_ifs with hodd
  · obtain ⟨q, _⟩ := Nat.odd_iff.mpr hodd
    rw [Odd.neg_one_pow (⟨q - 1, by omega⟩ : Odd (N - 2))]; field_simp [hlam2_ne]
  · obtain ⟨q, _⟩ := Nat.not_odd_iff_even.mp (fun ho ↦ hodd (Nat.odd_iff.mp ho))
    rw [Even.neg_one_pow (⟨q - 1, by omega⟩ : Even (N - 2))]; field_simp [hlam2_ne]

/-- For even `N ≥ 2` (`N ≠ 0`) and any symmetric non-fixed pair `(jStar, -jStar)` (`jStar ≠ 0`,
`jStar ≠ -jStar`), the top even quadratic-in-`δ` coefficient `d_{N-2}` vanishes identically. -/
theorem minSpacingCoeffD_sub_two_eq_zero {N : ℕ} [NeZero N] (hEven : Even N) (hN : 2 ≤ N)
    {jStar : Fin N} (hj0 : jStar ≠ 0) (hjne : jStar ≠ -jStar) :
    minSpacingCoeffD N jStar (-jStar) (N - 2) = 0 := by
  have _ := hN; rw [minSpacingCoeffD_apply, minSpacingPolyD_eq_sum_unitTracePoly hjne,
    coeff_finset_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_; rw [Polynomial.coeff_C_mul]
  obtain ⟨hjS, hnjS⟩ := (Finset.mem_filter.mp hS).2
  by_cases hcard : S.card = 2
  · have hSeq : S = {jStar, -jStar} := eq_pair_of_card_two hcard hjne hjS hnjS
    have hneg_val : ((-jStar : Fin N) : ℕ) = N - (jStar : ℕ) := by
      have : (jStar : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have := jStar.isLt; rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m, hm⟩ := hEven; have hEven' : Even N := ⟨m, hm⟩
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · rw [hSeq, unitTracePoly_pair_of_even hEven' hlt, ite_eq_right (by
        rw [hneg_val, Nat.not_odd_iff_even]; exact ⟨m - (jStar : ℕ), by omega⟩),
        Polynomial.coeff_zero, mul_zero]
    · rw [hSeq, Finset.pair_comm jStar (-jStar), unitTracePoly_pair_of_even hEven' hgt,
        ite_eq_right (by rw [hneg_val, Nat.not_odd_iff_even]; exact ⟨(jStar : ℕ) - m, by omega⟩),
        Polynomial.coeff_zero, mul_zero]
  · have hleN : S.card ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    rw [coeff_unitTracePoly_eq_zero S (Or.inl (by omega)), mul_zero]

/-- The constant coefficient `c_0 = minSpacingCoeffC N jStar jStar' 0` vanishes for every
`N ≠ 0` and all `jStar, jStar' : Fin N`. -/
theorem minSpacingCoeffC_zero_eq_zero {N : ℕ} [NeZero N] (jStar jStar' : Fin N) :
    minSpacingCoeffC N jStar jStar' 0 = 0 := by
  rw [minSpacingCoeffC_eq_sum_card jStar jStar' (NeZero.pos N)]
  exact Finset.sum_eq_zero fun S hS ↦ by
    obtain ⟨hcard, hjS, _⟩ := (Finset.mem_filter.mp hS).2
    exact absurd ((Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)) ▸
      Finset.mem_univ jStar) hjS

/-- Whenever `jStar` and `jStar'` are distinct and non-adjacent on `Fin N` (`N ≠ 0`,
`jStar + 1 ≠ jStar'`, `jStar' + 1 ≠ jStar`), `c_2 = minSpacingCoeffC N jStar jStar' 2 = 0`. -/
theorem minSpacingCoeffC_two_eq_zero {N : ℕ} [NeZero N] {jStar jStar' : Fin N}
    (hne : jStar ≠ jStar') (hadj₁ : jStar + 1 ≠ jStar') (hadj₂ : jStar' + 1 ≠ jStar) :
    minSpacingCoeffC N jStar jStar' 2 = 0 := by
  have hN4 : 4 ≤ N := by
    by_contra hlt
    have h2N := two_le_of_ne hne
    have hv1 := fin_val_one (N := N) h2N
    have h1 : ((jStar + 1 : Fin N) : ℕ) = ((jStar : ℕ) + 1) % N := by rw [Fin.val_add, hv1]
    have h2 : ((jStar' + 1 : Fin N) : ℕ) = ((jStar' : ℕ) + 1) % N := by rw [Fin.val_add, hv1]
    have hne' : (jStar : ℕ) ≠ (jStar' : ℕ) := Fin.val_ne_of_ne hne
    have ha1' : ((jStar + 1 : Fin N) : ℕ) ≠ (jStar' : ℕ) := Fin.val_ne_of_ne hadj₁
    have ha2' : ((jStar' + 1 : Fin N) : ℕ) ≠ (jStar : ℕ) := Fin.val_ne_of_ne hadj₂
    interval_cases N <;> omega
  have h1v := fin_val_one (N := N) (by omega)
  have h1ne0 : (1 : Fin N) ≠ 0 := fun h ↦ by rw [h] at h1v; simp at h1v
  have hj_m1_ne_j : jStar - 1 ≠ jStar := fun h ↦ h1ne0 (sub_eq_self.mp h)
  have hj_ne_p1 : jStar ≠ jStar + 1 := fun h ↦ h1ne0 (add_eq_left.mp h.symm)
  have hj_m1_ne_j' : jStar - 1 ≠ jStar' := fun h ↦ hadj₂ (by rw [← h, sub_add_cancel])
  rw [minSpacingCoeffC_eq_sum_card jStar jStar' (by omega)]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  obtain ⟨hcard, hjS, hj'S⟩ := (Finset.mem_filter.mp hS).2
  obtain rfl : S = (Finset.univ.erase jStar).erase jStar' := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj'S (h ▸ hx),
      Finset.mem_erase.mpr ⟨fun h ↦ hjS (h ▸ hx), Finset.mem_univ x⟩⟩)
    (by rw [card_erase_two hne]; omega)
  rw [unitTracePoly_eq_zero_of_isolated (by omega) hjS
      (Finset.mem_erase.mpr ⟨hj_m1_ne_j', Finset.mem_erase.mpr ⟨hj_m1_ne_j, Finset.mem_univ _⟩⟩)
      (Finset.mem_erase.mpr ⟨hadj₁, Finset.mem_erase.mpr ⟨hj_ne_p1.symm, Finset.mem_univ _⟩⟩),
    Polynomial.coeff_zero, mul_zero]

/-- Exact two-factor cancellation expression `S` in the `c_4` coefficient around
`(jStar, jStar')`. -/
noncomputable def minSpacingFactorS (N : ℕ) [NeZero N] (jStar jStar' : Fin N) : ℝ :=
  ((Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
      Real.cos (2 * Real.pi * ((jStar' + 1 : Fin N) : ℝ) / N)) +
    (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
      Real.cos (2 * Real.pi * ((jStar' - 1 : Fin N) : ℝ) / N))) *
  ((Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
      Real.cos (2 * Real.pi * ((jStar + 1 : Fin N) : ℝ) / N)) +
    (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
      Real.cos (2 * Real.pi * ((jStar - 1 : Fin N) : ℝ) / N)))

/-- Definitional equation for `minSpacingFactorS`. -/
theorem minSpacingFactorS_def (N : ℕ) [NeZero N] (jStar jStar' : Fin N) :
    minSpacingFactorS N jStar jStar' =
      ((Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
          Real.cos (2 * Real.pi * ((jStar' + 1 : Fin N) : ℝ) / N)) +
        (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
          Real.cos (2 * Real.pi * ((jStar' - 1 : Fin N) : ℝ) / N))) *
      ((Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
          Real.cos (2 * Real.pi * ((jStar + 1 : Fin N) : ℝ) / N)) +
        (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
          Real.cos (2 * Real.pi * ((jStar - 1 : Fin N) : ℝ) / N))) := by rfl

/-- Whenever `cos(2π jStar / N) = cos(2π jStar' / N) = λ_*` (`N ≠ 0`),
`minSpacingFactorS N jStar jStar' = 16 * λ_*^2 * sin^4(π / N)`. -/
theorem minSpacingFactorS_eq {N : ℕ} [NeZero N] {jStar jStar' : Fin N}
    (hcos : Real.cos (2 * Real.pi * (jStar : ℝ) / N) =
      Real.cos (2 * Real.pi * (jStar' : ℝ) / N)) :
    minSpacingFactorS N jStar jStar' =
      16 * Real.cos (2 * Real.pi * (jStar : ℝ) / N) ^ 2 * Real.sin (Real.pi / N) ^ 4 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcos_p1 (z : Fin N) : fCos N (z + 1) = Real.cos (2 * Real.pi * ((z : ℝ) + 1) / N) := by
    by_cases hN1 : N = 1
    · subst hN1; simp [fCos, Subsingleton.elim z 0, Real.cos_two_pi]
    · have h1v := fin_val_one (N := N) (by have := NeZero.pos N; omega)
      by_cases hlt : (z : ℕ) + 1 < N
      · rw [fCos, show ((z + 1 : Fin N) : ℝ) = (z : ℝ) + 1 by
          exact_mod_cast (Fin.val_add z 1).trans (by rw [h1v, Nat.mod_eq_of_lt hlt])]
      · have hzN : (z : ℕ) + 1 = N := by have := z.isLt; omega
        rw [fCos, Nat.cast_eq_zero.mpr ((Fin.val_add z 1).trans (by rw [h1v, hzN, Nat.mod_self])),
          show (z : ℝ) + 1 = N by exact_mod_cast hzN]; simp [hNne, Real.cos_two_pi]
  have hcos_m1 (z : Fin N) : fCos N (z - 1) = Real.cos (2 * Real.pi * ((z : ℝ) - 1) / N) := by
    by_cases hN1 : N = 1
    · subst hN1; simp [fCos, Subsingleton.elim z 0, Real.cos_neg, Real.cos_two_pi]
    · have h1v := fin_val_one (N := N) (by have := NeZero.pos N; omega)
      by_cases hz0 : (z : ℕ) = 0
      · obtain rfl : z = 0 := Fin.ext hz0
        have hu1 : (⟨N - 1, by have := NeZero.pos N; omega⟩ : Fin N) + 1 = 0 := Fin.ext (by
          rw [Fin.val_add, h1v]; dsimp
          rw [Nat.sub_add_cancel (NeZero.pos N), Nat.mod_self])
        rw [fCos, show (((0 : Fin N) - 1 : Fin N) : ℕ) = N - 1 from
            by rw [← eq_sub_of_add_eq hu1],
          Nat.cast_sub (NeZero.pos N), Nat.cast_one, Fin.val_zero, Nat.cast_zero, zero_sub,
          show 2 * Real.pi * ((N : ℝ) - 1) / N = 2 * Real.pi - 2 * Real.pi * 1 / N by
            field_simp [hNne], Real.cos_two_pi_sub,
          show 2 * Real.pi * (-1 : ℝ) / N = -(2 * Real.pi * 1 / N) by ring, Real.cos_neg]
      · have hu1 : (⟨(z : ℕ) - 1, by have := z.isLt; omega⟩ : Fin N) + 1 = z := Fin.ext (by
          rw [Fin.val_add, h1v]; dsimp
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt z.isLt])
        rw [fCos, show ((z - 1 : Fin N) : ℕ) = (z : ℕ) - 1 from by rw [← eq_sub_of_add_eq hu1],
          Nat.cast_sub (by omega : 1 ≤ (z : ℕ)), Nat.cast_one]
  set lamStar := fCos N jStar
  have hsingle (j : Fin N) (hj : Real.cos (2 * Real.pi * (j : ℝ) / N) = lamStar) :
      (lamStar - fCos N (j + 1)) + (lamStar - fCos N (j - 1)) =
        4 * lamStar * Real.sin (Real.pi / N) ^ 2 := by
    rw [hcos_p1 j, hcos_m1 j,
      show 2 * Real.pi * ((j : ℝ) + 1) / N = 2 * Real.pi * (j : ℝ) / N + 2 * (Real.pi / N)
        by ring,
      show 2 * Real.pi * ((j : ℝ) - 1) / N = 2 * Real.pi * (j : ℝ) / N - 2 * (Real.pi / N)
        by ring,
      Real.cos_add, Real.cos_sub, hj, Real.cos_two_mul']
    linear_combination -2 * lamStar * Real.sin_sq_add_cos_sq (Real.pi / N)
  rw [minSpacingFactorS_def, hsingle jStar' hcos.symm, hsingle jStar rfl]; ring

private lemma unitTracePoly_compl_two_pairs {N : ℕ} [NeZero N] (hN : 5 ≤ N) {a b : Fin N}
    (hcard : ({a, a + 1, b, b + 1} : Finset (Fin N)).card = 4) :
    unitTracePoly N ({a, a + 1, b, b + 1} : Finset (Fin N))ᶜ =
      Polynomial.C (1 / 16 : ℝ) * Polynomial.X ^ 4 := by
  let T : Finset (Fin N) := {a, a + 1, b, b + 1}
  have hTc_card : (Tᶜ).card = N - 4 := by rw [Finset.card_compl, Fintype.card_fin, hcard]
  obtain ⟨s₀, hs₀⟩ : (Tᶜ).Nonempty := Finset.card_pos.mp (by omega)
  let S' := Finset.univ.filter fun x : Fin N ↦ x + s₀ ∈ Tᶜ
  have h0 : (0 : Fin N) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hs₀⟩
  have hS'_card : S'.card = N - 4 := by rw [card_shift_filter, hTc_card]
  let a' := a - s₀; let b' := b - s₀
  have hmem (x : Fin N) : x ∉ S' ↔ x = a' ∨ x = a' + 1 ∨ x = b' ∨ x = b' + 1 := by
    have hiff (y : Fin N) : x + s₀ = y ↔ x = y - s₀ :=
      ⟨eq_sub_of_add_eq, fun h ↦ by rw [h, sub_add_cancel]⟩
    simp only [S', T, a', b', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      not_not, Finset.mem_insert, Finset.mem_singleton, hiff a, hiff (a + 1), hiff b,
      hiff (b + 1), add_sub_right_comm]
  have hT'_card : ({a', a' + 1, b', b' + 1} : Finset (Fin N)).card = 4 := by
    rw [show ({a', a' + 1, b', b' + 1} : Finset (Fin N)) = S'ᶜ from by
      ext x; simp [Finset.mem_compl, hmem x], Finset.card_compl, Fintype.card_fin, hS'_card]
    omega
  have hdisj : Disjoint ({a', a' + 1} : Finset (Fin N)) {b', b' + 1} := by
    by_contra hnd; obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
    have hpos := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩
    have hcu := Finset.card_union_add_card_inter ({a', a' + 1} : Finset (Fin N)) {b', b' + 1}
    rw [show ({a', a' + 1} ∪ {b', b' + 1} : Finset (Fin N)) = {a', a' + 1, b', b' + 1} from by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
      hT'_card] at hcu
    have := Finset.card_le_two (a := a') (b := a' + 1)
    have := Finset.card_le_two (a := b') (b := b' + 1); omega
  have h1val := fin_val_one (N := N) (by omega)
  have h1ne0 : (1 : Fin N) ≠ 0 := fun h ↦ by rw [h] at h1val; simp at h1val
  have hev_pair {i u : Fin N} (hu0 : u + 1 ≠ 0) (hi1 : i ≠ u + 1) :
      Even ((({u, u + 1} : Finset (Fin N)).filter fun x : Fin N ↦ (x : ℕ) < (i : ℕ)).card) := by
    have hu_val : ((u + 1 : Fin N) : ℕ) = (u : ℕ) + 1 := by
      have hlt : (u : ℕ) + 1 < N := by
        by_contra hge; have huN : (u : ℕ) + 1 = N := by have := u.isLt; omega
        exact hu0 (Fin.ext (by rw [Fin.val_add, h1val, huN, Nat.mod_self]; rfl))
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hi_ne : (i : ℕ) ≠ (u : ℕ) + 1 := fun h ↦ hi1 (Fin.ext (h.trans hu_val.symm))
    have h1 : ((u + 1 : Fin N) : ℕ) < (i : ℕ) ↔ (u : ℕ) < (i : ℕ) := by rw [hu_val]; omega
    by_cases hlt : (u : ℕ) < (i : ℕ)
    · rw [Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (fun h ↦ h ▸ hlt) (fun h ↦ (Finset.mem_singleton.mp h ▸ h1.mpr hlt)),
        Finset.card_pair fun h ↦ h1ne0 (add_eq_left.mp h.symm)]; exact ⟨1, rfl⟩
    · rw [Finset.filter_eq_empty_iff.mpr fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (fun h ↦ h ▸ hlt) (fun h ↦ Finset.mem_singleton.mp h ▸ mt h1.mp hlt),
        Finset.card_empty]; exact Even.zero
  have hall : ∀ i ∈ S', Even (countC S' (i : ℕ)) := fun i hi ↦ by
    rw [countC_def, show (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < (i : ℕ) ∧ x ∉ S') =
        (({a', a' + 1} : Finset (Fin N)).filter fun x : Fin N ↦ (x : ℕ) < (i : ℕ)) ∪
          (({b', b' + 1} : Finset (Fin N)).filter fun x : Fin N ↦ (x : ℕ) < (i : ℕ)) from by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem x,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    exact Even.add
      (hev_pair (fun h ↦ (hmem 0).mpr (by simp [h]) h0) (fun h ↦ (hmem i).mpr (by simp [h]) hi))
      (hev_pair (fun h ↦ (hmem 0).mpr (by simp [h]) h0) (fun h ↦ (hmem i).mpr (by simp [h]) hi))
  rw [unitTracePoly_shift (Tᶜ) s₀, show (Finset.univ.filter fun x : Fin N ↦
    x + s₀ ∈ Tᶜ) = S' from rfl, unitTracePoly_of_zero_mem h0, show N - S'.card = 4 by omega,
    ite_eq_left ⟨hall, ⟨2, rfl⟩⟩]; congr 1; norm_num

/-- Repaired quartic coefficient formula (`c_4`): whenever the six indices
`{jStar - 1, jStar, jStar + 1, jStar' - 1, jStar', jStar' + 1}` in `Fin N` (`N ≠ 0`) are
pairwise distinct (cardinality `6`), `minSpacingCoeffC N jStar jStar' 4` equals `(1 / 16)`
times the product of `λ_* - cos(2π j / N)` outside those six indices times
`minSpacingFactorS N jStar jStar'`. -/
theorem minSpacingCoeffC_four_eq {N : ℕ} [NeZero N] {jStar jStar' : Fin N}
    (hcard : ({jStar - 1, jStar, jStar + 1, jStar' - 1, jStar', jStar' + 1} :
      Finset (Fin N)).card = 6) :
    minSpacingCoeffC N jStar jStar' 4 = (1 / 16 : ℝ) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ ({jStar - 1, jStar, jStar + 1,
          jStar' - 1, jStar', jStar' + 1} : Finset (Fin N))),
        (Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (j : ℝ) / N))) *
      minSpacingFactorS N jStar jStar' := by
  let v : Fin 6 → Fin N := ![jStar - 1, jStar, jStar + 1, jStar' - 1, jStar', jStar' + 1]
  let Six : Finset (Fin N) := {jStar - 1, jStar, jStar + 1, jStar' - 1, jStar', jStar' + 1}
  have hSix_im : Finset.univ.image v = Six := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Six,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, v], fun hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  have hv_inj : Function.Injective v := fun i j hij ↦
    (Finset.card_image_iff.mp (by rw [hSix_im, hcard, Finset.card_univ, Fintype.card_fin]))
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hN6 : 6 ≤ N := by have := Finset.card_le_univ Six; rwa [Fintype.card_fin, hcard] at this
  set lamStar := fCos N jStar; let u (i : Fin N) := lamStar - fCos N i
  let Base := Finset.univ.filter fun j : Fin N ↦ j ∉ Six
  let T (p q : Bool) : Finset (Fin N) :=
    {if p then jStar else jStar - 1, if p then jStar + 1 else jStar,
     if q then jStar' else jStar' - 1, if q then jStar' + 1 else jStar'}
  let idx (p q : Bool) : Finset (Fin 6) :=
    {if p then 1 else 0, if p then 2 else 1, if q then 4 else 3, if q then 5 else 4}
  let rem (p q : Bool) : Fin 6 × Fin 6 := (if p then 0 else 2, if q then 3 else 5)
  have hT_im (p q : Bool) : (idx p q).image v = T p q := by
    cases p <;> cases q <;> simp [idx, T, v]
  have hT_card (p q : Bool) : (T p q).card = 4 := by
    rw [← hT_im, Finset.card_image_of_injective _ hv_inj]; cases p <;> cases q <;> decide
  have hT_eval (p q : Bool) : (∏ i ∈ (T p q)ᶜ, u i) * (unitTracePoly N (T p q)ᶜ).coeff 4 =
      (1 / 16 : ℝ) * (∏ j ∈ Base, u j) * u (v (rem p q).1) * u (v (rem p q).2) := by
    have hcomp : insert (v (rem p q).1) (insert (v (rem p q).2) Base) = (T p q)ᶜ := by
      ext x; simp only [Base, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, ← hSix_im, ← hT_im, Finset.mem_image]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (rfl | rfl | h) ⟨i, hi, heq⟩
        · have := hv_inj heq; subst this; revert hi; cases p <;> cases q <;> decide
        · have := hv_inj heq; subst this; revert hi; cases p <;> cases q <;> decide
        · exact h ⟨i, heq⟩
      · by_cases hm : ∃ i, v i = x
        · obtain ⟨i, rfl⟩ := hm; have hni : i ∉ idx p q := fun hi ↦ hx ⟨i, hi, rfl⟩
          rcases (by revert hni; cases p <;> cases q <;> fin_cases i <;> decide :
            i = (rem p q).1 ∨ i = (rem p q).2) with rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
        · exact Or.inr (Or.inr hm)
    have hne12 : v (rem p q).1 ≠ v (rem p q).2 := fun h ↦ by
      have := hv_inj h; revert this; cases p <;> cases q <;> decide
    have hnotB (k : Fin 6) : v k ∉ Base := by simp [Base, ← hSix_im]
    have hpoly : unitTracePoly N (T p q)ᶜ = Polynomial.C (1 / 16 : ℝ) * Polynomial.X ^ 4 := by
      have hsub : T p q = {if p then jStar else jStar - 1, (if p then jStar else jStar - 1) + 1,
          if q then jStar' else jStar' - 1, (if q then jStar' else jStar' - 1) + 1} := by
        cases p <;> cases q <;> simp [T]
      rw [hsub]; exact unitTracePoly_compl_two_pairs (by omega) (hsub ▸ hT_card p q)
    rw [hpoly, ← hcomp, Finset.prod_insert (by simp [hne12, hnotB]), Finset.prod_insert (hnotB _),
      coeff_C_mul_X_pow_self]; ring
  let Four : Finset (Finset (Fin N)) := Finset.univ.image fun pq : Bool × Bool ↦ (T pq.1 pq.2)ᶜ
  have hFour_inj : Function.Injective fun pq : Bool × Bool ↦ (T pq.1 pq.2)ᶜ := by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    have h1 : idx p₁ q₁ = idx p₂ q₂ := Finset.image_injective hv_inj
      (by rw [hT_im, hT_im]; exact compl_inj_iff.mp h)
    revert h1; cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂ <;> decide
  rw [minSpacingCoeffC_eq_sum_card jStar jStar' (by omega), Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ Four)]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hFour_inj h]
    have hcond (pq : Bool × Bool) : (T pq.1 pq.2)ᶜ.card = N - 4 ∧
        jStar ∉ (T pq.1 pq.2)ᶜ ∧ jStar' ∉ (T pq.1 pq.2)ᶜ :=
      ⟨by rw [Finset.card_compl, Fintype.card_fin, hT_card],
       by simp only [Finset.mem_compl, not_not]; cases pq.1 <;> simp [T],
       by simp only [Finset.mem_compl, not_not]; cases pq.2 <;> simp [T]⟩
    have hv_val : v 0 = jStar - 1 ∧ v 2 = jStar + 1 ∧ v 3 = jStar' - 1 ∧ v 5 = jStar' + 1 :=
      ⟨rfl, rfl, rfl, rfl⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [ite_eq_left (hcond (true, true)), ite_eq_left (hcond (true, false)),
      ite_eq_left (hcond (false, true)), ite_eq_left (hcond (false, false)),
      hT_eval true true, hT_eval true false, hT_eval false true, hT_eval false false,
      minSpacingFactorS_def]
    dsimp only [rem, u, lamStar]; simp only [↓reduceIte, Bool.false_eq_true, hv_val]; ring
  · intro S _ hnotFour; by_cases hcond : S.card = N - 4 ∧ jStar ∉ S ∧ jStar' ∉ S
    · rw [ite_eq_left hcond]
      by_cases hiso1 : jStar - 1 ∈ S ∧ jStar + 1 ∈ S
      · rw [unitTracePoly_eq_zero_of_isolated (by omega) hcond.2.1 hiso1.1 hiso1.2,
          Polynomial.coeff_zero, mul_zero]
      · by_cases hiso2 : jStar' - 1 ∈ S ∧ jStar' + 1 ∈ S
        · rw [unitTracePoly_eq_zero_of_isolated (by omega) hcond.2.2 hiso2.1 hiso2.2,
            Polynomial.coeff_zero, mul_zero]
        · exfalso; apply hnotFour
          have hSc : (Sᶜ).card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hcond.1]; omega
          have hjc := Finset.mem_compl.mpr hcond.2.1
          have hj'c := Finset.mem_compl.mpr hcond.2.2
          obtain ⟨p, hp⟩ : ∃ p : Bool, (if p then jStar + 1 else jStar - 1) ∈ Sᶜ :=
            (not_and_or.mp hiso1).elim (fun h ↦ ⟨false, Finset.mem_compl.mpr h⟩)
              (fun h ↦ ⟨true, Finset.mem_compl.mpr h⟩)
          obtain ⟨q, hq⟩ : ∃ q : Bool, (if q then jStar' + 1 else jStar' - 1) ∈ Sᶜ :=
            (not_and_or.mp hiso2).elim (fun h ↦ ⟨false, Finset.mem_compl.mpr h⟩)
              (fun h ↦ ⟨true, Finset.mem_compl.mpr h⟩)
          refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_univ _, ?_⟩
          have hsub : T p q ⊆ Sᶜ := fun x hx ↦ by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;>
              first | cases p <;> assumption | cases q <;> assumption
          rw [← (Finset.eq_of_subset_of_card_le hsub (by rw [hSc, hT_card])).symm, compl_compl]
    · rw [ite_eq_right hcond]

/-! ### Top-Degree Coefficients `c_N`, `c_{N-1}`, `c_{N-2}` and Leading-Balance Equations -/

/-- Closed-form top degree coefficient `c_N = minSpacingCoeffC N jStar jStar' N` for `N ≠ 0`. -/
theorem minSpacingCoeffC_self {N : ℕ} [NeZero N] (jStar jStar' : Fin N) :
    minSpacingCoeffC N jStar jStar' N =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then -(2 : ℝ) ^ (1 - (N : ℤ))
      else -(2 : ℝ) ^ (2 - (N : ℤ)) := by
  have hNpos : 1 ≤ N := NeZero.pos N
  rw [minSpacingCoeffC_apply, minSpacingTruncPoly_eq_sum_unitTracePoly, Polynomial.coeff_sub,
    coeff_C_mul_X_pow_self, coeff_finset_sum,
    Finset.sum_eq_single ∅ _ fun h ↦ absurd (Finset.mem_univ ∅) h]
  · rw [Finset.prod_empty, map_one, one_mul, unitTracePoly_empty]
    rcases Nat.even_or_odd N with ⟨q, hq⟩ | ⟨q, _⟩
    · rw [ite_eq_left ⟨q, hq⟩, coeff_C_mul_X_pow_self, show N / 2 = q by omega,
        neg_quarter_pow_eq, show -(2 * (q : ℤ)) = -(N : ℤ) by omega]
      have h1N : (2 : ℝ) ^ (1 - (N : ℤ)) = 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one]
      by_cases h4 : N % 4 = 0
      · rw [ite_eq_left h4, Even.neg_one_pow (⟨N / 4, by omega⟩ : Even q), one_mul, h1N, sub_self]
      · obtain ⟨m, rfl⟩ : Odd q := by rw [Nat.odd_iff]; omega
        rw [ite_eq_right h4, ite_eq_right (by omega : N % 2 ≠ 1), h1N, Odd.neg_one_pow ⟨m, rfl⟩,
          show (2 : ℝ) ^ (2 - (N : ℤ)) = 4 * (2 : ℝ) ^ (-(N : ℤ)) by
            rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]; norm_num]; ring
    · simp [show ¬Even N by rw [Nat.not_even_iff_odd]; exact ⟨q, by omega⟩,
        show N % 4 ≠ 0 by omega, show N % 2 = 1 by omega]
  · intro S _ hSne
    have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    rw [Polynomial.coeff_C_mul, coeff_unitTracePoly_eq_zero S (Or.inl (by omega)), mul_zero]

/-- Exact subleading coefficient `c_{N-1}` for odd `N`: sum of `λ_* - cos(2π k / N)` over
`k ∉ {jStar, jStar'}` times `(-1)^((N - 1) / 2) * 2^(1 - N)`. -/
theorem minSpacingCoeffC_sub_one_odd {N : ℕ} (hOdd : Odd N) (jStar jStar' : Fin N) :
    minSpacingCoeffC N jStar jStar' (N - 1) =
      (-1 : ℝ) ^ ((N - 1) / 2) * (2 : ℝ) ^ (1 - (N : ℤ)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ≠ jStar ∧ k ≠ jStar'),
          (Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (k : ℝ) / N)) := by
  obtain ⟨q, _⟩ := hOdd; have : NeZero N := ⟨by omega⟩
  rw [minSpacingCoeffC_eq_sum_card jStar jStar' (by omega), show N - (N - 1) = 1 by omega]
  have hunit1 (k : Fin N) : (unitTracePoly N {k}).coeff (N - 1) =
      (-1 : ℝ) ^ ((N - 1) / 2) * (2 : ℝ) ^ (1 - (N : ℤ)) := by
    rw [unitTracePoly_shift {k} k,
      show (Finset.univ.filter fun x : Fin N ↦ x + k ∈ ({k} : Finset (Fin N))) = {0} from by
        ext x; simp [add_eq_right],
      unitTracePoly_of_zero_mem (Finset.mem_singleton_self (0 : Fin N)), Finset.card_singleton,
      ite_eq_left ⟨fun i hi ↦ by simp [Finset.mem_singleton.mp hi, countC_def], ⟨q, by omega⟩⟩,
      coeff_C_mul_X_pow_self, neg_quarter_pow_eq, show (N - 1) / 2 = q by omega,
      show -(2 * (q : ℤ)) = 1 - (N : ℤ) by omega]
  have hbij := Finset.sum_bij (s := Finset.univ.filter fun k : Fin N ↦ k ≠ jStar ∧ k ≠ jStar')
    (t := Finset.univ.filter fun S : Finset (Fin N) ↦ S.card = 1 ∧ jStar ∉ S ∧ jStar' ∉ S)
    (f := fun k ↦ (fCos N jStar - fCos N k) * (unitTracePoly N {k}).coeff (N - 1))
    (g := fun S ↦ (∏ i ∈ S, (fCos N jStar - fCos N i)) * (unitTracePoly N S).coeff (N - 1))
    (fun k _ ↦ {k})
    (fun k hk ↦ by obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2; simp [h1.symm, h2.symm])
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun S hS ↦ by
      obtain ⟨hc1, hjS, hj'S⟩ := (Finset.mem_filter.mp hS).2
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc1; simp only [Finset.mem_singleton] at hjS hj'S
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hjS, Ne.symm hj'S⟩, rfl⟩)
    (fun k _ ↦ by rw [Finset.prod_singleton])
  rw [← hbij, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hunit1 k]; ring

/-- Closed-form evaluation `c_{N-1} = (-1)^((N - 1) / 2) * 2^(1 - N) * N * λ_*` for odd `N`
when `jStar ≠ jStar'` share the same cosine `λ_* = cos(2π jStar / N)`. -/
theorem minSpacingCoeffC_sub_one_odd_eq_mul {N : ℕ} (hOdd : Odd N) {jStar jStar' : Fin N}
    (hne : jStar ≠ jStar')
    (hcos : Real.cos (2 * Real.pi * (jStar : ℝ) / N) =
      Real.cos (2 * Real.pi * (jStar' : ℝ) / N)) :
    minSpacingCoeffC N jStar jStar' (N - 1) =
      (-1 : ℝ) ^ ((N - 1) / 2) * (2 : ℝ) ^ (1 - (N : ℤ)) * (N : ℝ) *
        Real.cos (2 * Real.pi * (jStar : ℝ) / N) := by
  have hN2 : 2 ≤ N := two_le_of_ne hne
  set lamStar := fCos N jStar
  have hsum_cos : (∑ k : Fin N, fCos N k) = 0 := by
    have htr := trace_harperOp hN2 0 0 1
    rw [harperOp_def, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul,
      cosAngleOp_eq_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sum] at htr
    exact Complex.ofReal_injective (htr.trans Complex.ofReal_zero.symm)
  have h1 := Finset.add_sum_erase Finset.univ (fCos N) (Finset.mem_univ jStar)
  have h2 := Finset.add_sum_erase (Finset.univ.erase jStar) (fCos N)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jStar'⟩)
  rw [minSpacingCoeffC_sub_one_odd hOdd jStar jStar', filter_ne_pair_eq_erase,
    Finset.sum_sub_distrib, Finset.sum_const, card_erase_two hne, nsmul_eq_mul,
    Nat.cast_sub hN2, Nat.cast_ofNat,
    show (∑ k ∈ (Finset.univ.erase jStar).erase jStar', fCos N k) = -2 * lamStar by
      linarith [show fCos N jStar' = lamStar from hcos.symm]]
  ring

/-- Repaired subleading coefficient `c_{N-2}` for even `N ≥ 4`: ordered double sum over pairs
`k' < k` outside `{jStar, jStar'}` with `k - k'` odd. -/
theorem minSpacingCoeffC_sub_two_even {N : ℕ} (hEven : Even N) (hN : 4 ≤ N)
    (jStar jStar' : Fin N) :
    minSpacingCoeffC N jStar jStar' (N - 2) =
      (-1 : ℝ) ^ ((N - 2) / 2) * (2 : ℝ) ^ (2 - (N : ℤ)) *
        ∑ k : Fin N,
          ∑ k' ∈ Finset.univ.filter (fun k' : Fin N ↦
              k' < k ∧ k ≠ jStar ∧ k ≠ jStar' ∧ k' ≠ jStar ∧ k' ≠ jStar' ∧
                Odd ((k : ℕ) - (k' : ℕ))),
            (Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (k : ℝ) / N)) *
              (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
                Real.cos (2 * Real.pi * (k' : ℝ) / N)) := by
  obtain ⟨m, hm⟩ := hEven; have hEven' : Even N := ⟨m, hm⟩; have : NeZero N := ⟨by omega⟩
  set lamStar := fCos N jStar; let u (i : Fin N) : ℝ := lamStar - fCos N i
  rw [minSpacingCoeffC_eq_sum_card jStar jStar' (by omega), show N - (N - 2) = 2 by omega]
  have hbij := Finset.sum_bij (s := Finset.univ.filter fun p : Fin N × Fin N ↦
        p.2 < p.1 ∧ p.1 ≠ jStar ∧ p.1 ≠ jStar' ∧ p.2 ≠ jStar ∧ p.2 ≠ jStar')
    (t := Finset.univ.filter fun S : Finset (Fin N) ↦ S.card = 2 ∧ jStar ∉ S ∧ jStar' ∉ S)
    (f := fun p ↦ (u p.1 * u p.2) * (unitTracePoly N {p.2, p.1}).coeff (N - 2))
    (g := fun S ↦ (∏ i ∈ S, u i) * (unitTracePoly N S).coeff (N - 2))
    (fun p _ ↦ {p.2, p.1})
    (fun _ hp ↦ by
      obtain ⟨hlt, h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hp).2
      simp [Finset.card_pair (Fin.ne_of_lt hlt), h1.symm, h2.symm, h3.symm, h4.symm])
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 : (p₁.2 : ℕ) < (p₁.1 : ℕ) := (Finset.mem_filter.mp hp₁).2.1
      have h2 : (p₂.2 : ℕ) < (p₂.1 : ℕ) := (Finset.mem_filter.mp hp₂).2.1
      have hb1 : p₁.2 ∈ ({p₂.2, p₂.1} : Finset (Fin N)) := heq ▸ by simp
      have ha1 : p₁.1 ∈ ({p₂.2, p₂.1} : Finset (Fin N)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb1 ha1
      rcases hb1 with hb1 | hb1 <;> rcases ha1 with ha1 | ha1
      exacts [absurd (hb1 ▸ ha1 ▸ h1) (lt_irrefl _), Prod.ext ha1 hb1,
        absurd (hb1 ▸ ha1 ▸ h1) (lt_asymm h2), absurd (hb1 ▸ ha1 ▸ h1) (lt_irrefl _)])
    (fun S hS ↦ by
      obtain ⟨hc2, hjS, hj'S⟩ := (Finset.mem_filter.mp hS).2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hjS hj'S
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨(y, x), by simp [h, hjS.2.symm, hj'S.2.symm, hjS.1.symm, hj'S.1.symm], rfl⟩
      · exact ⟨(x, y), by simp [h, hjS.1.symm, hj'S.1.symm, hjS.2.symm, hj'S.2.symm],
          Finset.pair_comm y x⟩)
    (fun p hp ↦ by
      rw [Finset.prod_pair (Fin.ne_of_lt (Finset.mem_filter.mp hp).2.1), mul_comm (u p.2)])
  rw [← hbij, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  by_cases hb : k' < k ∧ k ≠ jStar ∧ k ≠ jStar' ∧ k' ≠ jStar ∧ k' ≠ jStar'
  · rw [ite_eq_left hb, unitTracePoly_pair_of_even hEven' hb.1]
    by_cases hodd : Odd ((k : ℕ) - (k' : ℕ))
    · rw [ite_eq_left hodd, ite_eq_left ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, hodd⟩,
        coeff_C_mul_X_pow_self, neg_quarter_pow_eq,
        show -(2 * (((N - 2) / 2 : ℕ) : ℤ)) = 2 - (N : ℤ) by omega]
      dsimp [u, lamStar]; ring
    · rw [ite_eq_right hodd, ite_eq_right (fun h ↦ hodd h.2.2.2.2.2),
        Polynomial.coeff_zero, mul_zero]
  · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩]

private lemma balance_sq_iff {c E lamStar : ℝ} (hc : c ≠ 0) (hE : 0 ≤ E) (hlam : lamStar ≠ 0)
    (δ : ℝ) : c * E ^ 2 + δ ^ 2 * (-c / lamStar ^ 2) = 0 ↔ |δ| = E * |lamStar| := by
  have h2 := pow_ne_zero 2 hlam
  have h1 : c * E ^ 2 + δ ^ 2 * (-c / lamStar ^ 2) = 0 ↔ δ ^ 2 = (E * lamStar) ^ 2 := by
    rw [mul_pow]; exact ⟨fun h ↦ (div_eq_iff h2).mp (mul_left_cancel₀ hc
      (by linear_combination -h : c * (δ ^ 2 / lamStar ^ 2) = c * E ^ 2)),
      fun h ↦ by rw [h]; field_simp [h2]; ring⟩
  rw [h1, sq_eq_sq_iff_abs_eq_abs, abs_mul, abs_of_nonneg hE]

/-- Even-`N` (`N % 4 = 2`) leading balance equation for the minimum-spacing splitting `δ`. -/
theorem minSpacing_even_balance_iff {N : ℕ} (hN : N % 4 = 2) {ε lamStar : ℝ}
    (hε : 0 ≤ ε) (hlam : lamStar ≠ 0) (δ : ℝ) :
    (2 : ℝ) ^ (2 - (N : ℤ)) * ε ^ (N - 2) +
        δ ^ 2 * (-(2 : ℝ) ^ (2 - (N : ℤ)) / lamStar ^ 2) = 0 ↔
      |δ| = ε ^ ((N - 2) / 2) * |lamStar| := by
  rw [show ε ^ (N - 2) = (ε ^ ((N - 2) / 2)) ^ 2 by
    rw [← pow_mul, show (N - 2) / 2 * 2 = N - 2 by omega]]
  exact balance_sq_iff (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 - (N : ℤ))).ne'
    (pow_nonneg hε _) hlam δ

/-- Quarter-turn cosine identity at `N = 4 * m + 2`:
`cos(2π m / (4m + 2)) = sin(π / (4m + 2))`. -/
theorem cos_quarter_four_mul_add_two (m : ℕ) :
    Real.cos (2 * Real.pi * (m : ℝ) / (4 * m + 2 : ℕ)) =
      Real.sin (Real.pi / (4 * m + 2 : ℕ)) := by
  have hpos : (0 : ℝ) < (4 * m + 2 : ℕ) := by positivity
  rw [show 2 * Real.pi * (m : ℝ) / (4 * m + 2 : ℕ) = Real.pi / 2 - Real.pi / (4 * m + 2 : ℕ) by
    push_cast; field_simp [hpos.ne']; ring, Real.cos_pi_div_two_sub]

/-- Odd-`N` leading-order balance equation for the minimum-spacing splitting `δ`. -/
theorem minSpacing_odd_balance_iff {N : ℕ} (hOdd : Odd N) {ε lamStar : ℝ}
    (hε : 0 ≤ ε) (hlam : lamStar ≠ 0) (δ : ℝ) :
    (2 : ℝ) ^ (1 - (N : ℤ)) * Real.pi * ε ^ (N - 1) +
        δ ^ 2 * (-(2 : ℝ) ^ (1 - (N : ℤ)) / lamStar ^ 2) = 0 ↔
      |δ| = Real.sqrt Real.pi * ε ^ ((N - 1) / 2) * |lamStar| := by
  obtain ⟨q, _⟩ := hOdd
  rw [show (2 : ℝ) ^ (1 - (N : ℤ)) * Real.pi * ε ^ (N - 1) =
      (2 : ℝ) ^ (1 - (N : ℤ)) * (Real.sqrt Real.pi * ε ^ ((N - 1) / 2)) ^ 2 by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, ← pow_mul,
      show (N - 1) / 2 * 2 = N - 1 by omega]; ring]
  exact balance_sq_iff (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 - (N : ℤ))).ne'
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hε _)) hlam δ

/-! ### Genuine-Carrier Counterexamples for Minimum-Spacing Algebraic Discrepancies -/

/-- At `N = 5` and `ε = 1 / 2`, `matC (1 / 2) ^ (2 * 0 + 1)` does not equal
`((-1)^0 * ((1 / 2) / 2)^0) • matD 5 (cos(2π / 5)) j` for any site `j : Fin 5`. -/
theorem matC_pow_one_ne_matD_five (j : Fin 5) :
    matC (1 / 2) ^ (2 * 0 + 1) ≠
      ((-1 : ℂ) ^ (0 : ℕ) * (((1 / 2 : ℝ) : ℂ) / 2) ^ (0 : ℕ)) •
        matD 5 (Real.cos (2 * Real.pi / 5)) j := by
  intro heq; have h10 := congr_fun (congr_fun heq 1) 0; simp at h10

/-- At `N = 7`, `(jStar, jStar') = (2, 5)`, and `ε = 1 / 2`, the quartic coefficient
`minSpacingCoeffC 7 2 5 4` does not equal the expression with `-((1 / 2)^2 / 4)` in place of
`1 / 16`. -/
theorem minSpacingCoeffC_four_seven_ne_paper_prefactor :
    let lamStar := Real.cos (2 * Real.pi * ((2 : Fin 7) : ℝ) / 7)
    minSpacingCoeffC 7 2 5 4 ≠
      -((1 / 2 : ℝ) ^ 2 / 4) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 7 ↦
            j ∉ ({(2 : Fin 7) - 1, 2, 2 + 1, (5 : Fin 7) - 1, 5, 5 + 1} : Finset (Fin 7))),
          (lamStar - Real.cos (2 * Real.pi * (j : ℝ) / 7))) *
        minSpacingFactorS 7 2 5 := by
  intro lamStar heq
  have hcos : fCos 7 2 = fCos 7 5 := by
    dsimp [fCos]
    rw [show 2 * Real.pi * 5 / 7 = 2 * Real.pi - 2 * Real.pi * 2 / 7 by ring, Real.cos_two_pi_sub]
  rw [minSpacingCoeffC_four_eq (by decide), minSpacingFactorS_eq hcos,
    show (Finset.univ.filter (fun j : Fin 7 ↦ j ∉ ({(2 : Fin 7) - 1, 2, 2 + 1,
      (5 : Fin 7) - 1, 5, 5 + 1} : Finset (Fin 7)))) = {0} by decide] at heq
  simp only [Finset.prod_singleton, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
    Real.cos_zero, Nat.cast_ofNat] at heq
  change (1 / 16 : ℝ) * (lamStar - 1) * (16 * lamStar ^ 2 * Real.sin (Real.pi / 7) ^ 4) =
    -((1 / 2 : ℝ) ^ 2 / 4) * (lamStar - 1) *
      (16 * lamStar ^ 2 * Real.sin (Real.pi / 7) ^ 4) at heq
  have hlam : lamStar = Real.cos (2 * Real.pi * 2 / 7) := rfl
  have hneg : lamStar < 0 := hlam ▸ Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hnz : (lamStar - 1) * (16 * lamStar ^ 2 * Real.sin (Real.pi / 7) ^ 4) ≠ 0 :=
    mul_ne_zero (by linarith) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hneg.ne))
      (pow_ne_zero 4 hsin.ne'))
  exact hnz ((mul_eq_zero.mp (by linear_combination heq : (1 / 8 : ℝ) *
    ((lamStar - 1) * (16 * lamStar ^ 2 * Real.sin (Real.pi / 7) ^ 4)) = 0)).resolve_left
    (by norm_num))

/-- At `N = 6` and `(jStar, jStar') = (2, 4)`, `minSpacingCoeffC 6 2 4 4` (`= 9 / 64`) does not
equal the unordered double sum without `k' < k` (`= 9 / 32`). -/
theorem minSpacingCoeffC_sub_two_six_ne_unordered_sum :
    let lamStar := Real.cos (2 * Real.pi * ((2 : Fin 6) : ℝ) / 6)
    minSpacingCoeffC 6 2 4 4 ≠
      (-1 : ℝ) ^ ((6 - 2) / 2) * (2 : ℝ) ^ (2 - (6 : ℤ)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin 6 ↦ k ≠ 2 ∧ k ≠ 4),
          ∑ k' ∈ Finset.univ.filter (fun k' : Fin 6 ↦
              k' ≠ 2 ∧ k' ≠ 4 ∧ Odd (((k : ℕ) : ℤ) - (k' : ℕ))),
            (lamStar - Real.cos (2 * Real.pi * (k : ℝ) / 6)) *
              (lamStar - Real.cos (2 * Real.pi * (k' : ℝ) / 6)) := by
  intro lamStar heq
  let c6 : Fin 6 → ℝ := fun k ↦ match k with
    | 0 => 1 | 1 => 1 / 2 | 2 => -1 / 2 | 3 => -1 | 4 => -1 / 2 | 5 => 1 / 2
  have hcos (k : Fin 6) : Real.cos (2 * Real.pi * (k : ℝ) / 6) = c6 k := by
    fin_cases k <;> dsimp only [c6]
    · simp
    · rw [show 2 * Real.pi * (1 : ℕ) / 6 = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
    · rw [show 2 * Real.pi * (2 : ℕ) / 6 = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · rw [show 2 * Real.pi * (3 : ℕ) / 6 = Real.pi by push_cast; ring, Real.cos_pi]
    · rw [show 2 * Real.pi * (4 : ℕ) / 6 =
        2 * Real.pi - (Real.pi - Real.pi / 3) by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · rw [show 2 * Real.pi * (5 : ℕ) / 6 = 2 * Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
  rw [minSpacingCoeffC_sub_two_even (N := 6) ⟨3, rfl⟩ (by decide) 2 4] at heq
  dsimp only [lamStar] at heq
  simp only [Nat.cast_ofNat, Finset.sum_filter, Fin.sum_univ_six, hcos] at heq
  dsimp only [c6] at heq; norm_num [Int.odd_iff, Nat.odd_iff] at heq

end Papers.arxiv_2507_11696
