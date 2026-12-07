module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Papers.arxiv_2510_17209.GeneralizedEta

import PaperLib.NumberTheory.ModularForms.EtaMultiplier
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Robins's Modularity Theorem on $\Gamma_1(N)$

This module proves Robins's modularity theorem (Theorem 2.1) for generalized Dedekind eta-products
of level $N$ on the congruence subgroup $\Gamma_1(N)$, corresponding to Section 2.2 of Chen and Xu
(*On Bilateral Multiple Sums and Rogers--Ramanujan Type Identities*, `arXiv:2510.17209v5`,
SIGMA 22 (2026), 038):

1. **Normalized $\Gamma_1(N)$ multiplier parity cancellation**:
   `robins_normalized_parity_term` and `generalizedEtaProduct_smul_normalized`, showing that for
   any $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_1(N)$ normalized so that
   $48 N \mid b$, $48 N \mid c$, $c > 0$, and $d > 0$ odd, the Petersson--Knopp / Siegel-function
   root-of-unity multipliers reduce to $(-1)$-powers whose total exponent is an even integer linear
   combination of Robins's two congruence sums.
2. **Coset reduction and full $\Gamma_1(N)$-invariance (Theorem 2.1)**:
   `generalizedEtaProduct_smul_eq` and `slashWeightZero_generalizedEtaProduct` (using Mathlib's
   `ModularForm.SLAction` weight-zero slash `∣[(0 : ℤ)]`), reducing an arbitrary
   $\gamma \in \Gamma_1(N)$ to the normalized case via right multiplication by powers of the
   parabolic generators $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
   $L_N = \begin{pmatrix} 1 & 0 \\ N & 1 \end{pmatrix}$.

## Main declarations

* `Papers.arxiv_2510_17209.generalizedEtaProduct_smul_eq`: Theorem 2.1 ($\Gamma_1(N)$-invariance
  of level-$N$ generalized Dedekind eta-products under Robins's conditions).
* `Papers.arxiv_2510_17209.slashWeightZero_generalizedEtaProduct`: weight-zero slash-operator
  formulation `f ∣[(0 : ℤ)] γ = f` (via Mathlib's `ModularForm.SLAction`) for all
  $\gamma \in \Gamma_1(N)$.

## Source correspondence

Corresponds to Theorem 2.1 (`\label{Thm-2.1}`, Robins 1994 Theorem 3) in Section 2.2 of
`sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22 (2026), 038).
-/

public section

namespace Papers.arxiv_2510_17209

open Complex CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularGroup Subgroup TauCeti
open _root_.UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Real

section RobinsModularityProof

private lemma coe_SL_smul_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
  have hdet_pos : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  rw [show γ • τ = (γ : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
  simp [num, denom]

private lemma denom_SL_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [denom]

private lemma mul_lowerMat_zero_zero (A : SL(2, ℤ)) (m : ℤ) :
    (A * lowerMat m) 0 0 = A 0 0 + A 0 1 * m := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp

private lemma mul_lowerMat_zero_one (A : SL(2, ℤ)) (m : ℤ) :
    (A * lowerMat m) 0 1 = A 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp

private lemma mul_lowerMat_one_zero (A : SL(2, ℤ)) (m : ℤ) :
    (A * lowerMat m) 1 0 = A 1 0 + A 1 1 * m := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp

private lemma mul_lowerMat_one_one (A : SL(2, ℤ)) (m : ℤ) :
    (A * lowerMat m) 1 1 = A 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp

private lemma forall_smul_eq_iff_mul_right {f : ℍ → ℂ} {B : SL(2, ℤ)}
    (hB : ∀ τ : ℍ, f (B • τ) = f τ) (A : SL(2, ℤ)) :
    (∀ τ : ℍ, f ((A * B) • τ) = f τ) ↔ ∀ τ : ℍ, f (A • τ) = f τ := by
  have hB_inv : ∀ τ : ℍ, f (B⁻¹ • τ) = f τ := fun τ ↦ by
    have h := hB (B⁻¹ • τ)
    rw [smul_inv_smul] at h
    exact h.symm
  refine ⟨fun h τ ↦ ?_, fun h τ ↦ by rw [mul_smul, h, hB]⟩
  have h1 := h (B⁻¹ • τ)
  rwa [mul_smul, smul_inv_smul, hB_inv] at h1

private lemma smul_zpow_eq_of_smul_eq {f : ℍ → ℂ} {B : SL(2, ℤ)}
    (hB : ∀ τ : ℍ, f (B • τ) = f τ) (n : ℤ) (τ : ℍ) :
    f (B ^ n • τ) = f τ := by
  have hnat : ∀ {M : SL(2, ℤ)}, (∀ z : ℍ, f (M • z) = f z) →
      ∀ (k : ℕ) (z : ℍ), f (M ^ k • z) = f z := by
    intro M hM k
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [pow_succ', mul_smul, hM, ih]
  have hB_inv : ∀ z : ℍ, f (B⁻¹ • z) = f z := fun z ↦ by
    have h := hB (B⁻¹ • z)
    rw [smul_inv_smul] at h
    exact h.symm
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa [zpow_natCast] using hnat hB k τ
  · simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using hnat hB_inv k τ

private lemma dvd_sub_one_of_zmod_eq_one {N : ℕ} {x : ℤ} (hx : (x : ZMod N) = 1) :
    (N : ℤ) ∣ x - 1 :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub 1 x N).mp (by simpa using hx.symm)

private lemma odd_intCast_of_odd {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  obtain ⟨k, rfl⟩ := hn
  exact ⟨k, by push_cast; ring⟩

private lemma zpow_neg_one_finset_prod {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    (∏ i ∈ s, (-1 : ℂ) ^ e i) = (-1 : ℂ) ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (by norm_num), ih]

private lemma neg_one_zpow_add_two_mul (x y : ℤ) :
    (-1 : ℂ) ^ (x + 2 * y) = (-1 : ℂ) ^ x := by
  rw [zpow_add₀ (by norm_num), _root_.zpow_mul (-1 : ℂ) 2 y]
  simp

/-- The Jacobi symbol `(2 / d)` cast to `ℂ` for odd `d > 0` equals `(-1) ^ ((d ^ 2 - 1) / 8)`. -/
private lemma jacobiSym_two_eq_neg_one_zpow {d : ℤ} (hd_pos : 0 < d) (hd_odd : Odd d) :
    (jacobiSym 2 d.natAbs : ℂ) = (-1 : ℂ) ^ ((d ^ 2 - 1) / 8) := by
  set n : ℕ := d.natAbs
  have hd_nat : Odd n := Int.natAbs_odd.mpr hd_odd
  have hn_eq : (n : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
  rw [jacobiSym.at_two hd_nat]
  have hχ : (ZMod.χ₈ n : ℤ) =
      if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 :=
    ZMod.χ₈_nat_eq_if_mod_eight n
  have hχ_c : ((ZMod.χ₈ n : ℤ) : ℂ) = (-1 : ℂ) ^ ((d ^ 2 - 1) / 8) := by
    rw [hχ]
    have hmod2 : n % 2 ≠ 0 := by have := Nat.odd_iff.mp hd_nat; omega
    rw [ite_eq_right hmod2]
    set q : ℕ := n / 8
    set rem : ℕ := n % 8
    have hn_div : n = 8 * q + rem := (Nat.div_add_mod n 8).symm
    have hd_div : d = 8 * (q : ℤ) + (rem : ℤ) := by rw [← hn_eq, hn_div]; push_cast; ring
    have hrem_cases : rem = 1 ∨ rem = 3 ∨ rem = 5 ∨ rem = 7 := by
      have := Nat.odd_iff.mp hd_nat; omega
    rcases hrem_cases with hr | hr | hr | hr
    · have hsq : (d ^ 2 - 1) / 8 = 2 * (4 * (q : ℤ) ^ 2 + (q : ℤ)) := by
        have : d ^ 2 - 1 = 8 * (2 * (4 * (q : ℤ) ^ 2 + (q : ℤ))) := by rw [hd_div, hr]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hr, hsq, _root_.zpow_mul]; simp
    · have hsq : (d ^ 2 - 1) / 8 = 2 * (4 * (q : ℤ) ^ 2 + 3 * (q : ℤ)) + 1 := by
        have : d ^ 2 - 1 = 8 * (2 * (4 * (q : ℤ) ^ 2 + 3 * (q : ℤ)) + 1) := by
          rw [hd_div, hr]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hr, hsq, zpow_add₀ (by norm_num), _root_.zpow_mul]; simp
    · have hsq : (d ^ 2 - 1) / 8 = 2 * (4 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 1) + 1 := by
        have : d ^ 2 - 1 = 8 * (2 * (4 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 1) + 1) := by
          rw [hd_div, hr]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hr, hsq, zpow_add₀ (by norm_num), _root_.zpow_mul]; simp
    · have hsq : (d ^ 2 - 1) / 8 = 2 * (4 * (q : ℤ) ^ 2 + 7 * (q : ℤ) + 3) := by
        have : d ^ 2 - 1 = 8 * (2 * (4 * (q : ℤ) ^ 2 + 7 * (q : ℤ) + 3)) := by
          rw [hd_div, hr]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hr, hsq, _root_.zpow_mul]; simp
  exact hχ_c

private lemma periodicBernoulli_two_half {δ g : ℕ} (hg0 : 0 < g) (h2g : 2 * g = δ) :
    Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) = -1 / 12 := by
  apply Rat.cast_injective (α := ℝ)
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0.ne'
  have hδ_eq : (δ : ℝ) = 2 * (g : ℝ) := by exact_mod_cast h2g.symm
  rw [Real.periodicBernoulli_ratCast, Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]
  push_cast
  rw [hδ_eq, show (g : ℝ) / (2 * (g : ℝ)) = 1 / 2 by field_simp [hg_ne],
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩, _root_.bernoulliFun_two]
  norm_num

/-- Universal parity identity relating the $\Gamma_1(N)$ multiplier sign exponents at a normalized
matrix ($48 N \mid b$, $48 N \mid c$, $d > 0$ odd) to a fixed integer linear combination of
Robins's two congruence sums. -/
private lemma robins_normalized_parity_term {N δ g : ℕ} (hδ_dvd : δ ∣ N) (hg0 : 0 < g)
    (hgd : g < δ) {d uN : ℤ} (hd_odd : Odd d) (hd_eq : d - 1 = (N : ℤ) * uN) :
    let α : ℤ := 3 * (N : ℤ) * (uN % 2)
    let β : ℤ := 6 * (((d - 1) / 2) % 2) + 12 * (((d ^ 2 - 1) / 8) % 2)
    let qδ : ℕ := N / δ
    if 2 * g = δ then
      ∃ E : ℤ,
        ((α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) +
          (β : ℚ) * (qδ : ℚ) * (1 / 6 : ℚ)) / 2 = (E : ℚ) ∧
        Even (E - (d ^ 2 - 1) / 8)
    else
      ∃ E : ℤ,
        (α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) +
          (β : ℚ) * (qδ : ℚ) * (1 / 6 : ℚ) = (E : ℚ) ∧
        Even (E - ((d - 1) / 2 + (g : ℤ) * (qδ : ℤ) * uN)) := by
  intro α β qδ
  have hδ_pos : 0 < δ := lt_trans hg0 hgd
  have hN_mul : δ * qδ = N := Nat.mul_div_cancel' hδ_dvd
  have hN_int : (N : ℤ) = (δ : ℤ) * (qδ : ℤ) := by exact_mod_cast hN_mul.symm
  obtain ⟨kd, hkd⟩ := hd_odd
  have hd_sub_even : 2 * kd = (N : ℤ) * uN := by linarith
  set b1 : ℤ := ((d - 1) / 2) % 2
  set b2 : ℤ := ((d ^ 2 - 1) / 8) % 2
  have hβ_eq : β = 6 * b1 + 12 * b2 := rfl
  have hb1_par : Even (((d - 1) / 2) - b1) := by
    dsimp only [b1]; exact ⟨((d - 1) / 2) / 2, by omega⟩
  have hb2_par : Even (((d ^ 2 - 1) / 8) - b2) := by
    dsimp only [b2]; exact ⟨((d ^ 2 - 1) / 8) / 2, by omega⟩
  split_ifs with h2g
  · rw [periodicBernoulli_two_half hg0 h2g]
    rcases Int.even_or_odd uN with ⟨tu, htu⟩ | ⟨tu, htu⟩
    · have hu_mod : uN % 2 = 0 := by omega
      have hα0 : α = 0 := by dsimp only [α]; rw [hu_mod, mul_zero]
      have hd1_div : (d - 1) / 2 = 2 * ((g : ℤ) * (qδ : ℤ) * tu) := by
        have h1 : d - 1 = 2 * (2 * ((g : ℤ) * (qδ : ℤ) * tu)) := by
          rw [hd_eq, hN_int, ← h2g, htu]; push_cast; ring
        rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
      have hb1_0 : b1 = 0 := by
        dsimp only [b1]; rw [hd1_div, Int.mul_emod_right]
      refine ⟨(qδ : ℤ) * b2, ?_, ?_⟩
      · rw [hβ_eq, hα0, hb1_0]; push_cast; ring
      · rcases Nat.even_or_odd qδ with ⟨tq, htq⟩ | ⟨tq, htq⟩
        · have hd8 : 8 ∣ d - 1 := ⟨(g : ℤ) * (tq : ℤ) * tu, by
            rw [hd_eq, hN_int, ← h2g, htq, htu]; push_cast; ring⟩
          obtain ⟨w8, hw8⟩ := hd8
          have hd2_even : Even ((d ^ 2 - 1) / 8) := by
            have hd_w : d = 8 * w8 + 1 := by linarith
            have hsq : d ^ 2 - 1 = 8 * (2 * (4 * w8 ^ 2 + w8)) := by rw [hd_w]; ring
            rw [hsq, Int.mul_ediv_cancel_left _ (by decide)]
            exact ⟨4 * w8 ^ 2 + w8, by ring⟩
          have hb2_0 : b2 = 0 := by
            obtain ⟨z, hz⟩ := hd2_even; dsimp only [b2]; omega
          rw [hb2_0, mul_zero, zero_sub]
          exact hd2_even.neg
        · obtain ⟨z, hz⟩ := hb2_par
          refine ⟨(tq : ℤ) * b2 - z, ?_⟩
          rw [htq]; push_cast; linarith
    · have hu_mod : uN % 2 = 1 := by omega
      have hα1 : α = 3 * (N : ℤ) := by dsimp only [α]; rw [hu_mod, mul_one]
      have hd1_val : (d - 1) / 2 = (g : ℤ) * (qδ : ℤ) * (2 * tu + 1) := by
        have h1 : d - 1 = 2 * ((g : ℤ) * (qδ : ℤ) * (2 * tu + 1)) := by
          rw [hd_eq, hN_int, ← h2g, htu]; push_cast; ring
        rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
      have hnum_even : 2 ∣ -(g : ℤ) ^ 2 * (qδ : ℤ) + (qδ : ℤ) * b1 := by
        rcases Nat.even_or_odd qδ with ⟨tq, htq⟩ | ⟨tq, htq⟩
        · exact ⟨(tq : ℤ) * (b1 - (g : ℤ) ^ 2), by rw [htq]; push_cast; ring⟩
        · rcases Nat.even_or_odd g with ⟨tg, htg⟩ | ⟨tg, htg⟩
          · have hb1_0 : b1 = 0 := by
              dsimp only [b1]
              rw [hd1_val, htg]; push_cast
              rw [show ((tg : ℤ) + (tg : ℤ)) * (qδ : ℤ) * (2 * tu + 1) =
                  2 * ((tg : ℤ) * (qδ : ℤ) * (2 * tu + 1)) by ring, Int.mul_emod_right]
            exact ⟨-2 * (tg : ℤ) ^ 2 * (qδ : ℤ), by rw [hb1_0, htg]; push_cast; ring⟩
          · have hb1_1 : b1 = 1 := by
              dsimp only [b1]
              rw [hd1_val, htg, htq]; push_cast
              rw [show (2 * (tg : ℤ) + 1) * (2 * (tq : ℤ) + 1) * (2 * tu + 1) =
                  1 + ((2 * (tg : ℤ) * (tq : ℤ) * (2 * tu + 1) + (tg : ℤ) * (2 * tu + 1) +
                    (tq : ℤ) * (2 * tu + 1) + tu) * 2) by ring,
                Int.add_mul_emod_self_right]
              decide
            exact ⟨-2 * (tg : ℤ) * ((tg : ℤ) + 1) * (qδ : ℤ), by rw [hb1_1, htg]; push_cast; ring⟩
      obtain ⟨h_half, hh_half⟩ := hnum_even
      refine ⟨h_half + (qδ : ℤ) * b2, ?_, ?_⟩
      · rw [hβ_eq, hα1, hN_int, ← h2g]
        have hcast : (-(g : ℚ) ^ 2 * (qδ : ℚ) + (qδ : ℚ) * (b1 : ℚ)) = 2 * (h_half : ℚ) := by
          exact_mod_cast hh_half
        push_cast
        linear_combination hcast / 2
      · rcases Nat.even_or_odd qδ with ⟨tq, htq⟩ | ⟨tq, htq⟩
        · have hb1_0 : b1 = 0 := by
            dsimp only [b1]
            rw [hd1_val, htq]; push_cast
            rw [show (g : ℤ) * ((tq : ℤ) + (tq : ℤ)) * (2 * tu + 1) =
                2 * ((g : ℤ) * (tq : ℤ) * (2 * tu + 1)) by ring, Int.mul_emod_right]
          have hh_eq : h_half = -(g : ℤ) ^ 2 * (tq : ℤ) := by
            rw [htq, hb1_0] at hh_half; push_cast at hh_half; linarith
          have hd8_eq : (d ^ 2 - 1) / 8 =
              (g : ℤ) * (tq : ℤ) * (2 * tu + 1) *
                (1 + 2 * (g : ℤ) * (tq : ℤ) * (2 * tu + 1)) := by
            have hd_f : d = 1 + 4 * ((g : ℤ) * (tq : ℤ) * (2 * tu + 1)) := by
              rw [← sub_add_cancel d 1, hd_eq, hN_int, ← h2g, htq, htu]; push_cast; ring
            have hsq : d ^ 2 - 1 = 8 * ((g : ℤ) * (tq : ℤ) * (2 * tu + 1) *
                (1 + 2 * (g : ℤ) * (tq : ℤ) * (2 * tu + 1))) := by rw [hd_f]; ring
            rw [hsq, Int.mul_ediv_cancel_left _ (by decide)]
          rw [hh_eq, hd8_eq, htq]; push_cast
          rcases Nat.even_or_odd g with ⟨tg, htg⟩ | ⟨tg, htg⟩
          · rw [htg]; push_cast
            exact ⟨-2 * (tg : ℤ) ^ 2 * (tq : ℤ) + (tq : ℤ) * b2 -
              (tg : ℤ) * (tq : ℤ) * (2 * tu + 1) *
                (1 + 4 * (tg : ℤ) * (tq : ℤ) * (2 * tu + 1)), by ring⟩
          · rw [htg]; push_cast
            exact ⟨(tq : ℤ) * (-2 * (tg : ℤ) ^ 2 - 2 * (tg : ℤ) - 1 + b2 -
              (tg : ℤ) * (2 * tu + 1) - tu -
              (2 * (tg : ℤ) + 1) ^ 2 * (tq : ℤ) * (2 * tu + 1) ^ 2), by ring⟩
        · have hh_even : Even h_half := by
            rcases Nat.even_or_odd g with ⟨tg, htg⟩ | ⟨tg, htg⟩
            · have hb1_0 : b1 = 0 := by
                dsimp only [b1]
                rw [hd1_val, htg]; push_cast
                rw [show ((tg : ℤ) + (tg : ℤ)) * (qδ : ℤ) * (2 * tu + 1) =
                    2 * ((tg : ℤ) * (qδ : ℤ) * (2 * tu + 1)) by ring, Int.mul_emod_right]
              have hh_eq : h_half = -2 * (tg : ℤ) ^ 2 * (qδ : ℤ) := by
                rw [hb1_0, htg] at hh_half; push_cast at hh_half; linarith
              exact ⟨-(tg : ℤ) ^ 2 * (qδ : ℤ), by linarith⟩
            · have hb1_1 : b1 = 1 := by
                dsimp only [b1]
                rw [hd1_val, htg, htq]; push_cast
                rw [show (2 * (tg : ℤ) + 1) * (2 * (tq : ℤ) + 1) * (2 * tu + 1) =
                    1 + ((2 * (tg : ℤ) * (tq : ℤ) * (2 * tu + 1) + (tg : ℤ) * (2 * tu + 1) +
                      (tq : ℤ) * (2 * tu + 1) + tu) * 2) by ring,
                  Int.add_mul_emod_self_right]
                decide
              have hh_eq : h_half = -2 * (tg : ℤ) * ((tg : ℤ) + 1) * (qδ : ℤ) := by
                rw [hb1_1, htg] at hh_half; push_cast at hh_half; linarith
              exact ⟨-(tg : ℤ) * ((tg : ℤ) + 1) * (qδ : ℤ), by linarith⟩
          obtain ⟨zh, hzh⟩ := hh_even
          obtain ⟨zb, hzb⟩ := hb2_par
          refine ⟨zh + (tq : ℤ) * b2 - zb, ?_⟩
          rw [htq]; push_cast; linarith
  · have hp2 : Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) =
        ((6 * (g : ℤ) ^ 2 - 6 * (g : ℤ) * (δ : ℤ) + (δ : ℤ) ^ 2 : ℤ) : ℚ) /
          (6 * (δ : ℚ) ^ 2) := by
      apply Rat.cast_injective (α := ℝ)
      have hδ_pos' : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ_pos
      have hδ_ne : (δ : ℝ) ≠ 0 := hδ_pos'.ne'
      have hlo : (0 : ℝ) ≤ (g : ℝ) / (δ : ℝ) := div_nonneg (Nat.cast_nonneg g) hδ_pos'.le
      have hhi : (g : ℝ) / (δ : ℝ) < 1 := (div_lt_one hδ_pos').mpr (Nat.cast_lt.mpr hgd)
      rw [Real.periodicBernoulli_ratCast, Real.periodicBernoulli_eq_bernoulliFun_fract (by simp)]
      push_cast
      rw [Int.fract_eq_self.mpr ⟨hlo, hhi⟩, _root_.bernoulliFun_two]
      field_simp [hδ_ne]
    rw [hp2]
    rcases Int.even_or_odd uN with ⟨tu, htu⟩ | ⟨tu, htu⟩
    · have hu_mod : uN % 2 = 0 := by omega
      have hα0 : α = 0 := by dsimp only [α]; rw [hu_mod, mul_zero]
      refine ⟨(qδ : ℤ) * b1 + 2 * (qδ : ℤ) * b2, ?_, ?_⟩
      · rw [hβ_eq, hα0]; push_cast; ring
      · rcases Nat.even_or_odd qδ with ⟨tq, htq⟩ | ⟨tq, htq⟩
        · have hd1_even : Even ((d - 1) / 2) := by
            have h1 : d - 1 = 2 * (2 * ((δ : ℤ) * (tq : ℤ) * tu)) := by
              rw [hd_eq, hN_int, htq, htu]; push_cast; ring
            rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
            exact ⟨(δ : ℤ) * (tq : ℤ) * tu, by ring⟩
          obtain ⟨zd, hzd⟩ := hd1_even
          refine ⟨(tq : ℤ) * b1 + 2 * (tq : ℤ) * b2 - zd - (g : ℤ) * (qδ : ℤ) * tu, ?_⟩
          rw [htq, htu]; push_cast; linarith
        · obtain ⟨zb1, hzb1⟩ := hb1_par
          refine ⟨(tq : ℤ) * b1 + (qδ : ℤ) * b2 - zb1 - (g : ℤ) * (qδ : ℤ) * tu, ?_⟩
          rw [htq, htu]; push_cast; linarith
    · have hu_mod : uN % 2 = 1 := by omega
      have hα1 : α = 3 * (N : ℤ) := by dsimp only [α]; rw [hu_mod, mul_one]
      have hN_even : Even N := by
        by_contra hN_odd
        have hodd_prod : Odd ((N : ℤ) * uN) :=
          (odd_intCast_of_odd (Nat.not_even_iff_odd.mp hN_odd)).mul ⟨tu, htu⟩
        rw [← hd_sub_even] at hodd_prod
        exact Int.not_even_iff_odd.mpr hodd_prod ⟨kd, by ring⟩
      obtain ⟨hN2, hhN2⟩ := hN_even
      have hhN2_int : (δ : ℤ) * (qδ : ℤ) = 2 * (hN2 : ℤ) := by
        rw [← hN_int]; exact_mod_cast hhN2.trans (two_mul hN2).symm
      set E : ℤ := 3 * (qδ : ℤ) * (g : ℤ) * ((g : ℤ) - (δ : ℤ)) + (δ : ℤ) * (hN2 : ℤ) +
        (qδ : ℤ) * b1 + 2 * (qδ : ℤ) * b2
      refine ⟨E, ?_, ?_⟩
      · have hδ_ne : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hδ_pos.ne'
        have h2_q : (δ : ℚ) * (qδ : ℚ) = 2 * (hN2 : ℚ) := by exact_mod_cast hhN2_int
        calc (α : ℚ) * (δ : ℚ) *
                (((6 * (g : ℤ) ^ 2 - 6 * (g : ℤ) * (δ : ℤ) + (δ : ℤ) ^ 2 : ℤ) : ℚ) /
                  (6 * (δ : ℚ) ^ 2)) +
              (β : ℚ) * (qδ : ℚ) * (1 / 6 : ℚ)
            = ((3 * ((δ : ℚ) * (qδ : ℚ)) * (δ : ℚ) *
                  (6 * (g : ℚ) ^ 2 - 6 * (g : ℚ) * (δ : ℚ)) +
                3 * (2 * (hN2 : ℚ)) * (δ : ℚ) ^ 3) / (6 * (δ : ℚ) ^ 2)) +
              ((6 * (b1 : ℚ) + 12 * (b2 : ℚ)) * (qδ : ℚ) * (1 / 6 : ℚ)) := by
              rw [hα1, hβ_eq]; push_cast
              rw [show (N : ℚ) = (δ : ℚ) * (qδ : ℚ) by exact_mod_cast hN_int, ← h2_q]
              ring
          _ = (E : ℚ) := by
              dsimp only [E]; push_cast; field_simp [hδ_ne]; ring
      · have hd1_val : (d - 1) / 2 = (hN2 : ℤ) * (2 * tu + 1) := by
          have h1 : d - 1 = 2 * ((hN2 : ℤ) * (2 * tu + 1)) := by
            rw [hd_eq, hN_int, hhN2_int, htu]; ring
          rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
        have hg_sq : Even ((g : ℤ) * ((g : ℤ) - 1)) := by
          simpa using Int.even_mul_pred_self (g : ℤ)
        obtain ⟨zg, hzg⟩ := hg_sq
        obtain ⟨zb1, hzb1⟩ := hb1_par
        dsimp only [E]
        rcases Nat.even_or_odd qδ with ⟨tq, htq⟩ | ⟨tq, htq⟩
        · rcases Nat.even_or_odd δ with ⟨tδ, htδ⟩ | ⟨tδ, htδ⟩
          · have hhN2_ev : (hN2 : ℤ) = 2 * (tδ : ℤ) * (tq : ℤ) := by
              rw [htδ, htq] at hhN2_int; push_cast at hhN2_int; linarith
            rw [hhN2_ev, hd1_val, hhN2_ev, htq, htδ, htu]; push_cast
            refine ⟨3 * (tq : ℤ) * (g : ℤ) * ((g : ℤ) - 2 * (tδ : ℤ)) +
              2 * (tδ : ℤ) ^ 2 * (tq : ℤ) + (tq : ℤ) * b1 + 2 * (tq : ℤ) * b2 -
              (tδ : ℤ) * (tq : ℤ) * (2 * tu + 1) - (g : ℤ) * (tq : ℤ) * (2 * tu + 1), by ring⟩
          · rw [hd1_val, htq, htδ, htu]; push_cast
            refine ⟨3 * (tq : ℤ) * (g : ℤ) * ((g : ℤ) - (2 * (tδ : ℤ) + 1)) +
              (tδ : ℤ) * (hN2 : ℤ) + (tq : ℤ) * b1 + 2 * (tq : ℤ) * b2 - (hN2 : ℤ) * tu -
              (g : ℤ) * (tq : ℤ) * (2 * tu + 1), by ring⟩
        · have htδ_even : Even δ := by
            by_contra hδ_odd
            have hodd_N : Odd (δ * qδ) :=
              (Nat.not_even_iff_odd.mp hδ_odd).mul ⟨tq, htq⟩
            rw [hN_mul] at hodd_N
            exact (Nat.not_even_iff_odd.mpr hodd_N) ⟨hN2, hhN2⟩
          obtain ⟨tδ, htδ⟩ := htδ_even
          have htδ' : δ = 2 * tδ := by omega
          refine ⟨3 * (qδ : ℤ) * zg - 3 * (qδ : ℤ) * (g : ℤ) * (tδ : ℤ) +
            (tδ : ℤ) * (hN2 : ℤ) + (tq : ℤ) * b1 - zb1 + (qδ : ℤ) * b2 +
            (qδ : ℤ) * (g : ℤ) * (1 - tu), ?_⟩
          rw [htδ', htq, htu]; push_cast
          linear_combination 3 * (2 * (tq : ℤ) + 1) * hzg - hzb1

/-- Invariance of `generalizedEtaProduct N r` under a normalized matrix $M \in \Gamma_1(N)$ with
$(48 N) \mid b$, $(48 N) \mid c$, $c > 0$, and $d > 0$ odd. -/
private lemma generalizedEtaProduct_smul_normalized {N : ℕ} [NeZero N] {r : ℕ → ℕ → ℚ}
    (hmod : RobinsModularityCond N r) {M : SL(2, ℤ)} (hM : M ∈ Gamma1 N)
    (hb48 : ((48 * N : ℕ) : ℤ) ∣ M 0 1) (hc48 : ((48 * N : ℕ) : ℤ) ∣ M 1 0)
    (hc_pos : 0 < M 1 0) (hd_pos : 0 < M 1 1) (hd_odd : Odd (M 1 1)) (τ : ℍ) :
    generalizedEtaProduct N r (M • τ) = generalizedEtaProduct N r τ := by
  have hN_pos : 0 < N := NeZero.pos N
  set a : ℤ := M 0 0
  set b : ℤ := M 0 1
  set c : ℤ := M 1 0
  set d : ℤ := M 1 1
  have hdet : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using M.det_coe
  obtain ⟨ha_mod, hd_mod, _⟩ := (Gamma1_mem N M).mp hM
  obtain ⟨vN, hvN⟩ := dvd_sub_one_of_zmod_eq_one ha_mod
  obtain ⟨uN, huN⟩ := dvd_sub_one_of_zmod_eq_one hd_mod
  have huv_even : Even (vN + uN) := by
    rcases Nat.even_or_odd N with ⟨tN, htN⟩ | hN_odd
    · obtain ⟨kb, hkb⟩ := hb48
      obtain ⟨kc, hkc⟩ := hc48
      have hb' : b = 48 * (N : ℤ) * kb := by push_cast at hkb; exact hkb
      have hc' : c = 48 * (N : ℤ) * kc := by push_cast at hkc; exact hkc
      have hN2 : (N : ℤ) = 2 * (tN : ℤ) := by exact_mod_cast htN.trans (two_mul tN).symm
      have hdivN : (N : ℤ) * (vN + uN + 2 * (tN : ℤ) * vN * uN) =
          (N : ℤ) * (2 * (24 * kb * (48 * (N : ℤ) * kc))) := by
        have ha1 : a = 1 + (N : ℤ) * vN := by linarith
        have hd1 : d = 1 + (N : ℤ) * uN := by linarith
        calc (N : ℤ) * (vN + uN + 2 * (tN : ℤ) * vN * uN)
            = (N : ℤ) * (vN + uN + (N : ℤ) * vN * uN) := by rw [← hN2]
          _ = (1 + (N : ℤ) * vN) * (1 + (N : ℤ) * uN) - 1 := by ring
          _ = a * d - 1 := by rw [← ha1, ← hd1]
          _ = b * c := by linarith
          _ = (N : ℤ) * (2 * (24 * kb * (48 * (N : ℤ) * kc))) := by rw [hb', hc']; ring
      have hlin := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN_pos.ne') hdivN
      exact ⟨24 * kb * (48 * (N : ℤ) * kc) - (tN : ℤ) * vN * uN, by linear_combination hlin⟩
    · have ha_odd : Odd a := by
        obtain ⟨kc, hkc⟩ := hc48
        have hc_even : Even (b * c) := ⟨24 * (N : ℤ) * b * kc, by push_cast at hkc; rw [hkc]; ring⟩
        by_contra ha_not_odd
        have had_even : Even (a * d - b * c) :=
          ((Int.not_odd_iff_even.mp ha_not_odd).mul_right d).sub hc_even
        rw [hdet] at had_even
        exact Int.not_even_one had_even
      have hv_even : Even vN := by
        by_contra hv_not
        have hodd_prod : Odd ((N : ℤ) * vN) :=
          (odd_intCast_of_odd hN_odd).mul (Int.not_even_iff_odd.mp hv_not)
        rw [← hvN] at hodd_prod
        obtain ⟨ka, hka⟩ := ha_odd
        exact (Int.not_even_iff_odd.mpr hodd_prod) ⟨ka, by linarith⟩
      have hu_even : Even uN := by
        by_contra hu_not
        have hodd_prod : Odd ((N : ℤ) * uN) :=
          (odd_intCast_of_odd hN_odd).mul (Int.not_even_iff_odd.mp hu_not)
        rw [← huN] at hodd_prod
        obtain ⟨kd, hkd⟩ := hd_odd
        exact (Int.not_even_iff_odd.mpr hodd_prod) ⟨kd, by linarith⟩
      exact hv_even.add hu_even
  have hetaM_norm : ∀ m : ℕ, 0 < m → m ∣ N → ∀ z : ℍ,
      etaM m (M • z) =
        (jacobiSym (c / (m : ℤ)) d.natAbs : ℂ) *
          cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) *
          Complex.sqrt ((c : ℂ) * (z : ℂ) + (d : ℂ)) * etaM m z := by
    intro m hm_pos hm_dvd z
    have hm_c : (m : ℤ) ∣ c :=
      (Int.natCast_dvd_natCast.mpr hm_dvd).trans
        (dvd_trans ⟨48, by push_cast; ring⟩ hc48)
    set cm : ℤ := c / (m : ℤ)
    have hcm_mul : (m : ℤ) * cm = c := Int.mul_ediv_cancel' hm_c
    have hcm_pos : 0 < cm :=
      pos_of_mul_pos_right (hcm_mul.symm ▸ hc_pos) (Int.natCast_nonneg m)
    have hcm_24 : (24 : ℤ) ∣ cm := by
      obtain ⟨kc, hkc⟩ := hc48
      obtain ⟨qm, hqm⟩ := hm_dvd
      refine ⟨2 * (qm : ℤ) * kc, ?_⟩
      have h1 : (m : ℤ) * cm = (m : ℤ) * (24 * (2 * (qm : ℤ) * kc)) := by
        rw [hcm_mul]; push_cast at hkc; rw [hkc, hqm]; push_cast; ring
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm_pos.ne') h1
    have hbm_24 : (24 : ℤ) ∣ (m : ℤ) * b := by
      obtain ⟨kb, hkb⟩ := hb48
      exact ⟨2 * (N : ℤ) * (m : ℤ) * kb, by push_cast at hkb; rw [hkb]; ring⟩
    let M_m : SL(2, ℤ) := ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => (m : ℤ) * b
      | 1, 0 => cm | 1, 1 => d, by
        rw [Matrix.det_fin_two]
        change a * d - ((m : ℤ) * b) * cm = 1
        linear_combination hdet - b * hcm_mul⟩
    let z_m : ℍ := ⟨(m : ℂ) * (z : ℂ), by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm_pos) z.im_pos⟩
    have hsmul_m : (m : ℂ) * ((M • z : ℍ) : ℂ) = ((M_m • z_m : ℍ) : ℂ) := by
      rw [coe_SL_smul_eq, coe_SL_smul_eq]
      change (m : ℂ) * (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ))) =
        ((a : ℂ) * ((m : ℂ) * (z : ℂ)) + (((m : ℤ) * b : ℤ) : ℂ)) /
          ((cm : ℂ) * ((m : ℂ) * (z : ℂ)) + (d : ℂ))
      have hc_c : (c : ℂ) = (cm : ℂ) * (m : ℂ) := by
        exact_mod_cast hcm_mul.symm.trans (mul_comm _ _)
      push_cast; rw [hc_c]; ring
    rw [etaM_def, etaM_def, hsmul_m, ModularForm.eta_SL_smul_of_odd_d (γ := M_m) hcm_pos hd_odd z_m]
    have hden_m : denom M_m z_m = (c : ℂ) * (z : ℂ) + (d : ℂ) := by
      rw [denom_SL_eq]
      have hc_c : (c : ℂ) = (cm : ℂ) * (m : ℂ) := by
        exact_mod_cast hcm_mul.symm.trans (mul_comm _ _)
      change (cm : ℂ) * ((m : ℂ) * (z : ℂ)) + (d : ℂ) = (c : ℂ) * (z : ℂ) + (d : ℂ)
      rw [hc_c]; ring
    have hmult_m : ModularForm.etaMultOddD a ((m : ℤ) * b) cm d =
        (jacobiSym cm d.natAbs : ℂ) * cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) := by
      rw [ModularForm.etaMultOddD_def]
      congr 1
      obtain ⟨k1, hk1⟩ := hcm_24
      obtain ⟨k2, hk2⟩ := hbm_24
      have h24_diff : ((a + d) * cm + (m : ℤ) * b * d * (1 - cm ^ 2) + 3 * d - 3 - 3 * cm * d) =
          (3 * d - 3) + 24 * ((a + d - 3 * d) * k1 + k2 * d * (1 - cm ^ 2)) := by
        rw [hk1, hk2]; ring
      rw [h24_diff, show π * I / 12 * (((3 * d - 3) +
          24 * ((a + d - 3 * d) * k1 + k2 * d * (1 - cm ^ 2)) : ℤ) : ℂ) =
        π * I / 12 * ((3 * d - 3 : ℤ) : ℂ) +
          (((a + d - 3 * d) * k1 + k2 * d * (1 - cm ^ 2) : ℤ) : ℂ) * (2 * π * I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hden_m]; exact congrArg (· * Complex.sqrt ((c : ℂ) * (z : ℂ) + (d : ℂ)) * _) hmult_m
  have hhalf_M : ∀ δ ∈ N.divisors, ∀ g : ℕ, 0 < g → 2 * g = δ →
      generalizedEtaHalf δ (M • τ) =
        ((-1 : ℂ) ^ ((d ^ 2 - 1) / 8)) * generalizedEtaHalf δ τ := by
    intro δ hδ g hg0 h2g
    have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hg_div : δ / 2 = g := by omega
    have hg_dvd : g ∣ N := dvd_trans (⟨2, by omega⟩ : g ∣ δ) hδ_dvd
    rw [generalizedEtaHalf_def, generalizedEtaHalf_def, hg_div,
      hetaM_norm g hg0 hg_dvd τ, hetaM_norm δ (by omega) hδ_dvd τ]
    have hcg : c / (g : ℤ) = 2 * (c / (δ : ℤ)) := by
      have hδ_c : (δ : ℤ) ∣ c :=
        (Int.natCast_dvd_natCast.mpr hδ_dvd).trans
          (dvd_trans ⟨48, by push_cast; ring⟩ hc48)
      obtain ⟨qc, hqc⟩ := hδ_c
      have h1 : c = (g : ℤ) * (2 * qc) := by rw [hqc, ← h2g]; push_cast; ring
      calc c / (g : ℤ) = ((g : ℤ) * (2 * qc)) / (g : ℤ) := by rw [h1]
        _ = 2 * qc := Int.mul_ediv_cancel_left _ (by omega)
        _ = 2 * (((δ : ℤ) * qc) / (δ : ℤ)) := by
          rw [Int.mul_ediv_cancel_left _ (by omega : (δ : ℤ) ≠ 0)]
        _ = 2 * (c / (δ : ℤ)) := by rw [← hqc]
    rw [hcg, jacobiSym.mul_left]
    have hcop_cd : Int.gcd (c / (δ : ℤ)) d.natAbs = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one, Int.natAbs_of_nonneg hd_pos.le]
      have hδ_c : (δ : ℤ) ∣ c :=
        (Int.natCast_dvd_natCast.mpr hδ_dvd).trans
          (dvd_trans ⟨48, by push_cast; ring⟩ hc48)
      have hm := Int.mul_ediv_cancel' hδ_c
      exact ⟨-((δ : ℤ) * b), a, by linear_combination hdet - b * hm⟩
    have hj_ne : (jacobiSym (c / (δ : ℤ)) d.natAbs : ℂ) ≠ 0 := by
      rw [Int.cast_ne_zero]
      intro h0
      exact (jacobiSym.eq_zero_iff.mp h0).2 hcop_cd
    have hsq_ne : Complex.sqrt ((c : ℂ) * (τ : ℂ) + (d : ℂ)) ≠ 0 := by
      intro h0
      have hsq := Complex.sq_sqrt ((c : ℂ) * (τ : ℂ) + (d : ℂ))
      rw [h0, zero_pow two_ne_zero] at hsq
      have him0 := congrArg Complex.im hsq
      rw [Complex.zero_im] at him0
      have him_pos : 0 < ((c : ℂ) * (τ : ℂ) + (d : ℂ)).im := by
        simpa [Complex.add_im, Complex.mul_im] using mul_pos (Int.cast_pos.mpr hc_pos) τ.im_pos
      linarith
    have hη_ne : etaM δ τ ≠ 0 := etaM_ne_zero (by omega) τ
    have he_ne : cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [Int.cast_mul, jacobiSym_two_eq_neg_one_zpow hd_pos hd_odd]
    field_simp [hj_ne, hsq_ne, hη_ne, he_ne]
  have hgen_M : ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
      ModularForm.generalizedEta δ (g : ℤ) (M • τ) =
        ((-1 : ℂ) ^ ((d - 1) / 2 + (g : ℤ) * ((N / δ : ℕ) : ℤ) * uN)) *
          ModularForm.generalizedEta δ (g : ℤ) τ := by
    intro δ hδ g hg
    obtain ⟨hg0, hgd⟩ := Finset.mem_Ioo.mp hg
    have hδ_pos : 0 < δ := lt_trans hg0 hgd
    have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hδ_c : (δ : ℤ) ∣ c :=
      (Int.natCast_dvd_natCast.mpr hδ_dvd).trans
        (dvd_trans ⟨48, by push_cast; ring⟩ hc48)
    set cδ : ℤ := c / (δ : ℤ)
    have hcδ_mul : (δ : ℤ) * cδ = c := Int.mul_ediv_cancel' hδ_c
    have hcδ_pos : 0 < cδ :=
      pos_of_mul_pos_right (hcδ_mul.symm ▸ hc_pos) (Int.natCast_nonneg δ)
    let M_δ : SL(2, ℤ) := ⟨Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => (δ : ℤ) * b
      | 1, 0 => cδ | 1, 1 => d, by
        rw [Matrix.det_fin_two]
        change a * d - ((δ : ℤ) * b) * cδ = 1
        linear_combination hdet - b * hcδ_mul⟩
    obtain ⟨ε_δ, _, hε_δ⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul M_δ
    have hε_val : ε_δ = (-1 : ℂ) ^ ((d - 1) / 2) := by
      let w₀ : ℍ := ⟨I, by simp⟩
      let z₀ : ℍ := ⟨2 * I, by simp⟩
      have heval := hε_δ ![1 / 2, 0] z₀
      have hcδ_24 : (24 : ℤ) ∣ cδ := by
        obtain ⟨kc, hkc⟩ := hc48
        obtain ⟨qδ, hqδ⟩ := hδ_dvd
        refine ⟨2 * (qδ : ℤ) * kc, ?_⟩
        have h1 : (δ : ℤ) * cδ = (δ : ℤ) * (24 * (2 * (qδ : ℤ) * kc)) := by
          rw [hcδ_mul]; push_cast at hkc; rw [hkc, hqδ]; push_cast; ring
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hδ_pos.ne') h1
      have hbδ_48 : (48 : ℤ) ∣ (δ : ℤ) * b := by
        obtain ⟨kb, hkb⟩ := hb48
        exact ⟨(N : ℤ) * (δ : ℤ) * kb, by push_cast at hkb; rw [hkb]; ring⟩
      have hbδ_2 : (2 : ℤ) ∣ (δ : ℤ) * b := dvd_trans ⟨24, rfl⟩ hbδ_48
      set bh : ℤ := ((δ : ℤ) * b) / 2
      have hbh_mul : 2 * bh = (δ : ℤ) * b := Int.mul_ediv_cancel' hbδ_2
      have hbh_24 : (24 : ℤ) ∣ bh := by
        obtain ⟨kb', hkb'⟩ := hbδ_48
        exact ⟨kb', by linarith⟩
      let M_half : SL(2, ℤ) := ⟨Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a | 0, 1 => bh
        | 1, 0 => 2 * cδ | 1, 1 => d, by
          rw [Matrix.det_fin_two]
          change a * d - bh * (2 * cδ) = 1
          linear_combination hdet - b * hcδ_mul - cδ * hbh_mul⟩
      have hdiv2_smul : ((M_δ • z₀ : ℍ) : ℂ) / 2 = ((M_half • w₀ : ℍ) : ℂ) := by
        rw [coe_SL_smul_eq, coe_SL_smul_eq]
        change (((a : ℂ) * (2 * I) + (((δ : ℤ) * b : ℤ) : ℂ)) /
            ((cδ : ℂ) * (2 * I) + (d : ℂ))) / 2 =
          ((a : ℂ) * I + (bh : ℂ)) / (((2 * cδ : ℤ) : ℂ) * I + (d : ℂ))
        have hb_c : (((δ : ℤ) * b : ℤ) : ℂ) = 2 * (bh : ℂ) := by exact_mod_cast hbh_mul.symm
        rw [hb_c]; push_cast; ring
      have hlhs_eq : TauCeti.ModularForm.siegelFunction ![1 / 2, 0] ((M_δ • z₀ : ℍ) : ℂ) =
          TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (z₀ : ℂ) := by
        rw [TauCeti.ModularForm.siegelFunction_half_zero_eq_eta (M_δ • z₀).im_pos,
          TauCeti.ModularForm.siegelFunction_half_zero_eq_eta z₀.im_pos, hdiv2_smul]
        have hc2_pos : 0 < (M_half : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
          change 0 < 2 * cδ; omega
        rw [ModularForm.eta_SL_smul_of_odd_d (γ := M_half) hc2_pos hd_odd w₀,
          ModularForm.eta_SL_smul_of_odd_d (γ := M_δ) hcδ_pos hd_odd z₀]
        have hden_eq : denom M_half w₀ = denom M_δ z₀ := by
          rw [denom_SL_eq, denom_SL_eq]
          change ((2 * cδ : ℤ) : ℂ) * I + (d : ℂ) = (cδ : ℂ) * (2 * I) + (d : ℂ)
          push_cast; ring
        have hm_half : ModularForm.etaMultOddD a bh (2 * cδ) d =
            (jacobiSym (2 * cδ) d.natAbs : ℂ) * cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) := by
          rw [ModularForm.etaMultOddD_def]
          congr 1
          obtain ⟨k1, hk1⟩ := hcδ_24
          obtain ⟨k2, hk2⟩ := hbh_24
          have hdiff : ((a + d) * (2 * cδ) + bh * d * (1 - (2 * cδ) ^ 2) + 3 * d - 3 -
              3 * (2 * cδ) * d) =
              (3 * d - 3) + 24 * (2 * (a + d - 3 * d) * k1 + k2 * d * (1 - (2 * cδ) ^ 2)) := by
            rw [hk1, hk2]; ring
          rw [hdiff, show π * I / 12 * (((3 * d - 3) +
              24 * (2 * (a + d - 3 * d) * k1 + k2 * d * (1 - (2 * cδ) ^ 2)) : ℤ) : ℂ) =
            π * I / 12 * ((3 * d - 3 : ℤ) : ℂ) +
              (((2 * (a + d - 3 * d) * k1 + k2 * d * (1 - (2 * cδ) ^ 2)) : ℤ) : ℂ) * (2 * π * I) by
              push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hm_full : ModularForm.etaMultOddD a ((δ : ℤ) * b) cδ d =
            (jacobiSym cδ d.natAbs : ℂ) * cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) := by
          rw [ModularForm.etaMultOddD_def]
          congr 1
          obtain ⟨k1, hk1⟩ := hcδ_24
          obtain ⟨k2, hk2⟩ := hbδ_48
          have hdiff : ((a + d) * cδ + (δ : ℤ) * b * d * (1 - cδ ^ 2) + 3 * d - 3 -
              3 * cδ * d) =
              (3 * d - 3) + 24 * ((a + d - 3 * d) * k1 + 2 * k2 * d * (1 - cδ ^ 2)) := by
            rw [hk1, hk2]; ring
          rw [hdiff, show π * I / 12 * (((3 * d - 3) +
              24 * ((a + d - 3 * d) * k1 + 2 * k2 * d * (1 - cδ ^ 2)) : ℤ) : ℂ) =
            π * I / 12 * ((3 * d - 3 : ℤ) : ℂ) +
              ((((a + d - 3 * d) * k1 + 2 * k2 * d * (1 - cδ ^ 2)) : ℤ) : ℂ) * (2 * π * I) by
              push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        change -(ModularForm.etaMultOddD a bh (2 * cδ) d * Complex.sqrt (denom M_half w₀) *
              ModularForm.eta (w₀ : ℂ) /
            (ModularForm.etaMultOddD a ((δ : ℤ) * b) cδ d * Complex.sqrt (denom M_δ z₀) *
              ModularForm.eta (z₀ : ℂ))) ^ 2 = _
        rw [hden_eq, hm_half, hm_full, jacobiSym.mul_left, Int.cast_mul]
        have hcop_cd : Int.gcd cδ d.natAbs = 1 := by
          rw [← Int.isCoprime_iff_gcd_eq_one, Int.natAbs_of_nonneg hd_pos.le]
          exact ⟨-((δ : ℤ) * b), a, by linear_combination hdet - b * hcδ_mul⟩
        have hj_ne : (jacobiSym cδ d.natAbs : ℂ) ≠ 0 := by
          rw [Int.cast_ne_zero]; intro h0; exact (jacobiSym.eq_zero_iff.mp h0).2 hcop_cd
        have hsq_ne : Complex.sqrt (denom M_δ z₀) ≠ 0 := by
          intro h0
          have hsq := Complex.sq_sqrt (denom M_δ z₀)
          rw [h0, zero_pow two_ne_zero] at hsq
          exact UpperHalfPlane.denom_ne_zero M_δ z₀ hsq.symm
        have hη_ne : ModularForm.eta (z₀ : ℂ) ≠ 0 := ModularForm.eta_ne_zero z₀.im_pos
        have he_ne : cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        have hj2_sq : (jacobiSym 2 d.natAbs : ℂ) ^ 2 = 1 := by
          rw [jacobiSym_two_eq_neg_one_zpow hd_pos hd_odd, ← zpow_natCast, ← _root_.zpow_mul,
            mul_comm, _root_.zpow_mul]
          simp
        have h_z0_half : (z₀ : ℂ) / 2 = (w₀ : ℂ) := by simp [z₀, w₀]
        have hquot : ((jacobiSym 2 d.natAbs : ℂ) * (jacobiSym cδ d.natAbs : ℂ) *
              cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) * Complex.sqrt (denom M_δ z₀) *
              ModularForm.eta (w₀ : ℂ)) /
            ((jacobiSym cδ d.natAbs : ℂ) * cexp (π * I / 12 * ((3 * d - 3 : ℤ) : ℂ)) *
              Complex.sqrt (denom M_δ z₀) * ModularForm.eta (z₀ : ℂ)) =
            (jacobiSym 2 d.natAbs : ℂ) *
              (ModularForm.eta (w₀ : ℂ) / ModularForm.eta (z₀ : ℂ)) := by
          field_simp [hj_ne, hsq_ne, hη_ne, he_ne]
        rw [h_z0_half, hquot, mul_pow, hj2_sq, one_mul]
      have ha_odd : Odd a := by
        obtain ⟨kc, hkc⟩ := hc48
        have hc_ev : Even (b * c) := ⟨24 * (N : ℤ) * b * kc, by push_cast at hkc; rw [hkc]; ring⟩
        by_contra ha_ev
        have hev := ((Int.not_odd_iff_even.mp ha_ev).mul_right d).sub hc_ev
        rw [hdet] at hev; exact Int.not_even_one hev
      obtain ⟨ka, hka⟩ := ha_odd
      have hr_half : (![1 / 2, 0] ᵥ* (M_δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
          ![1 / 2, 0] + fun i ↦ (![ka, bh] i : ℝ) := by
        ext i; fin_cases i
        · simp only [M_δ, Matrix.of_apply, vecMul, dotProduct, Fin.sum_univ_two, cons_val_zero,
            cons_val_one, cons_val_fin_one, Matrix.map_apply, Int.coe_castRingHom, zero_mul,
            add_zero, Pi.add_apply]
          change (1 / 2 : ℝ) * (a : ℝ) = 1 / 2 + (ka : ℝ)
          rw [hka]; push_cast; ring
        · simp only [Fin.mk_one, M_δ, Matrix.of_apply, vecMul, dotProduct, Fin.sum_univ_two,
            cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.map_apply, Int.coe_castRingHom,
            zero_mul, add_zero, Pi.add_apply]
          change (1 / 2 : ℝ) * (((δ : ℤ) * b : ℤ) : ℝ) = 0 + (bh : ℝ)
          have hb_r : (((δ : ℤ) * b : ℤ) : ℝ) = 2 * (bh : ℝ) := by exact_mod_cast hbh_mul.symm
          rw [hb_r]; ring
      rw [hlhs_eq, hr_half,
        TauCeti.ModularForm.siegelFunction_add_intCast ![1 / 2, 0] ![ka, bh] z₀.im_pos] at heval
      simp only [cons_val_zero, cons_val_one, cons_val_fin_one, ofReal_zero, mul_zero, zero_sub]
        at heval
      obtain ⟨k24, hk24⟩ := hbh_24
      have hexp_bh : cexp (-(π * I * -((bh : ℂ) * ((1 / 2 : ℝ) : ℂ)))) = 1 := by
        rw [hk24, show -(π * I * -(((24 * k24 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) =
            ((6 * k24 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      have hsign_ka : (-1 : ℂ) ^ (ka * bh + ka + bh) = (-1 : ℂ) ^ ((d - 1) / 2) := by
        obtain ⟨kd, hkd⟩ := hd_odd
        have hkd_div : (d - 1) / 2 = kd := by omega
        have h4 : (4 : ℤ) ∣ a * d - 1 := by
          obtain ⟨kc, hkc⟩ := hc48
          have hc' : c = 48 * (N : ℤ) * kc := by push_cast at hkc; exact hkc
          exact ⟨12 * (N : ℤ) * b * kc, by rw [show a * d - 1 = b * c by linarith, hc']; ring⟩
        obtain ⟨k4, hk4⟩ := h4
        have hka_kd : Even (ka - kd) := ⟨k4 - ka * kd - kd, by rw [hka, hkd] at hk4; linarith⟩
        obtain ⟨zk, hzk⟩ := hka_kd
        have hev_diff : ka * bh + ka + bh = kd + 2 * (12 * ka * k24 + 12 * k24 + zk) := by
          rw [hk24]; linarith
        rw [hkd_div, hev_diff, zpow_add₀ (by norm_num), _root_.zpow_mul]; simp
      rw [hexp_bh, mul_one, hsign_ka] at heval
      have hsieg_ne : TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (z₀ : ℂ) ≠ 0 := by
        refine TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ ?_) z₀.im_pos
        have h0 := congrFun hs 0
        simp only [cons_val_zero] at h0
        have h1 : (1 : ℝ) = 2 * (s 0 : ℝ) := by linarith
        have h1' : (1 : ℤ) = 2 * s 0 := by exact_mod_cast h1
        omega
      have hpm_sq : ((-1 : ℂ) ^ ((d - 1) / 2)) * ((-1 : ℂ) ^ ((d - 1) / 2)) = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, _root_.zpow_mul]; simp
      apply mul_right_cancel₀ hsieg_ne
      calc ε_δ * TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (z₀ : ℂ)
          = ε_δ * (((-1 : ℂ) ^ ((d - 1) / 2) * (-1 : ℂ) ^ ((d - 1) / 2)) *
              TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (z₀ : ℂ)) := by rw [hpm_sq, one_mul]
        _ = (-1 : ℂ) ^ ((d - 1) / 2) *
              (ε_δ * ((-1 : ℂ) ^ ((d - 1) / 2) *
                TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (z₀ : ℂ))) := by ring
        _ = (-1 : ℂ) ^ ((d - 1) / 2) *
              TauCeti.ModularForm.siegelFunction ![1 / 2, 0] (z₀ : ℂ) := by rw [← heval]
    let τ_δ : ℍ := ⟨(δ : ℂ) * (τ : ℂ), by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hδ_pos) τ.im_pos⟩
    have hsmul_δ : (δ : ℂ) * ((M • τ : ℍ) : ℂ) = ((M_δ • τ_δ : ℍ) : ℂ) := by
      rw [coe_SL_smul_eq, coe_SL_smul_eq]
      change (δ : ℂ) * (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c : ℂ) * (τ : ℂ) + (d : ℂ))) =
        ((a : ℂ) * ((δ : ℂ) * (τ : ℂ)) + (((δ : ℤ) * b : ℤ) : ℂ)) /
          ((cδ : ℂ) * ((δ : ℂ) * (τ : ℂ)) + (d : ℂ))
      have hc_c : (c : ℂ) = (cδ : ℂ) * (δ : ℂ) := by
        exact_mod_cast hcδ_mul.symm.trans (mul_comm _ _)
      push_cast; rw [hc_c]; ring
    set qδ : ℕ := N / δ
    have hqδ_mul : δ * qδ = N := Nat.mul_div_cancel' hδ_dvd
    set s₀ : ℤ := (g : ℤ) * (qδ : ℤ) * vN
    set s₁ : ℤ := (g : ℤ) * b
    have hr_vec : (![(g : ℝ) / (δ : ℝ), 0] ᵥ*
        (M_δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
        ![(g : ℝ) / (δ : ℝ), 0] + fun i ↦ (![s₀, s₁] i : ℝ) := by
      ext i; fin_cases i
      · simp only [M_δ, Matrix.of_apply, vecMul, dotProduct, Fin.sum_univ_two, cons_val_zero,
          cons_val_one, cons_val_fin_one, Matrix.map_apply, Int.coe_castRingHom, zero_mul,
          add_zero, Pi.add_apply]
        change ((g : ℝ) / (δ : ℝ)) * (a : ℝ) = (g : ℝ) / (δ : ℝ) + (s₀ : ℝ)
        have ha_eq : (a : ℝ) = 1 + (δ : ℝ) * (qδ : ℝ) * (vN : ℝ) := by
          have hvN' : a - 1 = (N : ℤ) * vN := hvN
          have h1 : a = 1 + (δ : ℤ) * (qδ : ℤ) * vN := by
            have hN_i : (N : ℤ) = (δ : ℤ) * (qδ : ℤ) := by exact_mod_cast hqδ_mul.symm
            rw [hN_i] at hvN'
            linarith
          exact_mod_cast h1
        have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ_pos.ne'
        dsimp only [s₀]; rw [ha_eq]; push_cast; field_simp [hδ_ne]
      · simp only [Fin.mk_one, M_δ, Matrix.of_apply, vecMul, dotProduct, Fin.sum_univ_two,
          cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.map_apply, Int.coe_castRingHom,
          zero_mul, add_zero, Pi.add_apply]
        change ((g : ℝ) / (δ : ℝ)) * (((δ : ℤ) * b : ℤ) : ℝ) = 0 + (s₁ : ℝ)
        have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ_pos.ne'
        dsimp only [s₁]; push_cast; field_simp [hδ_ne]; ring
    rw [ModularForm.generalizedEta_eq_neg_siegelFunction hδ_pos (g : ℤ) (M • τ),
      ModularForm.generalizedEta_eq_neg_siegelFunction hδ_pos (g : ℤ) τ, Int.cast_natCast,
      hsmul_δ, hε_δ _ τ_δ, hε_val, hr_vec,
      TauCeti.ModularForm.siegelFunction_add_intCast ![(g : ℝ) / (δ : ℝ), 0] ![s₀, s₁] τ_δ.im_pos]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, ofReal_zero, mul_zero, zero_sub]
    obtain ⟨kb, hkb⟩ := hb48
    have hexp_s1 : cexp (-(π * I * -((s₁ : ℂ) * (((g : ℝ) / (δ : ℝ) : ℝ) : ℂ)))) = 1 := by
      have hb_eq : b = 2 * (δ : ℤ) * (24 * (qδ : ℤ) * kb) := by
        have hN_i : (N : ℤ) = (δ : ℤ) * (qδ : ℤ) := by exact_mod_cast hqδ_mul.symm
        push_cast at hkb; rw [hkb, hN_i]; ring
      have hδ_ne : (δ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hδ_pos.ne'
      have harg : -(π * I * -((s₁ : ℂ) * (((g : ℝ) / (δ : ℝ) : ℝ) : ℂ))) =
          (((g : ℤ) ^ 2 * 24 * (qδ : ℤ) * kb : ℤ) : ℂ) * (2 * π * I) := by
        dsimp only [s₁]; rw [hb_eq]; push_cast; field_simp [hδ_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hsign_s : (-1 : ℂ) ^ (s₀ * s₁ + s₀ + s₁) =
        (-1 : ℂ) ^ ((g : ℤ) * (qδ : ℤ) * uN) := by
      obtain ⟨zuv, hzuv⟩ := huv_even
      have hdiff : s₀ * s₁ + s₀ + s₁ =
          (g : ℤ) * (qδ : ℤ) * uN +
            2 * (s₀ * (g : ℤ) * 24 * (N : ℤ) * kb + (g : ℤ) * (qδ : ℤ) * zuv -
              (g : ℤ) * (qδ : ℤ) * uN + (g : ℤ) * 24 * (N : ℤ) * kb) := by
        dsimp only [s₀, s₁]
        have hb' : b = 48 * (N : ℤ) * kb := by push_cast at hkb; exact hkb
        rw [hb']
        linear_combination (g : ℤ) * (qδ : ℤ) * hzuv
      rw [hdiff, neg_one_zpow_add_two_mul]
    rw [hexp_s1, mul_one, hsign_s]
    dsimp only [τ_δ, qδ]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  set α : ℤ := 3 * (N : ℤ) * (uN % 2)
  set β : ℤ := 6 * (((d - 1) / 2) % 2) + 12 * (((d ^ 2 - 1) / 8) % 2)
  have hfac_M : ∀ δ ∈ N.divisors, ∀ g ∈ Finset.Ioo 0 δ,
      ∃ E_dg : ℤ,
        (α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g +
          (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g = (E_dg : ℚ) ∧
        generalizedEtaFactor δ g (r δ g) (M • τ) =
          ((-1 : ℂ) ^ E_dg) * generalizedEtaFactor δ g (r δ g) τ := by
    intro δ hδ g hg
    obtain ⟨hg0, hgd⟩ := Finset.mem_Ioo.mp hg
    have hδ_dvd : δ ∣ N := Nat.dvd_of_mem_divisors hδ
    have hpar := robins_normalized_parity_term hδ_dvd hg0 hgd hd_odd huN
    dsimp only at hpar
    by_cases h2g : 2 * g = δ
    · rw [ite_eq_left h2g] at hpar
      obtain ⟨E, hE_eq, ⟨zE, hzE⟩⟩ := hpar
      obtain ⟨k, hk⟩ := (hmod.1 δ hδ g hg).1 h2g
      refine ⟨k * E, ?_, ?_⟩
      · rw [hk]
        have hlin :
            (α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * ((k : ℚ) / 2) +
              (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * ((k : ℚ) / 2) =
            (k : ℚ) * (((α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) +
              (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ)) / 2) := by ring
        rw [hlin, hE_eq]; push_cast; rfl
      · rw [generalizedEtaFactor_of_two_mul_eq h2g hk, generalizedEtaFactor_of_two_mul_eq h2g hk,
          hhalf_M δ hδ g hg0 h2g, mul_zpow, ← _root_.zpow_mul]
        congr 1
        have hdiff : ((d ^ 2 - 1) / 8) * k = k * E + 2 * (-k * zE) := by
          linear_combination -k * hzE
        rw [hdiff, neg_one_zpow_add_two_mul]
    · rw [ite_eq_right h2g] at hpar
      obtain ⟨E, hE_eq, ⟨zE, hzE⟩⟩ := hpar
      obtain ⟨k, hk⟩ := (hmod.1 δ hδ g hg).2 h2g
      refine ⟨k * E, ?_, ?_⟩
      · rw [hk]
        have hlin :
            (α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * (k : ℚ) +
              (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * (k : ℚ) =
            (k : ℚ) * ((α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) +
              (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ)) := by ring
        rw [hlin, hE_eq]; push_cast; rfl
      · rw [generalizedEtaFactor_of_two_mul_ne h2g hk, generalizedEtaFactor_of_two_mul_ne h2g hk,
          hgen_M δ hδ g hg, mul_zpow, ← _root_.zpow_mul]
        congr 1
        have hdiff : ((d - 1) / 2 + (g : ℤ) * ((N / δ : ℕ) : ℤ) * uN) * k =
            k * E + 2 * (-k * zE) := by
          linear_combination -k * hzE
        rw [hdiff, neg_one_zpow_add_two_mul]
  have hfac_all : ∀ δ g : ℕ,
      ∃ E_dg : ℤ,
        (δ ∈ N.divisors → g ∈ Finset.Ioo 0 δ →
          (α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g +
            (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g = (E_dg : ℚ) ∧
          generalizedEtaFactor δ g (r δ g) (M • τ) =
            ((-1 : ℂ) ^ E_dg) * generalizedEtaFactor δ g (r δ g) τ) := by
    intro δ g
    by_cases hmem : δ ∈ N.divisors ∧ g ∈ Finset.Ioo 0 δ
    · obtain ⟨E_dg, h1, h2⟩ := hfac_M δ hmem.1 g hmem.2
      exact ⟨E_dg, fun _ _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun hδ hg ↦ absurd ⟨hδ, hg⟩ hmem⟩
  choose E_dg hE_all using hfac_all
  have hprod_eq : generalizedEtaProduct N r (M • τ) =
      ((-1 : ℂ) ^ (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ, E_dg δ g)) *
        generalizedEtaProduct N r τ := by
    rw [generalizedEtaProduct_def, generalizedEtaProduct_def]
    have h1 : (∏ δ ∈ N.divisors, ∏ g ∈ Finset.Ioo 0 δ,
          generalizedEtaFactor δ g (r δ g) (M • τ)) =
        ∏ δ ∈ N.divisors,
          ((-1 : ℂ) ^ (∑ g ∈ Finset.Ioo 0 δ, E_dg δ g) *
            ∏ g ∈ Finset.Ioo 0 δ, generalizedEtaFactor δ g (r δ g) τ) := by
      refine Finset.prod_congr rfl fun δ hδ ↦ ?_
      rw [← zpow_neg_one_finset_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun g hg ↦ (hE_all δ g hδ hg).2
    rw [h1, Finset.prod_mul_distrib, zpow_neg_one_finset_prod]
  rw [hprod_eq]
  obtain ⟨m₁, hm₁⟩ := hmod.2.1
  obtain ⟨m₂, hm₂⟩ := hmod.2.2
  have hsum_even : (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ, E_dg δ g) =
      2 * (α * m₁ + β * m₂) := by
    have hq_sum : ((∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ, E_dg δ g : ℤ) : ℚ) =
        ((2 * (α * m₁ + β * m₂) : ℤ) : ℚ) := by
      simp only [Int.cast_sum]
      have hcov : (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ, (E_dg δ g : ℚ)) =
          ∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
            ((α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g +
              (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g) :=
        Finset.sum_congr rfl fun δ hδ ↦
          Finset.sum_congr rfl fun g hg ↦ ((hE_all δ g hδ hg).1).symm
      rw [hcov]
      simp only [Finset.sum_add_distrib]
      have hs1 : (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
          (α : ℚ) * (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g) =
          (α : ℚ) * ∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
            (δ : ℚ) * Rat.periodicBernoulli 2 ((g : ℚ) / (δ : ℚ)) * r δ g := by
        simp only [Finset.mul_sum, mul_assoc]
      have hs2 : (∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
          (β : ℚ) * ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g) =
          (β : ℚ) * ∑ δ ∈ N.divisors, ∑ g ∈ Finset.Ioo 0 δ,
            ((N / δ : ℕ) : ℚ) * (1 / 6 : ℚ) * r δ g := by
        simp only [Finset.mul_sum, mul_assoc]
      rw [hs1, hs2, hm₁, hm₂]
      push_cast; ring
    exact_mod_cast hq_sum
  rw [hsum_even, _root_.zpow_mul]; simp

/-- Robins's modularity theorem on $\Gamma_1(N)$: if the exponent family `r` satisfies
`RobinsModularityCond N r`, then the level-$N$ generalized Dedekind eta-product
`generalizedEtaProduct N r` is invariant under every $\gamma \in \Gamma_1(N)$. -/
theorem generalizedEtaProduct_smul_eq {N : ℕ} [NeZero N] {r : ℕ → ℕ → ℚ}
    (hmod : RobinsModularityCond N r) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) (τ : ℍ) :
    generalizedEtaProduct N r (γ • τ) = generalizedEtaProduct N r τ := by
  by_cases hN1 : N = 1
  · subst hN1
    have hIoo : Finset.Ioo 0 1 = ∅ := rfl
    simp [generalizedEtaProduct_def, hIoo]
  have hT_zpow : ∀ w : ℤ, ∀ z : ℍ, generalizedEtaProduct N r (T ^ w • z) =
      generalizedEtaProduct N r z :=
    smul_zpow_eq_of_smul_eq (generalizedEtaProduct_T_smul hmod)
  have hL_zpow : ∀ z_exp : ℤ, ∀ z : ℍ,
      generalizedEtaProduct N r (lowerMat (N : ℤ) ^ z_exp • z) = generalizedEtaProduct N r z :=
    smul_zpow_eq_of_smul_eq (generalizedEtaProduct_lowerMat_smul hmod)
  set a : ℤ := γ 0 0
  set b : ℤ := γ 0 1
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hdet : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using γ.det_coe
  obtain ⟨ha_mod, _, _⟩ := (Gamma1_mem N γ).mp hγ
  have ha_sub : (N : ℤ) ∣ a - 1 := dvd_sub_one_of_zmod_eq_one ha_mod
  set e₂ : ℤ := if a % 2 = 0 then 1 else 0
  set e₃ : ℤ := if a % 3 = 0 then 1 else 0
  set z₁ : ℤ := 3 * e₂ + 2 * e₃
  set M₁ : SL(2, ℤ) := γ * lowerMat (N : ℤ) ^ z₁
  have hM₁_mem : M₁ ∈ Gamma1 N :=
    Subgroup.mul_mem _ hγ (Subgroup.zpow_mem _ (lowerMat_mem_Gamma1 N) z₁)
  suffices hM₁ : ∀ z : ℍ, generalizedEtaProduct N r (M₁ • z) = generalizedEtaProduct N r z by
    exact (forall_smul_eq_iff_mul_right (hL_zpow z₁) γ).mp hM₁ τ
  have hM₁_eq : M₁ = γ * lowerMat (z₁ * (N : ℤ)) := by rw [← lowerMat_zpow]
  have hM₁_00 : M₁ 0 0 = a + b * (N : ℤ) * z₁ := by
    rw [hM₁_eq, mul_lowerMat_zero_zero]
    dsimp only [a, b]; ring
  have hM₁_01 : M₁ 0 1 = b := by
    rw [hM₁_eq, mul_lowerMat_zero_one]
  have hM₁_11 : M₁ 1 1 = d := by
    rw [hM₁_eq, mul_lowerMat_one_one]
  set a₁ : ℤ := M₁ 0 0
  set c₁ : ℤ := M₁ 1 0
  have ha₁_mod2 : a₁ % 2 = 1 := by
    rw [hM₁_00]; dsimp only [z₁, e₂]
    by_cases ha2 : a % 2 = 0
    · rw [ite_eq_left ha2]
      have hnot_b2 : b % 2 ≠ 0 := by
        intro hb2
        obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha2
        obtain ⟨kb, hkb⟩ := Int.dvd_of_emod_eq_zero hb2
        have h2 : (2 : ℤ) ∣ a * d - b * c := ⟨ka * d - kb * c, by rw [hka, hkb]; ring⟩
        rw [hdet] at h2; omega
      have hnot_N2 : (N : ℤ) % 2 ≠ 0 := by
        intro hN2
        obtain ⟨kN, hkN⟩ := Int.dvd_of_emod_eq_zero hN2
        obtain ⟨k, hk⟩ := ha_sub
        obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha2
        have : 2 * ka - 1 = (2 * kN) * k := by rw [← hka, ← hkN]; exact hk
        have : 2 * (ka - kN * k) = 1 := by ring_nf at this ⊢; linarith
        omega
      have hb1 : b % 2 = 1 := by omega
      have hN1_mod : (N : ℤ) % 2 = 1 := by omega
      have hz_mod : (3 * 1 + 2 * e₃) % 2 = 1 := by omega
      rw [Int.add_emod, ha2, zero_add, Int.mul_emod (b * (N : ℤ)), Int.mul_emod b (N : ℤ),
        hb1, hN1_mod, hz_mod]
      decide
    · rw [ite_eq_right ha2]
      have ha1 : a % 2 = 1 := by omega
      rw [show a + b * (N : ℤ) * (3 * 0 + 2 * e₃) = a + (b * (N : ℤ) * e₃) * 2 by ring,
        Int.add_mul_emod_self_right, ha1]
  have ha₁_mod3 : a₁ % 3 ≠ 0 := by
    rw [hM₁_00]; dsimp only [z₁, e₃]
    by_cases ha3 : a % 3 = 0
    · rw [ite_eq_left ha3]
      have hnot_b3 : b % 3 ≠ 0 := by
        intro hb3
        have : (a * d - b * c) % 3 = 0 := by
          have ha' : 3 ∣ a := Int.dvd_of_emod_eq_zero ha3
          have hb' : 3 ∣ b := Int.dvd_of_emod_eq_zero hb3
          exact Int.emod_eq_zero_of_dvd (dvd_sub (ha'.mul_right d) (hb'.mul_right c))
        rw [hdet] at this; omega
      have hnot_N3 : (N : ℤ) % 3 ≠ 0 := by
        intro hN3
        obtain ⟨k, hk⟩ := ha_sub
        have h3a : 3 ∣ a - 1 := (Int.dvd_of_emod_eq_zero hN3).trans ⟨k, hk⟩
        obtain ⟨t, ht⟩ := h3a
        omega
      have hprod3 : (b * (N : ℤ) * 2) % 3 ≠ 0 := by
        rw [Int.mul_emod (b * (N : ℤ)), Int.mul_emod b (N : ℤ)]
        have hb_r : b % 3 = 1 ∨ b % 3 = 2 := by omega
        have hN_r : (N : ℤ) % 3 = 1 ∨ (N : ℤ) % 3 = 2 := by omega
        rcases hb_r with h1 | h1 <;> rcases hN_r with h2 | h2 <;> rw [h1, h2] <;> decide
      have hadd : (a + b * (N : ℤ) * (3 * e₂ + 2 * 1)) % 3 = (b * (N : ℤ) * 2) % 3 := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha3
        exact ⟨ka + b * (N : ℤ) * e₂, by rw [hka]; ring⟩
      rwa [hadd]
    · rw [ite_eq_right ha3]
      have hadd : (a + b * (N : ℤ) * (3 * e₂ + 2 * 0)) % 3 = a % 3 := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        exact ⟨b * (N : ℤ) * e₂, by ring⟩
      rwa [hadd]
  have hcop_a₁_48N : IsCoprime a₁ ((48 * N : ℕ) : ℤ) := by
    have hcop2 : IsCoprime a₁ 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hndvd : ¬ (2 ∣ a₁.natAbs) := by
        rintro ⟨k, hk⟩
        have h2 : (a₁.natAbs : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
        rcases Int.natAbs_eq a₁ with h | h <;> omega
      simpa [Int.gcd] using (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
    have hcop3 : IsCoprime a₁ 3 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hndvd : ¬ (3 ∣ a₁.natAbs) := by
        rintro ⟨k, hk⟩
        have h3 : (a₁.natAbs : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
        rcases Int.natAbs_eq a₁ with h | h <;> omega
      have hp3 : Nat.Prime 3 := by decide
      simpa [Int.gcd] using (hp3.coprime_iff_not_dvd.mpr hndvd).symm
    have hcop48 : IsCoprime a₁ 48 := by
      have h16 : IsCoprime a₁ (2 ^ 4) := hcop2.pow_right
      simpa using h16.mul_right hcop3
    obtain ⟨ha₁_modN, _, _⟩ := (Gamma1_mem N M₁).mp hM₁_mem
    obtain ⟨kN, hkN⟩ := dvd_sub_one_of_zmod_eq_one ha₁_modN
    have hcopN : IsCoprime a₁ (N : ℤ) := ⟨1, -kN, by linarith⟩
    simpa [Nat.cast_mul] using hcop48.mul_right hcopN
  by_cases hc₁_0 : c₁ = 0
  · intro z
    have hdet₁ : a₁ * M₁ 1 1 - M₁ 0 1 * c₁ = 1 := by
      simpa only [Matrix.det_fin_two] using M₁.det_coe
    rw [hc₁_0, mul_zero, sub_zero] at hdet₁
    have hu_a₁ : IsUnit a₁ := isUnit_of_dvd_one ⟨M₁ 1 1, hdet₁.symm⟩
    rcases Int.isUnit_iff.mp hu_a₁ with ha1 | ha1
    · have hd1 : M₁ 1 1 = 1 := by rw [ha1] at hdet₁; linarith
      have hact : M₁ • z = (T ^ (M₁ 0 1)) • z := by
        apply UpperHalfPlane.ext
        rw [coe_SL_smul_eq, ModularGroup.coe_T_zpow_smul_eq]
        have ha1' : M₁ 0 0 = 1 := ha1
        have hc1' : M₁ 1 0 = 0 := hc₁_0
        rw [ha1', hc1', hd1]
        push_cast; ring
      rw [hact, hT_zpow]
    · have hd1 : M₁ 1 1 = -1 := by rw [ha1] at hdet₁; linarith
      have hact : M₁ • z = (T ^ (-M₁ 0 1)) • z := by
        apply UpperHalfPlane.ext
        rw [coe_SL_smul_eq, ModularGroup.coe_T_zpow_smul_eq]
        have ha1' : M₁ 0 0 = -1 := ha1
        have hc1' : M₁ 1 0 = 0 := hc₁_0
        rw [ha1', hc1', hd1]
        push_cast; ring
      rw [hact, hT_zpow]
  obtain ⟨u, v, huv⟩ := hcop_a₁_48N
  set w₀ : ℤ := -b * u
  set sgn_c₁ : ℤ := if 0 < c₁ then 1 else -1
  set w : ℤ := w₀ + ((48 * N : ℕ) : ℤ) * sgn_c₁ * (|d + w₀ * c₁| + 1)
  set M₂ : SL(2, ℤ) := M₁ * T ^ w
  have hM₂_mem : M₂ ∈ Gamma1 N := by
    refine Subgroup.mul_mem _ hM₁_mem ?_
    rw [Gamma1_mem]; simp [coe_T_zpow]
  suffices hM₂ : ∀ z : ℍ, generalizedEtaProduct N r (M₂ • z) = generalizedEtaProduct N r z by
    exact (forall_smul_eq_iff_mul_right (hT_zpow w) M₁).mp hM₂
  have hM₂_entries : M₂ 0 0 = a₁ ∧ M₂ 0 1 = b + w * a₁ ∧ M₂ 1 0 = c₁ ∧
      M₂ 1 1 = d + w * c₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [M₂, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
        Fin.sum_univ_two, a₁]
    · simp only [M₂, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, a₁,
        hM₁_01]
      ring
    · simp [M₂, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
        Fin.sum_univ_two, c₁]
    · simp only [M₂, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val_fin_one, c₁,
        hM₁_11]
      ring
  set b₂ : ℤ := M₂ 0 1
  set d₂ : ℤ := M₂ 1 1
  have hb₂_48N : ((48 * N : ℕ) : ℤ) ∣ b₂ := by
    rw [hM₂_entries.2.1]
    refine ⟨b * v + sgn_c₁ * (|d + w₀ * c₁| + 1) * a₁, ?_⟩
    dsimp only [w, w₀]
    linear_combination -b * huv
  have hd₂_pos : 0 < d₂ := by
    rw [hM₂_entries.2.2.2]
    dsimp only [w, sgn_c₁]
    have h48_ge : (1 : ℤ) ≤ ((48 * N : ℕ) : ℤ) := by
      have : 1 ≤ 48 * N := by have := NeZero.pos N; omega
      exact_mod_cast this
    have hc_prod : 1 ≤ (if 0 < c₁ then (1 : ℤ) else -1) * c₁ := by
      split_ifs with hp <;> omega
    have hbig : |d + w₀ * c₁| + 1 ≤
        ((48 * N : ℕ) : ℤ) * (if 0 < c₁ then 1 else -1) * (|d + w₀ * c₁| + 1) * c₁ := by
      have h1 : 1 ≤ ((48 * N : ℕ) : ℤ) * ((if 0 < c₁ then 1 else -1) * c₁) :=
        one_le_mul_of_one_le_of_one_le h48_ge hc_prod
      have hnn : 0 ≤ |d + w₀ * c₁| + 1 := by positivity
      calc |d + w₀ * c₁| + 1 = 1 * (|d + w₀ * c₁| + 1) := (one_mul _).symm
        _ ≤ (((48 * N : ℕ) : ℤ) * ((if 0 < c₁ then 1 else -1) * c₁)) * (|d + w₀ * c₁| + 1) :=
          mul_le_mul_of_nonneg_right h1 hnn
        _ = _ := by ring
    have habs := neg_abs_le (d + w₀ * c₁)
    linarith
  have hdet₂ : a₁ * d₂ - b₂ * c₁ = 1 := by
    have hd := M₂.det_coe
    rw [Matrix.det_fin_two, hM₂_entries.1, hM₂_entries.2.2.1] at hd
    exact hd
  obtain ⟨kb₂, hkb₂⟩ := hb₂_48N
  have hcop_d₂_48 : IsCoprime d₂ 48 :=
    ⟨a₁, -(N : ℤ) * kb₂ * c₁, by push_cast at hkb₂; rw [hkb₂] at hdet₂; linarith⟩
  have hd₂_odd : Odd d₂ := by
    by_contra hd_ev
    obtain ⟨kd, hkd⟩ := Int.not_odd_iff_even.mp hd_ev
    obtain ⟨x, y, hxy⟩ := hcop_d₂_48
    have h2 : (2 : ℤ) ∣ x * d₂ + y * 48 := ⟨x * kd + 24 * y, by rw [hkd]; ring⟩
    rw [hxy] at h2; omega
  obtain ⟨_, _, hc₁_mod⟩ := (Gamma1_mem N M₂).mp hM₂_mem
  rw [hM₂_entries.2.2.1] at hc₁_mod
  obtain ⟨c₁', hc₁'⟩ : (N : ℤ) ∣ c₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ N).mp hc₁_mod
  obtain ⟨p, q_bez, hpq⟩ := hcop_d₂_48
  set z₂ : ℤ := -c₁' * p + 48 * (|c₁' * q_bez| + 1)
  set M₃ : SL(2, ℤ) := M₂ * lowerMat (N : ℤ) ^ z₂
  have hM₃_mem : M₃ ∈ Gamma1 N :=
    Subgroup.mul_mem _ hM₂_mem (Subgroup.zpow_mem _ (lowerMat_mem_Gamma1 N) z₂)
  suffices hM₃ : ∀ z : ℍ, generalizedEtaProduct N r (M₃ • z) = generalizedEtaProduct N r z by
    exact (forall_smul_eq_iff_mul_right (hL_zpow z₂) M₂).mp hM₃
  have hM₃_eq : M₃ = M₂ * lowerMat (z₂ * (N : ℤ)) := by rw [← lowerMat_zpow]
  have hM₃_01 : M₃ 0 1 = b₂ := by
    rw [hM₃_eq, mul_lowerMat_zero_one]
  have hM₃_10 : M₃ 1 0 = c₁ + d₂ * (N : ℤ) * z₂ := by
    rw [hM₃_eq, mul_lowerMat_one_zero, hM₂_entries.2.2.1]
    dsimp only [d₂]; ring
  have hM₃_11 : M₃ 1 1 = d₂ := by
    rw [hM₃_eq, mul_lowerMat_one_one]
  have hc₃_fac : M₃ 1 0 = ((48 * N : ℕ) : ℤ) * (c₁' * q_bez + d₂ * (|c₁' * q_bez| + 1)) := by
    rw [hM₃_10, hc₁']
    dsimp only [z₂]
    push_cast
    linear_combination -(N : ℤ) * c₁' * hpq
  have hc₃_48N : ((48 * N : ℕ) : ℤ) ∣ M₃ 1 0 := ⟨_, hc₃_fac⟩
  have hc₃_pos : 0 < M₃ 1 0 := by
    rw [hc₃_fac]
    have h48N_pos : 0 < 48 * N := by have := NeZero.pos N; omega
    apply mul_pos (by exact_mod_cast h48N_pos)
    have hd_ge1 : 1 ≤ d₂ := hd₂_pos
    have h1 : |c₁' * q_bez| + 1 ≤ d₂ * (|c₁' * q_bez| + 1) :=
      le_mul_of_one_le_left (by positivity) hd_ge1
    linarith [neg_abs_le (c₁' * q_bez)]
  intro z
  exact generalizedEtaProduct_smul_normalized hmod hM₃_mem
    (hM₃_01 ▸ ⟨kb₂, hkb₂⟩) hc₃_48N hc₃_pos (hM₃_11 ▸ hd₂_pos) (hM₃_11 ▸ hd₂_odd) z

/-- Slash-operator formulation of Robins's modularity theorem: for $\gamma \in \Gamma_1(N)$,
`generalizedEtaProduct N r ∣[(0 : ℤ)] γ = generalizedEtaProduct N r`. -/
theorem slashWeightZero_generalizedEtaProduct {N : ℕ} [NeZero N] {r : ℕ → ℕ → ℚ}
    (hmod : RobinsModularityCond N r) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    generalizedEtaProduct N r ∣[(0 : ℤ)] γ = generalizedEtaProduct N r := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  simpa using generalizedEtaProduct_smul_eq hmod hγ τ

end RobinsModularityProof

end Papers.arxiv_2510_17209
