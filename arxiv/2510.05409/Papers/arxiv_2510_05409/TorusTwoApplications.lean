module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Papers.arxiv_2510_05409.TorusApplications
public import TauCeti.NumberTheory.DiophantineApproximation.Exponent

import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Directional Poincaré Inequality on $\mathbb{T}^2$ and Perron Nonemptiness

This module formalizes the remaining corollaries of Section 3.1.1 of Dattori da Silva and
Pedroso Kowacs (`arXiv:2510.05409v1`), building on `TorusApplications`:

1. **Two-dimensional torus `\mathbb{T}^2` (Corollary 3.11)**:
   `coro_t2_iff`, `coro_t2_of_gt_irrationalityExponent`, and `coro_t2_of_quadratic` classify
   directional Poincaré inequalities on `\mathbb{T}^2` in terms of coordinate vanishing and
   non-Liouville / irrationality-exponent / quadratic-algebraic properties of `\alpha_2 / \alpha_1`.
2. **Global solvability with loss of derivatives (Corollary 3.12)**:
   `coro_torus_loss_of_derivatives_iff` proves equivalence between the directional Poincaré
   inequality with exponent `\delta \ge 1` and solvability `Yu = f` in `H^{2-\delta}(\mathbb{T}^n)`
   for every `f \in (\ker Y|_{H^1(\mathbb{T}^n)})^\perp`.
3. **Perron's algebraic-integer construction (Corollary 3.9)**:
   `coro_irrational_nonempty_self`, `coro_irrational_nonempty`, and
   `coro_irrational_nonempty_iff` prove that `\mathcal{B}_\delta` is nonempty for every
   `\delta \ge n` (`n \ge 2`) via `(1, 2^{1/n}, \dots, 2^{(n-1)/n})`, completing the exact
   characterization `(diophantineDirectionSet n δ).Nonempty ↔ (n : ℝ) ≤ δ`.

## Main declarations

* `Papers.arxiv_2510_05409.coro_t2_iff`,
  `Papers.arxiv_2510_05409.coro_t2_of_gt_irrationalityExponent`,
  `Papers.arxiv_2510_05409.coro_t2_of_quadratic`
* `Papers.arxiv_2510_05409.coro_torus_loss_of_derivatives_iff`
* `Papers.arxiv_2510_05409.coro_irrational_nonempty_self`,
  `Papers.arxiv_2510_05409.coro_irrational_nonempty`,
  `Papers.arxiv_2510_05409.coro_irrational_nonempty_iff`

## Source correspondence

* `main.tex`:
  * Corollary 3.11: `coro_t2_iff`, `coro_t2_of_gt_irrationalityExponent`,
    `coro_t2_of_quadratic`.
  * Corollary 3.12 (Section 3.1.1): `coro_torus_loss_of_derivatives_iff`.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_2510_05409

/-! ### 4. Two-dimensional torus $\mathbb{T}^2$ (Corollary 3.11) -/

section TorusTwo

private lemma smallestPosSingularValue_torus2_ge_of_rat_bound (α : Fin 2 → ℝ) (h0_ne : α 0 ≠ 0)
    {δ c₀ : ℝ} (hδ1 : 1 ≤ δ) (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1)
    (hrat_bound : ∀ (q : ℕ) (p : ℤ), 1 ≤ q → α 1 / α 0 ≠ (p : ℝ) / (q : ℝ) →
      c₀ * (q : ℝ) ^ (-δ) ≤ |α 1 / α 0 - (p : ℝ) / (q : ℝ)|) :
    ∃ C > 0, ∀ ξ : Fin 2 → ℤ, torusVectorFieldSymbol α ξ ≠ 0 →
      C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤
        smallestPosSingularValue (torusVectorFieldSymbol α ξ) := by
  refine ⟨|α 0| * c₀, mul_pos (abs_pos.mpr h0_ne) hc₀_pos, fun ξ hσ => ?_⟩
  have hinner_ne := mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mpr hσ
  rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne]
  by_cases hξ1 : ξ 1 = 0
  · rw [Fin.sum_univ_two] at hinner_ne ⊢
    simp only [hξ1, Int.cast_zero, mul_zero, add_zero, abs_mul] at hinner_ne ⊢
    have hξ0_ne : ξ 0 ≠ 0 := fun h => hinner_ne (by simp [h])
    have hge1 : (1 : ℝ) ≤ |(ξ 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hξ0_ne
    have hw_ge1 : (1 : ℝ) ≤ laplacianWeight (torusLaplacianEig ξ) :=
      one_le_laplacianWeight (torusLaplacianEig_nonneg ξ)
    have hrpow_le1 : laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hw_ge1 (by linarith)
    calc |α 0| * c₀ * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1))
        ≤ |α 0| * 1 * 1 := by
          gcongr
      _ = |α 0| := by ring
      _ ≤ |α 0| * |(ξ 0 : ℝ)| := by nlinarith [abs_pos.mpr h0_ne]
  · let q : ℕ := (ξ 1).natAbs
    have hq1 : 1 ≤ q := Int.natAbs_pos.mpr hξ1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hq_eq_abs : (q : ℝ) = |(ξ 1 : ℝ)| := by simp [q, Nat.cast_natAbs]
    let p : ℤ := if 0 < ξ 1 then -ξ 0 else ξ 0
    have hpq_ratio : (p : ℝ) / (q : ℝ) = -(ξ 0 : ℝ) / (ξ 1 : ℝ) := by
      dsimp [p, q]
      split_ifs with hpos
      · have hq_cast : (((ξ 1).natAbs : ℕ) : ℝ) = (ξ 1 : ℝ) := by
          rw [Nat.cast_natAbs, abs_of_pos hpos]
        rw [hq_cast]; push_cast; ring
      · have hneg : ξ 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hξ1
        have hq_cast : (((ξ 1).natAbs : ℕ) : ℝ) = -(ξ 1 : ℝ) := by
          rw [Nat.cast_natAbs, abs_of_neg hneg]
          push_cast
          rfl
        rw [hq_cast]; field_simp [Int.cast_ne_zero.mpr hξ1]
    have hsum_eq : |∑ j : Fin 2, α j * (ξ j : ℝ)| =
        |α 0| * (q : ℝ) * |α 1 / α 0 - (p : ℝ) / (q : ℝ)| := by
      rw [Fin.sum_univ_two, hpq_ratio, hq_eq_abs]
      have hξ1_ne : (ξ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hξ1
      have hlin : α 0 * (ξ 0 : ℝ) + α 1 * (ξ 1 : ℝ) =
          α 0 * (ξ 1 : ℝ) * (α 1 / α 0 - -(ξ 0 : ℝ) / (ξ 1 : ℝ)) := by
        field_simp [h0_ne, hξ1_ne]; ring
      rw [hlin, abs_mul, abs_mul]
    have hdiff_ne : α 1 / α 0 - (p : ℝ) / (q : ℝ) ≠ 0 := by
      intro h0
      apply hinner_ne
      rw [← abs_eq_zero, hsum_eq, h0, abs_zero, mul_zero]
    have hq_le_w : (q : ℝ) ≤ laplacianWeight (torusLaplacianEig ξ) := by
      rw [hq_eq_abs]
      exact (by
        rw [torusFreqNorm_def, torusLaplacianEig_def, Fin.sum_univ_two,
          ← Real.sqrt_sq (abs_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rw [sq_abs]; linarith [sq_nonneg (ξ 0 : ℝ)] : |(ξ 1 : ℝ)| ≤ torusFreqNorm ξ).trans
        (torusFreqNorm_le_laplacianWeight ξ)
    have hexp_nonneg : 0 ≤ δ - 1 := sub_nonneg.mpr hδ1
    have hrpow_w : laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤ (q : ℝ) ^ (-(δ - 1)) :=
      Real.rpow_le_rpow_of_nonpos hq_pos hq_le_w (neg_nonpos.mpr hexp_nonneg)
    have hrat := hrat_bound q p hq1 (sub_ne_zero.mp hdiff_ne)
    rw [hsum_eq]
    calc |α 0| * c₀ * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1))
        ≤ |α 0| * c₀ * (q : ℝ) ^ (-(δ - 1)) :=
          mul_le_mul_of_nonneg_left hrpow_w (by positivity)
      _ = |α 0| * (q : ℝ) * (c₀ * (q : ℝ) ^ (-δ)) := by
          have hq_split : (q : ℝ) * (q : ℝ) ^ (-δ) = (q : ℝ) ^ (-(δ - 1)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
            rw [← Real.rpow_add hq_pos]
            congr 1; ring
          calc |α 0| * c₀ * (q : ℝ) ^ (-(δ - 1))
              = |α 0| * c₀ * ((q : ℝ) * (q : ℝ) ^ (-δ)) := by rw [hq_split]
            _ = |α 0| * (q : ℝ) * (c₀ * (q : ℝ) ^ (-δ)) := by ring
      _ ≤ |α 0| * (q : ℝ) * |α 1 / α 0 - (p : ℝ) / (q : ℝ)| :=
          mul_le_mul_of_nonneg_left hrat (by positivity)

private lemma exists_rat_bound_of_not_liouvilleWith {β δ : ℝ} (hδ1 : 1 ≤ δ)
    (hnot_lw : ¬ LiouvilleWith δ β) :
    ∃ c₀ > 0, c₀ ≤ 1 ∧ ∀ (q : ℕ) (p : ℤ), 1 ≤ q → β ≠ (p : ℝ) / (q : ℝ) →
      c₀ * (q : ℝ) ^ (-δ) ≤ |β - (p : ℝ) / (q : ℝ)| := by
  dsimp [LiouvilleWith] at hnot_lw
  push Not at hnot_lw
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hnot_lw 1)
  let S_fin : Finset (ℕ × ℤ) :=
    (Finset.Ico 1 (N₀ + 1)) ×ˢ
      (Finset.Icc (-⌈(|β| + 1) * (N₀ : ℝ)⌉ - 1) (⌈(|β| + 1) * (N₀ : ℝ)⌉ + 1))
  let S_good : Finset (ℕ × ℤ) := S_fin.filter fun pq => β ≠ (pq.2 : ℝ) / (pq.1 : ℝ)
  let c_small : ℝ := if hS : S_good.Nonempty then
    S_good.inf' hS fun pq => |β - (pq.2 : ℝ) / (pq.1 : ℝ)| * (pq.1 : ℝ) ^ δ else 1
  have hc_small_pos : 0 < c_small := by
    dsimp [c_small]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro pq hpq
      dsimp only [S_good, S_fin] at hpq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hpq
      exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hpq.2))
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpq.1.1.1) δ)
    · exact zero_lt_one
  refine ⟨min 1 c_small, lt_min zero_lt_one hc_small_pos, min_le_left 1 c_small,
    fun q p hq1 hne => ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  by_cases hq_large : N₀ ≤ q
  · have hge := hN₀ q hq_large p hne
    rw [one_div, ← Real.rpow_neg hq_pos.le] at hge
    exact (mul_le_mul_of_nonneg_right (min_le_left 1 c_small)
      (Real.rpow_nonneg hq_pos.le _)).trans ((one_mul _).trans_le hge)
  · push Not at hq_large
    by_cases hfar : 1 ≤ |β - (p : ℝ) / (q : ℝ)|
    · have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hrpow_le1 : (q : ℝ) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
      exact (mul_le_mul (min_le_left 1 c_small) hrpow_le1
        (Real.rpow_nonneg hq_pos.le _) zero_le_one).trans (by linarith)
    · push Not at hfar
      have hpq_mem : (q, p) ∈ S_good := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hq1, by omega⟩,
          Finset.mem_Icc.mpr ?_⟩, hne⟩
        have hp_le : |(p : ℝ)| ≤ (|β| + 1) * (N₀ : ℝ) := by
          have h1 : |(p : ℝ) / (q : ℝ)| ≤ |β| + 1 := by
            have htri := abs_sub_le ((p : ℝ) / (q : ℝ)) β 0
            simp only [sub_zero] at htri; rw [abs_sub_comm] at hfar; linarith
          rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h1
          have hqN : (q : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hq_large.le
          nlinarith [abs_nonneg β]
        have hp_int : |p| ≤ ⌈(|β| + 1) * (N₀ : ℝ)⌉ := by
          exact_mod_cast hp_le.trans (Int.le_ceil _)
        obtain ⟨hp1, hp2⟩ := abs_le.mp hp_int
        exact ⟨by omega, by omega⟩
      have hS_ne : S_good.Nonempty := ⟨(q, p), hpq_mem⟩
      have hc₀_le : min 1 c_small ≤ |β - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ δ :=
        (min_le_right 1 c_small).trans
          (by dsimp [c_small]; rw [dite_eq_left hS_ne]; exact Finset.inf'_le _ hpq_mem)
      rw [Real.rpow_neg hq_pos.le]
      calc min 1 c_small * ((q : ℝ) ^ δ)⁻¹
          ≤ (|β - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ δ) * ((q : ℝ) ^ δ)⁻¹ :=
            mul_le_mul_of_nonneg_right hc₀_le (inv_nonneg.mpr (Real.rpow_nonneg hq_pos.le _))
        _ = |β - (p : ℝ) / (q : ℝ)| := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq_pos δ).ne', mul_one]

/-- **Corollary 3.11, full classification**:
For `\alpha = (\alpha_1, \alpha_2) \in \mathbb{R}^2`, there exist `\delta \ge 1` and `c_\alpha > 0`
such that the directional Poincaré inequality holds on `(\ker Y|_{H^1(\mathbb{T}^2)})^\perp`
if and only if either `\alpha_1 = 0` or `\alpha_2 = 0`, or `\alpha_1 \alpha_2 \ne 0` and
`\alpha_2 / \alpha_1` is not a Liouville number. -/
theorem coro_t2_iff (α : Fin 2 → ℝ) :
    (∃ δ ≥ (1 : ℝ), ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel 2),
      MemSobolev torusLaplacianEig 1 u →
      u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
      c * (sobolevNorm torusLaplacianEig 0 u) ^ δ ≤
        (gradientNorm torusLaplacianEig u) ^ (δ - 1) *
          sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u)) ↔
      (α 0 = 0 ∨ α 1 = 0) ∨ (α 0 * α 1 ≠ 0 ∧ ¬ Liouville (α 1 / α 0)) := by
  have hY0 : (torusVectorFieldMultiplier α).symbol 0 = 0 := by
    rw [torusVectorFieldMultiplier_symbol, torusVectorFieldSymbol_eq_zero_iff]
    simp
  have hmult : ∀ δ : ℝ, 1 ≤ δ →
      ((∃ c > 0, ∀ u : FourierSeq (torusIrrepModel 2),
        MemSobolev torusLaplacianEig 1 u →
        u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
        c * (sobolevNorm torusLaplacianEig 0 u) ^ δ ≤
          (gradientNorm torusLaplacianEig u) ^ (δ - 1) *
            sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u)) ↔
       ∃ C > 0, ∀ ξ : Fin 2 → ℤ, torusVectorFieldSymbol α ξ ≠ 0 →
         C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤
           smallestPosSingularValue (torusVectorFieldSymbol α ξ)) := by
    intro δ hδ
    have hg := directional_poincare_general_iff torusLaplacianEig_nonneg
      (i₀ := (0 : Fin 2 → ℤ)) (νMin := 1) zero_lt_one
      (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
      (torusVectorFieldMultiplier α) hY0 hδ
    constructor
    · rintro ⟨c, hc, hP⟩
      exact hg.mp ⟨c, hc, fun u hu => hP u (by simpa using hu.1) hu⟩
    · rintro ⟨C, hC, hS⟩
      obtain ⟨c, hc, hP⟩ := hg.mpr ⟨C, hC, hS⟩
      exact ⟨c, hc, fun u _ hu => hP u hu⟩
  constructor
  · rintro ⟨δ, hδ, hc⟩
    rw [hmult δ hδ] at hc
    by_cases hzero : α 0 = 0 ∨ α 1 = 0
    · exact Or.inl hzero
    · push Not at hzero
      refine Or.inr ⟨mul_ne_zero hzero.1 hzero.2, fun hliouv => ?_⟩
      obtain ⟨C, hC, hα⟩ := hc
      let M : ℝ := Real.sqrt (1 + ((|α 1 / α 0| + 1) ^ 2 + 1))
      have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
      have hexp_nonneg : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
      have hCM_pos : 0 < C * M ^ (-(δ - 1)) :=
        mul_pos hC (Real.rpow_pos_of_pos hM_pos _)
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
        (|α 0| / (C * M ^ (-(δ - 1)))) (by norm_num : (1 : ℝ) < 2)
      obtain ⟨p, q, hq1, hne, happrox⟩ := hliouv (Nat.ceil δ + 2 + k)
      have hq_pos_int : 0 < q := by omega
      have hq_pos : (0 : ℝ) < q := Int.cast_pos.mpr hq_pos_int
      have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq1
      let ξ : Fin 2 → ℤ := ![-p, q]
      have hsum_eq :
          ∑ j : Fin 2, α j * (ξ j : ℝ) = α 0 * (q : ℝ) * (α 1 / α 0 - (p : ℝ) / (q : ℝ)) := by
        rw [Fin.sum_univ_two]
        simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_neg]
        field_simp [hzero.1, hq_pos.ne']
        ring
      have hdiff_ne : α 1 / α 0 - (p : ℝ) / (q : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have hinner_ne : ∑ j : Fin 2, α j * (ξ j : ℝ) ≠ 0 := by
        rw [hsum_eq]
        exact mul_ne_zero (mul_ne_zero hzero.1 hq_pos.ne') hdiff_ne
      have hσ_ne : torusVectorFieldSymbol α ξ ≠ 0 :=
        mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mp hinner_ne
      have hlow := hα ξ hσ_ne
      rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne, hsum_eq, abs_mul, abs_mul,
        abs_of_pos hq_pos] at hlow
      have hp_bound : |(p : ℝ)| ≤ (|α 1 / α 0| + 1) * (q : ℝ) := by
        have h1 : |(p : ℝ) / (q : ℝ) - α 1 / α 0| ≤ 1 := by
          rw [abs_sub_comm]
          exact happrox.le.trans (div_le_one_of_le₀
            (one_le_pow₀ (by linarith)) (by positivity))
        have h2 : |(p : ℝ) / (q : ℝ)| ≤ |α 1 / α 0| + 1 := by
          have htri := abs_sub_le ((p : ℝ) / (q : ℝ)) (α 1 / α 0) 0
          simp only [sub_zero] at htri
          linarith
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at h2
        exact h2
      have hw_le : laplacianWeight (torusLaplacianEig ξ) ≤ M * (q : ℝ) := by
        rw [laplacianWeight_def, torusLaplacianEig_def, Fin.sum_univ_two, ← Real.sqrt_sq hq_pos.le,
          ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_neg, neg_sq]
        have hp_sq : (p : ℝ) ^ 2 ≤ (|α 1 / α 0| + 1) ^ 2 * (q : ℝ) ^ 2 := by
          nlinarith [abs_nonneg (p : ℝ), sq_abs (p : ℝ)]
        have hM_sq : M ^ 2 = 1 + ((|α 1 / α 0| + 1) ^ 2 + 1) := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (q : ℝ)]
      have hrpow_le :
          (M * (q : ℝ)) ^ (-(δ - 1)) ≤ laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) :=
        Real.rpow_le_rpow_of_nonpos (laplacianWeight_pos (torusLaplacianEig_nonneg _))
          hw_le (neg_nonpos.mpr hexp_nonneg)
      rw [Real.mul_rpow hM_pos.le hq_pos.le] at hrpow_le
      have hupp : |α 0| * (q : ℝ) * |α 1 / α 0 - (p : ℝ) / (q : ℝ)| <
          |α 0| * (q : ℝ) ^ ((1 : ℝ) - (Nat.ceil δ + 2 + k : ℕ)) := by
        have hlt : |α 1 / α 0 - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(Nat.ceil δ + 2 + k : ℕ) : ℝ) := by
          rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, ← one_div]
          exact happrox
        calc |α 0| * (q : ℝ) * |α 1 / α 0 - (p : ℝ) / (q : ℝ)|
            < |α 0| * (q : ℝ) * (q : ℝ) ^ (-(Nat.ceil δ + 2 + k : ℕ) : ℝ) := by
              gcongr
              exact mul_pos (abs_pos.mpr hzero.1) hq_pos
          _ = |α 0| * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(Nat.ceil δ + 2 + k : ℕ) : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = |α 0| * (q : ℝ) ^ ((1 : ℝ) - (Nat.ceil δ + 2 + k : ℕ)) := by
              rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
      have hq_exp : (q : ℝ) ^ ((1 : ℝ) - (Nat.ceil δ + 2 + k : ℕ)) ≤
          ((2 : ℝ) ^ k)⁻¹ * (q : ℝ) ^ (-(δ - 1)) := by
        have hsplit : ((1 : ℝ) - (Nat.ceil δ + 2 + k : ℕ)) =
            (-(k : ℝ)) + (-(δ - 1) - (2 + ((Nat.ceil δ : ℝ) - δ))) := by
          push_cast; ring
        rw [hsplit, Real.rpow_add hq_pos]
        have h1 : (q : ℝ) ^ (-(k : ℝ)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
          rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast]
          exact inv_anti₀ (pow_pos zero_lt_two k) (pow_le_pow_left₀ zero_le_two hq_ge2 k)
        have h2 : (q : ℝ) ^ (-(δ - 1) - (2 + ((Nat.ceil δ : ℝ) - δ))) ≤ (q : ℝ) ^ (-(δ - 1)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          linarith [Nat.le_ceil δ]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg hq_pos.le _) (by positivity)
      have hcomb : C * M ^ (-(δ - 1)) * (q : ℝ) ^ (-(δ - 1)) <
          |α 0| * (((2 : ℝ) ^ k)⁻¹ * (q : ℝ) ^ (-(δ - 1))) := by
        calc C * M ^ (-(δ - 1)) * (q : ℝ) ^ (-(δ - 1))
            = C * (M ^ (-(δ - 1)) * (q : ℝ) ^ (-(δ - 1))) := by ring
          _ ≤ C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) :=
              mul_le_mul_of_nonneg_left hrpow_le hC.le
          _ ≤ |α 0| * (q : ℝ) * |α 1 / α 0 - (p : ℝ) / (q : ℝ)| := hlow
          _ < |α 0| * (q : ℝ) ^ ((1 : ℝ) - (Nat.ceil δ + 2 + k : ℕ)) := hupp
          _ ≤ |α 0| * (((2 : ℝ) ^ k)⁻¹ * (q : ℝ) ^ (-(δ - 1))) :=
              mul_le_mul_of_nonneg_left hq_exp (abs_nonneg _)
      have hq_rpow_pos : 0 < (q : ℝ) ^ (-(δ - 1)) := Real.rpow_pos_of_pos hq_pos _
      have hk_cancel : C * M ^ (-(δ - 1)) < |α 0| * ((2 : ℝ) ^ k)⁻¹ := by
        nlinarith
      have hcontra : (2 : ℝ) ^ k < |α 0| / (C * M ^ (-(δ - 1))) := by
        rw [lt_div_iff₀ hCM_pos]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
        have h1 : (2 : ℝ) ^ k * (C * M ^ (-(δ - 1))) < (2 : ℝ) ^ k * (|α 0| * ((2 : ℝ) ^ k)⁻¹) :=
          mul_lt_mul_of_pos_left hk_cancel hpow_pos
        have h2 : (2 : ℝ) ^ k * (|α 0| * ((2 : ℝ) ^ k)⁻¹) = |α 0| := by
          rw [mul_comm (|α 0|), ← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
        linarith
      linarith
  · rintro (hzero | ⟨hprod_ne, hnot_liouv⟩)
    · refine ⟨1, le_rfl, ?_⟩
      rw [hmult 1 le_rfl]
      simp only [sub_self, neg_zero, Real.rpow_zero, mul_one]
      rcases hzero with h0 | h1
      · by_cases h1 : α 1 = 0
        · refine ⟨1, zero_lt_one, fun ξ hσ => ?_⟩
          exfalso; apply hσ
          rw [torusVectorFieldSymbol_eq_zero_iff, Fin.sum_univ_two]; simp [h0, h1]
        · refine ⟨|α 1|, abs_pos.mpr h1, fun ξ hσ => ?_⟩
          have hinner_ne := mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mpr hσ
          rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne]
          rw [Fin.sum_univ_two] at hinner_ne ⊢
          simp only [h0, zero_mul, zero_add, abs_mul] at hinner_ne ⊢
          have hξ1_ne : ξ 1 ≠ 0 := fun h => hinner_ne (by simp [h])
          have hge1 : (1 : ℝ) ≤ |(ξ 1 : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hξ1_ne
          nlinarith [abs_pos.mpr h1]
      · by_cases h0 : α 0 = 0
        · refine ⟨1, zero_lt_one, fun ξ hσ => ?_⟩
          exfalso; apply hσ
          rw [torusVectorFieldSymbol_eq_zero_iff, Fin.sum_univ_two]; simp [h0, h1]
        · refine ⟨|α 0|, abs_pos.mpr h0, fun ξ hσ => ?_⟩
          have hinner_ne := mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mpr hσ
          rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne]
          rw [Fin.sum_univ_two] at hinner_ne ⊢
          simp only [h1, zero_mul, add_zero, abs_mul] at hinner_ne ⊢
          have hξ0_ne : ξ 0 ≠ 0 := fun h => hinner_ne (by simp [h])
          have hge1 : (1 : ℝ) ≤ |(ξ 0 : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hξ0_ne
          nlinarith [abs_pos.mpr h0]
    · have h0_ne : α 0 ≠ 0 := left_ne_zero_of_mul hprod_ne
      have h1_ne : α 1 ≠ 0 := right_ne_zero_of_mul hprod_ne
      obtain ⟨δ₀, hnot_lw₀⟩ := not_forall.mp (mt forall_liouvilleWith_iff.mp hnot_liouv)
      let δ : ℝ := max 1 δ₀
      have hδ1 : 1 ≤ δ := le_max_left 1 δ₀
      have hnot_lw : ¬ LiouvilleWith δ (α 1 / α 0) :=
        fun h => hnot_lw₀ (h.mono (le_max_right 1 δ₀))
      refine ⟨δ, hδ1, ?_⟩
      rw [hmult δ hδ1]
      obtain ⟨c₀, hc₀_pos, hc₀_le1, hrat_bound⟩ :=
        exists_rat_bound_of_not_liouvilleWith hδ1 hnot_lw
      exact smallestPosSingularValue_torus2_ge_of_rat_bound α h0_ne hδ1 hc₀_pos hc₀_le1 hrat_bound

/-- **Corollary 3.11, part (2.1)**:
When `\alpha_1 \alpha_2 \ne 0` and `\delta \ge 1` exceeds the irrationality exponent of
`\alpha_2 / \alpha_1` (in particular, for every `\delta > 2` when `\alpha_2 / \alpha_1` is
irrational algebraic, by Roth's theorem `IsAlgebraic.irrationalityExponent_eq_two`), the
directional Poincaré inequality on `\mathbb{T}^2` holds with exponent `\delta`. -/
theorem coro_t2_of_gt_irrationalityExponent (α : Fin 2 → ℝ) {δ : ℝ} (hδ : 1 ≤ δ)
    (hexp : TauCeti.irrationalityExponent (α 1 / α 0) < ENNReal.ofReal δ) :
    ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel 2),
      MemSobolev torusLaplacianEig 1 u →
      u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
      c * (sobolevNorm torusLaplacianEig 0 u) ^ δ ≤
        (gradientNorm torusLaplacianEig u) ^ (δ - 1) *
          sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u) := by
  have hY0 : (torusVectorFieldMultiplier α).symbol 0 = 0 := by
    rw [torusVectorFieldMultiplier_symbol, torusVectorFieldSymbol_eq_zero_iff]
    simp
  have hg := directional_poincare_general_iff torusLaplacianEig_nonneg
    (i₀ := (0 : Fin 2 → ℤ)) (νMin := 1) zero_lt_one
    (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
    (torusVectorFieldMultiplier α) hY0 hδ
  have hnot_liouv : ¬ Liouville (α 1 / α 0) := by
    rw [← TauCeti.irrationalityExponent_eq_top_iff]
    exact ne_of_lt (lt_of_lt_of_le hexp le_top)
  have hfrom_sym :
      (∃ C > 0, ∀ ξ : Fin 2 → ℤ, torusVectorFieldSymbol α ξ ≠ 0 →
        C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤
          smallestPosSingularValue (torusVectorFieldSymbol α ξ)) →
      ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel 2),
        MemSobolev torusLaplacianEig 1 u →
        u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
        c * (sobolevNorm torusLaplacianEig 0 u) ^ δ ≤
          (gradientNorm torusLaplacianEig u) ^ (δ - 1) *
            sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u) := by
    rintro ⟨C, hC, hS⟩
    obtain ⟨c, hc, hP⟩ := hg.mpr ⟨C, hC, hS⟩
    exact ⟨c, hc, fun u _ hu => hP u hu⟩
  by_cases hzero : α 0 = 0 ∨ α 1 = 0
  · refine hfrom_sym ?_
    rcases hzero with h0 | h1'
    · by_cases h1'' : α 1 = 0
      · refine ⟨1, zero_lt_one, fun ξ hσ => ?_⟩
        exfalso; apply hσ
        rw [torusVectorFieldSymbol_eq_zero_iff, Fin.sum_univ_two]; simp [h0, h1'']
      · refine ⟨|α 1|, abs_pos.mpr h1'', fun ξ hσ => ?_⟩
        have hinner_ne := mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mpr hσ
        rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne]
        rw [Fin.sum_univ_two] at hinner_ne ⊢
        simp only [h0, zero_mul, zero_add, abs_mul] at hinner_ne ⊢
        have hξ1_ne : ξ 1 ≠ 0 := fun h => hinner_ne (by simp [h])
        have hge1 : (1 : ℝ) ≤ |(ξ 1 : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hξ1_ne
        have hrpow_le1 : laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_laplacianWeight (torusLaplacianEig_nonneg ξ)) (by linarith)
        nlinarith [abs_pos.mpr h1'']
    · by_cases h0' : α 0 = 0
      · refine ⟨1, zero_lt_one, fun ξ hσ => ?_⟩
        exfalso; apply hσ
        rw [torusVectorFieldSymbol_eq_zero_iff, Fin.sum_univ_two]; simp [h0', h1']
      · refine ⟨|α 0|, abs_pos.mpr h0', fun ξ hσ => ?_⟩
        have hinner_ne := mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mpr hσ
        rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner_ne]
        rw [Fin.sum_univ_two] at hinner_ne ⊢
        simp only [h1', zero_mul, add_zero, abs_mul] at hinner_ne ⊢
        have hξ0_ne : ξ 0 ≠ 0 := fun h => hinner_ne (by simp [h])
        have hge1 : (1 : ℝ) ≤ |(ξ 0 : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hξ0_ne
        have hrpow_le1 : laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_laplacianWeight (torusLaplacianEig_nonneg ξ)) (by linarith)
        nlinarith [abs_pos.mpr h0']
  · push Not at hzero
    have hnot_lw : ¬ LiouvilleWith δ (α 1 / α 0) := by
      intro hlw
      exact not_lt_of_ge (TauCeti.irrationalityExponent_le_iff.mp le_rfl δ hlw) hexp
    refine hfrom_sym ?_
    obtain ⟨c₀, hc₀_pos, hc₀_le1, hrat_bound⟩ :=
      exists_rat_bound_of_not_liouvilleWith hδ hnot_lw
    exact smallestPosSingularValue_torus2_ge_of_rat_bound α hzero.1 hδ hc₀_pos hc₀_le1 hrat_bound

/-- **Corollary 3.11, part (2.2)**:
If `\alpha_1 \alpha_2 \ne 0` and `\alpha_2 / \alpha_1` is algebraic of degree `2`, then the
directional Poincaré inequality on `\mathbb{T}^2` holds with sharp exponent `\delta = 2`. -/
theorem coro_t2_of_quadratic (α : Fin 2 → ℝ) (hprod : α 0 * α 1 ≠ 0)
    (hdeg : (minpoly ℚ (α 1 / α 0)).natDegree = 2) :
    ∃ c > 0, ∀ u : FourierSeq (torusIrrepModel 2),
      MemSobolev torusLaplacianEig 1 u →
      u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
      c * (sobolevNorm torusLaplacianEig 0 u) ^ (2 : ℝ) ≤
        (gradientNorm torusLaplacianEig u) ^ ((2 : ℝ) - 1) *
          sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) u) := by
  have hY0 : (torusVectorFieldMultiplier α).symbol 0 = 0 := by
    rw [torusVectorFieldMultiplier_symbol, torusVectorFieldSymbol_eq_zero_iff]
    simp
  have hg := directional_poincare_general_iff torusLaplacianEig_nonneg
    (i₀ := (0 : Fin 2 → ℤ)) (νMin := 1) zero_lt_one
    (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
    (torusVectorFieldMultiplier α) hY0 (by norm_num : (1 : ℝ) ≤ 2)
  have hbad : TauCeti.BadlyApproximable (α 1 / α 0) :=
    TauCeti.badlyApproximable_of_natDegree_minpoly_eq_two hdeg
  obtain ⟨c, hc, hrat⟩ := TauCeti.badlyApproximable_iff_forall_ratCast.mp hbad
  let c₀ : ℝ := min 1 c
  have hc₀ : 0 < c₀ := lt_min zero_lt_one hc
  have hrat_bound : ∀ (q : ℕ) (p : ℤ), 1 ≤ q → α 1 / α 0 ≠ (p : ℝ) / (q : ℝ) →
      c₀ * (q : ℝ) ^ (-(2 : ℝ)) ≤ |α 1 / α 0 - (p : ℝ) / (q : ℝ)| := by
    intro q p hq1 _
    let r : ℚ := (p : ℚ) / (q : ℚ)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hdvd : r.den ∣ q := by
      have hmk : r = Rat.divInt p q := by simp [r, Rat.divInt_eq_div]
      rw [hmk]
      simpa using Int.ofNat_dvd_left.mp (Rat.den_dvd p q)
    have hden_le : (r.den : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq1 hdvd
    have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have hcast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by simp [r, Rat.cast_div]
    calc c₀ * (q : ℝ) ^ (-(2 : ℝ))
        = c₀ / (q : ℝ) ^ 2 := by
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
            Real.rpow_natCast, div_eq_mul_inv]
      _ ≤ c₀ / (r.den : ℝ) ^ 2 := by gcongr
      _ ≤ |α 1 / α 0 - (r : ℝ)| :=
          (div_le_div_of_nonneg_right (min_le_right 1 c) (sq_nonneg _)).trans (hrat r)
      _ = |α 1 / α 0 - (p : ℝ) / (q : ℝ)| := by rw [hcast]
  obtain ⟨C, hC, hS⟩ := smallestPosSingularValue_torus2_ge_of_rat_bound α
    (left_ne_zero_of_mul hprod) (by norm_num : (1 : ℝ) ≤ 2) hc₀ (min_le_left 1 c) hrat_bound
  obtain ⟨c', hc', hP⟩ := hg.mpr ⟨C, hC, hS⟩
  exact ⟨c', hc', fun u _ hu => hP u hu⟩

end TorusTwo

/-! ### 5. Global solvability with loss of derivatives (Section 3.1.1, unnumbered corollary) -/

section TorusLossOfDerivatives

private lemma torus_univ_eq_singleton {n : ℕ} (ξ : Fin n → ℤ) :
    (Finset.univ : Finset (Fin (torusIrrepModel n ξ).dim)) = {⟨0, by simp⟩} := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Fin.ext (Nat.lt_one_iff.mp (torusIrrepModel_dim n ξ ▸ j.isLt))

/-- **Corollary 3.12 (Section 3.1.1)**:
For `\alpha \in \mathbb{R}^n`, `Y = \langle \nabla_{\mathbb{T}^n}, \alpha \rangle`, and
`\delta \ge 1`, global solvability of `Yu = f` in `H^{2 - \delta}(\mathbb{T}^n)` for every
`f \in (\ker Y|_{H^1(\mathbb{T}^n)})^\perp` is equivalent to the directional Poincaré inequality
`\|\nabla_{\mathbb{T}^n} f\|_{L^2(\mathbb{T}^n)}^{\delta - 1}`
`\|\langle \nabla_{\mathbb{T}^n} f, \alpha \rangle\|_{L^2(\mathbb{T}^n)} \ge`
`c \|f\|_{L^2(\mathbb{T}^n)}^\delta`
for every `f \in (\ker Y|_{H^1(\mathbb{T}^n)})^\perp`. -/
theorem coro_torus_loss_of_derivatives_iff {n : ℕ} (α : Fin n → ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    (∀ f : FourierSeq (torusIrrepModel n),
      MemSobolev torusLaplacianEig 1 f →
      f ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
      ∃ u : FourierSeq (torusIrrepModel n),
        MemSobolev torusLaplacianEig (2 - δ) u ∧
        multiplierApply (torusVectorFieldSymbol α) u = f) ↔
      ∃ c > 0, ∀ f : FourierSeq (torusIrrepModel n),
        MemSobolev torusLaplacianEig 1 f →
        f ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
        c * (sobolevNorm torusLaplacianEig 0 f) ^ δ ≤
          (gradientNorm torusLaplacianEig f) ^ (δ - 1) *
            sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) f) := by
  have hY0 : (torusVectorFieldMultiplier α).symbol 0 = 0 := by
    rw [torusVectorFieldMultiplier_symbol, torusVectorFieldSymbol_eq_zero_iff]
    simp
  have hg := directional_poincare_general_iff torusLaplacianEig_nonneg
    (i₀ := (0 : Fin n → ℤ)) (νMin := 1) zero_lt_one
    (fun ξ hξ => one_le_torusLaplacianEig_of_ne_zero hξ)
    (torusVectorFieldMultiplier α) hY0 hδ
  have hiff_sym : (∃ c > 0, ∀ f : FourierSeq (torusIrrepModel n),
      MemSobolev torusLaplacianEig 1 f →
      f ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) →
      c * (sobolevNorm torusLaplacianEig 0 f) ^ δ ≤
        (gradientNorm torusLaplacianEig f) ^ (δ - 1) *
          sobolevNorm torusLaplacianEig 0 (multiplierApply (torusVectorFieldSymbol α) f)) ↔
      ∃ C > 0, ∀ ξ : Fin n → ℤ, torusVectorFieldSymbol α ξ ≠ 0 →
        C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ≤
          smallestPosSingularValue (torusVectorFieldSymbol α ξ) := by
    constructor
    · rintro ⟨c, hc, hP⟩
      exact hg.mp ⟨c, hc, fun f hf => hP f (by simpa using hf.1) hf⟩
    · rintro ⟨C, hC, hS⟩
      obtain ⟨c, hc, hP⟩ := hg.mpr ⟨C, hC, hS⟩
      exact ⟨c, hc, fun f _ hf => hP f hf⟩
  rw [hiff_sym]
  constructor
  · intro hsolv
    by_contra hno_bound
    push Not at hno_bound
    have hex_mode : ∀ k : ℕ, ∃ ξ : Fin n → ℤ,
        torusVectorFieldSymbol α ξ ≠ 0 ∧
        smallestPosSingularValue (torusVectorFieldSymbol α ξ) <
          (1 / (2 : ℝ) ^ k) * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) :=
      fun k => hno_bound (1 / (2 : ℝ) ^ k) (by positivity)
    choose ξ_seq hσ_ne hsmall using hex_mode
    have hex_seq : ∃ η : ℕ → (Fin n → ℤ),
        Function.Injective η ∧
        ∀ k : ℕ, torusVectorFieldSymbol α (η k) ≠ 0 ∧
          smallestPosSingularValue (torusVectorFieldSymbol α (η k)) <
            (1 / (2 : ℝ) ^ k) * laplacianWeight (torusLaplacianEig (η k)) ^ (-(δ - 1)) := by
      have hstep : ∀ (k : ℕ) (prev : Fin k → (Fin n → ℤ)),
          (∀ m : Fin k, torusVectorFieldSymbol α (prev m) ≠ 0) →
          ∃ ξ : Fin n → ℤ, torusVectorFieldSymbol α ξ ≠ 0 ∧
            smallestPosSingularValue (torusVectorFieldSymbol α ξ) <
              (1 / (2 : ℝ) ^ k) * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)) ∧
            ∀ m : Fin k, ξ ≠ prev m := by
        intro k prev hprev
        by_cases hk0 : k = 0
        · subst hk0
          exact ⟨ξ_seq 0, hσ_ne 0, hsmall 0, fun m => Fin.elim0 m⟩
        · let c_prev : ℝ :=
            Finset.univ.inf'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩)
              fun m : Fin k =>
                smallestPosSingularValue (torusVectorFieldSymbol α (prev m)) *
                  laplacianWeight (torusLaplacianEig (prev m)) ^ (δ - 1)
          have hc_prev_pos : 0 < c_prev := by
            rw [Finset.lt_inf'_iff]
            intro m _
            exact mul_pos (smallestPosSingularValue_pos (hprev m))
              (Real.rpow_pos_of_pos (laplacianWeight_pos (torusLaplacianEig_nonneg _)) _)
          let eps : ℝ := min c_prev (1 / (2 : ℝ) ^ k)
          have heps_pos : 0 < eps := lt_min hc_prev_pos (by positivity)
          obtain ⟨ξ, hξσ, hξsmall⟩ := hno_bound eps heps_pos
          refine ⟨ξ, hξσ, hξsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (Real.rpow_nonneg (laplacianWeight_pos (torusLaplacianEig_nonneg _)).le _)),
            fun m hmeq => ?_⟩
          have hc_le : c_prev ≤
              smallestPosSingularValue (torusVectorFieldSymbol α (prev m)) *
                laplacianWeight (torusLaplacianEig (prev m)) ^ (δ - 1) :=
            Finset.inf'_le _ (Finset.mem_univ m)
          have hw_pos : 0 < laplacianWeight (torusLaplacianEig (prev m)) :=
            laplacianWeight_pos (torusLaplacianEig_nonneg _)
          rw [hmeq] at hξsmall
          have hmul : smallestPosSingularValue (torusVectorFieldSymbol α (prev m)) *
              laplacianWeight (torusLaplacianEig (prev m)) ^ (δ - 1) < eps := by
            calc smallestPosSingularValue (torusVectorFieldSymbol α (prev m)) *
                  laplacianWeight (torusLaplacianEig (prev m)) ^ (δ - 1)
                < (eps * laplacianWeight (torusLaplacianEig (prev m)) ^ (-(δ - 1))) *
                    laplacianWeight (torusLaplacianEig (prev m)) ^ (δ - 1) :=
                  mul_lt_mul_of_pos_right hξsmall (Real.rpow_pos_of_pos hw_pos _)
              _ = eps := by
                  rw [mul_assoc, ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero, mul_one]
          linarith [min_le_left c_prev (1 / (2 : ℝ) ^ k)]
      have hex_chain : ∃ build : ∀ k : ℕ, Fin k → (Fin n → ℤ),
          (∀ (k : ℕ) (m : Fin k), build (k + 1) m.castSucc = build k m) ∧
          (∀ (k : ℕ) (m : Fin k), torusVectorFieldSymbol α (build k m) ≠ 0 ∧
            smallestPosSingularValue (torusVectorFieldSymbol α (build k m)) <
              (1 / (2 : ℝ) ^ (m : ℕ)) *
                laplacianWeight (torusLaplacianEig (build k m)) ^ (-(δ - 1)) ∧
            ∀ m' : Fin k, m' ≠ m → build k m' ≠ build k m) := by
        let P : ℕ → Type _ := fun k => {prev : Fin k → (Fin n → ℤ) //
            ∀ m : Fin k, torusVectorFieldSymbol α (prev m) ≠ 0 ∧
              smallestPosSingularValue (torusVectorFieldSymbol α (prev m)) <
                (1 / (2 : ℝ) ^ (m : ℕ)) *
                  laplacianWeight (torusLaplacianEig (prev m)) ^ (-(δ - 1)) ∧
              ∀ m' : Fin k, m' ≠ m → prev m' ≠ prev m}
        let stepFn : ∀ k : ℕ, P k → P (k + 1) := fun k ih =>
          let step := hstep k ih.1 fun m => (ih.2 m).1
          ⟨Fin.snoc ih.1 (Classical.choose step), fun m => by
            refine Fin.lastCases ?_ ?_ m
            · refine ⟨?_, ?_, fun m' hm' => ?_⟩
              · rw [Fin.snoc_last]; exact (Classical.choose_spec step).1
              · rw [Fin.snoc_last]; exact (Classical.choose_spec step).2.1
              · rw [Fin.snoc_last]
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hm'
                rw [Fin.snoc_castSucc]
                exact ((Classical.choose_spec step).2.2 j).symm
            · intro j
              refine ⟨?_, ?_, fun m' hm' => ?_⟩
              · rw [Fin.snoc_castSucc]; exact (ih.2 j).1
              · rw [Fin.snoc_castSucc]; simpa using (ih.2 j).2.1
              · rw [Fin.snoc_castSucc]
                revert hm'
                refine Fin.lastCases ?_ ?_ m'
                · intro _
                  rw [Fin.snoc_last]; exact (Classical.choose_spec step).2.2 j
                · intro j' hm'
                  rw [Fin.snoc_castSucc]
                  exact (ih.2 j).2.2 j' fun h => hm' (congrArg Fin.castSucc h)⟩
        let seq : ∀ k : ℕ, P k := Nat.rec ⟨Fin.elim0, fun m => Fin.elim0 m⟩ stepFn
        refine ⟨fun k => (seq k).1, fun k m => ?_, fun k => (seq k).2⟩
        change (stepFn k (seq k)).1 m.castSucc = (seq k).1 m
        dsimp only [stepFn]
        exact Fin.snoc_castSucc _ _ _
      obtain ⟨build, hbuild_ext, hbuild_prop⟩ := hex_chain
      refine ⟨fun k => build (k + 1) (Fin.last k), fun a b hab => ?_, fun k => ?_⟩
      · by_contra hne
        wlog hlt : a < b generalizing a b
        · exact this b a hab.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
        have h_eq : build (b + 1) ⟨a, by omega⟩ = build (b + 1) (Fin.last b) := by
          have hstable : ∀ d : ℕ, ∀ (ha : a < a + 1 + d),
              build (a + 1 + d) ⟨a, ha⟩ = build (a + 1) (Fin.last a) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ihd =>
                intro ha
                have ha' : a < a + 1 + d := by omega
                have hstep_eq :
                    build (a + 1 + (d + 1)) ⟨a, ha⟩ =
                      build (a + 1 + d + 1) (⟨a, ha'⟩ : Fin (a + 1 + d)).castSucc := by
                  have hassoc : a + 1 + (d + 1) = a + 1 + d + 1 := Nat.add_assoc (a + 1) d 1
                  have hgen : ∀ (N M : ℕ) (hNM : N = M) (iN : Fin N) (iM : Fin M),
                      iN.1 = iM.1 → build N iN = build M iM := by
                    rintro N M rfl iN iM hval
                    obtain rfl := Fin.ext hval
                    rfl
                  exact hgen _ _ hassoc _ _ rfl
                rw [hstep_eq, hbuild_ext]
                exact ihd ha'
          have h1 := hstable (b - a) (by omega)
          have hb_eq : a + 1 + (b - a) = b + 1 := by omega
          have h1' : build (b + 1) ⟨a, by omega⟩ = build (a + 1) (Fin.last a) := by
            have hcast_eq : ∀ (N M : ℕ) (hNM : N = M) (haN : a < N) (haM : a < M),
                build N ⟨a, haN⟩ = build M ⟨a, haM⟩ := by
              rintro N M rfl haN haM; rfl
            exact (hcast_eq _ _ hb_eq (by omega) (by omega)).symm.trans h1
          exact h1'.trans hab
        exact (hbuild_prop (b + 1) (Fin.last b)).2.2 ⟨a, by omega⟩
          (Fin.ne_of_val_ne (by simp; omega)) h_eq
      · exact ⟨(hbuild_prop (k + 1) (Fin.last k)).1,
          by simpa using (hbuild_prop (k + 1) (Fin.last k)).2.1⟩
    obtain ⟨η, hη_inj, hη_prop⟩ := hex_seq
    classical
    let f : FourierSeq (torusIrrepModel n) := fun ξ =>
      if h : ∃ k : ℕ, η k = ξ then
        let k := Classical.choose h
        Matrix.of fun _ _ =>
          (((1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig ξ))⁻¹ : ℝ) : ℂ)
      else 0
    have hf_apply_η : ∀ k : ℕ, f (η k) =
        Matrix.of fun _ _ =>
          (((1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)))⁻¹ : ℝ) : ℂ) := by
      intro k
      have hex : ∃ m : ℕ, η m = η k := ⟨k, rfl⟩
      dsimp only [f]
      split_ifs
      have hchoose : Classical.choose hex = k := hη_inj (Classical.choose_spec hex)
      rw [hchoose]
    have hf_hs_η : ∀ k : ℕ, hsNorm (f (η k)) =
        (1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)))⁻¹ := by
      intro k
      rw [hf_apply_η k, hsNorm_def]
      simp only [torus_univ_eq_singleton, Finset.sum_singleton, Matrix.of_apply,
        Complex.norm_real, Real.norm_eq_abs]
      have hw_pos := laplacianWeight_pos (torusLaplacianEig_nonneg (η k))
      rw [Real.sqrt_sq (abs_nonneg _), abs_of_nonneg (by positivity)]
    have hf_mem1 : MemSobolev torusLaplacianEig 1 f := by
      rw [memSobolev_def]
      have hsumm_geom : Summable fun k : ℕ => ((1 / (4 : ℝ)) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hcomp : Summable fun k : ℕ =>
          ((torusIrrepModel n (η k)).dim : ℝ) *
            laplacianWeight (torusLaplacianEig (η k)) ^ (2 * (1 : ℝ)) * hsNorm (f (η k)) ^ 2 := by
        refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsumm_geom
        · have hw_pos := laplacianWeight_pos (torusLaplacianEig_nonneg (η k))
          positivity
        · have hdim1 : ((torusIrrepModel n (η k)).dim : ℝ) = 1 := by
            exact_mod_cast torusIrrepModel_dim n (η k)
          set w : ℝ := laplacianWeight (torusLaplacianEig (η k))
          have hw_ne : w ≠ 0 := (laplacianWeight_pos (torusLaplacianEig_nonneg (η k))).ne'
          rw [hdim1, one_mul, mul_one, hf_hs_η k, mul_pow]
          have hcancel : w ^ (2 : ℝ) * ((1 / (2 : ℝ) ^ k) ^ 2 * (w⁻¹) ^ 2) = (1 / (4 : ℝ)) ^ k := by
            rw [Real.rpow_two]
            field_simp [hw_ne]
            rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
            norm_num
          exact hcancel.le
      rw [← hη_inj.summable_iff fun ξ hnot => ?_]
      · exact hcomp
      · dsimp only [f]
        split_ifs with h
        · exact absurd h hnot
        · have hhs0 :
              hsNorm (0 : Matrix (Fin (torusIrrepModel n ξ).dim)
                (Fin (torusIrrepModel n ξ).dim) ℂ) = 0 := by
            rw [hsNorm_def]
            change Real.sqrt (∑ i, ∑ j, ‖(0 : ℂ)‖ ^ 2) = 0
            simp
          rw [hhs0]
          ring
    have hf_orth : f ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol α) := by
      refine (mem_orthKerSobolev_iff_cols_mem_orthKer torusLaplacianEig_nonneg 1 0
        (torusVectorFieldSymbol α) (by simpa using hf_mem1)).mpr fun ξ j => ?_
      by_cases hex : ∃ k : ℕ, η k = ξ
      · obtain ⟨k, rfl⟩ := hex
        have hσ_ne : torusVectorFieldSymbol α (η k) ≠ 0 := (hη_prop k).1
        have hker_bot :
            LinearMap.ker (Matrix.toEuclideanLin (torusVectorFieldSymbol α (η k))) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          rw [LinearMap.mem_ker] at hv
          ext r
          have hr : r = ⟨0, by simp⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (torusIrrepModel_dim n (η k) ▸ r.isLt))
          subst hr
          have hv0 := congrArg (fun w => w ⟨0, by simp⟩) hv
          simp only [torusVectorFieldSymbol_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, torus_univ_eq_singleton, Finset.sum_singleton,
            Matrix.of_apply, PiLp.zero_apply, mul_eq_zero, Complex.I_ne_zero, false_or] at hv0
          have hinner_ne : ∑ i : Fin n, α i * (η k i : ℝ) ≠ 0 :=
            mt (torusVectorFieldSymbol_eq_zero_iff α (η k)).mpr hσ_ne
          have hc_ne : ∑ i : Fin n, (α i : ℂ) * (η k i : ℂ) ≠ 0 := by exact_mod_cast hinner_ne
          exact hv0.resolve_left hc_ne
        rw [Submodule.mem_orthogonal]
        intro y hy
        rw [hker_bot, Submodule.mem_bot] at hy
        rw [hy, inner_zero_left]
      · dsimp only [f]
        split_ifs
        exact Submodule.zero_mem _
    obtain ⟨u, hu_mem, hu_eq⟩ := hsolv f hf_mem1 hf_orth
    have hu_lower : ∀ k : ℕ,
        (1 : ℝ) ≤ ((torusIrrepModel n (η k)).dim : ℝ) *
          laplacianWeight (torusLaplacianEig (η k)) ^ (2 * (2 - δ)) * hsNorm (u (η k)) ^ 2 := by
      intro k
      let z0 : Fin (torusIrrepModel n (η k)).dim := ⟨0, by simp⟩
      have hmul_k := congrFun hu_eq (η k)
      rw [multiplierApply_apply, hf_apply_η k] at hmul_k
      have hinner_ne : ∑ i : Fin n, α i * (η k i : ℝ) ≠ 0 :=
        mt (torusVectorFieldSymbol_eq_zero_iff α (η k)).mpr (hη_prop k).1
      have h00 := congrFun (congrFun hmul_k z0) z0
      simp only [Matrix.mul_apply, torus_univ_eq_singleton, Finset.sum_singleton,
        torusVectorFieldSymbol_def, Matrix.of_apply] at h00
      have hnorm_eq : |∑ i : Fin n, α i * (η k i : ℝ)| * ‖u (η k) z0 z0‖ =
          (1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)))⁻¹ := by
        have habs := congrArg Norm.norm h00
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at habs
        have hcast : (∑ i : Fin n, (α i : ℂ) * (η k i : ℂ)) =
            ((∑ i : Fin n, α i * (η k i : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        have hw_pos := laplacianWeight_pos (torusLaplacianEig_nonneg (η k))
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at habs
        exact habs
      have hhs_u : hsNorm (u (η k)) = ‖u (η k) z0 z0‖ := by
        rw [hsNorm_def]
        simp only [torus_univ_eq_singleton, Finset.sum_singleton, z0]
        exact Real.sqrt_sq (norm_nonneg _)
      have hsing := smallestPosSingularValue_torusVectorFieldSymbol α (η k) hinner_ne
      have hsmallk := (hη_prop k).2
      rw [hsing] at hsmallk
      have habs_pos : 0 < |∑ i : Fin n, α i * (η k i : ℝ)| := abs_pos.mpr hinner_ne
      have hw_pos : 0 < laplacianWeight (torusLaplacianEig (η k)) :=
        laplacianWeight_pos (torusLaplacianEig_nonneg (η k))
      have hu00_ge : laplacianWeight (torusLaplacianEig (η k)) ^ (δ - 2) ≤ ‖u (η k) z0 z0‖ := by
        have h1 : (1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)))⁻¹ =
            |∑ i : Fin n, α i * (η k i : ℝ)| * ‖u (η k) z0 z0‖ := hnorm_eq.symm
        have h2 : |∑ i : Fin n, α i * (η k i : ℝ)| * ‖u (η k) z0 z0‖ <
            ((1 / (2 : ℝ) ^ k) * laplacianWeight (torusLaplacianEig (η k)) ^ (-(δ - 1))) *
              ‖u (η k) z0 z0‖ := by
          by_cases hu0 : ‖u (η k) z0 z0‖ = 0
          · rw [hu0, mul_zero] at hnorm_eq
            have : 0 < (1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)))⁻¹ := by
              positivity
            linarith
          · exact mul_lt_mul_of_pos_right hsmallk (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0))
        have h3 : (laplacianWeight (torusLaplacianEig (η k)))⁻¹ ≤
            laplacianWeight (torusLaplacianEig (η k)) ^ (-(δ - 1)) * ‖u (η k) z0 z0‖ := by
          have h2' : (1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)))⁻¹ ≤
              (1 / (2 : ℝ) ^ k) * (laplacianWeight (torusLaplacianEig (η k)) ^ (-(δ - 1)) *
                ‖u (η k) z0 z0‖) := by linarith
          exact le_of_mul_le_mul_left h2' (by positivity)
        calc laplacianWeight (torusLaplacianEig (η k)) ^ (δ - 2)
            = laplacianWeight (torusLaplacianEig (η k)) ^ (δ - 1) *
                (laplacianWeight (torusLaplacianEig (η k)))⁻¹ := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hw_pos]
              congr 1; ring
          _ ≤ laplacianWeight (torusLaplacianEig (η k)) ^ (δ - 1) *
                (laplacianWeight (torusLaplacianEig (η k)) ^ (-(δ - 1)) * ‖u (η k) z0 z0‖) :=
              mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hw_pos.le _)
          _ = ‖u (η k) z0 z0‖ := by
              rw [← mul_assoc, ← Real.rpow_add hw_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      have hdim1 : ((torusIrrepModel n (η k)).dim : ℝ) = 1 := by
        exact_mod_cast torusIrrepModel_dim n (η k)
      rw [hdim1, one_mul, hhs_u]
      have hpow_ge : 1 ≤ laplacianWeight (torusLaplacianEig (η k)) ^ (2 * (2 - δ)) *
          (laplacianWeight (torusLaplacianEig (η k)) ^ (δ - 2)) ^ 2 := by
        rw [← Real.rpow_natCast (laplacianWeight (torusLaplacianEig (η k)) ^ (δ - 2)) 2,
          ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
        have hexp0 : 2 * (2 - δ) + (δ - 2) * (2 : ℕ) = 0 := by push_cast; ring
        rw [hexp0, Real.rpow_zero]
      exact hpow_ge.trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.rpow_nonneg hw_pos.le _),
          abs_of_nonneg (norm_nonneg _)]))
        (Real.rpow_nonneg hw_pos.le _))
    rw [memSobolev_def] at hu_mem
    have hsumm_sub : Summable fun k : ℕ =>
        ((torusIrrepModel n (η k)).dim : ℝ) *
          laplacianWeight (torusLaplacianEig (η k)) ^ (2 * (2 - δ)) * hsNorm (u (η k)) ^ 2 :=
      hu_mem.comp_injective hη_inj
    have htend := hsumm_sub.tendsto_atTop_zero
    have hlim_ge :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hu_lower)
    linarith
  · rintro ⟨C, hC, hα⟩ f hf_mem hf_orth
    let u : FourierSeq (torusIrrepModel n) := fun ξ =>
      if ∑ j : Fin n, α j * (ξ j : ℝ) = 0 then 0
      else Matrix.of fun _ _ =>
        (Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ))⁻¹ * f ξ ⟨0, by simp⟩ ⟨0, by simp⟩
    refine ⟨u, ?_, ?_⟩
    · rw [memSobolev_def] at hf_mem ⊢
      refine Summable.of_nonneg_of_le (fun ξ => ?_) (fun ξ => ?_)
        (hf_mem.mul_left (C⁻¹ ^ 2))
      · have hw_pos := laplacianWeight_pos (torusLaplacianEig_nonneg ξ)
        positivity
      · by_cases hinner0 : ∑ j : Fin n, α j * (ξ j : ℝ) = 0
        · have hu0 : u ξ = 0 := by
            dsimp only [u]; split_ifs; rfl
          have hhs0 :
              hsNorm (0 : Matrix (Fin (torusIrrepModel n ξ).dim)
                (Fin (torusIrrepModel n ξ).dim) ℂ) = 0 := by
            rw [hsNorm_def]
            change Real.sqrt (∑ i, ∑ j, ‖(0 : ℂ)‖ ^ 2) = 0
            simp
          rw [hu0, hhs0]
          have hw_pos := laplacianWeight_pos (torusLaplacianEig_nonneg ξ)
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
          positivity
        · have hσ_ne : torusVectorFieldSymbol α ξ ≠ 0 :=
            mt (torusVectorFieldSymbol_eq_zero_iff α ξ).mp hinner0
          have hlow := hα ξ hσ_ne
          rw [smallestPosSingularValue_torusVectorFieldSymbol α ξ hinner0] at hlow
          have hhs_u : hsNorm (u ξ) =
              |∑ j : Fin n, α j * (ξ j : ℝ)|⁻¹ * hsNorm (f ξ) := by
            rw [hsNorm_def, hsNorm_def]
            simp only [torus_univ_eq_singleton, Finset.sum_singleton]
            dsimp only [u]
            split_ifs
            simp only [Matrix.of_apply, norm_mul, norm_inv, Complex.norm_I, one_mul]
            have hcast : (∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ)) =
                ((∑ j : Fin n, α j * (ξ j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
            rw [hcast, Complex.norm_real, Real.norm_eq_abs,
              Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)]
          have hw_pos : 0 < laplacianWeight (torusLaplacianEig ξ) :=
            laplacianWeight_pos (torusLaplacianEig_nonneg ξ)
          have habs_pos : 0 < |∑ j : Fin n, α j * (ξ j : ℝ)| := abs_pos.mpr hinner0
          have hinv_le : |∑ j : Fin n, α j * (ξ j : ℝ)|⁻¹ ≤
              C⁻¹ * laplacianWeight (torusLaplacianEig ξ) ^ (δ - 1) := by
            have h1 : (|∑ j : Fin n, α j * (ξ j : ℝ)|)⁻¹ ≤
                (C * laplacianWeight (torusLaplacianEig ξ) ^ (-(δ - 1)))⁻¹ :=
              inv_anti₀ (mul_pos hC (Real.rpow_pos_of_pos hw_pos _)) hlow
            rwa [mul_inv, ← Real.rpow_neg hw_pos.le, neg_neg] at h1
          rw [hhs_u, mul_pow]
          have hsq_le : (|∑ j : Fin n, α j * (ξ j : ℝ)|⁻¹) ^ 2 ≤
              C⁻¹ ^ 2 * laplacianWeight (torusLaplacianEig ξ) ^ (2 * (δ - 1)) := by
            calc (|∑ j : Fin n, α j * (ξ j : ℝ)|⁻¹) ^ 2
                ≤ (C⁻¹ * laplacianWeight (torusLaplacianEig ξ) ^ (δ - 1)) ^ 2 := by
                  refine sq_le_sq.mpr ?_
                  rw [abs_of_nonneg (inv_nonneg.mpr habs_pos.le),
                    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hC.le)
                      (Real.rpow_nonneg hw_pos.le _))]
                  exact hinv_le
              _ = C⁻¹ ^ 2 * (laplacianWeight (torusLaplacianEig ξ) ^ (δ - 1)) ^ 2 := by ring
              _ = C⁻¹ ^ 2 * laplacianWeight (torusLaplacianEig ξ) ^ (2 * (δ - 1)) := by
                  rw [← Real.rpow_natCast (laplacianWeight (torusLaplacianEig ξ) ^ (δ - 1)) 2,
                    ← Real.rpow_mul hw_pos.le]
                  congr 2; push_cast; ring
          calc ((torusIrrepModel n ξ).dim : ℝ) *
                laplacianWeight (torusLaplacianEig ξ) ^ (2 * (2 - δ)) *
                ((|∑ j : Fin n, α j * (ξ j : ℝ)|⁻¹) ^ 2 * hsNorm (f ξ) ^ 2)
              ≤ ((torusIrrepModel n ξ).dim : ℝ) *
                  laplacianWeight (torusLaplacianEig ξ) ^ (2 * (2 - δ)) *
                  ((C⁻¹ ^ 2 * laplacianWeight (torusLaplacianEig ξ) ^ (2 * (δ - 1))) *
                    hsNorm (f ξ) ^ 2) := by gcongr
            _ = C⁻¹ ^ 2 * (((torusIrrepModel n ξ).dim : ℝ) *
                  (laplacianWeight (torusLaplacianEig ξ) ^ (2 * (2 - δ)) *
                    laplacianWeight (torusLaplacianEig ξ) ^ (2 * (δ - 1))) * hsNorm (f ξ) ^ 2) := by
                  ring
            _ = C⁻¹ ^ 2 * (((torusIrrepModel n ξ).dim : ℝ) *
                  laplacianWeight (torusLaplacianEig ξ) ^ (2 * (1 : ℝ)) * hsNorm (f ξ) ^ 2) := by
                  rw [← Real.rpow_add hw_pos]
                  congr 3
                  ring_nf
    · ext ξ r c
      have hr : r = ⟨0, by simp⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (torusIrrepModel_dim n ξ ▸ r.isLt))
      have hc : c = ⟨0, by simp⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (torusIrrepModel_dim n ξ ▸ c.isLt))
      subst hr; subst hc
      rw [multiplierApply_apply]
      simp only [Matrix.mul_apply, torus_univ_eq_singleton, Finset.sum_singleton,
        torusVectorFieldSymbol_def, Matrix.of_apply]
      dsimp only [u]
      by_cases hinner0 : ∑ j : Fin n, α j * (ξ j : ℝ) = 0
      · split_ifs
        have hf0 := apply_eq_zero_of_mem_orthKerSobolev_of_symbol_eq_zero torusLaplacianEig_nonneg
          hf_orth ((torusVectorFieldSymbol_eq_zero_iff α ξ).mpr hinner0)
        rw [hf0]
        simp
      · split_ifs
        simp only [Matrix.of_apply]
        have hz_ne : Complex.I * ∑ j : Fin n, (α j : ℂ) * (ξ j : ℂ) ≠ 0 := by
          refine mul_ne_zero Complex.I_ne_zero ?_
          intro h0; apply hinner0; exact_mod_cast h0
        rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]

end TorusLossOfDerivatives

/-! ### 6. Perron's algebraic-integer construction for $\mathcal{B}_\delta$ ($\delta \ge n$)
(Corollary 3.9) -/

section TorusPerron

private theorem aeval_fin_poly_ne_zero {n : ℕ} (hn : 0 < n) {θ : ℝ}
    (hmin_deg : (minpoly ℚ θ).natDegree = n) {u : Fin n → ℚ} (hu : u ≠ 0) :
    ∑ j : Fin n, (u j : ℝ) * θ ^ (j : ℕ) ≠ 0 := by
  let U : Polynomial ℚ := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (u j)
  have hU_eval : Polynomial.aeval θ U = ∑ j : Fin n, (u j : ℝ) * θ ^ (j : ℕ) := by
    dsimp [U]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.aeval_monomial]
    simp [mul_comm]
  have hU_ne : U ≠ 0 := by
    intro hU0
    apply hu
    ext j
    have hcoeff : ∑ i : Fin n, (Polynomial.monomial (i : ℕ) (u i)).coeff (j : ℕ) = 0 := by
      have hU_coeff : U.coeff (j : ℕ) = 0 := by rw [hU0, Polynomial.coeff_zero]
      rw [← hU_coeff]
      dsimp [U]
      generalize (Finset.univ : Finset (Fin n)) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa using hcoeff
    · intro i _ hij
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      exact ite_eq_right (fun h => hij (Fin.ext h))
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hU_deg : U.natDegree < n := by
    have hle : U.natDegree ≤ n - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ => ?_⟩
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    omega
  rw [← hU_eval]
  intro hev0
  have hdvd : minpoly ℚ θ ∣ U := minpoly.dvd ℚ θ hev0
  have hdeg_le : (minpoly ℚ θ).natDegree ≤ U.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hU_ne
  omega

/-- **Perron's algebraic-integer construction (1921) for `\delta = n` (`n \ge 2`)**:
The algebraic-number vector `(1, 2^{1/n}, \dots, 2^{(n-1)/n}) \in \mathbb{R}^n` belongs to
`\mathcal{B}_n` for every `n \ge 2`. -/
theorem coro_irrational_nonempty_self {n : ℕ} (hn : 2 ≤ n) :
    (diophantineDirectionSet n n).Nonempty := by
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := by omega
  let P : Polynomial ℤ := Polynomial.X ^ n - Polynomial.C 2
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 2 hn_ne
  have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C (2 : ℤ)
  have hP_irr_int : Irreducible P := by
    have hp2 : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    refine Polynomial.irreducible_of_eisenstein_criterion hp2 ?_ ?_ ?_ ?_ hP_monic.isPrimitive
    · rw [hP_monic.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro k hk
      have hkn : k < n := by
        rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg] at hk
        exact Nat.cast_lt.mp hk
      dsimp [P]
      rw [Polynomial.coeff_X_pow, Polynomial.coeff_C, ite_eq_right hkn.ne]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · simp [hk0]
    · rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
      exact Nat.cast_pos.mpr hn_pos
    · dsimp [P]
      rw [Polynomial.coeff_X_pow, ite_eq_right hn_ne.symm,
        Polynomial.coeff_C_zero, zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
  have hP_irr_rat : Irreducible (P.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hP_monic.isPrimitive).mp hP_irr_int
  let Pℚ : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  have hPℚ_irr : Irreducible Pℚ := hP_irr_rat
  have hPℚ_monic : Pℚ.Monic := hP_monic.map (Int.castRingHom ℚ)
  have hPℚ_deg : Pℚ.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  let θ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hθ_gt1 : 1 < θ := Real.one_lt_rpow (by norm_num) (by positivity)
  have hθ_pow : θ ^ n = 2 := by
    dsimp [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  have hθ_le2 : θ ≤ 2 := by
    calc θ ≤ θ ^ n := le_self_pow₀ hθ_gt1.le hn_ne
      _ = 2 := hθ_pow
  have hPℚ_eval : Polynomial.aeval θ Pℚ = 0 := by
    change Polynomial.aeval θ (Polynomial.map (algebraMap ℤ ℚ) P) = 0
    rw [Polynomial.aeval_map_algebraMap]
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, hθ_pow, map_ofNat]
    norm_num
  have hmin : minpoly ℚ θ = Pℚ :=
    (minpoly.eq_of_irreducible_of_monic hPℚ_irr hPℚ_eval hPℚ_monic).symm
  have hmin_deg : (minpoly ℚ θ).natDegree = n := by
    rw [hmin, hPℚ_deg]
  let α : Fin n → ℝ := fun j => θ ^ (j : ℕ)
  let C : ℝ := 1 / ((n : ℝ) * (2 : ℝ) * (n.factorial : ℝ) * (2 : ℝ) ^ (n - 1))
  refine ⟨α, C, by positivity, fun ξ hξ => ?_⟩
  have hfreq_pos : 0 < torusFreqNorm ξ := torusFreqNorm_pos_of_ne_zero hξ
  have hfreq_ge1 : (1 : ℝ) ≤ torusFreqNorm ξ := by
    rw [torusFreqNorm_def]; exact Real.one_le_sqrt.mpr (one_le_torusLaplacianEig_of_ne_zero hξ)
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c : Fin n =>
    if hle : (c : ℕ) ≤ (r : ℕ) then
      ξ ⟨(r : ℕ) - (c : ℕ), by omega⟩
    else
      2 * ξ ⟨n + (r : ℕ) - (c : ℕ), by omega⟩
  have hv_eig : ∀ c : Fin n,
      ∑ r : Fin n, (M r c : ℝ) * θ ^ (r : ℕ) =
        (∑ j : Fin n, α j * (ξ j : ℝ)) * θ ^ (c : ℕ) := by
    intro c
    rw [Finset.sum_mul]
    refine Finset.sum_bij
      (fun (r : Fin n) _ =>
        if hle : (c : ℕ) ≤ (r : ℕ) then
          (⟨(r : ℕ) - (c : ℕ), by omega⟩ : Fin n)
        else
          (⟨n + (r : ℕ) - (c : ℕ), by omega⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _)
      (fun r₁ _ r₂ _ h => by
        split_ifs at h with h1 h2 h2 <;>
          have hv := congrArg Fin.val h <;> dsimp at hv <;> ext <;> omega)
      (fun j _ => by
        by_cases hlt : (j : ℕ) + (c : ℕ) < n
        · refine ⟨⟨(j : ℕ) + (c : ℕ), hlt⟩, Finset.mem_univ _, ?_⟩
          rw [dite_eq_left (by dsimp; omega)]
          ext; dsimp; omega
        · refine ⟨⟨(j : ℕ) + (c : ℕ) - n, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [dite_eq_right (by dsimp; omega)]
          ext; dsimp; omega)
      (fun r _ => by
        dsimp [M, α, Matrix.of_apply]
        split_ifs with hle
        · have hrc : (r : ℕ) = ((r : ℕ) - (c : ℕ)) + (c : ℕ) := by omega
          conv_lhs => arg 2; rw [hrc, pow_add]
          ring
        · have hrc : n + (r : ℕ) = (n + (r : ℕ) - (c : ℕ)) + (c : ℕ) := by omega
          have hpow2 : (2 : ℝ) * θ ^ (r : ℕ) = θ ^ (n + (r : ℕ) - (c : ℕ)) * θ ^ (c : ℕ) := by
            rw [← pow_add, ← hrc, pow_add, hθ_pow]
          push_cast
          calc (2 : ℝ) * (ξ ⟨n + (r : ℕ) - (c : ℕ), by omega⟩ : ℝ) * θ ^ (r : ℕ)
              = (ξ ⟨n + (r : ℕ) - (c : ℕ), by omega⟩ : ℝ) * ((2 : ℝ) * θ ^ (r : ℕ)) := by ring
            _ = (ξ ⟨n + (r : ℕ) - (c : ℕ), by omega⟩ : ℝ) *
                  (θ ^ (n + (r : ℕ) - (c : ℕ)) * θ ^ (c : ℕ)) := by rw [hpow2]
            _ = θ ^ (n + (r : ℕ) - (c : ℕ)) *
                  (ξ ⟨n + (r : ℕ) - (c : ℕ), by omega⟩ : ℝ) * θ ^ (c : ℕ) := by ring)
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    let Mℚ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
    have hMℚ_det : Mℚ.det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
    obtain ⟨wℚ, hwℚ_ne, hMwℚ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMℚ_det
    have hprod0 :
        (∑ j : Fin n, ((ξ j : ℚ) : ℝ) * θ ^ (j : ℕ)) *
          (∑ c : Fin n, (wℚ c : ℝ) * θ ^ (c : ℕ)) = 0 := by
      have h0 : ∑ r : Fin n, θ ^ (r : ℕ) * (((Mℚ *ᵥ wℚ) r : ℚ) : ℝ) = 0 := by
        simp [hMwℚ]
      calc (∑ j : Fin n, ((ξ j : ℚ) : ℝ) * θ ^ (j : ℕ)) *
              (∑ c : Fin n, (wℚ c : ℝ) * θ ^ (c : ℕ))
          = ∑ c : Fin n, ((∑ j : Fin n, α j * (ξ j : ℝ)) * θ ^ (c : ℕ)) * (wℚ c : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              dsimp [α]
              simp only [Rat.cast_intCast, mul_comm (ξ _ : ℝ)]
              ring
        _ = ∑ c : Fin n, (∑ r : Fin n, (M r c : ℝ) * θ ^ (r : ℕ)) * (wℚ c : ℝ) := by
              refine Finset.sum_congr rfl fun c _ => by rw [hv_eig c]
        _ = ∑ r : Fin n, θ ^ (r : ℕ) * (((Mℚ *ᵥ wℚ) r : ℚ) : ℝ) := by
              simp only [Matrix.mulVec, dotProduct, Mℚ, Matrix.map_apply, Int.coe_castRingHom,
                Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := h0
    have hξℚ_ne : (fun j : Fin n => (ξ j : ℚ)) ≠ 0 := by
      intro h0
      apply hξ
      ext j
      exact Int.cast_eq_zero.mp (congrFun h0 j)
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact aeval_fin_poly_ne_zero hn_pos hmin_deg hξℚ_ne h1
    · exact aeval_fin_poly_ne_zero hn_pos hmin_deg hwℚ_ne h2
  have hdet_ge1 : (1 : ℝ) ≤ |(M.det : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM_det_ne
  let r0 : Fin n := ⟨0, hn_pos⟩
  have hv_bound : ∀ r : Fin n, |θ ^ (r : ℕ)| ≤ 2 := by
    intro r
    rw [abs_of_pos (pow_pos (by linarith) _)]
    calc θ ^ (r : ℕ) ≤ θ ^ n := pow_le_pow_right₀ hθ_gt1.le (Nat.le_of_lt r.isLt)
      _ = 2 := hθ_pow
  have hdet_factor :
      (M.det : ℝ) =
        (∑ j : Fin n, α j * (ξ j : ℝ)) *
          ∑ r : Fin n, θ ^ (r : ℕ) * (M.adjugate r r0 : ℝ) := by
    calc (M.det : ℝ)
        = (M.det : ℝ) * θ ^ (r0 : ℕ) := by simp [r0]
      _ = ∑ r : Fin n, θ ^ (r : ℕ) * ((M * M.adjugate) r r0 : ℝ) := by
          rw [Matrix.mul_adjugate, Finset.sum_eq_single r0]
          · simp [mul_comm]
          · intro r _ hr; simp [Matrix.one_apply_ne hr]
          · intro h; exact absurd (Finset.mem_univ r0) h
      _ = ∑ r : Fin n, θ ^ (r : ℕ) * ∑ c : Fin n, (M r c : ℝ) * (M.adjugate c r0 : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Matrix.mul_apply]
      _ = ∑ c : Fin n,
            (∑ r : Fin n, (M r c : ℝ) * θ ^ (r : ℕ)) * (M.adjugate c r0 : ℝ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ c : Fin n,
            ((∑ j : Fin n, α j * (ξ j : ℝ)) * θ ^ (c : ℕ)) * (M.adjugate c r0 : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => by rw [hv_eig c]
      _ = (∑ j : Fin n, α j * (ξ j : ℝ)) *
            ∑ c : Fin n, θ ^ (c : ℕ) * (M.adjugate c r0 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  have hM_entry_bound : ∀ r c : Fin n, |(M r c : ℝ)| ≤ 2 * torusFreqNorm ξ := by
    intro r c
    have hξ_le : ∀ j : Fin n, |(ξ j : ℝ)| ≤ torusFreqNorm ξ := by
      intro j
      rw [torusFreqNorm_def, torusLaplacianEig_def, ← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (ξ k : ℝ)) (Finset.mem_univ j)
    dsimp [M, Matrix.of_apply]
    split_ifs
    · linarith [hξ_le ⟨(r : ℕ) - (c : ℕ), by omega⟩]
    · push_cast
      rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [hξ_le ⟨n + (r : ℕ) - (c : ℕ), by omega⟩]
  have hadj_bound : ∀ r : Fin n,
      |(M.adjugate r r0 : ℝ)| ≤ (n.factorial : ℝ) * (2 * torusFreqNorm ξ) ^ (n - 1) := by
    intro r
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Int.cast_sum]
    calc |∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ •
            ∏ k : Fin n, (M.updateRow r0 (Pi.single r 1)) (σ k) k : ℤ) : ℝ)|
        ≤ ∑ σ : Equiv.Perm (Fin n),
          |((Equiv.Perm.sign σ •
            ∏ k : Fin n, (M.updateRow r0 (Pi.single r 1)) (σ k) k : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 * torusFreqNorm ξ) ^ (n - 1) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign_eq :
              |((Equiv.Perm.sign σ •
                ∏ k : Fin n, (M.updateRow r0 (Pi.single r 1)) (σ k) k : ℤ) : ℝ)| =
                ∏ k : Fin n, |((M.updateRow r0 (Pi.single r 1)) (σ k) k : ℝ)| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
              simp [hsign, Int.cast_prod, Finset.abs_prod]
          rw [hsign_eq]
          by_cases hσr : σ r = r0
          · have hprod_split :
                (∏ k : Fin n, |((M.updateRow r0 (Pi.single r 1)) (σ k) k : ℝ)|) =
                  ∏ k ∈ Finset.univ.erase r, |(M (σ k) k : ℝ)| := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
              simp only [hσr, Matrix.updateRow_self, Pi.single_eq_same, Int.cast_one, abs_one,
                one_mul]
              refine Finset.prod_congr rfl fun k hk => ?_
              have hne : σ k ≠ r0 :=
                fun h => (Finset.ne_of_mem_erase hk) (σ.injective (h.trans hσr.symm))
              simp [Matrix.updateRow_ne hne]
            rw [hprod_split]
            calc ∏ k ∈ Finset.univ.erase r, |(M (σ k) k : ℝ)|
                ≤ ∏ _k ∈ Finset.univ.erase r, (2 * torusFreqNorm ξ) := by
                  gcongr with k _; exact hM_entry_bound (σ k) k
              _ = (2 * torusFreqNorm ξ) ^ (Finset.univ.erase r).card := Finset.prod_const _
              _ = (2 * torusFreqNorm ξ) ^ (n - 1) := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
          · let k₀ : Fin n := σ.symm r0
            have hk₀_ne : k₀ ≠ r := fun h => hσr (by rw [← h, Equiv.apply_symm_apply])
            have h0 : |((M.updateRow r0 (Pi.single r 1)) (σ k₀) k₀ : ℝ)| = 0 := by
              simp [k₀, Matrix.updateRow_self, Pi.single_eq_of_ne hk₀_ne]
            rw [Finset.prod_eq_zero (Finset.mem_univ k₀) h0]; positivity
      _ = (n.factorial : ℝ) * (2 * torusFreqNorm ξ) ^ (n - 1) := by simp [Fintype.card_perm]
  set B : ℝ := (n : ℝ) * (2 : ℝ) * (n.factorial : ℝ) * (2 : ℝ) ^ (n - 1)
  have hB_pos : 0 < B := by positivity
  have hsum_adj :
      |∑ r : Fin n, θ ^ (r : ℕ) * (M.adjugate r r0 : ℝ)| ≤ B * (torusFreqNorm ξ) ^ (n - 1) := by
    calc |∑ r : Fin n, θ ^ (r : ℕ) * (M.adjugate r r0 : ℝ)|
        ≤ ∑ r : Fin n, |θ ^ (r : ℕ) * (M.adjugate r r0 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin n, |θ ^ (r : ℕ)| * |(M.adjugate r r0 : ℝ)| := by simp [abs_mul]
      _ ≤ ∑ _r : Fin n, (2 : ℝ) * ((n.factorial : ℝ) * (2 * torusFreqNorm ξ) ^ (n - 1)) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul (hv_bound r) (hadj_bound r) (abs_nonneg _) zero_le_two
      _ = B * (torusFreqNorm ξ) ^ (n - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B, mul_pow]
          ring
  have hdet_abs :
      |(M.det : ℝ)| =
        |∑ j : Fin n, α j * (ξ j : ℝ)| * |∑ r : Fin n, θ ^ (r : ℕ) * (M.adjugate r r0 : ℝ)| := by
    rw [hdet_factor, abs_mul]
  have hB_freq_pos : 0 < B * (torusFreqNorm ξ) ^ (n - 1) := by positivity
  have h1_le : (1 : ℝ) ≤ |∑ j : Fin n, α j * (ξ j : ℝ)| * (B * (torusFreqNorm ξ) ^ (n - 1)) :=
    hdet_ge1.trans (hdet_abs ▸ mul_le_mul_of_nonneg_left hsum_adj (abs_nonneg _))
  have hdiv : 1 / (B * (torusFreqNorm ξ) ^ (n - 1)) ≤ |∑ j : Fin n, α j * (ξ j : ℝ)| := by
    rw [div_le_iff₀ hB_freq_pos]; linarith
  have hC_eq :
      C * (torusFreqNorm ξ) ^ (-((n : ℝ) - 1)) = 1 / (B * (torusFreqNorm ξ) ^ (n - 1)) := by
    have hexp : -((n : ℝ) - 1) = -((n - 1 : ℕ) : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    rw [hexp, Real.rpow_neg hfreq_pos.le, Real.rpow_natCast]
    dsimp [C, B]; field_simp [hB_pos.ne', hfreq_pos.ne']
  rw [hC_eq]; exact hdiv

/-- **Corollary 3.9, nonemptiness for all `\delta \ge n` (`n \ge 2`)**:
Combining Perron's construction at `\delta = n` (`coro_irrational_nonempty_self`) with monotonicity
in `\delta` (`coro_irrational_mono`), `\mathcal{B}_\delta` is nonempty for every `\delta \ge n`. -/
theorem coro_irrational_nonempty {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : (n : ℝ) ≤ δ) :
    (diophantineDirectionSet n δ).Nonempty := by
  obtain ⟨α, hα⟩ := coro_irrational_nonempty_self hn
  exact ⟨α, coro_irrational_mono hδ hα⟩

/-- **Corollary 3.9, exact nonemptiness characterization**:
For every dimension `n \ge 2` and every `\delta \in \mathbb{R}`, `\mathcal{B}_\delta` is nonempty
if and only if `\delta \ge n`. -/
theorem coro_irrational_nonempty_iff {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    (diophantineDirectionSet n δ).Nonempty ↔ (n : ℝ) ≤ δ := by
  refine ⟨fun hne => not_lt.mp fun hlt => ?_, coro_irrational_nonempty hn⟩
  by_cases hδ1 : 1 ≤ δ
  · exact Set.not_nonempty_iff_eq_empty.mpr (coro_irrational_empty_of_lt hδ1 hlt) hne
  · exact Set.not_nonempty_iff_eq_empty.mpr (coro_irrational_empty_of_lt_one hn (not_le.mp hδ1)) hne

end TorusPerron
section TorusTwoKernelBridge
open scoped InnerProductSpace BigOperators
/-- For an irrational slope `a_0 \in \mathbb{R}`, a Sobolev `H^1(\mathbb{T}^2)` Fourier sequence
belongs to `(\ker (\partial_t + a_0 \partial_x)|_{H^1(\mathbb{T}^2)})^\perp` if and only if its
zero-frequency mode vanishes (`u(0) = 0`). -/
theorem orthKerSobolev_t2_iff_zero_at_zero {a₀ : ℝ} (ha₀ : Irrational a₀)
    (u : FourierSeq (torusIrrepModel 2)) :
    u ∈ orthKerSobolev torusLaplacianEig 1 0 (torusVectorFieldSymbol ![1, a₀]) ↔
      MemSobolev torusLaplacianEig 1 u ∧ u 0 = 0 := by
  have fin1_eq0 : ∀ {ξ : Fin 2 → ℤ} (r : Fin (torusIrrepModel 2 ξ).dim), r = ⟨0, by simp⟩ :=
    fun r => Fin.ext (by have := r.isLt; simp [torusIrrepModel_dim] at this; omega)
  constructor
  · intro hu
    refine ⟨by simpa using hu.1, ?_⟩
    have horth := (mem_orthKerSobolev_iff_cols_mem_orthKer torusLaplacianEig_nonneg 1 0
      (torusVectorFieldSymbol ![1, a₀]) (by simpa using hu.1)).mp hu 0 ⟨0, by simp⟩
    rw [Submodule.mem_orthogonal] at horth
    have hsym0 : torusVectorFieldSymbol ![1, a₀] 0 = 0 := by
      rw [torusVectorFieldSymbol_eq_zero_iff, Fin.sum_univ_two]; simp
    have hker : (WithLp.toLp 2 fun r : Fin (torusIrrepModel 2 0).dim => u 0 r ⟨0, by simp⟩) ∈
        LinearMap.ker (Matrix.toEuclideanLin (torusVectorFieldSymbol ![1, a₀] 0)) := by
      rw [LinearMap.mem_ker, hsym0, map_zero, LinearMap.zero_apply]
    have hv0 := inner_self_eq_zero.mp (horth _ hker)
    have h00 : u 0 ⟨0, by simp⟩ ⟨0, by simp⟩ = 0 :=
      congrArg (fun z : EuclideanSpace ℂ (Fin (torusIrrepModel 2 0).dim) => z.ofLp ⟨0, by simp⟩) hv0
    ext r s; obtain rfl := fin1_eq0 r; obtain rfl := fin1_eq0 s; exact h00
  · rintro ⟨hmem, hu0⟩
    refine (mem_orthKerSobolev_iff_cols_mem_orthKer torusLaplacianEig_nonneg 1 0
      (torusVectorFieldSymbol ![1, a₀]) (by simpa using hmem)).mpr fun ξ j => ?_
    rw [Submodule.mem_orthogonal]; intro w hw
    by_cases hξ : ξ = 0
    · subst hξ
      have h0vec : (WithLp.toLp 2 fun r : Fin (torusIrrepModel 2 0).dim => u 0 r j) = 0 := by
        ext r; simp [hu0]
      rw [h0vec, inner_zero_right]
    · rw [LinearMap.mem_ker] at hw
      have hlin_ne : (ξ 0 : ℝ) + a₀ * (ξ 1 : ℝ) ≠ 0 := by
        intro h0
        by_cases hξ1 : ξ 1 = 0
        · apply hξ; ext k; fin_cases k
          · simp only [hξ1, Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at h0; exact h0
          · exact hξ1
        · have hrat : (Rat.cast ((-ξ 0 : ℚ) / (ξ 1 : ℚ)) : ℝ) = a₀ := by
            have h1 : (ξ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hξ1
            rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff h1]
            linarith
          exact ha₀ ⟨(-ξ 0 : ℚ) / (ξ 1 : ℚ), hrat⟩
      have hw0 : w.ofLp ⟨0, by simp⟩ = 0 := by
        have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin (torusIrrepModel 2 ξ).dim) =>
          z.ofLp ⟨0, by simp⟩) hw
        simp only [torusVectorFieldSymbol_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.zero_apply] at h0
        rw [Finset.sum_eq_single ⟨0, by simp⟩, Fin.sum_univ_two] at h0
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Complex.ofReal_one, one_mul] at h0
          have hne_c : Complex.I * ((ξ 0 : ℂ) + (a₀ : ℂ) * (ξ 1 : ℂ)) ≠ 0 :=
            mul_ne_zero Complex.I_ne_zero fun hc => hlin_ne (by exact_mod_cast hc)
          exact (mul_eq_zero.mp h0).resolve_left hne_c
        · intro b _ hb; exact absurd (fin1_eq0 b) hb
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hw_eq : w = 0 := by ext i; obtain rfl := fin1_eq0 i; exact hw0
      rw [hw_eq, inner_zero_left]

end TorusTwoKernelBridge

end Papers.arxiv_2510_05409
