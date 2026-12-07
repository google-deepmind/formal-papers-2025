module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Schaller, Stephen Boyd, "A Note
   on Optimal Product Pricing", arXiv:2511.06156 (v4), https://arxiv.org/abs/2511.06156.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06156.Majorizers
public import Papers.arxiv_2511_06156.SecantBound
public import Papers.arxiv_2511_06156.UtilityDemand
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr

/-!
# Non-Unimodality Counterexample, Intended-Domain Witnesses, and Separable Positivity Repair

Formalization of the two-product non-unimodality example and numerical scaling discrepancy of
Section 4.4, intended-domain joint non-vacuity and full
algorithmic pipeline witnesses for the PPP, and the counterexample and full multi-product diagonal
repair for positive self-elasticities (`E_{ii} > 0`) in Section 2.4 of
Maximilian Schaller and Stephen Boyd, *A Note on Optimal Product Pricing* (`arXiv:2511.06156v4`).

## Main declarations

- `Papers.arxiv_2511_06156.twoProductRNom`, `Papers.arxiv_2511_06156.twoProductκNom`,
  `Papers.arxiv_2511_06156.twoProductE`, `Papers.arxiv_2511_06156.twoProductBox`:
  the two-product instance of Section 4.4.
- `Papers.arxiv_2511_06156.exists_suboptimal_localMax_twoProduct`,
  `Papers.arxiv_2511_06156.not_concaveOn_profit_twoProduct`,
  `Papers.arxiv_2511_06156.twoProduct_profit_discrepancy`: rigorous proof that the two-product
  PPP admits a suboptimal local maximum on `[-3, 3]^2`, failure of concavity on `[-3, 3]^2`, and
  rigorous profit lower bounds (`> 5` at `(0.703, 3)` and `> 10` at `(3, 0.002)`) refuting the
  factor-of-5 scaled numbers `1.024` and `2.018` printed in `pricing.tex` lines 792–793.
- `Papers.arxiv_2511_06156.exists_nontrivial_ppp_instance`,
  `Papers.arxiv_2511_06156.exists_nontrivial_ppp_full_witness`: joint intended-domain
  satisfiability and end-to-end polyhedrality, DC decomposition, monotone convergent CCP/QMM
  iterates, and certified secant upper bound witness on a two-product substitute instance.
- `Papers.arxiv_2511_06156.counterexample_separable_pos_elasticity`,
  `Papers.arxiv_2511_06156.isMaxOn_singleProductProfit_of_pos`,
  `Papers.arxiv_2511_06156.isMaxOn_profit_diagonal_of_any`: counterexample showing that
  `π_i^⋆ = π_i^{max}` fails when `E_{ii} > 0`, sharp endpoint characterization for `E_{ii} > 0`,
  and full multi-product diagonal repair for arbitrary `e : n → ℝ`.

## Source correspondence

- `pricing.tex`, Section 2.4 (lines 436–465) and Section 4.4
  (`\label{s-performance-bounds}`, lines 776–800).

## Source notes

- Section 2.4 (`pricing.tex`, line 463) states that `π_i^⋆ = π_i^{max}` whenever `E_{ii} ≥ -1`
  without repeating the standing downward-sloping demand assumption `E_{ii} ≤ 0`.
  `counterexample_separable_pos_elasticity` shows `π_i^⋆ = π_i^{max}` fails for `E_{ii} = 1 > 0`,
  and `isMaxOn_singleProductProfit_of_pos` / `isMaxOn_profit_diagonal_of_any` establish the sharp
  repair for arbitrary diagonal elasticities.
- Section 4.4 (`pricing.tex`, lines 792–793) prints profit values `1.024` at `π = (0.703, 3)` and
  `2.018` at `π = (3, 0.002)`, which are scaled by `1 / 5` relative to the true objective
  (`≈ 5.119 > 5` and `≈ 10.090 > 10`); `twoProduct_profit_discrepancy` establishes the true
  lower bounds. See `Papers/arxiv_2511_06156/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2511_06156

open Matrix Finset Filter

section TwoProductLocalMax

/-- Nominal revenue vector `(1, 1)` for the two-product non-unimodality example. -/
def twoProductRNom : Fin 2 → ℝ := ![1, 1]

/-- Nominal cost vector `(1, 1/2)` for the two-product non-unimodality example. -/
noncomputable def twoProductκNom : Fin 2 → ℝ := ![1, 1 / 2]

/-- Elasticity matrix `[[-2, 1], [1, -2]]` for the two-product non-unimodality example. -/
noncomputable def twoProductE : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -2]

/-- Feasible box `[-3, 3]^2` for the two-product non-unimodality example. -/
def twoProductBox : Set (Fin 2 → ℝ) := {π | ∀ i, -3 ≤ π i ∧ π i ≤ 3}

/-- Closed-form profit expression `exp(-x + y) - exp(-2x + y) + exp(x - y) - (1/2) exp(x - 2y)`
for the two-product instance at `π = ![x, y]`. -/
theorem profit_twoProduct_eq (x y : ℝ) :
    profit twoProductRNom twoProductκNom twoProductE ![x, y] =
      Real.exp (-x + y) - Real.exp (-2 * x + y) +
        Real.exp (x - y) - (1 / 2) * Real.exp (x - 2 * y) := by
  simp only [profit_def, Fin.sum_univ_two, twoProductRNom, twoProductκNom, twoProductE,
    mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  ring_nf

private noncomputable def expFortieth : ℝ := Real.exp (1 / 40)

private theorem expFortieth_pow_forty : expFortieth ^ 40 = Real.exp 1 := by
  simp only [expFortieth, ← Real.exp_nat_mul]
  norm_num

private theorem exp_nat_div_forty_eq_pow (k : ℕ) :
    Real.exp ((k : ℝ) / 40) = expFortieth ^ k := by
  simp only [expFortieth, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem exp_neg_nat_div_forty_eq_inv_pow (k : ℕ) :
    Real.exp (-((k : ℝ) / 40)) = (expFortieth ^ k)⁻¹ := by
  rw [Real.exp_neg, exp_nat_div_forty_eq_pow]

private theorem expFortieth_ge : (3281 : ℝ) / 3200 ≤ expFortieth := by
  have h1 : (1 : ℝ) + (1 / 40) + (1 / 40 : ℝ) ^ 2 / 2 ≤ Real.exp (1 / 40) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  dsimp only [expFortieth]
  linarith

private theorem expFortieth_le : expFortieth ≤ (25633 : ℝ) / 25000 := by
  have hpos : 0 < expFortieth := Real.exp_pos _
  have hpow : expFortieth ^ 40 < ((25633 : ℝ) / 25000) ^ 40 := by
    rw [expFortieth_pow_forty]
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith [show (2.7182818286 : ℝ) < ((25633 : ℝ) / 25000) ^ 40 by norm_num]
  by_contra hgt
  push Not at hgt
  have hge := pow_le_pow_left₀ (by norm_num) hgt.le 40
  linarith

private theorem profit_twoProduct_at_base_gt_five :
    (5 : ℝ) < profit twoProductRNom twoProductκNom twoProductE ![7 / 10, 3] := by
  rw [profit_twoProduct_eq]
  have h1 : Real.exp (-(7 / 10 : ℝ) + 3) = expFortieth ^ (92 : ℕ) := by
    rw [show -(7 / 10 : ℝ) + 3 = ((92 : ℕ) : ℝ) / 40 by norm_num, exp_nat_div_forty_eq_pow]
  have h2 : Real.exp (-2 * (7 / 10 : ℝ) + 3) = expFortieth ^ (64 : ℕ) := by
    rw [show -2 * (7 / 10 : ℝ) + 3 = ((64 : ℕ) : ℝ) / 40 by norm_num, exp_nat_div_forty_eq_pow]
  have h3 : Real.exp ((7 / 10 : ℝ) - 3) = (expFortieth ^ (92 : ℕ))⁻¹ := by
    rw [show (7 / 10 : ℝ) - 3 = -(((92 : ℕ) : ℝ) / 40) by norm_num,
      exp_neg_nat_div_forty_eq_inv_pow]
  have h4 : Real.exp ((7 / 10 : ℝ) - 2 * 3) = (expFortieth ^ (212 : ℕ))⁻¹ := by
    rw [show (7 / 10 : ℝ) - 2 * 3 = -(((212 : ℕ) : ℝ) / 40) by norm_num,
      exp_neg_nat_div_forty_eq_inv_pow]
  rw [h1, h2, h3, h4]
  have hp92 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3281 / 3200) expFortieth_ge 92
  have hp64 : expFortieth ^ (64 : ℕ) ≤ ((25633 : ℝ) / 25000) ^ 64 :=
    pow_le_pow_left₀ (Real.exp_pos _).le expFortieth_le 64
  have hp92_hi : expFortieth ^ (92 : ℕ) ≤ ((25633 : ℝ) / 25000) ^ 92 :=
    pow_le_pow_left₀ (Real.exp_pos _).le expFortieth_le 92
  have hp212 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3281 / 3200) expFortieth_ge 212
  have hinv92 : (((25633 : ℝ) / 25000) ^ 92)⁻¹ ≤ (expFortieth ^ (92 : ℕ))⁻¹ :=
    inv_anti₀ (pow_pos (Real.exp_pos _) 92) hp92_hi
  have hinv212 := inv_anti₀ (by norm_num : (0 : ℝ) < ((3281 : ℝ) / 3200) ^ 212) hp212
  norm_num at hp92 hp64 hinv92 hinv212
  linarith

private theorem profit_twoProduct_face_left {y : ℝ} (hy1 : 27 / 10 ≤ y) (hy2 : y ≤ 3) :
    profit twoProductRNom twoProductκNom twoProductE ![1 / 2, y] < 5 := by
  rw [profit_twoProduct_eq]
  have hy_sub : Real.exp (-(1 / 2 : ℝ) + y) - Real.exp (-2 * (1 / 2 : ℝ) + y) ≤
      expFortieth ^ (100 : ℕ) - expFortieth ^ (80 : ℕ) := by
    have hfactor : Real.exp (-(1 / 2 : ℝ) + y) - Real.exp (-2 * (1 / 2 : ℝ) + y) =
        Real.exp (y - 1) * (Real.exp (1 / 2) - 1) := by
      rw [show -(1 / 2 : ℝ) + y = (y - 1) + 1 / 2 by ring,
        show -2 * (1 / 2 : ℝ) + y = y - 1 by ring, Real.exp_add]
      ring
    have hpos_f : 0 ≤ Real.exp (1 / 2) - 1 := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hmono : Real.exp (y - 1) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have hbound : Real.exp 2 * (Real.exp (1 / 2) - 1) =
        expFortieth ^ (100 : ℕ) - expFortieth ^ (80 : ℕ) := by
      rw [mul_sub, ← Real.exp_add, mul_one,
        show (2 : ℝ) + 1 / 2 = ((100 : ℕ) : ℝ) / 40 by norm_num,
        show (2 : ℝ) = ((80 : ℕ) : ℝ) / 40 by norm_num,
        exp_nat_div_forty_eq_pow 100, exp_nat_div_forty_eq_pow 80]
    nlinarith
  have h3 : Real.exp ((1 / 2 : ℝ) - y) ≤ (expFortieth ^ (88 : ℕ))⁻¹ := by
    calc
      Real.exp ((1 / 2 : ℝ) - y) ≤ Real.exp (-(((88 : ℕ) : ℝ) / 40)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (expFortieth ^ (88 : ℕ))⁻¹ := exp_neg_nat_div_forty_eq_inv_pow 88
  have h4 : 0 < (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) - 2 * y) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  have hp100 : expFortieth ^ (100 : ℕ) ≤ ((25633 : ℝ) / 25000) ^ 100 :=
    pow_le_pow_left₀ (Real.exp_pos _).le expFortieth_le 100
  have hp80 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3281 / 3200) expFortieth_ge 80
  have hp88 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3281 / 3200) expFortieth_ge 88
  have hinv88 := inv_anti₀ (by norm_num : (0 : ℝ) < ((3281 : ℝ) / 3200) ^ 88) hp88
  norm_num at hp100 hp80 hinv88
  linarith

private theorem profit_twoProduct_face_right {y : ℝ} (hy1 : 27 / 10 ≤ y) (hy2 : y ≤ 3) :
    profit twoProductRNom twoProductκNom twoProductE ![1, y] < 5 := by
  rw [profit_twoProduct_eq]
  have hy_sub : Real.exp (-(1 : ℝ) + y) - Real.exp (-2 * (1 : ℝ) + y) ≤
      expFortieth ^ (80 : ℕ) - expFortieth ^ (40 : ℕ) := by
    have hfactor : Real.exp (-(1 : ℝ) + y) - Real.exp (-2 * (1 : ℝ) + y) =
        Real.exp (y - 2) * (Real.exp 1 - 1) := by
      rw [show -(1 : ℝ) + y = (y - 2) + 1 by ring,
        show -2 * (1 : ℝ) + y = y - 2 by ring, Real.exp_add]
      ring
    have hpos_f : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp zero_le_one]
    have hmono : Real.exp (y - 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hbound : Real.exp 1 * (Real.exp 1 - 1) =
        expFortieth ^ (80 : ℕ) - expFortieth ^ (40 : ℕ) := by
      rw [mul_sub, ← Real.exp_add, mul_one,
        show (1 : ℝ) + 1 = ((80 : ℕ) : ℝ) / 40 by norm_num,
        show (1 : ℝ) = ((40 : ℕ) : ℝ) / 40 by norm_num,
        exp_nat_div_forty_eq_pow 80, exp_nat_div_forty_eq_pow 40]
    nlinarith
  have h3 : Real.exp ((1 : ℝ) - y) ≤ (expFortieth ^ (68 : ℕ))⁻¹ := by
    calc
      Real.exp ((1 : ℝ) - y) ≤ Real.exp (-(((68 : ℕ) : ℝ) / 40)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (expFortieth ^ (68 : ℕ))⁻¹ := exp_neg_nat_div_forty_eq_inv_pow 68
  have h4 : 0 < (1 / 2 : ℝ) * Real.exp ((1 : ℝ) - 2 * y) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  have hp80 : expFortieth ^ (80 : ℕ) ≤ ((25633 : ℝ) / 25000) ^ 80 :=
    pow_le_pow_left₀ (Real.exp_pos _).le expFortieth_le 80
  have hp40 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3281 / 3200) expFortieth_ge 40
  have hp68 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3281 / 3200) expFortieth_ge 68
  have hinv68 := inv_anti₀ (by norm_num : (0 : ℝ) < ((3281 : ℝ) / 3200) ^ 68) hp68
  norm_num at hp80 hp40 hinv68
  calc
    Real.exp (-1 + y) - Real.exp (-2 * 1 + y) +
        Real.exp (1 - y) - 1 / 2 * Real.exp (1 - 2 * y) ≤
        (expFortieth ^ (80 : ℕ) - expFortieth ^ (40 : ℕ)) +
          (expFortieth ^ (68 : ℕ))⁻¹ - 0 := by
      gcongr
    _ < 5 := by linarith

private theorem profit_twoProduct_subbox_bound {x y : ℝ} {a b c d : ℕ}
    (hx1 : (a : ℝ) / 40 ≤ x) (hx2 : x ≤ (b : ℝ) / 40)
    (hy1 : (c : ℝ) / 40 ≤ y) (hy2 : y ≤ (d : ℝ) / 40)
    (h1 : a ≤ d) (h2 : 2 * b ≤ c) (h3 : b ≤ c) :
    profit twoProductRNom twoProductκNom twoProductE ![x, y] ≤
      ((25633 : ℝ) / 25000) ^ (d - a) - ((3281 : ℝ) / 3200) ^ (c - 2 * b) +
        (((3281 : ℝ) / 3200) ^ (c - b))⁻¹ := by
  rw [profit_twoProduct_eq]
  have hpos : 0 < expFortieth := Real.exp_pos _
  have hlo := expFortieth_ge
  have hhi := expFortieth_le
  have e1 : Real.exp (-x + y) ≤ ((25633 : ℝ) / 25000) ^ (d - a) := by
    have hle : -x + y ≤ ((d - a : ℕ) : ℝ) / 40 := by
      rw [Nat.cast_sub h1]
      linarith
    calc
      Real.exp (-x + y) ≤ Real.exp (((d - a : ℕ) : ℝ) / 40) := Real.exp_le_exp.mpr hle
      _ = expFortieth ^ (d - a) := exp_nat_div_forty_eq_pow _
      _ ≤ ((25633 : ℝ) / 25000) ^ (d - a) := pow_le_pow_left₀ hpos.le hhi _
  have e2 : ((3281 : ℝ) / 3200) ^ (c - 2 * b) ≤ Real.exp (-2 * x + y) := by
    have hge : ((c - 2 * b : ℕ) : ℝ) / 40 ≤ -2 * x + y := by
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    calc
      ((3281 : ℝ) / 3200) ^ (c - 2 * b) ≤ expFortieth ^ (c - 2 * b) :=
        pow_le_pow_left₀ (by norm_num) hlo _
      _ = Real.exp (((c - 2 * b : ℕ) : ℝ) / 40) := (exp_nat_div_forty_eq_pow _).symm
      _ ≤ Real.exp (-2 * x + y) := Real.exp_le_exp.mpr hge
  have e3 : Real.exp (x - y) ≤ (((3281 : ℝ) / 3200) ^ (c - b))⁻¹ := by
    have hle : x - y ≤ -(((c - b : ℕ) : ℝ) / 40) := by
      rw [Nat.cast_sub h3]
      linarith
    have hp : ((3281 : ℝ) / 3200) ^ (c - b) ≤ expFortieth ^ (c - b) :=
      pow_le_pow_left₀ (by norm_num) hlo _
    calc
      Real.exp (x - y) ≤ Real.exp (-(((c - b : ℕ) : ℝ) / 40)) := Real.exp_le_exp.mpr hle
      _ = (expFortieth ^ (c - b))⁻¹ := exp_neg_nat_div_forty_eq_inv_pow _
      _ ≤ (((3281 : ℝ) / 3200) ^ (c - b))⁻¹ := inv_anti₀ (by norm_num) hp
  have e4 : 0 < (1 / 2 : ℝ) * Real.exp (x - 2 * y) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  linarith

private theorem profit_twoProduct_strip_lt {x y B : ℝ} {c d : ℕ}
    (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1)
    (hy1 : (c : ℝ) / 40 ≤ y) (hy2 : y ≤ (d : ℝ) / 40)
    (h1 : 40 ≤ d) (h2 : 80 ≤ c)
    (hb20 : ((25633 : ℝ) / 25000) ^ (d - 20) - ((3281 : ℝ) / 3200) ^ (c - 50) +
      (((3281 : ℝ) / 3200) ^ (c - 25))⁻¹ < B)
    (hb25 : ((25633 : ℝ) / 25000) ^ (d - 25) - ((3281 : ℝ) / 3200) ^ (c - 60) +
      (((3281 : ℝ) / 3200) ^ (c - 30))⁻¹ < B)
    (hb30 : ((25633 : ℝ) / 25000) ^ (d - 30) - ((3281 : ℝ) / 3200) ^ (c - 70) +
      (((3281 : ℝ) / 3200) ^ (c - 35))⁻¹ < B)
    (hb35 : ((25633 : ℝ) / 25000) ^ (d - 35) - ((3281 : ℝ) / 3200) ^ (c - 80) +
      (((3281 : ℝ) / 3200) ^ (c - 40))⁻¹ < B) :
    profit twoProductRNom twoProductκNom twoProductE ![x, y] < B := by
  have h20 : ((20 : ℕ) : ℝ) / 40 ≤ x := by norm_num; linarith
  have h40 : x ≤ ((40 : ℕ) : ℝ) / 40 := by norm_num; linarith
  rcases le_or_gt x (((25 : ℕ) : ℝ) / 40) with h25 | h25
  · exact (profit_twoProduct_subbox_bound h20 h25 hy1 hy2
      (by omega) (by omega) (by omega)).trans_lt hb20
  rcases le_or_gt x (((30 : ℕ) : ℝ) / 40) with h30 | h30
  · exact (profit_twoProduct_subbox_bound h25.le h30 hy1 hy2
      (by omega) (by omega) (by omega)).trans_lt hb25
  rcases le_or_gt x (((35 : ℕ) : ℝ) / 40) with h35 | h35
  · exact (profit_twoProduct_subbox_bound h30.le h35 hy1 hy2
      (by omega) (by omega) (by omega)).trans_lt hb30
  · exact (profit_twoProduct_subbox_bound h35.le h40 hy1 hy2
      (by omega) (by omega) (by omega)).trans_lt hb35

private theorem profit_twoProduct_face_bottom {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    profit twoProductRNom twoProductκNom twoProductE ![x, 27 / 10] < 5 :=
  profit_twoProduct_strip_lt hx1 hx2 (by norm_num : ((108 : ℕ) : ℝ) / 40 ≤ 27 / 10)
    (by norm_num : (27 : ℝ) / 10 ≤ ((108 : ℕ) : ℝ) / 40) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem profit_twoProduct_box_lt_nine {x y : ℝ}
    (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) (hy1 : 27 / 10 ≤ y) (hy2 : y ≤ 3) :
    profit twoProductRNom twoProductκNom twoProductE ![x, y] < 9 :=
  profit_twoProduct_strip_lt hx1 hx2 (by norm_num; linarith : ((108 : ℕ) : ℝ) / 40 ≤ y)
    (by norm_num; linarith : y ≤ ((120 : ℕ) : ℝ) / 40) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem profit_twoProduct_at_three_zero_gt_nine :
    (9 : ℝ) < profit twoProductRNom twoProductκNom twoProductE ![3, 0] := by
  rw [profit_twoProduct_eq]
  have h1 : Real.exp (-(3 : ℝ) + 0) = (expFortieth ^ (120 : ℕ))⁻¹ := by
    rw [show -(3 : ℝ) + 0 = -(((120 : ℕ) : ℝ) / 40) by norm_num,
      exp_neg_nat_div_forty_eq_inv_pow]
  have h2 : Real.exp (-2 * (3 : ℝ) + 0) = (expFortieth ^ (240 : ℕ))⁻¹ := by
    rw [show -2 * (3 : ℝ) + 0 = -(((240 : ℕ) : ℝ) / 40) by norm_num,
      exp_neg_nat_div_forty_eq_inv_pow]
  have h3 : Real.exp ((3 : ℝ) - 0) = expFortieth ^ (120 : ℕ) := by
    rw [show (3 : ℝ) - 0 = ((120 : ℕ) : ℝ) / 40 by norm_num, exp_nat_div_forty_eq_pow]
  have h4 : Real.exp ((3 : ℝ) - 2 * 0) = expFortieth ^ (120 : ℕ) := by
    rw [show (3 : ℝ) - 2 * 0 = ((120 : ℕ) : ℝ) / 40 by norm_num, exp_nat_div_forty_eq_pow]
  rw [h1, h2, h3, h4]
  have hlo := expFortieth_ge
  have hp120 : ((3281 : ℝ) / 3200) ^ 120 ≤ expFortieth ^ (120 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hlo 120
  have hinv_le : (expFortieth ^ (240 : ℕ))⁻¹ ≤ (expFortieth ^ (120 : ℕ))⁻¹ := by
    refine inv_anti₀ (pow_pos (Real.exp_pos _) 120) ?_
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  norm_num at hp120
  linarith

/-- Non-unimodality of the PPP: on the two-product instance with
`rNom = (1, 1)`, `κNom = (1, 1/2)`, `E = [[-2, 1], [1, -2]]`, and `𝒫 = [-3, 3]^2`, there exists
a genuine local maximum `πLoc ∈ [-3, 3]^2` whose profit is strictly less than the profit at
`![3, 0] ∈ [-3, 3]^2`. -/
theorem exists_suboptimal_localMax_twoProduct :
    ∃ πLoc ∈ twoProductBox,
      IsLocalMaxOn (profit twoProductRNom twoProductκNom twoProductE) twoProductBox πLoc ∧
        profit twoProductRNom twoProductκNom twoProductE πLoc <
          profit twoProductRNom twoProductκNom twoProductE ![3, 0] := by
  let K : Set (Fin 2 → ℝ) := {π | 1 / 2 ≤ π 0 ∧ π 0 ≤ 1 ∧ 27 / 10 ≤ π 1 ∧ π 1 ≤ 3}
  have hK_eq : K = Set.Icc ![1 / 2, 27 / 10] ![1, 3] := by
    ext π
    simp only [K, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hK_comp : IsCompact K := hK_eq ▸ isCompact_Icc
  have h0_mem : (![7 / 10, 3] : Fin 2 → ℝ) ∈ K := by
    simp only [K, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  obtain ⟨πLoc, hπLoc_K, hπLoc_max⟩ :=
    hK_comp.exists_isMaxOn ⟨![7 / 10, 3], h0_mem⟩
      (continuous_profit twoProductRNom twoProductκNom twoProductE).continuousOn
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hπLoc_K
  have hπLoc_box : πLoc ∈ twoProductBox := by
    intro i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]
      constructor <;> linarith
    · dsimp only [Fin.mk_one, Fin.isValue]
      constructor <;> linarith
  have hπLoc_gt_five : (5 : ℝ) < profit twoProductRNom twoProductκNom twoProductE πLoc :=
    lt_of_lt_of_le profit_twoProduct_at_base_gt_five (hπLoc_max h0_mem)
  have hπ_vec : πLoc = ![πLoc 0, πLoc 1] := by
    ext i
    fin_cases i <;> rfl
  have hx1_lt : 1 / 2 < πLoc 0 := by
    refine lt_of_le_of_ne hx1 fun heq ↦ ?_
    have hlt := profit_twoProduct_face_left hy1 hy2
    rw [hπ_vec, ← heq] at hπLoc_gt_five
    linarith
  have hx2_lt : πLoc 0 < 1 := by
    refine lt_of_le_of_ne hx2 fun heq ↦ ?_
    have hlt := profit_twoProduct_face_right hy1 hy2
    rw [hπ_vec, heq] at hπLoc_gt_five
    linarith
  have hy1_lt : 27 / 10 < πLoc 1 := by
    refine lt_of_le_of_ne hy1 fun heq ↦ ?_
    have hlt := profit_twoProduct_face_bottom hx1 hx2
    rw [hπ_vec, ← heq] at hπLoc_gt_five
    linarith
  have hnhds : K ∈ nhdsWithin πLoc twoProductBox := by
    rw [mem_nhdsWithin]
    refine ⟨{π | 1 / 2 < π 0} ∩ ({π | π 0 < 1} ∩ {π | 27 / 10 < π 1}), ?_, ?_, ?_⟩
    · refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
      · exact isOpen_lt continuous_const (continuous_apply 0)
      · exact isOpen_lt (continuous_apply 0) continuous_const
      · exact isOpen_lt continuous_const (continuous_apply 1)
    · exact ⟨hx1_lt, hx2_lt, hy1_lt⟩
    · rintro π ⟨⟨h1, h2, h3⟩, hbox⟩
      exact ⟨h1.le, h2.le, h3.le, (hbox 1).2⟩
  refine ⟨πLoc, hπLoc_box, ?_, ?_⟩
  · exact Filter.mem_of_superset hnhds fun π hπK ↦ hπLoc_max hπK
  · have hlt9 : profit twoProductRNom twoProductκNom twoProductE πLoc < 9 := by
      rw [hπ_vec]
      exact profit_twoProduct_box_lt_nine hx1 hx2 hy1 hy2
    linarith [profit_twoProduct_at_three_zero_gt_nine]

/-- Failure of concavity for the two-product profit objective on `[-3, 3]^2`, deduced directly
from the suboptimal local maximum
`exists_suboptimal_localMax_twoProduct`. -/
theorem not_concaveOn_profit_twoProduct :
    ¬ ConcaveOn ℝ twoProductBox (profit twoProductRNom twoProductκNom twoProductE) := by
  intro hconc
  set P : (Fin 2 → ℝ) → ℝ := profit twoProductRNom twoProductκNom twoProductE
  obtain ⟨πLoc, hπLoc_box, hloc, hlt⟩ := exists_suboptimal_localMax_twoProduct
  have h30_box : (![3, 0] : Fin 2 → ℝ) ∈ twoProductBox := by
    intro i
    fin_cases i <;> simp
  let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ (1 - t) • πLoc + t • ![3, 0]
  have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ twoProductBox := by
    intro t ht i
    have hLoc_i := hπLoc_box i
    have h30_i := h30_box i
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [ht.1, ht.2]
  have hγ_tendsto : Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin πLoc twoProductBox) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous γ := by unfold γ; fun_prop
      have h0 : γ 0 = πLoc := by
        ext i
        fin_cases i <;> simp [γ] <;> rfl
      rw [← h0]
      exact (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with t ht
      exact hγ_seg t ⟨ht.1.le, ht.2.le⟩
  have hev_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), P (γ t) ≤ P πLoc :=
    hγ_tendsto.eventually hloc
  have hev_ioo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with t ht
    exact ⟨ht.1, ht.2⟩
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht_ioo, ht_le⟩ := (hev_ioo.and hev_le).exists
  have hconc_t := hconc.2 hπLoc_box h30_box (sub_nonneg.mpr ht_ioo.2.le) ht_ioo.1.le
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconc_t
  change (1 - t) * P πLoc + t * P ![3, 0] ≤ P (γ t) at hconc_t
  have hstrict : P πLoc < (1 - t) * P πLoc + t * P ![3, 0] := by
    nlinarith [ht_ioo.1, hlt]
  linarith

/-- Numerical discrepancy witness for Section 4.4 (`pricing.tex`, lines 792–793): the two
points `(0.703, 3)` and `(3, 0.002)` lie in `[-3, 3]^2` and yield true profits strictly greater
than `5` and `10` (specifically `≈ 5.119` and `≈ 10.090`), differing by a factor of `5` from the
values `1.024` and `2.018` printed in the paper. -/
theorem twoProduct_profit_discrepancy :
    (![703 / 1000, 3] : Fin 2 → ℝ) ∈ twoProductBox ∧
      (![3, 2 / 1000] : Fin 2 → ℝ) ∈ twoProductBox ∧
      (5 : ℝ) < profit twoProductRNom twoProductκNom twoProductE ![703 / 1000, 3] ∧
      (10 : ℝ) < profit twoProductRNom twoProductκNom twoProductE ![3, 2 / 1000] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
    norm_num
  · intro i
    fin_cases i <;> simp
    norm_num
  · rw [profit_twoProduct_eq]
    have h1 : (9942 : ℝ) / 1000 ≤ Real.exp (-(703 / 1000 : ℝ) + 3) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2297 / 1000) 10
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      rw [show -(703 / 1000 : ℝ) + 3 = 2297 / 1000 by norm_num]
      linarith
    have h2 : Real.exp (-2 * (703 / 1000 : ℝ) + 3) ≤ ((25633 : ℝ) / 25000) ^ 64 := by
      have hle : -2 * (703 / 1000 : ℝ) + 3 ≤ ((64 : ℕ) : ℝ) / 40 := by norm_num
      calc
        Real.exp (-2 * (703 / 1000 : ℝ) + 3) ≤ Real.exp (((64 : ℕ) : ℝ) / 40) :=
          Real.exp_le_exp.mpr hle
        _ = expFortieth ^ 64 := exp_nat_div_forty_eq_pow 64
        _ ≤ ((25633 : ℝ) / 25000) ^ 64 :=
          pow_le_pow_left₀ (Real.exp_pos _).le expFortieth_le 64
    have h3 : (((25633 : ℝ) / 25000) ^ 92)⁻¹ ≤ Real.exp ((703 / 1000 : ℝ) - 3) := by
      have hle : -(((92 : ℕ) : ℝ) / 40) ≤ (703 / 1000 : ℝ) - 3 := by norm_num
      have hp92 : expFortieth ^ 92 ≤ ((25633 : ℝ) / 25000) ^ 92 :=
        pow_le_pow_left₀ (Real.exp_pos _).le expFortieth_le 92
      calc
        (((25633 : ℝ) / 25000) ^ 92)⁻¹ ≤ (expFortieth ^ 92)⁻¹ :=
          inv_anti₀ (pow_pos (Real.exp_pos _) 92) hp92
        _ = Real.exp (-(((92 : ℕ) : ℝ) / 40)) := (exp_neg_nat_div_forty_eq_inv_pow 92).symm
        _ ≤ Real.exp ((703 / 1000 : ℝ) - 3) := Real.exp_le_exp.mpr hle
    have h4 : Real.exp ((703 / 1000 : ℝ) - 2 * 3) ≤ Real.exp ((703 / 1000 : ℝ) - 3) :=
      Real.exp_le_exp.mpr (by norm_num)
    norm_num at h2 h3
    linarith
  · rw [profit_twoProduct_eq]
    have h12 : Real.exp (-2 * (3 : ℝ) + 2 / 1000) ≤ Real.exp (-(3 : ℝ) + 2 / 1000) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h3 : (20 : ℝ) ≤ Real.exp ((3 : ℝ) - 2 * (2 / 1000)) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2996 / 1000) 12
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      rw [show (3 : ℝ) - 2 * (2 / 1000) = 2996 / 1000 by norm_num]
      linarith
    have h4 : 1 + (2 / 1000 : ℝ) ≤ Real.exp (2 / 1000) := by
      linarith [Real.add_one_le_exp (2 / 1000 : ℝ)]
    have hsplit : Real.exp ((3 : ℝ) - 2 / 1000) - (1 / 2) * Real.exp ((3 : ℝ) - 2 * (2 / 1000)) =
        Real.exp ((3 : ℝ) - 2 * (2 / 1000)) * (Real.exp (2 / 1000) - 1 / 2) := by
      have harg : (3 : ℝ) - 2 / 1000 = ((3 : ℝ) - 2 * (2 / 1000)) + 2 / 1000 := by norm_num
      rw [harg, Real.exp_add]
      ring
    nlinarith

end TwoProductLocalMax

section JointNonVacuity

/-- Intended-domain joint non-vacuity witness: a non-degenerate two-product substitute model
(`rNom = ![2, 3]`, `κNom = ![1, 2]`, `E = !![-2, 1/2; 1/2, -3/2]`, box `[-1/2, 1/2]^2`) jointly
satisfies all hypotheses of the PPP, CCP, QMM, and secant upper bound theorems, with positive
nominal profit `2`. -/
theorem exists_nontrivial_ppp_instance :
    let rNom : Fin 2 → ℝ := ![2, 3]
    let κNom : Fin 2 → ℝ := ![1, 2]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1 / 2; 1 / 2, -3 / 2]
    let πMin : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
    let πMax : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let πHat : Fin 2 → ℝ := ![0, 0]
    let δMax : Fin 2 → ℝ := demandUpperBound E πMin πMax
    (∀ i, 0 < rNom i) ∧
      (∀ i, 0 < κNom i) ∧
      (∀ i, πMin i ≤ πHat i ∧ πHat i ≤ πMax i) ∧
      (∀ i, (E *ᵥ πHat) i ≤ δMax i) ∧
      ConcaveOn ℝ Set.univ (ccpSurrogate rNom κNom E πHat) ∧
      ConcaveOn ℝ Set.univ (qmmSurrogate rNom κNom E δMax πHat) ∧
      profit rNom κNom E πHat = 2 := by
  intro rNom κNom E πMin πMax πHat δMax
  have hr : ∀ i, 0 < rNom i := by
    intro i
    fin_cases i <;> simp [rNom]
  have hκ : ∀ i, 0 < κNom i := by
    intro i
    fin_cases i <;> simp [κNom]
  have hHat : ∀ i, πMin i ≤ πHat i ∧ πHat i ≤ πMax i := by
    intro i
    fin_cases i <;> simp [πMin, πMax, πHat] <;> norm_num
  have hδ : ∀ i, (E *ᵥ πHat) i ≤ δMax i := fun i ↦
    mulVec_le_demandUpperBound E (fun j ↦ (hHat j).1) (fun j ↦ (hHat j).2) i
  refine ⟨hr, hκ, hHat, hδ, ?_, ?_, ?_⟩
  · exact concaveOn_ccpSurrogate rNom (fun i ↦ (hκ i).le) E πHat
  · exact concaveOn_qmmSurrogate rNom (fun i ↦ (hκ i).le) E hδ
  · simp [profit_def, Fin.sum_univ_two, rNom, κNom, E, πHat, mulVec, dotProduct]
    norm_num

/-- End-to-end algorithmic witness on the concrete two-product substitute instance: jointly
establishes `TauCeti.IsConvexPolyhedron`, `NonsmoothOptimization.IsDC`, existence of feasible
monotone convergent CCP and QMM iterate sequences from `π0 = ![0, 0]`, and existence of a
global secant upper bound maximizer `πUB ∈ boxPriceSet πMin πMax` certifying an upper bound on
`profit` across the entire box. -/
theorem exists_nontrivial_ppp_full_witness :
    let rNom : Fin 2 → ℝ := ![2, 3]
    let κNom : Fin 2 → ℝ := ![1, 2]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1 / 2; 1 / 2, -3 / 2]
    let πMin : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
    let πMax : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let π0 : Fin 2 → ℝ := ![0, 0]
    let δMax : Fin 2 → ℝ := demandUpperBound E πMin πMax
    let l : Fin 2 → ℝ := demandLowerBound (E + 1) πMin πMax
    let u : Fin 2 → ℝ := demandUpperBound (E + 1) πMin πMax
    TauCeti.IsConvexPolyhedron (boxPriceSet πMin πMax) ∧
      NonsmoothOptimization.IsDC (profit rNom κNom E) ∧
      (∃ πSeq : ℕ → Fin 2 → ℝ, πSeq 0 = π0 ∧
        (∀ t, πSeq t ∈ boxPriceSet πMin πMax) ∧
        (∀ t, IsMaxOn (ccpSubproblemObj rNom κNom E (πSeq t))
          (boxPriceSet πMin πMax) (πSeq (t + 1))) ∧
        Monotone (fun t ↦ profit rNom κNom E (πSeq t)) ∧
        Tendsto (fun t ↦ profit rNom κNom E (πSeq t)) atTop
          (nhds (⨆ t, profit rNom κNom E (πSeq t)))) ∧
      (∃ πSeq : ℕ → Fin 2 → ℝ, πSeq 0 = π0 ∧
        (∀ t, πSeq t ∈ boxPriceSet πMin πMax) ∧
        (∀ t, IsMaxOn (qmmSubproblemObj rNom κNom E δMax (πSeq t))
          (boxPriceSet πMin πMax) (πSeq (t + 1))) ∧
        Monotone (fun t ↦ profit rNom κNom E (πSeq t)) ∧
        Tendsto (fun t ↦ profit rNom κNom E (πSeq t)) atTop
          (nhds (⨆ t, profit rNom κNom E (πSeq t)))) ∧
      (∃ πUB ∈ boxPriceSet πMin πMax,
        ∀ π ∈ boxPriceSet πMin πMax,
          profit rNom κNom E π ≤ profitUpperSurrogate rNom κNom E l u πUB) := by
  intro rNom κNom E πMin πMax π0 δMax l u
  have hr : ∀ i, 0 ≤ rNom i := by
    intro i
    fin_cases i <;> simp [rNom]
  have hκ : ∀ i, 0 ≤ κNom i := by
    intro i
    fin_cases i <;> simp [κNom]
  have hπ0 : π0 ∈ boxPriceSet πMin πMax := by
    intro i
    fin_cases i <;> simp [πMin, πMax, π0] <;> norm_num
  have hboxEq := boxPriceSet_eq_polyhedralPriceSet πMin πMax
  have hb : Bornology.IsBounded (boxPriceSet πMin πMax) := isBounded_boxPriceSet πMin πMax
  have hDom : ∀ π ∈ boxPriceSet πMin πMax, ∀ i, (E *ᵥ π) i ≤ δMax i :=
    fun π hπ i ↦ mulVec_le_demandUpperBound E (fun j ↦ (hπ j).1) (fun j ↦ (hπ j).2) i
  refine ⟨?_, isDC_profit hr hκ E, ?_, ?_, ?_⟩
  · rw [hboxEq]
    exact isConvexPolyhedron_polyhedralPriceSet _ _ _ _
  · have hccp := exists_ccp_seq hr κNom E (hboxEq ▸ hb) (hboxEq ▸ hπ0)
    rwa [← hboxEq] at hccp
  · have hqmm := exists_qmm_seq hr hκ E (hboxEq ▸ hb) (hboxEq ▸ hDom) (hboxEq ▸ hπ0)
    rwa [← hboxEq] at hqmm
  · obtain ⟨πUB, hπUB_poly, hπUB_max⟩ :=
      exists_isMaxOn_profitUpperSurrogate rNom κNom E l u ⟨π0, hboxEq ▸ hπ0⟩ (hboxEq ▸ hb)
    rw [← hboxEq] at hπUB_poly hπUB_max
    refine ⟨πUB, hπUB_poly, fun π hπ ↦ ?_⟩
    exact profit_le_of_isMaxOn_profitUpperSurrogate hr κNom E
      (fun π' hπ' i ↦ demandPlusPrice_bounds_of_box E (fun j ↦ (hπ' j).1) (fun j ↦ (hπ' j).2) i)
      hπUB_max hπ

end JointNonVacuity

section SeparableErratumAndRepair

/-- Compiling counterexample to the literal `E_{ii} ≥ -1` clause in Section 2.4 (`pricing.tex`,
line 463): for `r = 1`, `κ = 2`, `e = 1 ≥ -1`, and `[l, u] = [-log 2, 0]`, the upper endpoint
`u = 0` gives profit `-1`, whereas `l = -log 2` gives strictly greater profit `-3 / 4`. -/
theorem counterexample_separable_pos_elasticity :
    let r : ℝ := 1
    let κ : ℝ := 2
    let e : ℝ := 1
    let l : ℝ := -Real.log (2 : ℝ)
    let u : ℝ := 0
    0 < r ∧ 0 < κ ∧ -1 ≤ e ∧ l ≤ u ∧ l ∈ Set.Icc l u ∧
      singleProductProfit r κ e u < singleProductProfit r κ e l := by
  intro r κ e l u
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl_le_u : l ≤ u := by
    dsimp only [l, u]
    linarith
  have hval_u : singleProductProfit r κ e u = -1 := by
    simp [singleProductProfit_def, r, κ, e, u]
    norm_num
  have hval_l : singleProductProfit r κ e l = -3 / 4 := by
    dsimp only [r, κ, e, l]
    rw [singleProductProfit_def]
    have h1 : ((1 : ℝ) + 1) * -Real.log 2 = -Real.log 2 + -Real.log 2 := by ring
    have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have hneg2log : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, h2]
      norm_num
    simp only [one_mul, h1, Real.exp_add, hneg2log]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hl_le_u, ⟨le_rfl, hl_le_u⟩, ?_⟩
  linarith

private theorem hasDerivAt_singleProductProfit' (r κ e x : ℝ) :
    HasDerivAt (singleProductProfit r κ e)
      (Real.exp (e * x) * (r * (e + 1) * Real.exp x - κ * e)) x := by
  have heq : singleProductProfit r κ e =
      fun t ↦ r * Real.exp ((e + 1) * t) - κ * Real.exp (e * t) :=
    funext (singleProductProfit_def r κ e)
  rw [heq]
  have h1 : HasDerivAt (fun t ↦ r * Real.exp ((e + 1) * t))
      (r * (Real.exp ((e + 1) * x) * ((e + 1) * 1))) x :=
    ((Real.hasDerivAt_exp ((e + 1) * x)).comp x
      ((hasDerivAt_id x).const_mul (e + 1))).const_mul r
  have h2 : HasDerivAt (fun t ↦ κ * Real.exp (e * t))
      (κ * (Real.exp (e * x) * (e * 1))) x :=
    ((Real.hasDerivAt_exp (e * x)).comp x
      ((hasDerivAt_id x).const_mul e)).const_mul κ
  convert h1.sub h2 using 1
  have hexp : Real.exp ((e + 1) * x) = Real.exp (e * x) * Real.exp x := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

/-- Sharp endpoint characterization for positive self-elasticity `e > 0`: when `r, κ, e > 0` and
`l ≤ u`, `singleProductProfit r κ e` is quasiconvex (antitone below `log ((κ / r) * (e / (e + 1)))`
and monotone above it) and therefore attains its maximum on `[l, u]` at one of the endpoints `l`
or `u`. -/
theorem isMaxOn_singleProductProfit_of_pos {r κ e l u : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (he : 0 < e) (hlu : l ≤ u) :
    let πStar : ℝ :=
      if singleProductProfit r κ e u ≤ singleProductProfit r κ e l then l else u
    πStar ∈ Set.Icc l u ∧
      IsMaxOn (singleProductProfit r κ e) (Set.Icc l u) πStar := by
  intro πStar
  have he1 : 0 < e + 1 := by linarith
  have hratio_pos : 0 < (κ / r) * (e / (e + 1)) :=
    mul_pos (div_pos hκ hr) (div_pos he he1)
  set x0 : ℝ := Real.log ((κ / r) * (e / (e + 1)))
  have hexp_x0 : Real.exp x0 = (κ / r) * (e / (e + 1)) := Real.exp_log hratio_pos
  have hdiff : ∀ x, DifferentiableAt ℝ (singleProductProfit r κ e) x :=
    fun x ↦ (hasDerivAt_singleProductProfit' r κ e x).differentiableAt
  have hcancel : r * (e + 1) * ((κ / r) * (e / (e + 1))) = κ * e := by
    calc
      r * (e + 1) * ((κ / r) * (e / (e + 1))) =
          (r * (κ / r)) * ((e + 1) * (e / (e + 1))) := by ring
      _ = κ * e := by rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ he1.ne']
  have hanti : AntitoneOn (singleProductProfit r κ e) (Set.Iic x0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic x0)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
    intro x hx
    rw [(hasDerivAt_singleProductProfit' r κ e x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hx' : x ≤ x0 := le_of_lt (by simpa [interior_Iic] using hx)
    have hexp_le : Real.exp x ≤ (κ / r) * (e / (e + 1)) :=
      (Real.exp_le_exp.mpr hx').trans_eq hexp_x0
    have hmul : r * (e + 1) * Real.exp x ≤ r * (e + 1) * ((κ / r) * (e / (e + 1))) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_pos hr he1).le
    linarith
  have hmono : MonotoneOn (singleProductProfit r κ e) (Set.Ici x0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x0)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdiff x).differentiableWithinAt) ?_
    intro x hx
    rw [(hasDerivAt_singleProductProfit' r κ e x).deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hx' : x0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have hexp_ge : (κ / r) * (e / (e + 1)) ≤ Real.exp x :=
      hexp_x0.symm.trans_le (Real.exp_le_exp.mpr hx')
    have hmul : r * (e + 1) * ((κ / r) * (e / (e + 1))) ≤ r * (e + 1) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp_ge (mul_pos hr he1).le
    linarith
  have hendpoint : ∀ x ∈ Set.Icc l u,
      singleProductProfit r κ e x ≤
        max (singleProductProfit r κ e l) (singleProductProfit r κ e u) := by
    intro x hx
    rcases le_total x x0 with hle | hge
    · exact (hanti (Set.mem_Iic.mpr (hx.1.trans hle)) (Set.mem_Iic.mpr hle) hx.1).trans
        (le_max_left _ _)
    · exact (hmono (Set.mem_Ici.mpr hge) (Set.mem_Ici.mpr (hge.trans hx.2)) hx.2).trans
        (le_max_right _ _)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · dsimp only [πStar]
    split_ifs
    · exact ⟨le_rfl, hlu⟩
    · exact ⟨hlu, le_rfl⟩
  · have hmax := hendpoint x hx
    dsimp only [πStar]
    split_ifs with hle
    · exact hmax.trans (max_le le_rfl hle)
    · exact hmax.trans (max_le (le_of_not_ge hle) le_rfl)

/-- Full multi-product diagonal repair for arbitrary self-elasticities `e : n → ℝ`
(`\label{s-PPP}`, Section 2.4): partitions coordinates into `e i < -1` (clipped interior peak),
`-1 ≤ e i ≤ 0` (upper endpoint `πMax i`), and `0 < e i` (better of endpoints `πMin i` and `πMax i`),
yielding a certified global maximizer on `boxPriceSet πMin πMax`. -/
theorem isMaxOn_profit_diagonal_of_any {n : Type*} [Fintype n] [DecidableEq n]
    {rNom κNom e πMin πMax : n → ℝ}
    (hr : ∀ i, 0 < rNom i) (hκ : ∀ i, 0 < κNom i) (hlu : ∀ i, πMin i ≤ πMax i) :
    let πStar : n → ℝ := fun i ↦
      if e i < -1 then clip (Real.log ((κNom i / rNom i) * (e i / (e i + 1)))) (πMin i) (πMax i)
      else if e i ≤ 0 then πMax i
      else if singleProductProfit (rNom i) (κNom i) (e i) (πMax i) ≤
          singleProductProfit (rNom i) (κNom i) (e i) (πMin i) then πMin i
      else πMax i
    πStar ∈ boxPriceSet πMin πMax ∧
      IsMaxOn (profit rNom κNom (Matrix.diagonal e)) (boxPriceSet πMin πMax) πStar := by
  intro πStar
  refine ⟨fun i ↦ ?_, fun π hπ ↦ ?_⟩
  · dsimp only [πStar]
    split_ifs
    · exact clip_mem_Icc (hlu i) _
    · exact ⟨hlu i, le_rfl⟩
    · exact ⟨le_rfl, hlu i⟩
    · exact ⟨hlu i, le_rfl⟩
  · simp only [profit_def, Matrix.mulVec_diagonal]
    refine sum_le_sum fun i _ ↦ ?_
    have hterm (x : ℝ) : rNom i * Real.exp (e i * x + x) - κNom i * Real.exp (e i * x) =
        singleProductProfit (rNom i) (κNom i) (e i) x := by
      simp only [singleProductProfit_def]
      ring_nf
    rw [hterm (π i), hterm (πStar i)]
    dsimp only [πStar]
    split_ifs with hlt hle hcomp
    · exact isMaxOn_singleProductProfit_of_lt_neg_one (hr i) (hκ i) hlt (hlu i)
        ⟨(hπ i).1, (hπ i).2⟩
    · exact isMaxOn_singleProductProfit_of_neg_one_le_le_zero (hr i) (hκ i)
        (not_lt.mp hlt) hle ⟨(hπ i).1, (hπ i).2⟩
    · have hpos := (isMaxOn_singleProductProfit_of_pos (hr i) (hκ i) (not_le.mp hle) (hlu i)).2
      simp only [hcomp, ↓reduceIte] at hpos
      exact hpos ⟨(hπ i).1, (hπ i).2⟩
    · have hpos := (isMaxOn_singleProductProfit_of_pos (hr i) (hκ i) (not_le.mp hle) (hlu i)).2
      simp only [hcomp, ↓reduceIte] at hpos
      exact hpos ⟨(hπ i).1, (hπ i).2⟩

end SeparableErratumAndRepair

end Papers.arxiv_2511_06156
