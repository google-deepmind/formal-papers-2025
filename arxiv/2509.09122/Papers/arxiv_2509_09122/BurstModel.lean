module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09122.BinomialMoments
public import Papers.arxiv_2509_09122.LowOrderMoments

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Translational Burst Approximation Model, Moments, and Expectation Bridge

Formalization of the geometric translational burst reaction network `\eqref{Reaction2}`, burst
rates `\eqref{appr}`, low-order burst binomial moments `\eqref{LowBMburst}`, steady-state burst
CME moment derivation, and probabilistic expectation/variance bridge for `coarsePMF` from
Yuntao Lu and Yunxin Zhang, *Approximation Error of the Burst Approximation for a Stochastic Gene
Expression Model* (`arXiv:2509.09122v3`), proved under standard Lean axioms.

## Main declarations

* `burstRate`, `burstRateMatrix`, `hasSum_burstRateMatrix`, `D₀_add_tsum_burstRateMatrix_eq`
* `GeneExpressionRates.burstCmeRhs`, `burstBinomialMoment`, `burstMatrixBinomialMoment₁`,
  `burstMatrixBinomialMoment₂`, `burstMatrixBinomialMoment₁_unique`,
  `burstMatrixBinomialMoment₂_unique`, `burstBinomialMoment_one_eq`, `burstBinomialMoment_two_eq`,
  `burstBinomialMoment_one_coarse_eq`, `burstBinomialMoment_two_coarse_eq`,
  `burstCme_stationary_witness`
* `burstCoarseBinomialMoment₁`, `burstCoarseBinomialMoment₂`, `burstCoarseBinomialMoment₁_eq_full`,
  `proteinVariance_sub_burst_eq_two_mul`, `coarseProteinExpectation`,
  `coarseProteinSecondMoment`, `coarseProteinVariance`,
  `coarseProteinExpectation_eq_coarseBinomialMomentOf`,
  `coarseProteinVariance_eq_coarseBinomialMomentOf`
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_09122

variable {S : Type*}

/-! ### Section 4: Geometric burst transition rates and burst rate matrices -/

/-- Burst transition rates `b_{i,j}^{[r]} = (v / (u + v))^r (1 - v / (u + v)) b_{i,j}` for
producing `r` proteins in a single geometric translational burst (Eq. `\eqref{appr}`). -/
noncomputable def burstRate (R : GeneExpressionRates S) (r : ℕ) (i j : S) : ℝ :=
  (R.v / (R.u + R.v)) ^ r * (1 - R.v / (R.u + R.v)) * R.b i j

/-- Burst rate matrix `D₁^{[r]} = (b_{i,j}^{[r]})` for burst size `r`. -/
noncomputable def burstRateMatrix (R : GeneExpressionRates S) (r : ℕ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ burstRate R r i j

/-- Entrywise evaluation of `burstRateMatrix`. -/
@[simp] lemma burstRateMatrix_apply (R : GeneExpressionRates S) (r : ℕ) (i j : S) :
    burstRateMatrix R r i j = burstRate R r i j := rfl

private lemma burstProb_nonneg (R : GeneExpressionRates S) : 0 ≤ R.v / (R.u + R.v) :=
  div_nonneg R.v_nonneg (add_pos_of_pos_of_nonneg R.u_pos R.v_nonneg).le

private lemma burstProb_lt_one (R : GeneExpressionRates S) : R.v / (R.u + R.v) < 1 := by
  rw [div_lt_one (add_pos_of_pos_of_nonneg R.u_pos R.v_nonneg)]; linarith [R.u_pos]

private lemma burstProb_norm_lt_one (R : GeneExpressionRates S) : ‖R.v / (R.u + R.v)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (burstProb_nonneg R)]; exact burstProb_lt_one R

private lemma one_sub_burstProb_eq (R : GeneExpressionRates S) :
    1 - R.v / (R.u + R.v) = R.u / (R.u + R.v) := by
  have huv : R.u + R.v ≠ 0 := (add_pos_of_pos_of_nonneg R.u_pos R.v_nonneg).ne'
  field_simp [huv]; ring

private lemma burstRateMatrix_eq_smul (R : GeneExpressionRates S) (r : ℕ) :
    burstRateMatrix R r = ((R.v / (R.u + R.v)) ^ r * (1 - R.v / (R.u + R.v))) • R.D₁ := by
  ext i j; simp [burstRateMatrix, burstRate, mul_assoc]

/-- Every burst transition rate `b_{i,j}^{[r]}` is nonnegative. -/
theorem burstRate_nonneg (R : GeneExpressionRates S) (r : ℕ) (i j : S) :
    0 ≤ burstRate R r i j := by
  rw [burstRate, one_sub_burstProb_eq]
  exact mul_nonneg (mul_nonneg (pow_nonneg (burstProb_nonneg R) r)
    (div_nonneg R.u_pos.le (add_pos_of_pos_of_nonneg R.u_pos R.v_nonneg).le)) (R.b_nonneg i j)

private lemma hasSum_choose_burstRate (R : GeneExpressionRates S) (q : ℕ) (i j : S) :
    HasSum (fun r : ℕ ↦ ((Nat.choose (r + q) q : ℕ) : ℝ) * burstRate R (r + q) i j)
      ((R.v / R.u) ^ q * R.b i j) := by
  have huv : R.u + R.v ≠ 0 := (add_pos_of_pos_of_nonneg R.u_pos R.v_nonneg).ne'
  set p := R.v / (R.u + R.v)
  have h1p : 1 - p = R.u / (R.u + R.v) := one_sub_burstProb_eq R
  have h := (((hasSum_choose_mul_geometric_of_norm_lt_one q (burstProb_norm_lt_one R)).mul_left
    (p ^ q)).mul_right (1 - p)).mul_right (R.b i j)
  have hcongr : (fun r : ℕ ↦ p ^ q * (((Nat.choose (r + q) q : ℕ) : ℝ) * p ^ r) *
      (1 - p) * R.b i j) =
      fun r : ℕ ↦ ((Nat.choose (r + q) q : ℕ) : ℝ) * burstRate R (r + q) i j := by
    ext r; simp only [burstRate, p, pow_add]; ring
  have hval :
      p ^ q * (1 / (1 - p) ^ (q + 1)) * (1 - p) * R.b i j = (R.v / R.u) ^ q * R.b i j := by
    rw [pow_succ, one_div, mul_inv, mul_assoc (p ^ q), mul_assoc ((1 - p) ^ q)⁻¹,
      inv_mul_cancel₀ (by rw [h1p]; exact div_ne_zero R.u_pos.ne' huv), mul_one,
      ← div_eq_mul_inv, ← div_pow, show p / (1 - p) = R.v / R.u by
        rw [h1p]; simp only [p, div_div_div_cancel_right₀ huv]]
  rwa [hcongr, hval] at h

/-- Summing `b_{i,j}^{[r]}` over all burst sizes `r ≥ 0` recovers `b_{i,j}`. -/
theorem hasSum_burstRate_zero (R : GeneExpressionRates S) (i j : S) :
    HasSum (fun r : ℕ ↦ burstRate R r i j) (R.b i j) := by
  simpa using hasSum_choose_burstRate R 0 i j

/-- First factorial burst rate sum `∑_{r=1}^∞ r b_{i,j}^{[r]} = (v / u) b_{i,j}`. -/
theorem hasSum_burstRate_one (R : GeneExpressionRates S) (i j : S) :
    HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * burstRate R (r + 1) i j)
      ((R.v / R.u) * R.b i j) := by
  simpa [Nat.choose_one_right] using hasSum_choose_burstRate R 1 i j

/-- Second binomial burst rate sum `∑_{r=2}^∞ \binom{r}{2} b_{i,j}^{[r]} = (v / u)^2 b_{i,j}`. -/
theorem hasSum_burstRate_two (R : GeneExpressionRates S) (i j : S) :
    HasSum (fun r : ℕ ↦ ((Nat.choose (r + 2) 2 : ℕ) : ℝ) * burstRate R (r + 2) i j)
      ((R.v / R.u) ^ 2 * R.b i j) :=
  hasSum_choose_burstRate R 2 i j

private lemma hasSum_burstRateMatrix_choose (R : GeneExpressionRates S) (q : ℕ) :
    HasSum (fun r : ℕ ↦ (Nat.choose (r + q) q : ℝ) • burstRateMatrix R (r + q))
      ((R.v / R.u) ^ q • R.D₁) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul, burstRateMatrix_apply,
      GeneExpressionRates.D₁_apply] using hasSum_choose_burstRate R q i j

/-- Summing the burst rate matrices `burstRateMatrix R r` over all `r ≥ 0` recovers `R.D₁`. -/
theorem hasSum_burstRateMatrix (R : GeneExpressionRates S) :
    HasSum (fun r : ℕ ↦ burstRateMatrix R r) R.D₁ :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ hasSum_burstRate_zero R i j

/-- First factorial sum of burst rate matrices: `∑'_{r} r • D₁^{[r]} = (v / u) • D₁`. -/
theorem hasSum_burstRateMatrix_one (R : GeneExpressionRates S) :
    HasSum (fun r : ℕ ↦ (r : ℝ) • burstRateMatrix R r) ((R.v / R.u) • R.D₁) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := hasSum_burstRateMatrix_choose R 1
  simp only [Nat.choose_one_right, pow_one] at h
  simpa using h

/-- Second binomial sum of burst rate matrices:
`∑'_{r} \binom{r}{2} • D₁^{[r]} = (v / u)^2 • D₁`. -/
theorem hasSum_burstRateMatrix_two (R : GeneExpressionRates S) :
    HasSum (fun r : ℕ ↦ (Nat.choose r 2 : ℝ) • burstRateMatrix R r) ((R.v / R.u) ^ 2 • R.D₁) := by
  rw [← hasSum_nat_add_iff' 2]
  simpa [Finset.sum_range_succ] using hasSum_burstRateMatrix_choose R 2

/-- The `q`-th matrix-valued binomial moment `∑'_n \binom{n}{q} Q(n)` of a 1D protein matrix
PMF `Q : ℕ → Matrix S S ℝ`. -/
noncomputable def burstBinomialMoment (Q : ℕ → Matrix S S ℝ) (q : ℕ) : Matrix S S ℝ :=
  ∑' n : ℕ, (Nat.choose n q : ℝ) • Q n

/-- Unfolding lemma for `burstBinomialMoment`. -/
theorem burstBinomialMoment_def (Q : ℕ → Matrix S S ℝ) (q : ℕ) :
    burstBinomialMoment Q q = ∑' n : ℕ, (Nat.choose n q : ℝ) • Q n := rfl

/-- The `0`-th burst matrix binomial moment equals `∑' n, Q n`. -/
theorem burstBinomialMoment_zero (Q : ℕ → Matrix S S ℝ) :
    burstBinomialMoment Q 0 = ∑' n : ℕ, Q n := by simp [burstBinomialMoment]

section BurstApproximationBounds

variable [Fintype S] [DecidableEq S]

/-- Adding `R.D₀` to the total burst rate matrix sum `∑' r, D₁^{[r]}` recovers `R.D`. -/
theorem D₀_add_tsum_burstRateMatrix_eq (R : GeneExpressionRates S) :
    R.D₀ + ∑' r : ℕ, burstRateMatrix R r = R.D := by
  rw [(hasSum_burstRateMatrix R).tsum_eq]; rfl

/-- Right-hand side of the steady-state matrix Chemical Master Equation for the burst
approximation reaction system `\eqref{Reaction2}` at protein copy number `n`. -/
noncomputable def GeneExpressionRates.burstCmeRhs (R : GeneExpressionRates S)
    (Q : ℕ → Matrix S S ℝ) (n : ℕ) : Matrix S S ℝ :=
  Q n * (R.D₀ + burstRateMatrix R 0) +
    (∑ r ∈ Finset.range n, Q (n - (r + 1)) * burstRateMatrix R (r + 1)) +
    (((n + 1 : ℕ) : ℝ) * R.δ) • Q (n + 1) - ((n : ℝ) * R.δ) • Q n

/-- Unfolding lemma for `GeneExpressionRates.burstCmeRhs`. -/
theorem GeneExpressionRates.burstCmeRhs_def (R : GeneExpressionRates S)
    (Q : ℕ → Matrix S S ℝ) (n : ℕ) :
    R.burstCmeRhs Q n =
      Q n * (R.D₀ + burstRateMatrix R 0) +
        (∑ r ∈ Finset.range n, Q (n - (r + 1)) * burstRateMatrix R (r + 1)) +
        (((n + 1 : ℕ) : ℝ) * R.δ) • Q (n + 1) - ((n : ℝ) * R.δ) • Q n := rfl

/-- First-order matrix binomial moment under the burst approximation:
`𝓑̃₁ = (v / u) D₁ (δ I - D)⁻¹` (Section 4). -/
noncomputable def burstMatrixBinomialMoment₁ (R : GeneExpressionRates S) : Matrix S S ℝ :=
  (R.v / R.u) • (R.D₁ * (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹)

/-- Second-order matrix binomial moment under the burst approximation:
`𝓑̃₂ = (v / u)² D₁ (2δ I - D)⁻¹ + (v / u)² D₁ (δ I - D)⁻¹ D₁ (2δ I - D)⁻¹` (Section 4). -/
noncomputable def burstMatrixBinomialMoment₂ (R : GeneExpressionRates S) : Matrix S S ℝ :=
  (R.v ^ 2 / R.u ^ 2) •
    (R.D₁ * ((2 * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹ +
      R.D₁ * (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁ *
        ((2 * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹)

/-- `burstMatrixBinomialMoment₁` solves the first-order burst steady-state equation
`𝓑̃₁ (D - δ I) + (v / u) D₁ = 0`. -/
theorem burstMatrixBinomialMoment₁_eq_rec (R : GeneExpressionRates S) :
    burstMatrixBinomialMoment₁ R * (R.D - R.δ • (1 : Matrix S S ℝ)) +
      (R.v / R.u) • R.D₁ = 0 := by
  set M := R.δ • (1 : Matrix S S ℝ) - R.D
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub_generator R R.δ_pos)
  rw [burstMatrixBinomialMoment₁, show R.D - R.δ • (1 : Matrix S S ℝ) = -M by simp [M],
    smul_mul_assoc, Matrix.mul_neg, Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet,
    Matrix.mul_one, ← smul_add, neg_add_cancel, smul_zero]

/-- `burstMatrixBinomialMoment₂` solves the second-order burst steady-state equation
`𝓑̃₂ (D - 2δ I) + (v / u) 𝓑̃₁ D₁ + (v / u)² D₁ = 0`. -/
theorem burstMatrixBinomialMoment₂_eq_rec (R : GeneExpressionRates S) :
    burstMatrixBinomialMoment₂ R * (R.D - (2 * R.δ) • (1 : Matrix S S ℝ)) +
      (R.v / R.u) • (burstMatrixBinomialMoment₁ R * R.D₁) +
      (R.v / R.u) ^ 2 • R.D₁ = 0 := by
  set M2 := (2 * R.δ) • (1 : Matrix S S ℝ) - R.D
  have hdet : IsUnit M2.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_smul_one_sub_generator R (by linarith [R.δ_pos]))
  rw [burstMatrixBinomialMoment₂, burstMatrixBinomialMoment₁,
    show R.D - (2 * R.δ) • (1 : Matrix S S ℝ) = -M2 by simp [M2], div_pow R.v R.u 2,
    smul_mul_assoc, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul M2 hdet, Matrix.mul_one, smul_mul_assoc, smul_smul,
    show (R.v / R.u) * (R.v / R.u) = R.v ^ 2 / R.u ^ 2 by ring, ← smul_add, ← smul_add,
    show -(R.D₁ + R.D₁ * (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) +
      R.D₁ * (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁ + R.D₁ = 0 by abel, smul_zero]

private lemma eq_of_mul_sub_neg_eq {γ : ℝ} (hγ : 0 < γ) (R : GeneExpressionRates S)
    {A B Y : Matrix S S ℝ} (hA : A * (R.D - γ • (1 : Matrix S S ℝ)) + Y = 0)
    (hB : B * (R.D - γ • (1 : Matrix S S ℝ)) + Y = 0) : A = B := by
  set M := γ • (1 : Matrix S S ℝ) - R.D
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub_generator R hγ)
  rw [show R.D - γ • (1 : Matrix S S ℝ) = -M by simp [M]] at hA hB
  have hmul : (A - B) * M = 0 := by
    rw [← neg_eq_zero, ← Matrix.mul_neg, Matrix.sub_mul]
    exact sub_eq_zero.mpr (by rw [eq_neg_of_add_eq_zero_left hA, eq_neg_of_add_eq_zero_left hB])
  rw [← sub_add_cancel A B, ← Matrix.mul_one (A - B), ← Matrix.mul_nonsing_inv M hdet,
    ← Matrix.mul_assoc, hmul, Matrix.zero_mul, zero_add]

/-- Uniqueness of `burstMatrixBinomialMoment₁` from the first-order steady-state burst equation. -/
theorem burstMatrixBinomialMoment₁_unique (R : GeneExpressionRates S) {B₁ : Matrix S S ℝ}
    (hB₁ : B₁ * (R.D - R.δ • (1 : Matrix S S ℝ)) + (R.v / R.u) • R.D₁ = 0) :
    B₁ = burstMatrixBinomialMoment₁ R :=
  eq_of_mul_sub_neg_eq R.δ_pos R hB₁ (burstMatrixBinomialMoment₁_eq_rec R)

/-- Uniqueness of `burstMatrixBinomialMoment₂` from the steady-state burst hierarchy equations. -/
theorem burstMatrixBinomialMoment₂_unique (R : GeneExpressionRates S) {B₁ B₂ : Matrix S S ℝ}
    (hB₁ : B₁ * (R.D - R.δ • (1 : Matrix S S ℝ)) + (R.v / R.u) • R.D₁ = 0)
    (hB₂ : B₂ * (R.D - (2 * R.δ) • (1 : Matrix S S ℝ)) + (R.v / R.u) • (B₁ * R.D₁) +
      (R.v / R.u) ^ 2 • R.D₁ = 0) :
    B₂ = burstMatrixBinomialMoment₂ R := by
  rw [burstMatrixBinomialMoment₁_unique R hB₁, add_assoc] at hB₂
  exact eq_of_mul_sub_neg_eq (by linarith [R.δ_pos]) R hB₂
    (by have h := burstMatrixBinomialMoment₂_eq_rec R; rwa [add_assoc] at h)

/-! ### Steady-state burst CME moment derivation -/

omit [Fintype S] [DecidableEq S] in
private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases n <;> [simp; (simp only [Nat.add_sub_cancel] at ih ⊢; rw [mul_add, ih]; ring)]

omit [Fintype S] [DecidableEq S] in
private lemma choose_le_add_one_sq (n q : ℕ) (hq : q ≤ 2) :
    (Nat.choose n q : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
  exact_mod_cast show Nat.choose n q ≤ (n + 1) ^ 2 by
    interval_cases q
    · simpa using Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    · rw [Nat.choose_one_right]; nlinarith
    · exact Nat.le_of_mul_le_mul_left (by
        rw [two_mul_choose_two]; nlinarith [Nat.mul_le_mul_left n (Nat.sub_le n 1)] :
        2 * Nat.choose n 2 ≤ 2 * (n + 1) ^ 2) (by norm_num)

private lemma summable_choose_norm_of_sq {f : ℕ → Matrix S S ℝ}
    (hf : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖f n‖) {q : ℕ} (hq : q ≤ 2) :
    Summable fun n : ℕ ↦ ‖(Nat.choose n q : ℝ) • f n‖ :=
  Summable.of_norm_bounded hf fun n ↦ by
    rw [norm_norm, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (choose_le_add_one_sq n q hq) (norm_nonneg _)

private lemma summable_norm_burstRateMatrix_choose (R : GeneExpressionRates S) {q : ℕ}
    (hq : q ≤ 2) : Summable fun r : ℕ ↦ ‖(Nat.choose r q : ℝ) • burstRateMatrix R r‖ := by
  set p := R.v / (R.u + R.v)
  have hpoly (r : ℕ) : ((r : ℝ) + 1) ^ 2 ≤ 2 * ((Nat.choose (r + 2) 2 : ℕ) : ℝ) := by
    exact_mod_cast show (r + 1) ^ 2 ≤ 2 * Nat.choose (r + 2) 2 by
      rw [two_mul_choose_two, show r + 2 - 1 = r + 1 by omega]; nlinarith
  have hnorm (r : ℕ) : ‖burstRateMatrix R r‖ = p ^ r * (1 - p) * ‖R.D₁‖ := by
    rw [burstRateMatrix_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (burstProb_nonneg R) r) (sub_nonneg.mpr (burstProb_lt_one R).le))]
  refine summable_choose_norm_of_sq (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun r ↦ (mul_le_mul (hpoly r) (hnorm r).le (norm_nonneg _) (by positivity)).trans_eq
      (by ring))
    ((hasSum_choose_mul_geometric_of_norm_lt_one 2
      (burstProb_norm_lt_one R)).summable.mul_left (2 * (1 - p) * ‖R.D₁‖))) hq

private lemma summable_matrix_of_norm {ι : Type*} {f : ι → Matrix S S ℝ}
    (hf : Summable fun x : ι ↦ ‖f x‖) : Summable f :=
  Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦
    (Summable.of_norm_bounded hf fun x ↦ by
      simpa only [norm_norm] using Matrix.norm_apply_le_linfty_opNorm (f x) a b).of_norm

private lemma summable_mul_of_norm {f g : ℕ → Matrix S S ℝ}
    (hf : Summable fun k : ℕ ↦ ‖f k‖) (hg : Summable fun r : ℕ ↦ ‖g r‖) :
    Summable fun x : ℕ × ℕ ↦ f x.1 * g x.2 :=
  summable_matrix_of_norm (Summable.of_norm_bounded
    (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) fun x ↦ by
      simpa only [norm_norm] using norm_mul_le (f x.1) (g x.2))

omit [DecidableEq S] in
private lemma sum_range_mul_rev (f g : ℕ → Matrix S S ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
      ∑ r ∈ Finset.range (n + 1), f (n - r) * g r :=
  (Finset.sum_range_reflect (fun k ↦ f k * g (n - k)) (n + 1)).symm.trans <|
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

private lemma tsum_mul_tsum_eq_tsum_sum_range_rev {f g : ℕ → Matrix S S ℝ}
    (hf : Summable fun k : ℕ ↦ ‖f k‖) (hg : Summable fun r : ℕ ↦ ‖g r‖) :
    (∑' k : ℕ, f k) * (∑' r : ℕ, g r) =
      ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), f (n - r) * g r :=
  ((summable_matrix_of_norm hf).tsum_mul_tsum_eq_tsum_sum_range (summable_matrix_of_norm hg)
    (summable_mul_of_norm hf hg)).trans (tsum_congr (sum_range_mul_rev f g))

private lemma summable_range_conv_of_norm {f g : ℕ → Matrix S S ℝ}
    (hf : Summable fun k : ℕ ↦ ‖f k‖) (hg : Summable fun r : ℕ ↦ ‖g r‖) :
    Summable fun n : ℕ ↦ ∑ r ∈ Finset.range (n + 1), f (n - r) * g r :=
  (summable_sum_mul_range_of_summable_mul (f := f) (g := g)
    (summable_mul_of_norm hf hg)).congr (sum_range_mul_rev f g)

omit [Fintype S] [DecidableEq S] in
private lemma not_summable_tail_inv (M : ℕ) : ¬ Summable fun n : ℕ ↦ ((n + M : ℕ) : ℝ)⁻¹ := by
  intro hsum
  have hT := ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).mpr
    ((summable_nat_add_iff M (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).mp hsum)).hasSum.tendsto_sum_nat
  have hdiff := (hT.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
    Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop)).sub hT
  rw [sub_self] at hdiff
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiff (1 / 4) (by norm_num)
  have hhalf : (1 : ℝ) / 2 ≤ (∑ m ∈ Finset.range (2 * max N₀ 1), ((m + 1 : ℕ) : ℝ)⁻¹) -
      (∑ m ∈ Finset.range (max N₀ 1), ((m + 1 : ℕ) : ℝ)⁻¹) := by
    set N := max N₀ 1
    have hNr : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    rw [show 2 * N = N + N by omega, Finset.sum_range_add, add_sub_cancel_left,
      show (1 : ℝ) / 2 = ∑ _j ∈ Finset.range N, ((2 * N : ℕ) : ℝ)⁻¹ by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
        field_simp [hNr]]
    exact Finset.sum_le_sum fun j hj ↦ (inv_le_inv₀ (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
        (by exact_mod_cast show N + j + 1 ≤ 2 * N by have := Finset.mem_range.mp hj; omega)
  have hlt := hN₀ (max N₀ 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_lt, Function.comp_apply] at hlt; linarith [hhalf, hlt.2]

omit [Fintype S] [DecidableEq S] in
private lemma sum_range_burstBoundary (R : GeneExpressionRates S) (Q : ℕ → Matrix S S ℝ)
    {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∑ n ∈ Finset.range N, (Nat.choose n q : ℝ) •
        ((((n + 1 : ℕ) : ℝ) * R.δ) • Q (n + 1) - ((n : ℝ) * R.δ) • Q n) =
      ((Nat.choose N q : ℝ) * (N : ℝ) * R.δ) • Q N -
        ((q : ℝ) * R.δ) • ∑ m ∈ Finset.range (N + 1), (Nat.choose m q : ℝ) • Q m := by
  have hpoint (n : ℕ) : (Nat.choose n q : ℝ) •
      ((((n + 1 : ℕ) : ℝ) * R.δ) • Q (n + 1) - ((n : ℝ) * R.δ) • Q n) =
      (((Nat.choose (n + 1) q : ℝ) * ((n + 1 : ℕ) : ℝ) * R.δ) • Q (n + 1) -
        ((Nat.choose n q : ℝ) * (n : ℝ) * R.δ) • Q n) -
      ((q : ℝ) * R.δ) • ((Nat.choose (n + 1) q : ℝ) • Q (n + 1)) := by
    have h2 := Nat.add_one_mul_choose_eq n (q - 1); rw [Nat.sub_add_cancel hq] at h2
    have hreal : (Nat.choose n q : ℝ) * ((n + 1 : ℕ) : ℝ) + (Nat.choose (n + 1) q : ℝ) *
        (q : ℝ) = (Nat.choose (n + 1) q : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← h2, Nat.choose_succ_left n q hq]; ring :
        Nat.choose n q * (n + 1) + Nat.choose (n + 1) q * q = Nat.choose (n + 1) q * (n + 1))
    rw [smul_sub, smul_smul, smul_smul, smul_smul, show (Nat.choose n q : ℝ) *
      (((n + 1 : ℕ) : ℝ) * R.δ) = (Nat.choose (n + 1) q : ℝ) * ((n + 1 : ℕ) : ℝ) * R.δ -
      ((q : ℝ) * R.δ) * (Nat.choose (n + 1) q : ℝ) by linarith [congrArg (· * R.δ) hreal],
      sub_smul, mul_assoc ((Nat.choose n q : ℝ))]; abel
  rw [Finset.sum_congr rfl fun n _ ↦ hpoint n, Finset.sum_sub_distrib,
    show ∑ n ∈ Finset.range N, (((Nat.choose (n + 1) q : ℝ) * ((n + 1 : ℕ) : ℝ) * R.δ) •
      Q (n + 1) - ((Nat.choose n q : ℝ) * (n : ℝ) * R.δ) • Q n) =
      ((Nat.choose N q : ℝ) * (N : ℝ) * R.δ) • Q N from by
      simpa using Finset.sum_range_sub (fun n ↦ ((Nat.choose n q : ℝ) * (n : ℝ) * R.δ) • Q n) N,
    ← Finset.smul_sum, Finset.sum_range_succ', Nat.choose_eq_zero_of_lt hq,
    Nat.cast_zero, zero_smul, add_zero]

private lemma burstCmeRhs_moment_step (R : GeneExpressionRates S) (Q : ℕ → Matrix S S ℝ)
    (hQ_summ : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {Y : Matrix S S ℝ}
    (hconv_summ : Summable fun n : ℕ ↦
      (Nat.choose n q : ℝ) • ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r)
    (hconv_eq : (∑' n : ℕ, (Nat.choose n q : ℝ) •
      ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) =
      burstBinomialMoment Q q * R.D₁ + Y)
    (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0) :
    burstBinomialMoment Q q * (R.D - ((q : ℝ) * R.δ) • (1 : Matrix S S ℝ)) + Y = 0 := by
  have hδ := R.δ_pos
  have hQ_choose := summable_matrix_of_norm (summable_choose_norm_of_sq hQ_summ hq2)
  have hD0_summ : Summable fun n : ℕ ↦ (Nat.choose n q : ℝ) • (Q n * R.D₀) :=
    (hQ_choose.mul_right R.D₀).congr fun n ↦ smul_mul_assoc _ _ _
  have hsumm_src := (hD0_summ.add hconv_summ).congr fun n ↦ (smul_add _ _ _).symm
  let S_src := ∑' n : ℕ, (Nat.choose n q : ℝ) •
    (Q n * R.D₀ + ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r)
  have hsplit (n : ℕ) : R.burstCmeRhs Q n =
      (Q n * R.D₀ + ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) +
        ((((n + 1 : ℕ) : ℝ) * R.δ) • Q (n + 1) - ((n : ℝ) * R.δ) • Q n) := by
    rw [GeneExpressionRates.burstCmeRhs_def, Finset.sum_range_succ', Nat.sub_zero, Matrix.mul_add]
    abel
  have hbound_eq (N : ℕ) : ((Nat.choose N q : ℝ) * (N : ℝ) * R.δ) • Q N =
      ((q : ℝ) * R.δ) • ∑ m ∈ Finset.range (N + 1), (Nat.choose m q : ℝ) • Q m -
      ∑ n ∈ Finset.range N, (Nat.choose n q : ℝ) •
        (Q n * R.D₀ + ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) := by
    have h0 : ∑ n ∈ Finset.range N, (Nat.choose n q : ℝ) • R.burstCmeRhs Q n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hcme n, smul_zero]
    rw [Finset.sum_congr rfl (fun n _ ↦ by rw [hsplit n, smul_add]),
      Finset.sum_add_distrib, sum_range_burstBoundary R Q hq1 N] at h0
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  have hlim_bdy : Tendsto (fun N : ℕ ↦ ((Nat.choose N q : ℝ) * (N : ℝ) * R.δ) • Q N)
      atTop (𝓝 (((q : ℝ) * R.δ) • burstBinomialMoment Q q - S_src)) := by
    rw [burstBinomialMoment_def]
    exact (((hQ_choose.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_smul
      ((q : ℝ) * R.δ)).sub hsumm_src.hasSum.tendsto_sum_nat).congr fun N ↦ (hbound_eq N).symm
  set L : Matrix S S ℝ := ((q : ℝ) * R.δ) • burstBinomialMoment Q q - S_src
  have hL0 : L = 0 := by
    by_contra hL
    have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_bdy.norm (‖L‖ / 2) (half_pos hLpos)
    let M : ℕ := max N₀ 1
    have hle_tail (k : ℕ) : (‖L‖ / (2 * R.δ)) * ((k + M : ℕ) : ℝ)⁻¹ ≤
        (((k + M : ℕ) : ℝ) + 1) ^ 2 * ‖Q (k + M)‖ := by
      set N : ℕ := k + M
      have h1 : ‖L‖ / 2 ≤ ((Nat.choose N q : ℝ) * (N : ℝ) * R.δ) * ‖Q N‖ := by
        have h : ‖L‖ / 2 ≤ ‖((Nat.choose N q : ℝ) * (N : ℝ) * R.δ) • Q N‖ := by
          linarith [(abs_lt.mp (Real.dist_eq _ _ ▸
            hN₀ N (le_trans (le_max_left _ _) (Nat.le_add_left _ _)))).1]
        rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      have hNRδ : 0 < (N : ℝ) * R.δ := mul_pos (Nat.cast_pos.mpr
        (le_trans (le_max_right _ _) (Nat.le_add_left _ _))) hδ
      have hmul := mul_le_mul_of_nonneg_left (h1.trans <| show ((Nat.choose N q : ℝ) * (N : ℝ) *
          R.δ) * ‖Q N‖ ≤ ((N : ℝ) * R.δ) * (((N : ℝ) + 1) ^ 2 * ‖Q N‖) by
        nlinarith [mul_le_mul_of_nonneg_right (choose_le_add_one_sq N q hq2)
          (mul_nonneg (Nat.cast_nonneg N) hδ.le), norm_nonneg (Q N)]) (inv_nonneg.mpr hNRδ.le)
      rw [inv_mul_cancel_left₀ hNRδ.ne'] at hmul
      exact le_trans (le_of_eq (by rw [mul_inv]; ring)) hmul
    exact not_summable_tail_inv M <|
      ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_tail
        ((summable_nat_add_iff M).mpr hQ_summ)).mul_left (‖L‖ / (2 * R.δ))⁻¹).congr
        fun k ↦ inv_mul_cancel_left₀ (div_pos hLpos (mul_pos two_pos hδ)).ne' _
  have hS_src : S_src = burstBinomialMoment Q q * R.D + Y := by
    have hD0 : (∑' n : ℕ, (Nat.choose n q : ℝ) • (Q n * R.D₀)) =
      burstBinomialMoment Q q * R.D₀ := by
      rw [burstBinomialMoment_def]
      exact (tsum_congr fun n ↦ (smul_mul_assoc _ _ _).symm).trans (hQ_choose.tsum_mul_right R.D₀)
    rw [show S_src = (∑' n : ℕ, (Nat.choose n q : ℝ) • (Q n * R.D₀)) +
          ∑' n : ℕ, (Nat.choose n q : ℝ) •
            ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r from
          (tsum_congr fun n ↦ smul_add _ _ _).trans (hD0_summ.tsum_add hconv_summ),
      hD0, hconv_eq, ← D₀_add_tsum_burstRateMatrix_eq R,
      (hasSum_burstRateMatrix R).tsum_eq, Matrix.mul_add]; abel
  rw [← show S_src - ((q : ℝ) * R.δ) • burstBinomialMoment Q q = 0 by
      rw [show S_src - ((q : ℝ) * R.δ) • burstBinomialMoment Q q = -L by simp [L], hL0, neg_zero],
    hS_src, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel

omit [Fintype S] [DecidableEq S] in
private lemma choose_add_two_eq (m r : ℕ) :
    Nat.choose (m + r) 2 = Nat.choose m 2 + Nat.choose m 1 * r + Nat.choose r 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : Nat.choose (m + r + 1) 2 = (m + r) + Nat.choose (m + r) 2 := by
      simpa using Nat.choose_succ_succ (m + r) 1
    have h2 : Nat.choose (r + 1) 2 = r + Nat.choose r 2 := by
      simpa using Nat.choose_succ_succ r 1
    rw [← add_assoc, h1, ih, h2, Nat.choose_one_right]; ring

private lemma conv_choose_burst (R : GeneExpressionRates S) (Q : ℕ → Matrix S S ℝ)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) (i j : ℕ) (hi : i ≤ 2)
    (hj : j ≤ 2) :
    Summable (fun n ↦ ∑ r ∈ Finset.range (n + 1),
      ((Nat.choose (n - r) i : ℝ) • Q (n - r)) * ((Nat.choose r j : ℝ) • burstRateMatrix R r)) ∧
      (∑' n, ∑ r ∈ Finset.range (n + 1),
        ((Nat.choose (n - r) i : ℝ) • Q (n - r)) * ((Nat.choose r j : ℝ) • burstRateMatrix R r)) =
      burstBinomialMoment Q i * ∑' r : ℕ, (Nat.choose r j : ℝ) • burstRateMatrix R r := by
  let f : ℕ → Matrix S S ℝ := fun k ↦ (Nat.choose k i : ℝ) • Q k
  let g : ℕ → Matrix S S ℝ := fun r ↦ (Nat.choose r j : ℝ) • burstRateMatrix R r
  have hf : Summable fun k ↦ ‖f k‖ := summable_choose_norm_of_sq hsumm hi
  have hg : Summable fun r ↦ ‖g r‖ := summable_norm_burstRateMatrix_choose R hj
  have h1 := summable_range_conv_of_norm hf hg
  have h2 := (tsum_mul_tsum_eq_tsum_sum_range_rev hf hg).symm
  dsimp only [f, g] at h1 h2
  rw [burstBinomialMoment_def]
  exact ⟨h1, h2⟩

/-- First-order steady-state burst equation derived directly from `R.burstCmeRhs Q n = 0` for any
second-moment-summable stationary matrix PMF `Q` (with zeroth moment `𝓑̃₀ = ∑' n, Q n`). -/
theorem burstBinomialMoment_one_eq_rec (R : GeneExpressionRates S)
    {Q : ℕ → Matrix S S ℝ} (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) :
    burstBinomialMoment Q 1 * (R.D - R.δ • (1 : Matrix S S ℝ)) +
      (R.v / R.u) • (burstBinomialMoment Q 0 * R.D₁) = 0 := by
  obtain ⟨hconv1, ht1⟩ := conv_choose_burst R Q hsumm 1 0 (by norm_num) (by norm_num)
  obtain ⟨hconv2, ht2⟩ := conv_choose_burst R Q hsumm 0 1 (by norm_num) (by norm_num)
  have hsplit (n : ℕ) : (Nat.choose n 1 : ℝ) •
      (∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) =
      (∑ r ∈ Finset.range (n + 1),
        ((Nat.choose (n - r) 1 : ℝ) • Q (n - r)) * ((Nat.choose r 0 : ℝ) • burstRateMatrix R r)) +
      (∑ r ∈ Finset.range (n + 1),
        ((Nat.choose (n - r) 0 : ℝ) • Q (n - r)) *
          ((Nat.choose r 1 : ℝ) • burstRateMatrix R r)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_smul]
    rw [show (n : ℝ) = ((n - r : ℕ) : ℝ) + (r : ℝ) from by
      exact_mod_cast (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).symm,
      add_smul, smul_mul_assoc, Matrix.mul_smul]
  have hconv_eq : (∑' n : ℕ, (Nat.choose n 1 : ℝ) •
      ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) =
      burstBinomialMoment Q 1 * R.D₁ + (R.v / R.u) • (burstBinomialMoment Q 0 * R.D₁) := by
    rw [tsum_congr hsplit, hconv1.tsum_add hconv2, ht1, ht2]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_smul]
    rw [(hasSum_burstRateMatrix R).tsum_eq, (hasSum_burstRateMatrix_one R).tsum_eq, Matrix.mul_smul]
  simpa only [Nat.cast_one, one_mul] using burstCmeRhs_moment_step R Q hsumm (by norm_num)
    (by norm_num) ((hconv1.add hconv2).congr fun n ↦ (hsplit n).symm) hconv_eq hcme

/-- First-order burst matrix binomial moment identity:
`burstBinomialMoment Q 1 = burstBinomialMoment Q 0 * 𝓑̃₁`. -/
theorem burstBinomialMoment_one_eq (R : GeneExpressionRates S)
    {Q : ℕ → Matrix S S ℝ} (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) :
    burstBinomialMoment Q 1 = burstBinomialMoment Q 0 * burstMatrixBinomialMoment₁ R := by
  have hright : (burstBinomialMoment Q 0 * burstMatrixBinomialMoment₁ R) *
      (R.D - R.δ • (1 : Matrix S S ℝ)) + (R.v / R.u) • (burstBinomialMoment Q 0 * R.D₁) = 0 := by
    have h := congrArg (burstBinomialMoment Q 0 * ·) (burstMatrixBinomialMoment₁_eq_rec R)
    simpa only [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_zero] using h
  exact eq_of_mul_sub_neg_eq R.δ_pos R (burstBinomialMoment_one_eq_rec R hcme hsumm) hright

/-- Second-order steady-state burst equation derived directly from `R.burstCmeRhs Q n = 0` for any
second-moment-summable stationary matrix PMF `Q` (with zeroth moment `𝓑̃₀ = ∑' n, Q n`). -/
theorem burstBinomialMoment_two_eq_rec (R : GeneExpressionRates S)
    {Q : ℕ → Matrix S S ℝ} (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) :
    burstBinomialMoment Q 2 * (R.D - (2 * R.δ) • (1 : Matrix S S ℝ)) +
      (R.v / R.u) • (burstBinomialMoment Q 1 * R.D₁) +
      (R.v / R.u) ^ 2 • (burstBinomialMoment Q 0 * R.D₁) = 0 := by
  obtain ⟨hconv1, ht1⟩ := conv_choose_burst R Q hsumm 2 0 (by norm_num) (by norm_num)
  obtain ⟨hconv2, ht2⟩ := conv_choose_burst R Q hsumm 1 1 (by norm_num) (by norm_num)
  obtain ⟨hconv3, ht3⟩ := conv_choose_burst R Q hsumm 0 2 (by norm_num) (by norm_num)
  have hsplit (n : ℕ) : (Nat.choose n 2 : ℝ) •
      (∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) =
      (∑ r ∈ Finset.range (n + 1),
        ((Nat.choose (n - r) 2 : ℝ) • Q (n - r)) * ((Nat.choose r 0 : ℝ) • burstRateMatrix R r)) +
      (∑ r ∈ Finset.range (n + 1),
        ((Nat.choose (n - r) 1 : ℝ) • Q (n - r)) * ((Nat.choose r 1 : ℝ) • burstRateMatrix R r)) +
      (∑ r ∈ Finset.range (n + 1), ((Nat.choose (n - r) 0 : ℝ) • Q (n - r)) *
        ((Nat.choose r 2 : ℝ) • burstRateMatrix R r)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_smul]
    rw [show (Nat.choose n 2 : ℝ) = (Nat.choose (n - r) 2 : ℝ) + ((n - r : ℕ) : ℝ) * (r : ℝ) +
        (Nat.choose r 2 : ℝ) from by
      exact_mod_cast (by
        have h := choose_add_two_eq (n - r) r
        rw [Nat.choose_one_right,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))] at h; exact h),
      add_smul, add_smul, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc,
      Matrix.mul_smul, smul_smul, mul_comm (r : ℝ)]
  have hconv_eq : (∑' n : ℕ, (Nat.choose n 2 : ℝ) •
      ∑ r ∈ Finset.range (n + 1), Q (n - r) * burstRateMatrix R r) =
      burstBinomialMoment Q 2 * R.D₁ +
        ((R.v / R.u) • (burstBinomialMoment Q 1 * R.D₁) +
          (R.v / R.u) ^ 2 • (burstBinomialMoment Q 0 * R.D₁)) := by
    rw [tsum_congr hsplit, (hconv1.add hconv2).tsum_add hconv3, hconv1.tsum_add hconv2,
      ht1, ht2, ht3]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_smul]
    rw [(hasSum_burstRateMatrix R).tsum_eq, (hasSum_burstRateMatrix_one R).tsum_eq,
      (hasSum_burstRateMatrix_two R).tsum_eq, Matrix.mul_smul, Matrix.mul_smul, add_assoc]
  have hrec := burstCmeRhs_moment_step R Q hsumm (by norm_num) le_rfl
    (((hconv1.add hconv2).add hconv3).congr fun n ↦ (hsplit n).symm) hconv_eq hcme
  rw [Nat.cast_ofNat, ← add_assoc] at hrec; exact hrec

/-- Second-order burst matrix binomial moment identity:
`burstBinomialMoment Q 2 = burstBinomialMoment Q 0 * 𝓑̃₂`. -/
theorem burstBinomialMoment_two_eq (R : GeneExpressionRates S)
    {Q : ℕ → Matrix S S ℝ} (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) :
    burstBinomialMoment Q 2 = burstBinomialMoment Q 0 * burstMatrixBinomialMoment₂ R := by
  have h1 := burstBinomialMoment_one_eq R hcme hsumm
  have h2 := burstBinomialMoment_two_eq_rec R hcme hsumm
  rw [h1, add_assoc] at h2
  have hright : (burstBinomialMoment Q 0 * burstMatrixBinomialMoment₂ R) *
      (R.D - (2 * R.δ) • (1 : Matrix S S ℝ)) +
      ((R.v / R.u) • ((burstBinomialMoment Q 0 * burstMatrixBinomialMoment₁ R) * R.D₁) +
        (R.v / R.u) ^ 2 • (burstBinomialMoment Q 0 * R.D₁)) = 0 := by
    have h := congrArg (burstBinomialMoment Q 0 * ·) (burstMatrixBinomialMoment₂_eq_rec R)
    simpa only [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_zero,
      add_assoc] using h
  exact eq_of_mul_sub_neg_eq (by linarith [R.δ_pos]) R h2 hright

/-- Coarse-grained first-order protein binomial moment `B̃₁` under the burst approximation
(Eq. `\eqref{LowBMburst}`). -/
noncomputable def burstCoarseBinomialMoment₁ (R : GeneExpressionRates S) (π : S → ℝ) : ℝ :=
  π ⬝ᵥ (burstMatrixBinomialMoment₁ R *ᵥ fun _ ↦ (1 : ℝ))

/-- Coarse-grained second-order protein binomial moment `B̃₂` under the burst approximation
(Eq. `\eqref{LowBMburst}`). -/
noncomputable def burstCoarseBinomialMoment₂ (R : GeneExpressionRates S) (π : S → ℝ) : ℝ :=
  π ⬝ᵥ (burstMatrixBinomialMoment₂ R *ᵥ fun _ ↦ (1 : ℝ))

/-- Coarse-grained first-order burst CME identity: for any stationary burst CME solution `Q` with
gene-state marginal `∑' n, Q n = stationaryProjMatrix π`,
`πᵀ (burstBinomialMoment Q 1) 1 = burstCoarseBinomialMoment₁ R π`. -/
theorem burstBinomialMoment_one_coarse_eq (R : GeneExpressionRates S)
    {Q : ℕ → Matrix S S ℝ} {π : S → ℝ} (hπ : IsStationaryDist R π)
    (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0)
    (hQ0 : ∑' n : ℕ, Q n = stationaryProjMatrix π)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) :
    π ⬝ᵥ (burstBinomialMoment Q 1 *ᵥ fun _ ↦ (1 : ℝ)) = burstCoarseBinomialMoment₁ R π := by
  rw [burstBinomialMoment_one_eq R hcme hsumm, burstBinomialMoment_zero, hQ0,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_stationaryProjMatrix π hπ.1.2]
  rfl

/-- Coarse-grained second-order burst CME identity: for any stationary burst CME solution `Q` with
gene-state marginal `∑' n, Q n = stationaryProjMatrix π`,
`πᵀ (burstBinomialMoment Q 2) 1 = burstCoarseBinomialMoment₂ R π`. -/
theorem burstBinomialMoment_two_coarse_eq (R : GeneExpressionRates S)
    {Q : ℕ → Matrix S S ℝ} {π : S → ℝ} (hπ : IsStationaryDist R π)
    (hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0)
    (hQ0 : ∑' n : ℕ, Q n = stationaryProjMatrix π)
    (hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) :
    π ⬝ᵥ (burstBinomialMoment Q 2 *ᵥ fun _ ↦ (1 : ℝ)) = burstCoarseBinomialMoment₂ R π := by
  rw [burstBinomialMoment_two_eq R hcme hsumm, burstBinomialMoment_zero, hQ0,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_stationaryProjMatrix π hπ.1.2]
  rfl

/-- Explicit closed-form formula `B̃₁ = (v / (u δ)) (πᵀ D₁ 1)` (Eq. `\eqref{LowBMburst}`). -/
theorem burstCoarseBinomialMoment₁_eq_explicit (R : GeneExpressionRates S) (π : S → ℝ) :
    burstCoarseBinomialMoment₁ R π =
      (R.v / (R.u * R.δ)) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) := by
  rw [burstCoarseBinomialMoment₁, burstMatrixBinomialMoment₁, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, inv_smul_one_sub_generator_mulVec_ones R R.δ_pos,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Explicit Closed-Form Burst Second Binomial Moment (Eq. `\eqref{LowBMburst}`)**:
`B̃₂ = v² / (2 u² δ) πᵀ D₁ 1 + v² / (2 u² δ) πᵀ D₁ (δ I - D)⁻¹ D₁ 1`. -/
theorem burstCoarseBinomialMoment₂_eq_explicit (R : GeneExpressionRates S) (π : S → ℝ) :
    burstCoarseBinomialMoment₂ R π =
      (R.v ^ 2 / (2 * R.u ^ 2 * R.δ)) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) +
      (R.v ^ 2 / (2 * R.u ^ 2 * R.δ)) *
        (π ⬝ᵥ ((R.D₁ * (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) := by
  rw [burstCoarseBinomialMoment₂, burstMatrixBinomialMoment₂, Matrix.smul_mulVec,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    inv_smul_one_sub_generator_mulVec_ones R (by linarith [R.δ_pos]), Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- **Exact First-Order Moment Preservation**: the burst approximation preserves the steady-state
mean protein copy number identically (`B̃₁ = B_{0,1}`). -/
theorem burstCoarseBinomialMoment₁_eq_full (R : GeneExpressionRates S) (π : S → ℝ) :
    burstCoarseBinomialMoment₁ R π = coarseBinomialMoment R π 0 1 := by
  rw [burstCoarseBinomialMoment₁_eq_explicit, coarseBinomialMoment_zero_one]

/-- **Variance Gap Identity (Figure 4)**: because `B̃₁ = B_{0,1}`, the difference between the
steady-state protein copy-number variances equals `2 (B_{0,2} - B̃₂)`. -/
theorem proteinVariance_sub_burst_eq_two_mul (R : GeneExpressionRates S) (π : S → ℝ) :
    (2 * coarseBinomialMoment R π 0 2 + coarseBinomialMoment R π 0 1 -
        coarseBinomialMoment R π 0 1 ^ 2) -
      (2 * burstCoarseBinomialMoment₂ R π + burstCoarseBinomialMoment₁ R π -
        burstCoarseBinomialMoment₁ R π ^ 2) =
      2 * (coarseBinomialMoment R π 0 2 - burstCoarseBinomialMoment₂ R π) := by
  rw [burstCoarseBinomialMoment₁_eq_full]; ring

/-- **Non-Vacuity Witness for Steady-State Burst CME Moment Identities**: a concrete 2-state
gene-switching model (`R.D ≠ 0`, `0 < R.v`) with uniform stationary distribution `π` and geometric
stationary matrix PMF `Q(n) = (1 / 2)^(n + 1) • stationaryProjMatrix π` satisfying
`R.burstCmeRhs Q n = 0`, `∑' n, Q n = stationaryProjMatrix π`, finite second moment, and both
coarse-grained burst moment identities. -/
theorem burstCme_stationary_witness :
    ∃ (R : GeneExpressionRates (Fin 2)) (π : Fin 2 → ℝ) (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      R.D ≠ 0 ∧ 0 < R.v ∧ IsStationaryDist R π ∧
        (∀ n : ℕ, R.burstCmeRhs Q n = 0) ∧
        (∑' n : ℕ, Q n = stationaryProjMatrix π) ∧
        (Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖) ∧
        π ⬝ᵥ (burstBinomialMoment Q 1 *ᵥ fun _ ↦ (1 : ℝ)) = burstCoarseBinomialMoment₁ R π ∧
        π ⬝ᵥ (burstBinomialMoment Q 2 *ᵥ fun _ ↦ (1 : ℝ)) = burstCoarseBinomialMoment₂ R π := by
  let R : GeneExpressionRates (Fin 2) :=
    ⟨fun i j ↦ if i ≠ j then 1 else 0, fun i j ↦ if i = j then 1 else 0, 1, 1, 1,
      fun i ↦ by fin_cases i <;> rfl, fun i j hij ↦ by simp [hij],
      fun i j ↦ by split_ifs <;> norm_num, by norm_num, by norm_num, by norm_num⟩
  let π : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := stationaryProjMatrix π
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ ((1 : ℝ) / 2) ^ (n + 1) • P₀
  have hD_ne : R.D ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [R, GeneExpressionRates.D_apply, GeneExpressionRates.D₀_apply_ne,
      GeneExpressionRates.D₁_apply] at h01
  have hπ : IsStationaryDist R π := by
    refine ⟨⟨fun _ ↦ by norm_num [π], by simp [π]⟩, ?_⟩
    ext j; fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, π, R, Fin.sum_univ_two, GeneExpressionRates.D_apply,
        GeneExpressionRates.D₀_apply_self, GeneExpressionRates.D₀_apply_ne,
        GeneExpressionRates.D₁_apply]
  have hD1_eq : R.D₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, GeneExpressionRates.D₁_apply]
  have hP₀D : P₀ * R.D = 0 := stationaryProjMatrix_mul_generator_eq_zero R hπ.2
  have hbr (r : ℕ) :
      burstRateMatrix R r = ((1 : ℝ) / 2) ^ (r + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [burstRateMatrix_eq_smul, hD1_eq]; congr 1; simp only [R]; norm_num; ring
  have hP₀_D0_b0 : P₀ * (R.D₀ + burstRateMatrix R 0) = (-((1 : ℝ) / 2)) • P₀ := by
    have hD0 : R.D₀ = R.D - (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← hD1_eq]; exact eq_sub_of_add_eq rfl
    rw [hD0, hbr 0, pow_one, Matrix.mul_add, Matrix.mul_sub, hP₀D, zero_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcme : ∀ n : ℕ, R.burstCmeRhs Q n = 0 := by
    intro n
    rw [GeneExpressionRates.burstCmeRhs_def]
    have hsum : ∑ r ∈ Finset.range n, Q (n - (r + 1)) * burstRateMatrix R (r + 1) =
        ((n : ℝ) * ((1 : ℝ) / 2) ^ (n + 2)) • P₀ := by
      have hterm : ∀ r ∈ Finset.range n,
          Q (n - (r + 1)) * burstRateMatrix R (r + 1) = (((1 : ℝ) / 2) ^ (n + 2)) • P₀ := by
        intro r hr
        have hlt : r + 1 ≤ n := Finset.mem_range.mp hr
        simp only [Q, hbr, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← pow_add]
        rw [show r + 1 + 1 + (n - (r + 1) + 1) = n + 2 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hδ : R.δ = 1 := rfl
    rw [hsum, hδ]
    simp only [Q, Matrix.smul_mul, hP₀_D0_b0, smul_smul]
    rw [← add_smul, ← add_smul, ← sub_smul]
    have hcoeff : ((1 : ℝ) / 2) ^ (n + 1) * -((1 : ℝ) / 2) + (n : ℝ) * ((1 : ℝ) / 2) ^ (n + 2) +
        (((n + 1 : ℕ) : ℝ) * 1) * ((1 : ℝ) / 2) ^ (n + 1 + 1) -
        ((n : ℝ) * 1) * ((1 : ℝ) / 2) ^ (n + 1) = 0 := by
      push_cast; rw [pow_succ ((1 : ℝ) / 2) (n + 1)]; ring
    rw [hcoeff, zero_smul]
  have hhalf_lt : ‖((1 : ℝ) / 2)‖ < 1 := by norm_num
  have hQ0 : ∑' n : ℕ, Q n = P₀ := by
    have hgeo : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) 1 := by
      have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).mul_left
        ((1 : ℝ) / 2)
      have hcongr : (fun n : ℕ ↦ (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ n) =
          fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1) := funext fun n ↦ by rw [pow_succ']
      rw [hcongr] at h; norm_num at h; exact h
    have hmat : HasSum Q P₀ := by
      simpa only [Q, one_smul] using hgeo.smul_const P₀
    exact hmat.tsum_eq
  have hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖Q n‖ := by
    have hpoly (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 2 * ((Nat.choose (n + 2) 2 : ℕ) : ℝ) := by
      exact_mod_cast show (n + 1) ^ 2 ≤ 2 * Nat.choose (n + 2) 2 by
        rw [two_mul_choose_two, show n + 2 - 1 = n + 1 by omega]; nlinarith
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hhalf_lt).summable.mul_left ‖P₀‖)
    rw [show ‖Q n‖ = ((1 : ℝ) / 2) ^ (n + 1) * ‖P₀‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
    rw [pow_succ' ((1 : ℝ) / 2) n]
    calc ((n : ℝ) + 1) ^ 2 * ((1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ n * ‖P₀‖)
        ≤ (2 * ((Nat.choose (n + 2) 2 : ℕ) : ℝ)) * ((1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ n * ‖P₀‖) :=
          mul_le_mul_of_nonneg_right (hpoly n) (by positivity)
      _ = ‖P₀‖ * (((Nat.choose (n + 2) 2 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ n) := by ring
  exact ⟨R, π, Q, hD_ne, by norm_num [R], hπ, hcme, hQ0, hsumm,
    burstBinomialMoment_one_coarse_eq R hπ hcme hQ0 hsumm,
    burstBinomialMoment_two_coarse_eq R hπ hcme hQ0 hsumm⟩

end BurstApproximationBounds

/-! ### Probabilistic expectation/variance bridge for `coarsePMF` -/

section CoarsePMFBridge

variable [Fintype S]

/-- Expected protein copy number `∑'_{m, n} n P(m, n)` of `coarsePMF P π`. -/
noncomputable def coarseProteinExpectation (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  ∑' k : ℕ × ℕ, (k.2 : ℝ) * coarsePMF P π k.1 k.2

/-- Unfolding lemma for `coarseProteinExpectation`. -/
theorem coarseProteinExpectation_def (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) :
    coarseProteinExpectation P π = ∑' k : ℕ × ℕ, (k.2 : ℝ) * coarsePMF P π k.1 k.2 := rfl

/-- Second raw protein moment `∑'_{m, n} n^2 P(m, n)` of `coarsePMF P π`. -/
noncomputable def coarseProteinSecondMoment (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  ∑' k : ℕ × ℕ, (k.2 : ℝ) ^ 2 * coarsePMF P π k.1 k.2

/-- Unfolding lemma for `coarseProteinSecondMoment`. -/
theorem coarseProteinSecondMoment_def (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) :
    coarseProteinSecondMoment P π = ∑' k : ℕ × ℕ, (k.2 : ℝ) ^ 2 * coarsePMF P π k.1 k.2 := rfl

/-- Protein copy-number variance `E[N^2] - (E[N])^2` of `coarsePMF P π`. -/
noncomputable def coarseProteinVariance (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  coarseProteinSecondMoment P π - coarseProteinExpectation P π ^ 2

/-- Unfolding lemma for `coarseProteinVariance`. -/
theorem coarseProteinVariance_def (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) :
    coarseProteinVariance P π = coarseProteinSecondMoment P π - coarseProteinExpectation P π ^ 2 :=
  rfl

private noncomputable def coarseEvalCLM (π : S → ℝ) : Matrix S S ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ π ⬝ᵥ (M *ᵥ fun _ ↦ (1 : ℝ))
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    (∑ i : S, |π i|) fun M ↦ by
      have hM (i : S) : |(M *ᵥ fun _ ↦ (1 : ℝ)) i| ≤ ‖M‖ :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (M *ᵥ fun _ ↦ (1 : ℝ)) i).trans <|
          (Matrix.linfty_opNorm_mulVec M _).trans <| (mul_le_mul_of_nonneg_left
            ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num)
            (norm_nonneg _)).trans_eq (mul_one _)
      refine (Real.norm_eq_abs _).le.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _))

private lemma summable_choose_protein {P : ℕ → ℕ → Matrix S S ℝ}
    (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.2 : ℝ) + 1) ^ 2 * ‖P k.1 k.2‖) {q : ℕ} (hq : q ≤ 2) :
    Summable fun k : ℕ × ℕ ↦ ((Nat.choose k.1 0 * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2 := by
  refine (Summable.of_norm_bounded hsumm fun k ↦ ?_).of_norm
  rw [norm_norm, norm_smul, Real.norm_eq_abs, Nat.abs_cast, Nat.choose_zero_right, one_mul]
  exact mul_le_mul_of_nonneg_right (choose_le_add_one_sq k.2 q hq) (norm_nonneg _)

private lemma coarseBinomialMomentOf_eq_eval (B : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) (p q : ℕ) :
    coarseBinomialMomentOf B π p q = coarseEvalCLM π (B p q) := rfl

private lemma coarseEvalCLM_choose (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) (k : ℕ × ℕ) (q : ℕ) :
    coarseEvalCLM π (((Nat.choose k.1 0 * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2) =
      (Nat.choose k.2 q : ℝ) * coarsePMF P π k.1 k.2 := by
  rw [(coarseEvalCLM π).map_smul, smul_eq_mul, Nat.choose_zero_right, one_mul]; rfl

private lemma coarseBinomialMomentOf_protein_eq (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ)
    (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.2 : ℝ) + 1) ^ 2 * ‖P k.1 k.2‖) {q : ℕ} (hq : q ≤ 2) :
    coarseBinomialMomentOf (binomialMoment P) π 0 q =
      ∑' k : ℕ × ℕ, (Nat.choose k.2 q : ℝ) * coarsePMF P π k.1 k.2 := by
  rw [coarseBinomialMomentOf_eq_eval, binomialMoment_def,
    (coarseEvalCLM π).map_tsum (summable_choose_protein hsumm hq)]
  exact tsum_congr fun k ↦ coarseEvalCLM_choose P π k q

private lemma summable_choose_coarse (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ)
    (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.2 : ℝ) + 1) ^ 2 * ‖P k.1 k.2‖) {q : ℕ} (hq : q ≤ 2) :
    Summable fun k : ℕ × ℕ ↦ (Nat.choose k.2 q : ℝ) * coarsePMF P π k.1 k.2 :=
  ((coarseEvalCLM π).summable (summable_choose_protein hsumm hq)).congr
    fun k ↦ coarseEvalCLM_choose P π k q

/-- **Protein Expectation Bridge**: `coarseProteinExpectation P π = B_{0,1}` under finite second
protein moment summability. -/
theorem coarseProteinExpectation_eq_coarseBinomialMomentOf (P : ℕ → ℕ → Matrix S S ℝ)
    (π : S → ℝ) (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.2 : ℝ) + 1) ^ 2 * ‖P k.1 k.2‖) :
    coarseProteinExpectation P π = coarseBinomialMomentOf (binomialMoment P) π 0 1 := by
  rw [coarseBinomialMomentOf_protein_eq P π hsumm (by norm_num), coarseProteinExpectation_def]
  exact tsum_congr fun k ↦ by simp

/-- **Protein Second Moment Bridge**: `coarseProteinSecondMoment P π = 2 B_{0,2} + B_{0,1}` under
finite second protein moment summability. -/
theorem coarseProteinSecondMoment_eq_coarseBinomialMomentOf (P : ℕ → ℕ → Matrix S S ℝ)
    (π : S → ℝ) (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.2 : ℝ) + 1) ^ 2 * ‖P k.1 k.2‖) :
    coarseProteinSecondMoment P π =
      2 * coarseBinomialMomentOf (binomialMoment P) π 0 2 +
        coarseBinomialMomentOf (binomialMoment P) π 0 1 := by
  rw [coarseBinomialMomentOf_protein_eq P π hsumm le_rfl,
    coarseBinomialMomentOf_protein_eq P π hsumm (by norm_num), ← tsum_mul_left,
    ← ((summable_choose_coarse P π hsumm le_rfl).mul_left 2).tsum_add
      (summable_choose_coarse P π hsumm (by norm_num)), coarseProteinSecondMoment_def]
  refine tsum_congr fun k ↦ ?_
  rw [show (k.2 : ℝ) ^ 2 = 2 * (Nat.choose k.2 2 : ℝ) + (Nat.choose k.2 1 : ℝ) by
    exact_mod_cast show k.2 ^ 2 = 2 * Nat.choose k.2 2 + Nat.choose k.2 1 by
      rw [Nat.choose_one_right, two_mul_choose_two]
      cases k.2 <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]]; ring

/-- **Protein Variance Bridge**: `coarseProteinVariance P π = 2 B_{0,2} + B_{0,1} - B_{0,1}²`
under finite second protein moment summability. -/
theorem coarseProteinVariance_eq_coarseBinomialMomentOf (P : ℕ → ℕ → Matrix S S ℝ)
    (π : S → ℝ) (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.2 : ℝ) + 1) ^ 2 * ‖P k.1 k.2‖) :
    coarseProteinVariance P π =
      2 * coarseBinomialMomentOf (binomialMoment P) π 0 2 +
        coarseBinomialMomentOf (binomialMoment P) π 0 1 -
        coarseBinomialMomentOf (binomialMoment P) π 0 1 ^ 2 := by
  rw [coarseProteinVariance_def, coarseProteinSecondMoment_eq_coarseBinomialMomentOf P π hsumm,
    coarseProteinExpectation_eq_coarseBinomialMomentOf P π hsumm]

end CoarsePMFBridge

end Papers.arxiv_2509_09122
