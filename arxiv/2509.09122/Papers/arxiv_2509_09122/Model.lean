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

public import Papers.arxiv_2509_09122.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Set.Image
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Generating Function Calculus and PDE Reduction for the Matrix CME

Formalization of Section 2.2 and Appendix A of Yuntao Lu and Yunxin Zhang,
*Approximation Error of the Burst Approximation for a Stochastic Gene Expression Model*
(`arXiv:2509.09122v3`), proved under standard Lean axioms:

1. **Bivariate shift lemmas and power-series uniqueness (`shiftFst_injective`,
   `shiftSnd_injective`, `summable_prod_shift_fst`, `summable_prod_shift_snd`,
   `tsum_prod_shift_fst`, `tsum_prod_shift_snd`, `tsum_prod_succ_fst`, `tsum_prod_succ_snd`,
   `eq_zero_of_tsum_pow_smul_eq_zero`, `matrixGenFun_init_eq_one`)**: reusable reindexing
   identities on `ℕ × ℕ`, power-series uniqueness on arbitrary radius `ρ > 0`, and initial
   evaluation of `matrixGenFun`.
2. **Termwise differentiation and CME series rearrangement (`hasDerivAt_matrixGenFun_z`,
   `hasDerivAt_matrixGenFun_w`, `tsum_cmeRhs_eq`, `norm_smul_cmeRhs_le`,
   `summable_cmeRhs_weighted`)**: partial derivatives of `𝒢(z, w; t)` in `z` and `w`, and the
   weighted series identity transforming `R.cmeRhs (P t)` into the PDE operator.
3. **Matrix Generating Function PDE (`cme_implies_genFun_pde_series`, `cme_implies_genFun_pde`,
   `genFun_pde_marginal_mRNA`)**: derivation of the finite-dimensional linear first-order PDE
   system for `𝒢(z, w; t)` from `SatisfiesCME` and its mRNA marginal reduction at `w = 1`.

## Source correspondence

* `main.tex` (`arXiv:2509.09122v3`):
  - Section 2.2 (`\label{sec3}`, Eqs. `\eqref{partial1}`, `\eqref{partial2}`) and Appendix A
    (Eqs. `\eqref{CME2}`, `\eqref{CME_Matrix}`): `tsum_cmeRhs_eq`,
    `cme_implies_genFun_pde_series`, `cme_implies_genFun_pde`, `genFun_pde_marginal_mRNA`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_09122

/-! ### Bivariate shift lemmas and power-series uniqueness -/

section SeriesUtilities

/-- Shifting the first coordinate of `ℕ × ℕ` upward by `1` is injective. -/
theorem shiftFst_injective : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) :=
  fun _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- Shifting the second coordinate of `ℕ × ℕ` upward by `1` is injective. -/
theorem shiftSnd_injective : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) :=
  fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)

private lemma extend_shiftFst_eq {M : Type*} [Zero M] (f : ℕ × ℕ → M) :
    Function.extend (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) f 0 =
      fun p : ℕ × ℕ ↦ if 0 < p.1 then f (p.1 - 1, p.2) else 0 := by
  ext ⟨m, n⟩; cases m with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte]
    exact Function.extend_apply' _ _ _ fun ⟨⟨a, _⟩, h⟩ ↦ Nat.succ_ne_zero a (Prod.mk.inj h).1
  | succ m =>
    have heq : (m + 1, n) = (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) (m, n) := rfl
    rw [heq, shiftFst_injective.extend_apply]; simp

private lemma extend_shiftSnd_eq {M : Type*} [Zero M] (f : ℕ × ℕ → M) :
    Function.extend (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) f 0 =
      fun p : ℕ × ℕ ↦ if 0 < p.2 then f (p.1, p.2 - 1) else 0 := by
  ext ⟨m, n⟩; cases n with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte]
    exact Function.extend_apply' _ _ _ fun ⟨⟨_, b⟩, h⟩ ↦ Nat.succ_ne_zero b (Prod.mk.inj h).2
  | succ n =>
    have heq : (m, n + 1) = (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) (m, n) := rfl
    rw [heq, shiftSnd_injective.extend_apply]; simp

/-- Shifting a summable family on `ℕ × ℕ` upward by `1` in the first coordinate (padding with `0`
on the `p.1 = 0` boundary) preserves summability. -/
theorem summable_prod_shift_fst {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℕ × ℕ → M} (hf : Summable f) :
    Summable fun p : ℕ × ℕ ↦ if 0 < p.1 then f (p.1 - 1, p.2) else 0 := by
  rw [← extend_shiftFst_eq]
  refine (shiftFst_injective.summable_iff
    (f := Function.extend (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) f 0) fun x hp ↦
      Function.extend_apply' f (0 : ℕ × ℕ → M) x (mt Set.mem_range.mpr hp)).1 ?_
  exact hf.congr fun p ↦ (shiftFst_injective.extend_apply f 0 p).symm

/-- Shifting a summable family on `ℕ × ℕ` upward by `1` in the second coordinate (padding with `0`
on the `p.2 = 0` boundary) preserves summability. -/
theorem summable_prod_shift_snd {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℕ × ℕ → M} (hf : Summable f) :
    Summable fun p : ℕ × ℕ ↦ if 0 < p.2 then f (p.1, p.2 - 1) else 0 := by
  rw [← extend_shiftSnd_eq]
  refine (shiftSnd_injective.summable_iff
    (f := Function.extend (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) f 0) fun x hp ↦
      Function.extend_apply' f (0 : ℕ × ℕ → M) x (mt Set.mem_range.mpr hp)).1 ?_
  exact hf.congr fun p ↦ (shiftSnd_injective.extend_apply f 0 p).symm

/-- Reindexing an infinite sum on `ℕ × ℕ` by shifting the first coordinate upward by `1` (padding
with `0` at `p.1 = 0`) leaves the sum unchanged. -/
theorem tsum_prod_shift_fst {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ × ℕ → M) :
    (∑' p : ℕ × ℕ, if 0 < p.1 then f (p.1 - 1, p.2) else 0) = ∑' p : ℕ × ℕ, f p := by
  rw [← extend_shiftFst_eq]; exact tsum_extend_zero (f := f) shiftFst_injective

/-- Reindexing an infinite sum on `ℕ × ℕ` by shifting the second coordinate upward by `1` (padding
with `0` at `p.2 = 0`) leaves the sum unchanged. -/
theorem tsum_prod_shift_snd {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ × ℕ → M) :
    (∑' p : ℕ × ℕ, if 0 < p.2 then f (p.1, p.2 - 1) else 0) = ∑' p : ℕ × ℕ, f p := by
  rw [← extend_shiftSnd_eq]; exact tsum_extend_zero (f := f) shiftSnd_injective

/-- Dropping the `p.1 = 0` boundary from an infinite sum on `ℕ × ℕ` when `f (0, n) = 0` for all
`n` leaves the sum unchanged. -/
theorem tsum_prod_succ_fst {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ × ℕ → M) (hf0 : ∀ n, f (0, n) = 0) :
    (∑' p : ℕ × ℕ, f (p.1 + 1, p.2)) = ∑' p : ℕ × ℕ, f p := by
  rw [← tsum_prod_shift_fst (fun p ↦ f (p.1 + 1, p.2))]
  exact tsum_congr fun ⟨m, n⟩ ↦ by cases m <;> simp [hf0]

/-- Dropping the `p.2 = 0` boundary from an infinite sum on `ℕ × ℕ` when `f (m, 0) = 0` for all
`m` leaves the sum unchanged. -/
theorem tsum_prod_succ_snd {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : ℕ × ℕ → M) (hf0 : ∀ m, f (m, 0) = 0) :
    (∑' p : ℕ × ℕ, f (p.1, p.2 + 1)) = ∑' p : ℕ × ℕ, f p := by
  rw [← tsum_prod_shift_snd (fun p ↦ f (p.1, p.2 + 1))]
  exact tsum_congr fun ⟨m, n⟩ ↦ by cases n <;> simp [hf0]

/-- Uniqueness of bounded power-series coefficients: if `‖f n‖ ≤ M` for all `n` and
`∑' n, r ^ n • f n = 0` for all `r ∈ (0, ρ)` (with `ρ > 0`), then `f n = 0` for all `n`. -/
theorem eq_zero_of_tsum_pow_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → E} {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hf_bound : ∀ n, ‖f n‖ ≤ M)
    (hf_zero : ∀ r : ℝ, 0 < r → r < ρ → (∑' n : ℕ, r ^ n • f n) = 0) (n : ℕ) :
    f n = 0 := by
  let δ : ℝ := min ρ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hρ (by norm_num)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h_le : ∀ r : ℝ, 0 < r → r < δ → ‖f n‖ ≤ 2 * M * r := by
      intro r hr0 hrδ
      have hrρ : r < ρ := hrδ.trans_le (min_le_left _ _)
      have hr1 : r < 1 / 2 := hrδ.trans_le (min_le_right _ _)
      have hsumm_all : Summable fun k : ℕ ↦ r ^ k • f k := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one hr0.le (by linarith)).mul_left M) fun k ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hr0, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bound k) (pow_nonneg hr0.le _)
      have hsplit := hsumm_all.sum_add_tsum_nat_add (n + 1)
      rw [hf_zero r hr0 hrρ, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun x hx ↦ by simp [ih x (Finset.mem_range.mp hx)]), zero_add] at hsplit
      have hgeom : Summable fun k : ℕ ↦ M * (r * r ^ k) :=
        ((summable_geometric_of_lt_one hr0.le (by linarith)).mul_left r).mul_left M
      have htail_le : ∀ k, ‖r ^ (k + 1) • f (k + (n + 1))‖ ≤ M * (r * r ^ k) := fun k ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hr0, pow_succ']
        have := mul_le_mul_of_nonneg_left (hf_bound (k + (n + 1))) (by positivity : 0 ≤ r * r ^ k)
        linarith
      have htail_norm : Summable fun k : ℕ ↦ ‖r ^ (k + 1) • f (k + (n + 1))‖ :=
        Summable.of_norm_bounded hgeom fun k ↦ by simpa only [norm_norm] using htail_le k
      have hfn : f n = - ∑' k : ℕ, r ^ (k + 1) • f (k + (n + 1)) := by
        refine smul_right_injective E (pow_ne_zero n hr0.ne') ?_
        dsimp only
        rw [eq_neg_of_add_eq_zero_left hsplit, smul_neg,
          ← htail_norm.of_norm.tsum_const_smul (r ^ n)]
        congr 1; refine tsum_congr fun k ↦ ?_; simp only [smul_smul, ← pow_add]; congr 1; ring
      have h1r : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc ‖f n‖ = ‖∑' k : ℕ, r ^ (k + 1) • f (k + (n + 1))‖ := by rw [hfn, norm_neg]
        _ ≤ ∑' k : ℕ, ‖r ^ (k + 1) • f (k + (n + 1))‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' k : ℕ, M * (r * r ^ k) := htail_norm.tsum_le_tsum htail_le hgeom
        _ = M * (r * (1 - r)⁻¹) := by
            rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
        _ ≤ 2 * M * r := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1r hr0.le) hM
            linarith
    by_contra hne
    have hpos : 0 < ‖f n‖ := norm_pos_iff.mpr hne
    let r₀ : ℝ := min (δ / 2) (‖f n‖ / (4 * M + 1))
    have hcontra := h_le r₀ (lt_min (half_pos hδ_pos) (div_pos hpos (by linarith)))
      ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hbound2 : 2 * M * r₀ ≤ ‖f n‖ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans <| by
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith

/-- Initial value of the bivariate generating function: if `P 0 0 0 = 1` and `P 0 m n = 0` for
all `(m, n) ≠ (0, 0)`, then `matrixGenFun P 0 z w = 1` for all `z, w : ℝ`. -/
theorem matrixGenFun_init_eq_one {S : Type*} [DecidableEq S]
    {P : ℝ → ℕ → ℕ → Matrix S S ℝ}
    (h00 : P 0 0 0 = 1) (hzero : ∀ m n, (m, n) ≠ (0, 0) → P 0 m n = 0) (z w : ℝ) :
    matrixGenFun P 0 z w = 1 := by
  rw [matrixGenFun_def, tsum_eq_single ((0, 0) : ℕ × ℕ)]
  · simp [h00]
  · rintro ⟨m, n⟩ hne; simp [hzero m n hne]

end SeriesUtilities

/-! ### Matrix generating function and PDE reduction -/

section GeneratingFunction

variable {S : Type*} [Fintype S] [DecidableEq S]

open scoped Matrix.Norms.Operator

private lemma abs_le_add_one_of_mem_ball {x y : ℝ} (hy : y ∈ Metric.ball x 1) :
    |y| ≤ |x| + 1 := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  linarith [abs_sub_abs_le_abs_sub y x, abs_lt.mpr hy]

private lemma weighted_prod_le {A B M : ℝ} {m n : ℕ} {z w : ℝ}
    (hA : A ≤ ((m : ℝ) + 1) * (|z| + 1) ^ m)
    (hB0 : 0 ≤ B) (hB : B ≤ ((n : ℝ) + 1) * (|w| + 1) ^ n) (hM : 0 ≤ M) :
    A * B * M ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * (|z| + 1) ^ m * (|w| + 1) ^ n * M := by
  have := mul_le_mul_of_nonneg_right (mul_le_mul hA hB hB0 (by positivity)) hM
  linarith

private lemma factor_le_succ_pow {c : ℝ} {k : ℕ} (hc : c ≤ (k : ℝ) + 1)
    {x y : ℝ} (hy : |y| ≤ |x| + 1) {j : ℕ} (hj : j ≤ k) :
    c * |y| ^ j ≤ ((k : ℝ) + 1) * (|x| + 1) ^ k :=
  mul_le_mul hc
    ((pow_le_pow_left₀ (abs_nonneg y) hy j).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hj))
    (pow_nonneg (abs_nonneg y) _) (by positivity)

private lemma one_mul_pow_le {k : ℕ} (x : ℝ) :
    (1 : ℝ) * |x| ^ k ≤ ((k : ℝ) + 1) * (|x| + 1) ^ k :=
  factor_le_succ_pow (by exact_mod_cast Nat.succ_pos k) (by linarith) le_rfl

private lemma summable_base_of_weighted {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • P t p.1 p.2 := by
  refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have := weighted_prod_le (one_mul_pow_le (k := m) z) (by positivity)
    (one_mul_pow_le (k := n) w) (norm_nonneg (P t m n))
  linarith

private lemma summable_dz_of_weighted {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    Summable fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * z ^ (p.1 - 1) * w ^ p.2) • P t p.1 p.2 := by
  refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  have hz := factor_le_succ_pow (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
    (by linarith : |z| ≤ |z| + 1) (Nat.sub_le m 1)
  have := weighted_prod_le hz (by positivity) (one_mul_pow_le (k := n) w) (norm_nonneg (P t m n))
  linarith

private lemma summable_dw_of_weighted {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * ((p.2 : ℝ) * w ^ (p.2 - 1))) • P t p.1 p.2 := by
  refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  have hw := factor_le_succ_pow (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    (by linarith : |w| ≤ |w| + 1) (Nat.sub_le n 1)
  have := weighted_prod_le (one_mul_pow_le (k := m) z) (by positivity) hw (norm_nonneg (P t m n))
  linarith

/-- Partial derivative of `matrixGenFun` with respect to `z`. -/
theorem hasDerivAt_matrixGenFun_z {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    HasDerivAt (fun ζ ↦ matrixGenFun P t ζ w)
      (∑' p : ℕ × ℕ, ((p.1 : ℝ) * z ^ (p.1 - 1) * w ^ p.2) • P t p.1 p.2) z := by
  simp_rw [matrixGenFun_def]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (ζ : ℝ) ↦ (ζ ^ p.1 * w ^ p.2) • P t p.1 p.2)
    (g' := fun (p : ℕ × ℕ) (ζ : ℝ) ↦ ((p.1 : ℝ) * ζ ^ (p.1 - 1) * w ^ p.2) • P t p.1 p.2)
    hsumm Metric.isOpen_ball (convex_ball z 1).isPreconnected
    (fun ⟨m, n⟩ ζ _ ↦ ((hasDerivAt_pow m ζ).mul_const (w ^ n)).smul_const (P t m n)) ?_
    (Metric.mem_ball_self zero_lt_one) (summable_base_of_weighted hsumm)
    (Metric.mem_ball_self zero_lt_one)
  intro ⟨m, n⟩ ζ hζ
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  have hζ_le := factor_le_succ_pow (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
    (abs_le_add_one_of_mem_ball hζ) (Nat.sub_le m 1)
  have := weighted_prod_le hζ_le (by positivity) (one_mul_pow_le (k := n) w)
    (norm_nonneg (P t m n))
  linarith

/-- Partial derivative of `matrixGenFun` with respect to `w`. -/
theorem hasDerivAt_matrixGenFun_w {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    HasDerivAt (fun ω ↦ matrixGenFun P t z ω)
      (∑' p : ℕ × ℕ, (z ^ p.1 * ((p.2 : ℝ) * w ^ (p.2 - 1))) • P t p.1 p.2) w := by
  simp_rw [matrixGenFun_def]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (ω : ℝ) ↦ (z ^ p.1 * ω ^ p.2) • P t p.1 p.2)
    (g' := fun (p : ℕ × ℕ) (ω : ℝ) ↦ (z ^ p.1 * ((p.2 : ℝ) * ω ^ (p.2 - 1))) • P t p.1 p.2)
    hsumm Metric.isOpen_ball (convex_ball w 1).isPreconnected
    (fun ⟨m, n⟩ ω _ ↦ ((hasDerivAt_pow n ω).const_mul (z ^ m)).smul_const (P t m n)) ?_
    (Metric.mem_ball_self zero_lt_one) (summable_base_of_weighted hsumm)
    (Metric.mem_ball_self zero_lt_one)
  intro ⟨m, n⟩ ω hω
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  have hω_le := factor_le_succ_pow (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    (abs_le_add_one_of_mem_ball hω) (Nat.sub_le n 1)
  have := weighted_prod_le (one_mul_pow_le (k := m) z) (by positivity) hω_le
    (norm_nonneg (P t m n))
  linarith

/-- Unfolding lemma for `GeneExpressionRates.cmeRhs`. -/
theorem GeneExpressionRates.cmeRhs_def (R : GeneExpressionRates S)
    (Q : ℕ → ℕ → Matrix S S ℝ) (m n : ℕ) :
    R.cmeRhs Q m n =
      Q m n * R.D₀ +
        (if 0 < m then Q (m - 1) n * R.D₁ else 0) +
        (if 0 < n then ((m : ℝ) * R.v) • Q m (n - 1) else 0) +
        (((m + 1 : ℕ) : ℝ) * R.u) • Q (m + 1) n +
        (((n + 1 : ℕ) : ℝ) * R.δ) • Q m (n + 1) -
        ((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • Q m n := rfl

/-- Pure series rearrangement for the generating-function transform of `R.cmeRhs (P t)`: under
weighted summability of `P t`, the bivariate power series of `R.cmeRhs (P t)` equals the PDE
operator applied to `matrixGenFun P t z w` and its partial derivative series `Gz, Gw`, without
assuming `SatisfiesCME`. -/
theorem tsum_cmeRhs_eq (R : GeneExpressionRates S)
    {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    {Gz Gw : Matrix S S ℝ}
    (hGz_eq : Gz = ∑' p : ℕ × ℕ, ((p.1 : ℝ) * z ^ (p.1 - 1) * w ^ p.2) • P t p.1 p.2)
    (hGw_eq : Gw = ∑' p : ℕ × ℕ, (z ^ p.1 * ((p.2 : ℝ) * w ^ (p.2 - 1))) • P t p.1 p.2)
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2) =
      matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
        (R.u * (1 - z) + R.v * z * (w - 1)) • Gz + (R.δ * (1 - w)) • Gw := by
  have hbase := summable_base_of_weighted hsumm
  have hdz_summ := summable_dz_of_weighted hsumm
  have hdw_summ := summable_dw_of_weighted hsumm
  have hzm_summ : Summable fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * z ^ p.1 * w ^ p.2) • P t p.1 p.2 := by
    refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
    have hz := factor_le_succ_pow (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      (by linarith : |z| ≤ |z| + 1) le_rfl
    have := weighted_prod_le hz (by positivity) (one_mul_pow_le (k := n) w)
      (norm_nonneg (P t m n))
    linarith
  have hwn_summ : Summable fun p : ℕ × ℕ ↦ ((p.2 : ℝ) * z ^ p.1 * w ^ p.2) • P t p.1 p.2 := by
    refine Summable.of_norm_bounded hsumm fun ⟨m, n⟩ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
    have hw := factor_le_succ_pow (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
      (by linarith : |w| ≤ |w| + 1) le_rfl
    have := weighted_prod_le (one_mul_pow_le (k := m) z) (by positivity) hw
      (norm_nonneg (P t m n))
    linarith
  let mulD₀ : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix S S ℝ)).flip R.D₀
  let mulD₁ : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix S S ℝ)).flip R.D₁
  have hs1 : Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • (P t p.1 p.2 * R.D₀) :=
    (mulD₀.summable hbase).congr fun _ ↦ smul_mul_assoc _ _ _
  have hs2 : Summable fun p : ℕ × ℕ ↦
      (z ^ p.1 * w ^ p.2) • (if 0 < p.1 then P t (p.1 - 1) p.2 * R.D₁ else 0) := by
    have h2b : Summable fun p : ℕ × ℕ ↦ (z ^ (p.1 + 1) * w ^ p.2) • (P t p.1 p.2 * R.D₁) :=
      ((mulD₁.summable hbase).const_smul z).congr fun ⟨m, n⟩ ↦ by
        change z • ((z ^ m * w ^ n) • P t m n * R.D₁) = _
        rw [smul_mul_assoc, smul_smul, pow_succ']; congr 1; ring
    exact (summable_prod_shift_fst h2b).congr fun ⟨m, n⟩ ↦ by cases m <;> simp
  have hs3 : Summable fun p : ℕ × ℕ ↦
      (z ^ p.1 * w ^ p.2) • (if 0 < p.2 then ((p.1 : ℝ) * R.v) • P t p.1 (p.2 - 1) else 0) := by
    have h3b : Summable fun p : ℕ × ℕ ↦
        (z ^ p.1 * w ^ (p.2 + 1) * ((p.1 : ℝ) * R.v)) • P t p.1 p.2 :=
      (hzm_summ.const_smul (w * R.v)).congr fun ⟨m, n⟩ ↦ by
        simp only [smul_smul, pow_succ']; congr 1; ring
    exact (summable_prod_shift_snd h3b).congr fun ⟨m, n⟩ ↦ by cases n <;> simp [smul_smul]
  have hs4 : Summable fun p : ℕ × ℕ ↦
      (z ^ p.1 * w ^ p.2) • ((((p.1 + 1 : ℕ) : ℝ) * R.u) • P t (p.1 + 1) p.2) :=
    ((hdz_summ.const_smul R.u).comp_injective shiftFst_injective).congr fun ⟨m, n⟩ ↦ by
      simp only [Function.comp_apply, Nat.add_sub_cancel, smul_smul]; congr 1; ring
  have hs5 : Summable fun p : ℕ × ℕ ↦
      (z ^ p.1 * w ^ p.2) • ((((p.2 + 1 : ℕ) : ℝ) * R.δ) • P t p.1 (p.2 + 1)) :=
    ((hdw_summ.const_smul R.δ).comp_injective shiftSnd_injective).congr fun ⟨m, n⟩ ↦ by
      simp only [Function.comp_apply, Nat.add_sub_cancel, smul_smul]; congr 1; ring
  have hs6 : Summable fun p : ℕ × ℕ ↦
      (z ^ p.1 * w ^ p.2) •
        (((p.1 : ℝ) * R.u + (p.2 : ℝ) * R.δ + (p.1 : ℝ) * R.v) • P t p.1 p.2) :=
    (((hzm_summ.const_smul R.u).add (hwn_summ.const_smul R.δ)).add
      (hzm_summ.const_smul R.v)).congr fun ⟨m, n⟩ ↦ by
        simp only [smul_smul, ← add_smul]; congr 1; ring
  have hpoint : (fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2) =
      fun p : ℕ × ℕ ↦
        (z ^ p.1 * w ^ p.2) • (P t p.1 p.2 * R.D₀) +
        (z ^ p.1 * w ^ p.2) • (if 0 < p.1 then P t (p.1 - 1) p.2 * R.D₁ else 0) +
        (z ^ p.1 * w ^ p.2) •
          (if 0 < p.2 then ((p.1 : ℝ) * R.v) • P t p.1 (p.2 - 1) else 0) +
        (z ^ p.1 * w ^ p.2) • ((((p.1 + 1 : ℕ) : ℝ) * R.u) • P t (p.1 + 1) p.2) +
        (z ^ p.1 * w ^ p.2) • ((((p.2 + 1 : ℕ) : ℝ) * R.δ) • P t p.1 (p.2 + 1)) -
        (z ^ p.1 * w ^ p.2) •
          (((p.1 : ℝ) * R.u + (p.2 : ℝ) * R.δ + (p.1 : ℝ) * R.v) • P t p.1 p.2) := by
    ext ⟨m, n⟩
    rw [GeneExpressionRates.cmeRhs_def, smul_sub, smul_add, smul_add, smul_add, smul_add]
  have ht1 : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • (P t p.1 p.2 * R.D₀)) =
      matrixGenFun P t z w * R.D₀ := by
    have h := (mulD₀.map_tsum hbase).symm
    change ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • P t p.1 p.2 * R.D₀ = _ at h
    rw [← matrixGenFun_def] at h
    exact (tsum_congr fun _ ↦ (smul_mul_assoc _ _ _).symm).trans h
  have ht2 : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
      (if 0 < p.1 then P t (p.1 - 1) p.2 * R.D₁ else 0)) =
      z • (matrixGenFun P t z w * R.D₁) := by
    have hcongr : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
        (if 0 < p.1 then P t (p.1 - 1) p.2 * R.D₁ else 0)) =
        ∑' p : ℕ × ℕ, if 0 < p.1 then
          (z ^ (p.1 - 1 + 1) * w ^ p.2) • (P t (p.1 - 1) p.2 * R.D₁) else 0 :=
      tsum_congr fun ⟨m, n⟩ ↦ by cases m <;> simp
    rw [hcongr, tsum_prod_shift_fst
      (fun p : ℕ × ℕ ↦ (z ^ (p.1 + 1) * w ^ p.2) • (P t p.1 p.2 * R.D₁))]
    have hmul_summ : Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • (P t p.1 p.2 * R.D₁) :=
      (mulD₁.summable hbase).congr fun _ ↦ smul_mul_assoc _ _ _
    have h2 : (∑' p : ℕ × ℕ, (z ^ (p.1 + 1) * w ^ p.2) • (P t p.1 p.2 * R.D₁)) =
        z • ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • (P t p.1 p.2 * R.D₁) := by
      rw [← hmul_summ.tsum_const_smul]
      exact tsum_congr fun ⟨m, n⟩ ↦ by simp only [smul_smul, pow_succ']; congr 1; ring
    have h := congrArg (z • ·) (mulD₁.map_tsum hbase).symm
    change z • ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • P t p.1 p.2 * R.D₁ = _ at h
    rw [← matrixGenFun_def] at h
    exact h2.trans ((congrArg (z • ·) (tsum_congr fun _ ↦ (smul_mul_assoc _ _ _).symm)).trans h)
  have ht3 : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
      (if 0 < p.2 then ((p.1 : ℝ) * R.v) • P t p.1 (p.2 - 1) else 0)) =
      (R.v * z * w) • Gz := by
    have hcongr : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
        (if 0 < p.2 then ((p.1 : ℝ) * R.v) • P t p.1 (p.2 - 1) else 0)) =
        ∑' p : ℕ × ℕ, if 0 < p.2 then
          (z ^ p.1 * w ^ (p.2 - 1 + 1) * ((p.1 : ℝ) * R.v)) • P t p.1 (p.2 - 1) else 0 :=
      tsum_congr fun ⟨m, n⟩ ↦ by cases n <;> simp [smul_smul]
    rw [hcongr, tsum_prod_shift_snd
      (fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ (p.2 + 1) * ((p.1 : ℝ) * R.v)) • P t p.1 p.2),
      hGz_eq, ← hdz_summ.tsum_const_smul]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    cases m with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, smul_smul, pow_succ']; congr 1; ring
  have ht4 : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
      ((((p.1 + 1 : ℕ) : ℝ) * R.u) • P t (p.1 + 1) p.2)) = R.u • Gz := by
    rw [hGz_eq, ← hdz_summ.tsum_const_smul,
      ← tsum_prod_succ_fst (fun p ↦ R.u • ((p.1 : ℝ) * z ^ (p.1 - 1) * w ^ p.2) • P t p.1 p.2)
        (fun _ ↦ by simp)]
    exact tsum_congr fun ⟨m, n⟩ ↦ by
      simp only [Nat.add_sub_cancel, smul_smul, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have ht5 : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
      ((((p.2 + 1 : ℕ) : ℝ) * R.δ) • P t p.1 (p.2 + 1))) = R.δ • Gw := by
    rw [hGw_eq, ← hdw_summ.tsum_const_smul,
      ← tsum_prod_succ_snd (fun p ↦ R.δ • (z ^ p.1 * ((p.2 : ℝ) * w ^ (p.2 - 1))) • P t p.1 p.2)
        (fun _ ↦ by simp)]
    exact tsum_congr fun ⟨m, n⟩ ↦ by
      simp only [Nat.add_sub_cancel, smul_smul, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have ht6 : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) •
      (((p.1 : ℝ) * R.u + (p.2 : ℝ) * R.δ + (p.1 : ℝ) * R.v) • P t p.1 p.2)) =
      ((R.u + R.v) * z) • Gz + (R.δ * w) • Gw := by
    rw [hGz_eq, hGw_eq, ← hdz_summ.tsum_const_smul, ← hdw_summ.tsum_const_smul]
    refine (tsum_congr fun ⟨m, n⟩ ↦ ?_).trans
      ((hdz_summ.const_smul ((R.u + R.v) * z)).tsum_add (hdw_summ.const_smul (R.δ * w)))
    simp only [smul_smul, ← add_smul]; congr 1
    cases m <;> cases n <;> simp [pow_succ'] <;> ring
  rw [hpoint, (((hs1.add hs2).add hs3).add hs4 |>.add hs5).tsum_sub hs6,
    (((hs1.add hs2).add hs3).add hs4).tsum_add hs5, ((hs1.add hs2).add hs3).tsum_add hs4,
    (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, ht1, ht2, ht3, ht4, ht5, ht6]
  have hz_coeff : (R.v * z * w) • Gz + R.u • Gz - ((R.u + R.v) * z) • Gz =
      (R.u * (1 - z) + R.v * z * (w - 1)) • Gz := by
    rw [← add_smul, ← sub_smul]; congr 1; ring
  have hw_coeff : R.δ • Gw - (R.δ * w) • Gw = (R.δ * (1 - w)) • Gw := by
    rw [← sub_smul]; congr 1; ring
  calc matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
        (R.v * z * w) • Gz + R.u • Gz + R.δ • Gw -
        (((R.u + R.v) * z) • Gz + (R.δ * w) • Gw)
      = matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
          ((R.v * z * w) • Gz + R.u • Gz - ((R.u + R.v) * z) • Gz) +
          (R.δ • Gw - (R.δ * w) • Gw) := by abel
    _ = matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
          (R.u * (1 - z) + R.v * z * (w - 1)) • Gz + (R.δ * (1 - w)) • Gw := by
        rw [hz_coeff, hw_coeff]

/-- Termwise algebraic identity for the generating function PDE from the matrix CME. -/
theorem cme_implies_genFun_pde_series (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hcme : SatisfiesCME R P dP t)
    {Gt Gz Gw : Matrix S S ℝ}
    (hGt_eq : Gt = ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • dP t p.1 p.2)
    (hGz_eq : Gz = ∑' p : ℕ × ℕ, ((p.1 : ℝ) * z ^ (p.1 - 1) * w ^ p.2) • P t p.1 p.2)
    (hGw_eq : Gw = ∑' p : ℕ × ℕ, (z ^ p.1 * ((p.2 : ℝ) * w ^ (p.2 - 1))) • P t p.1 p.2)
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    Gt = matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
      (R.u * (1 - z) + R.v * z * (w - 1)) • Gz + (R.δ * (1 - w)) • Gw := by
  rw [hGt_eq, tsum_congr fun p ↦ by rw [hcme.2 p.1 p.2]]
  exact tsum_cmeRhs_eq R hGz_eq hGw_eq hsumm

/-- Pointwise norm bound on the weighted CME right-hand side `(z^m w^n) • R.cmeRhs (P τ) m n`
in terms of a dominating weight `M`. -/
theorem norm_smul_cmeRhs_le (R : GeneExpressionRates S)
    {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {M : ℕ × ℕ → ℝ} {τ z w : ℝ}
    (hdom : ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) *
        ‖P τ p.1 p.2‖ ≤ M p)
    (hM_nonneg : ∀ p : ℕ × ℕ, 0 ≤ M p) (m n : ℕ) :
    ‖(z ^ m * w ^ n) • R.cmeRhs (P τ) m n‖ ≤
      (‖R.D₀‖ + (|z| + 1) * ‖R.D₁‖ + R.v * (|w| + 1) + R.u + R.δ + (R.u + R.δ + R.v)) *
        (M (m, n) + (if 0 < m then M (m - 1, n) else 0) +
          (if 0 < n then M (m, n - 1) else 0) + M (m + 1, n) + M (m, n + 1)) := by
  rw [GeneExpressionRates.cmeRhs_def]
  have hbase_le : ∀ a b : ℕ, |z| ^ a * |w| ^ b * ‖P τ a b‖ ≤ M (a, b) := fun a b ↦ by
    have := (weighted_prod_le (one_mul_pow_le (k := a) z) (by positivity)
      (one_mul_pow_le (k := b) w) (norm_nonneg (P τ a b))).trans (hdom (a, b))
    linarith
  have hb1 : |z| ^ m * |w| ^ n * ‖P τ m n * R.D₀‖ ≤ ‖R.D₀‖ * M (m, n) := by
    have h1 := mul_le_mul_of_nonneg_left (norm_mul_le (P τ m n) R.D₀)
      (by positivity : 0 ≤ |z| ^ m * |w| ^ n)
    have h2 := mul_le_mul_of_nonneg_left (hbase_le m n) (norm_nonneg R.D₀)
    linarith
  have hb2 : |z| ^ m * |w| ^ n * ‖if 0 < m then P τ (m - 1) n * R.D₁ else 0‖ ≤
      (|z| + 1) * ‖R.D₁‖ * (if 0 < m then M (m - 1, n) else 0) := by
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : |z| ^ (m' + 1) * |w| ^ n * ‖P τ m' n * R.D₁‖ ≤
          (|z| + 1) * |z| ^ m' * |w| ^ n * (‖P τ m' n‖ * ‖R.D₁‖) := by
        rw [pow_succ']
        have hz : |z| ≤ |z| + 1 := by linarith
        have hn := norm_mul_le (P τ m' n) R.D₁
        gcongr
      have h2 := mul_le_mul_of_nonneg_left (hbase_le m' n) (by positivity : 0 ≤ (|z| + 1) * ‖R.D₁‖)
      linarith
  have hb3 : |z| ^ m * |w| ^ n * ‖if 0 < n then ((m : ℝ) * R.v) • P τ m (n - 1) else 0‖ ≤
      R.v * (|w| + 1) * (if 0 < n then M (m, n - 1) else 0) := by
    have hv := R.v_nonneg
    cases n with
    | zero => simp
    | succ n' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg hv, pow_succ']
      have hz := factor_le_succ_pow (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
        (by linarith : |z| ≤ |z| + 1) le_rfl
      have h1 := (weighted_prod_le hz (by positivity) (one_mul_pow_le (k := n') w)
        (norm_nonneg (P τ m n'))).trans (hdom (m, n'))
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : |w| ≤ |w| + 1) hv)
        h1 (by positivity) (by positivity)
      linarith
  have hb4 : |z| ^ m * |w| ^ n * ‖(((m + 1 : ℕ) : ℝ) * R.u) • P τ (m + 1) n‖ ≤
      R.u * M (m + 1, n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg R.u_pos.le]
    have hz := factor_le_succ_pow
      (by linarith : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1)
      (by linarith : |z| ≤ |z| + 1) (Nat.le_succ m)
    have h1 := (weighted_prod_le hz (by positivity) (one_mul_pow_le (k := n) w)
      (norm_nonneg (P τ (m + 1) n))).trans (hdom (m + 1, n))
    have h2 := mul_le_mul_of_nonneg_left h1 R.u_pos.le
    linarith
  have hb5 : |z| ^ m * |w| ^ n * ‖(((n + 1 : ℕ) : ℝ) * R.δ) • P τ m (n + 1)‖ ≤
      R.δ * M (m, n + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg R.δ_pos.le]
    have hw := factor_le_succ_pow
      (by linarith : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)
      (by linarith : |w| ≤ |w| + 1) (Nat.le_succ n)
    have h1 := (weighted_prod_le (one_mul_pow_le (k := m) z) (by positivity) hw
      (norm_nonneg (P τ m (n + 1)))).trans (hdom (m, n + 1))
    have h2 := mul_le_mul_of_nonneg_left h1 R.δ_pos.le
    linarith
  have hb6 : |z| ^ m * |w| ^ n *
      ‖((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • P τ m n‖ ≤
      (R.u + R.δ + R.v) * M (m, n) := by
    have hu := R.u_pos.le; have hδ := R.δ_pos.le; have hv := R.v_nonneg
    have hcoeff : 0 ≤ (m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    have hz := factor_le_succ_pow (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      (by linarith : |z| ≤ |z| + 1) le_rfl
    have hw := factor_le_succ_pow (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
      (by linarith : |w| ≤ |w| + 1) le_rfl
    have hzm : |z| ^ m * |w| ^ n * ((m : ℝ) * ‖P τ m n‖) ≤ M (m, n) := by
      have := (weighted_prod_le hz (by positivity) (one_mul_pow_le (k := n) w)
        (norm_nonneg (P τ m n))).trans (hdom (m, n))
      linarith
    have hwn : |z| ^ m * |w| ^ n * ((n : ℝ) * ‖P τ m n‖) ≤ M (m, n) := by
      have := (weighted_prod_le (one_mul_pow_le (k := m) z) (by positivity) hw
        (norm_nonneg (P τ m n))).trans (hdom (m, n))
      linarith
    nlinarith
  set T1 := P τ m n * R.D₀
  set T2 := if 0 < m then P τ (m - 1) n * R.D₁ else 0
  set T3 := if 0 < n then ((m : ℝ) * R.v) • P τ m (n - 1) else 0
  set T4 := (((m + 1 : ℕ) : ℝ) * R.u) • P τ (m + 1) n
  set T5 := (((n + 1 : ℕ) : ℝ) * R.δ) • P τ m (n + 1)
  set T6 := ((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • P τ m n
  have htri : ‖T1 + T2 + T3 + T4 + T5 - T6‖ ≤
      ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ + ‖T6‖ := by
    linarith [norm_sub_le (T1 + T2 + T3 + T4 + T5) T6, norm_add_le (T1 + T2 + T3 + T4) T5,
      norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
  let C : ℝ := ‖R.D₀‖ + (|z| + 1) * ‖R.D₁‖ + R.v * (|w| + 1) + R.u + R.δ + (R.u + R.δ + R.v)
  have h0 : 0 ≤ ‖R.D₀‖ := norm_nonneg _
  have h1 : 0 ≤ (|z| + 1) * ‖R.D₁‖ := by positivity
  have h2 : 0 ≤ R.v * (|w| + 1) := mul_nonneg R.v_nonneg (by positivity)
  have hu : 0 ≤ R.u := R.u_pos.le
  have hv : 0 ≤ R.v := R.v_nonneg
  have hδ : 0 ≤ R.δ := R.δ_pos.le
  have hm00 : 0 ≤ M (m, n) := hM_nonneg (m, n)
  have hm10 : 0 ≤ (if 0 < m then M (m - 1, n) else 0) := by
    split_ifs <;> [exact hM_nonneg _; exact le_rfl]
  have hm01 : 0 ≤ (if 0 < n then M (m, n - 1) else 0) := by
    split_ifs <;> [exact hM_nonneg _; exact le_rfl]
  have hmp1 : 0 ≤ M (m + 1, n) := hM_nonneg (m + 1, n)
  have hnp1 : 0 ≤ M (m, n + 1) := hM_nonneg (m, n + 1)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hzw := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ |z| ^ m * |w| ^ n)
  nlinarith

/-- Weighted summability of `p ↦ (z^p.1 * w^p.2) • R.cmeRhs (P t) p.1 p.2` under the standard
polynomial-exponential dominating condition on `P t`. -/
theorem summable_cmeRhs_weighted (R : GeneExpressionRates S)
    {P : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w : ℝ}
    (hsumm : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖) :
    Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2 := by
  let M : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖
  let C : ℝ := ‖R.D₀‖ + (|z| + 1) * ‖R.D₁‖ + R.v * (|w| + 1) + R.u + R.δ +
    (R.u + R.δ + R.v)
  have hU_summ : Summable fun p : ℕ × ℕ ↦ C * (M p +
      (if 0 < p.1 then M (p.1 - 1, p.2) else 0) +
      (if 0 < p.2 then M (p.1, p.2 - 1) else 0) +
      M (p.1 + 1, p.2) + M (p.1, p.2 + 1)) :=
    (((hsumm.add (summable_prod_shift_fst hsumm)).add (summable_prod_shift_snd hsumm)).add
      (hsumm.comp_injective shiftFst_injective)).add
      (hsumm.comp_injective shiftSnd_injective) |>.const_smul C
  exact Summable.of_norm_bounded hU_summ fun ⟨m, n⟩ ↦
    norm_smul_cmeRhs_le R (fun _ ↦ le_rfl) (fun _ ↦ by positivity) m n

private lemma hasDerivAt_matrixGenFun_t (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w r : ℝ} (hr : 0 < r)
    (hcme : ∀ τ ∈ Metric.ball t r, SatisfiesCME R P dP τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) *
        ‖P τ p.1 p.2‖ ≤ M p) :
    HasDerivAt (fun τ ↦ matrixGenFun P τ z w)
      (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • dP t p.1 p.2) t := by
  let C : ℝ := ‖R.D₀‖ + (|z| + 1) * ‖R.D₁‖ + R.v * (|w| + 1) + R.u + R.δ +
    (R.u + R.δ + R.v)
  have hU_summ : Summable fun p : ℕ × ℕ ↦ C * (M p +
      (if 0 < p.1 then M (p.1 - 1, p.2) else 0) +
      (if 0 < p.2 then M (p.1, p.2 - 1) else 0) +
      M (p.1 + 1, p.2) + M (p.1, p.2 + 1)) :=
    (((hM.add (summable_prod_shift_fst hM)).add (summable_prod_shift_snd hM)).add
      (hM.comp_injective shiftFst_injective)).add
      (hM.comp_injective shiftSnd_injective) |>.const_smul C
  have hM_nonneg : ∀ p : ℕ × ℕ, 0 ≤ M p := fun p ↦
    (by positivity : 0 ≤ ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 *
      (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖).trans (hdom t (Metric.mem_ball_self hr) p)
  have hsumm_t : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hdom t (Metric.mem_ball_self hr)) hM
  simp_rw [matrixGenFun_def]
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (τ : ℝ) ↦ (z ^ p.1 * w ^ p.2) • P τ p.1 p.2)
    (g' := fun (p : ℕ × ℕ) (τ : ℝ) ↦ (z ^ p.1 * w ^ p.2) • dP τ p.1 p.2)
    hU_summ Metric.isOpen_ball (convex_ball t r).isPreconnected
    (fun ⟨m, n⟩ τ hτ ↦ ((hcme τ hτ).1 m n).const_smul (z ^ m * w ^ n))
    (fun ⟨m, n⟩ τ hτ ↦ by
      rw [(hcme τ hτ).2 m n]; exact norm_smul_cmeRhs_le R (hdom τ hτ) hM_nonneg m n)
    (Metric.mem_ball_self hr) (summable_base_of_weighted hsumm_t)
    (Metric.mem_ball_self hr)

/-- **Matrix Generating Function PDE**: if `P` satisfies the matrix-form Chemical Master Equation
on a neighborhood `Metric.ball t r` (`r > 0`) and is dominated by a summable weight `M`, then
`𝒢(z, w; ·)` is differentiable at `t` and satisfies
`∂_t 𝒢 = 𝒢 D₀ + z 𝒢 D₁ + (u(1 - z) + v z(w - 1)) ∂_z 𝒢 + δ(1 - w) ∂_w 𝒢`. -/
theorem cme_implies_genFun_pde (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z w r : ℝ} (hr : 0 < r)
    (hcme : ∀ τ ∈ Metric.ball t r, SatisfiesCME R P dP τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) *
        ‖P τ p.1 p.2‖ ≤ M p) :
    HasDerivAt (fun τ ↦ matrixGenFun P τ z w)
      (matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
        (R.u * (1 - z) + R.v * z * (w - 1)) • deriv (fun ζ ↦ matrixGenFun P t ζ w) z +
        (R.δ * (1 - w)) • deriv (fun ω ↦ matrixGenFun P t z ω) w) t := by
  have hsumm_t : Summable fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hdom t (Metric.mem_ball_self hr)) hM
  have ht := hasDerivAt_matrixGenFun_t R hr hcme hM hdom
  have hz := hasDerivAt_matrixGenFun_z (P := P) (t := t) (z := z) (w := w) hsumm_t
  have hw := hasDerivAt_matrixGenFun_w (P := P) (t := t) (z := z) (w := w) hsumm_t
  exact ht.congr_deriv <| cme_implies_genFun_pde_series R (hcme t (Metric.mem_ball_self hr))
    (Gt := ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • dP t p.1 p.2)
    (Gz := deriv (fun ζ ↦ matrixGenFun P t ζ w) z)
    (Gw := deriv (fun ω ↦ matrixGenFun P t z ω) w)
    rfl hz.deriv hw.deriv hsumm_t

/-- **Marginal mRNA Generating Function PDE**: evaluating the bivariate generating function PDE at
`w = 1` eliminates the protein terms and yields the marginal mRNA generating function PDE
`∂_t 𝒢(z, 1; t) = 𝒢(z, 1; t) D₀ + z 𝒢(z, 1; t) D₁ + u(1 - z) ∂_z 𝒢(z, 1; t)`. -/
theorem genFun_pde_marginal_mRNA (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t z r : ℝ} (hr : 0 < r)
    (hcme : ∀ τ ∈ Metric.ball t r, SatisfiesCME R P dP τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|(1 : ℝ)| + 1) ^ p.2) *
        ‖P τ p.1 p.2‖ ≤ M p) :
    HasDerivAt (fun τ ↦ matrixGenFun P τ z 1)
      (matrixGenFun P t z 1 * R.D₀ + z • (matrixGenFun P t z 1 * R.D₁) +
        (R.u * (1 - z)) • deriv (fun ζ ↦ matrixGenFun P t ζ 1) z) t := by
  simpa using cme_implies_genFun_pde R hr hcme hM hdom

end GeneratingFunction

end Papers.arxiv_2509_09122
