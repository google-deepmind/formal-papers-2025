module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean, "Rates
   of (T-)asymptotic regularity of the generalized Krasnoselskii-Mann-type iteration",
   arXiv:2501.09523, https://arxiv.org/abs/2501.09523v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2501_09523.MainResults

import Mathlib.Analysis.Normed.Group.Basic

/-!
# Concrete Parameter Regimes and Quadratic Hilbert-Space Rates

Formalizes Section 5 (shifted inverse-square Cauchy moduli, Example 1, and Example 2) of Paulo
Firmino and Laurențiu Leuștean, *Rates of ($T$-)asymptotic regularity of the generalized
Krasnoselskii-Mann-type iteration* (`arXiv:2501.09523v2`), together with concrete
infinite-dimensional Hilbert-space instantiations on $\ell^2(\mathbb{N})$:

- **Shifted inverse-square series bounds (Section 5)**: `invShiftSqModulus`,
  `invShiftSqModulusStar`, `invShiftSqBound`, `isSeriesCauchyModulus_invShiftSq_star`,
  `isSeriesCauchyModulus_invShiftSq`, `tsum_invShiftSq_le`, `invShiftSqBound_le_two_mul_ceil`,
  and `tsum_invShiftSq_le_and_bound`.
- **Example 1 (Subsection 5.1)**: constant averaging $\alpha_n = 1 - \lambda$, $\beta_n = \lambda$
  with inverse-square errors $r_n = (n + L)^{-2} r^*$, including general uniformly convex rates
  (`rates_example1`, `rates_example1_special`), quadratic Hilbert-space rates
  (`rates_example1_innerProductSpace`), and the error-free specialization $r^* = 0$
  (`rates_example1_innerProductSpace_zero`).
- **Example 2 (Subsection 5.2)**: non-convex-sum parameters $\alpha_n = \lambda$,
  $\beta_n = 1 - \lambda - (n + J)^{-2}$ with $r_n = (n + L)^{-2} r^*$, including the divergence
  rate claim (`isRateOfDivergence_example2`), general uniformly convex rates (`rates_example2`,
  `rates_example2_special`), and quadratic Hilbert-space rates
  (`rates_example2_innerProductSpace`).
- **Infinite-dimensional $\ell^2(\mathbb{N})$ witnesses**: reflection $T(v) = -v$ on
  `lp (fun _ : ℕ ↦ ℝ) 2`, whose unaveraged Picard iterates fail asymptotic regularity while both
  Example 1 and Example 2 enjoy explicit quadratic rates.

## Main declarations

- `invShiftSqModulus`, `invShiftSqModulusStar`, `invShiftSqBound`,
  `isSeriesCauchyModulus_invShiftSq_star`, `isSeriesCauchyModulus_invShiftSq`,
  `tsum_invShiftSq_le`, `invShiftSqBound_le_two_mul_ceil`, `tsum_invShiftSq_le_and_bound`
- `stepScaleBound`, `isRateOfDivergence_const_stepScale`, `rates_example1`,
  `rates_example1_special`, `rates_example1_innerProductSpace`,
  `rates_example1_innerProductSpace_zero`
- `example2_param_bounds`, `isRateOfDivergence_example2`, `rates_example2`,
  `rates_example2_special`, `rates_example2_innerProductSpace`
- `not_isAsymptoticallyRegular_picard_neg_lp`, `rates_example1_neg_lp`, `rates_example2_neg_lp`

## Source correspondence

- `main.tex` (`arXiv:2501.09523v2`, Section 5, lines 632–787):
  - `\label{Cauchy-modulus-bound-u-i+L2}`, `\label{Cauchy-modulus-bound-u-i+L2-bound}`:
    `invShiftSqModulus`, `invShiftSqModulusStar`, `invShiftSqBound`,
    `isSeriesCauchyModulus_invShiftSq_star`, `isSeriesCauchyModulus_invShiftSq`,
    `tsum_invShiftSq_le`, `invShiftSqBound_le_two_mul_ceil`, `tsum_invShiftSq_le_and_bound`.
  - Subsection 5.1 (`\label{example1-result1}` and Hilbert propositions, lines 673–720):
    `stepScaleBound`, `isRateOfDivergence_const_stepScale`, `rates_example1`,
    `rates_example1_special`, `rates_example1_innerProductSpace`,
    `rates_example1_innerProductSpace_zero`.
  - Subsection 5.2 (`\label{rates-ex2}`, Claim, and Hilbert proposition, lines 726–786):
    `example2_param_bounds`, `isRateOfDivergence_example2`, `rates_example2`,
    `rates_example2_special`, `rates_example2_innerProductSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09523

open Filter Finset Set

section ShiftedInverseSquareSeries

/-- Linear Cauchy modulus $\varphi(k) = \lceil t \rceil (k + 1)$ for the shifted inverse-square
series $\sum_{n=0}^\infty t / (n + L)^2$. -/
noncomputable def invShiftSqModulus (t : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil t * (k + 1)

/-- Definitional equality for `invShiftSqModulus`. -/
theorem invShiftSqModulus_def (t : ℝ) :
    invShiftSqModulus t = fun k : ℕ ↦ Nat.ceil t * (k + 1) := by
  rfl

/-- Pointwise evaluation formula for `invShiftSqModulus`. -/
@[simp, grind =]
theorem invShiftSqModulus_apply (t : ℝ) (k : ℕ) :
    invShiftSqModulus t k = Nat.ceil t * (k + 1) := by
  rfl

/-- Shifted Cauchy modulus $\varphi^*(k) = \max(\lceil t \rceil (k + 1) - L, 0)$ for
$\sum_{n=0}^\infty t / (n + L)^2$. -/
noncomputable def invShiftSqModulusStar (t : ℝ) (L k : ℕ) : ℕ :=
  max (Nat.ceil t * (k + 1) - L) 0

/-- Definitional equality for `invShiftSqModulusStar`. -/
theorem invShiftSqModulusStar_def (t : ℝ) (L : ℕ) :
    invShiftSqModulusStar t L = fun k : ℕ ↦ max (Nat.ceil t * (k + 1) - L) 0 := by
  rfl

/-- Pointwise evaluation formula for `invShiftSqModulusStar`. -/
@[simp, grind =]
theorem invShiftSqModulusStar_apply (t : ℝ) (L k : ℕ) :
    invShiftSqModulusStar t L k = Nat.ceil t * (k + 1) - L := by
  change max (Nat.ceil t * (k + 1) - L) 0 = Nat.ceil t * (k + 1) - L
  exact Nat.max_zero _

/-- Upper-bound integer $M_t = 0$ if $t = 0$ and
$M_t = \lceil t (L^{-1} + L^{-2}) \rceil$ if $t \ne 0$ for $\sum_{n=0}^\infty t / (n + L)^2$. -/
noncomputable def invShiftSqBound (t : ℝ) (L : ℕ) : ℕ :=
  @ite _ (t = 0) (Classical.propDecidable (t = 0)) 0
    (Nat.ceil (t * (1 / (L : ℝ) + 1 / (L : ℝ) ^ 2)))

/-- Definitional equality for `invShiftSqBound`. -/
theorem invShiftSqBound_def (t : ℝ) (L : ℕ) :
    invShiftSqBound t L =
      @ite _ (t = 0) (Classical.propDecidable (t = 0)) 0
        (Nat.ceil (t * (1 / (L : ℝ) + 1 / (L : ℝ) ^ 2))) := by
  rfl

/-- For every $t \in \mathbb{R}$, `invShiftSqBound t L` agrees with
$\lceil t (L^{-1} + L^{-2}) \rceil$. -/
@[simp, grind =]
theorem invShiftSqBound_eq_ceil (t : ℝ) (L : ℕ) :
    invShiftSqBound t L = Nat.ceil (t * (1 / (L : ℝ) + 1 / (L : ℝ) ^ 2)) := by
  rw [invShiftSqBound_def]
  split_ifs with ht
  · subst ht; simp
  · rfl

private lemma sum_Icc_invShiftSq_le {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) (n p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), t / ((i : ℝ) + (L : ℝ)) ^ 2 ≤
      t / ((n : ℝ) + (L : ℝ)) - t / ((n : ℝ) + (p : ℝ) + (L : ℝ)) := by
  induction p with
  | zero =>
    have hempty : Finset.Icc (n + 1) (n + 0) = ∅ := by
      ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, Nat.cast_zero, add_zero, sub_self]
  | succ p ih =>
    have htop : Finset.Icc (n + 1) (n + (p + 1)) =
        insert (n + p + 1) (Finset.Icc (n + 1) (n + p)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + p + 1 ∉ Finset.Icc (n + 1) (n + p) := by
      simp only [Finset.mem_Icc]; omega
    rw [htop, Finset.sum_insert hnotmem]
    set a : ℝ := (n : ℝ) + (p : ℝ) + (L : ℝ)
    have ha_pos : 0 < a := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      positivity
    have ha1_pos : 0 < a + 1 := by linarith
    have hterm : t / (((n + p + 1 : ℕ) : ℝ) + (L : ℝ)) ^ 2 ≤ t / a - t / (a + 1) := by
      have hcast : ((n + p + 1 : ℕ) : ℝ) + (L : ℝ) = a + 1 := by
        dsimp only [a]; push_cast; ring
      rw [hcast]
      have hdiff : t / a - t / (a + 1) = t / (a * (a + 1)) := by
        field_simp [ha_pos.ne', ha1_pos.ne']; ring
      rw [hdiff]
      exact div_le_div_of_nonneg_left ht (mul_pos ha_pos ha1_pos) (by nlinarith)
    have hcast2 : (n : ℝ) + ((p + 1 : ℕ) : ℝ) + (L : ℝ) = a + 1 := by
      dsimp only [a]; push_cast; ring
    rw [hcast2]
    linarith

/-- For $t \ge 0$ and $L \ge 1$, $\varphi^*(k) = \max(\lceil t \rceil (k + 1) - L, 0)$ is a Cauchy
modulus of $\sum_{n=0}^\infty t / (n + L)^2$. -/
theorem isSeriesCauchyModulus_invShiftSq_star {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) :
    IsSeriesCauchyModulus (fun n ↦ t / ((n : ℝ) + (L : ℝ)) ^ 2)
      (invShiftSqModulusStar t L) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  rw [invShiftSqModulusStar_apply] at hn
  have hterm_nn : ∀ i : ℕ, 0 ≤ t / ((i : ℝ) + (L : ℝ)) ^ 2 := fun i ↦ by positivity
  have hsplit : ∑ i ∈ Finset.range (n + p + 1), t / ((i : ℝ) + (L : ℝ)) ^ 2 -
      ∑ i ∈ Finset.range (n + 1), t / ((i : ℝ) + (L : ℝ)) ^ 2 =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), t / ((i : ℝ) + (L : ℝ)) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ t / ((i : ℝ) + (L : ℝ)) ^ 2)
      (by omega : n + 1 ≤ n + p + 1), add_sub_cancel_left]
    congr 1
  rw [hsplit, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hterm_nn i)]
  have htel := sum_Icc_invShiftSq_le ht hL n p
  have hsub_nn : 0 ≤ t / ((n : ℝ) + (p : ℝ) + (L : ℝ)) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    exact div_nonneg ht (by positivity)
  have hnL_pos : 0 < (n : ℝ) + (L : ℝ) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    positivity
  have hnL_ge : t * ((k : ℝ) + 1) ≤ (n : ℝ) + (L : ℝ) := by
    have hnat : Nat.ceil t * (k + 1) ≤ n + L := by omega
    have hreal : ((Nat.ceil t * (k + 1) : ℕ) : ℝ) ≤ ((n + L : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have hceil : t * ((k : ℝ) + 1) ≤ (Nat.ceil t : ℝ) * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil t) (by positivity)
    push_cast at hreal
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac : t / ((n : ℝ) + (L : ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hnL_pos hk_pos]
    linarith
  linarith

/-- For $t \ge 0$ and $L \ge 1$, $\varphi(k) = \lceil t \rceil (k + 1)$ is a Cauchy modulus of
$\sum_{n=0}^\infty t / (n + L)^2$. -/
theorem isSeriesCauchyModulus_invShiftSq {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) :
    IsSeriesCauchyModulus (fun n ↦ t / ((n : ℝ) + (L : ℝ)) ^ 2)
      (invShiftSqModulus t) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  refine isSeriesCauchyModulus_iff.mp (isSeriesCauchyModulus_invShiftSq_star ht hL) k n p ?_
  rw [invShiftSqModulus_apply] at hn
  rw [invShiftSqModulusStar_apply]
  omega

/-- Infinite-sum bound $\sum_{n=0}^\infty t / (n + L)^2 \le M_t$ for $t \ge 0$ and $L \ge 1$. -/
theorem tsum_invShiftSq_le {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) :
    ∑' n : ℕ, t / ((n : ℝ) + (L : ℝ)) ^ 2 ≤ (invShiftSqBound t L : ℝ) := by
  have hterm_nn : ∀ n : ℕ, 0 ≤ t / ((n : ℝ) + (L : ℝ)) ^ 2 := fun _ ↦ by positivity
  have hsum : Summable (fun n : ℕ ↦ t / ((n : ℝ) + (L : ℝ)) ^ 2) :=
    summable_of_isSeriesCauchyModulus hterm_nn (isSeriesCauchyModulus_invShiftSq ht hL)
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [invShiftSqBound_eq_ceil]
  rcases N with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have hsplit : ∑ i ∈ Finset.range (n + 1), t / ((i : ℝ) + (L : ℝ)) ^ 2 =
        t / (L : ℝ) ^ 2 + ∑ i ∈ Finset.Icc 1 n, t / ((i : ℝ) + (L : ℝ)) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ t / ((i : ℝ) + (L : ℝ)) ^ 2)
        (by omega : 1 ≤ n + 1)]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add]
      congr 1
    have htel := sum_Icc_invShiftSq_le ht hL 0 n
    simp only [Nat.cast_zero, zero_add] at htel
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have htail_nn : 0 ≤ t / ((n : ℝ) + (L : ℝ)) := div_nonneg ht (by positivity)
    have hceil := Nat.le_ceil (t * (1 / (L : ℝ) + 1 / (L : ℝ) ^ 2))
    have halg : t / (L : ℝ) ^ 2 + t / (L : ℝ) = t * (1 / (L : ℝ) + 1 / (L : ℝ) ^ 2) := by ring
    linarith

/-- Integer bound $M_t \le 2 \lceil t \rceil$ for $t \ge 0$ and $L \ge 1$. -/
theorem invShiftSqBound_le_two_mul_ceil {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) :
    invShiftSqBound t L ≤ 2 * Nat.ceil t := by
  rw [invShiftSqBound_eq_ceil]
  refine Nat.ceil_le.mpr ?_
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hinv1 : 1 / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hL1
  have hinv2 : 1 / (L : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h1 : t * (1 / (L : ℝ) + 1 / (L : ℝ) ^ 2) ≤ t * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have h2 : t * 2 ≤ (Nat.ceil t : ℝ) * 2 :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil t) zero_le_two
  push_cast
  linarith

/-- Combined infinite-sum bound $\sum_{n=0}^\infty t / (n + L)^2 \le M_t \le 2 \lceil t \rceil$. -/
theorem tsum_invShiftSq_le_and_bound {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) :
    ∑' n : ℕ, t / ((n : ℝ) + (L : ℝ)) ^ 2 ≤ (invShiftSqBound t L : ℝ) ∧
      invShiftSqBound t L ≤ 2 * Nat.ceil t :=
  ⟨tsum_invShiftSq_le ht hL, invShiftSqBound_le_two_mul_ceil ht hL⟩

end ShiftedInverseSquareSeries

section Example1

/-- Step-size scale factor $\Lambda = \lceil (\lambda (1 - \lambda))^{-1} \rceil$ for
$\lambda \in (0, 1)$. -/
noncomputable def stepScaleBound (lam : ℝ) : ℕ :=
  Nat.ceil (1 / (lam * (1 - lam)))

/-- Definitional equality for `stepScaleBound`. -/
theorem stepScaleBound_def :
    stepScaleBound = fun lam : ℝ ↦ Nat.ceil (1 / (lam * (1 - lam))) := by
  rfl

/-- Pointwise evaluation formula for `stepScaleBound`. -/
@[simp, grind =]
theorem stepScaleBound_apply (lam : ℝ) :
    stepScaleBound lam = Nat.ceil (1 / (lam * (1 - lam))) := by
  rfl

/-- For $\lambda \in (0, 1)$, the constant series $\sum_{n=0}^\infty \lambda (1 - \lambda)$
diverges with linear rate $\sigma_2(k) = k \Lambda$, where
$\Lambda = \lceil (\lambda (1 - \lambda))^{-1} \rceil$. -/
theorem isRateOfDivergence_const_stepScale {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    IsRateOfDivergence (fun _ ↦ lam * (1 - lam)) (fun k ↦ k * stepScaleBound lam) := by
  rw [isRateOfDivergence_iff]
  intro k
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hprod : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hΛ : 1 ≤ (stepScaleBound lam : ℝ) * (lam * (1 - lam)) := by
    rw [stepScaleBound_apply]
    have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / (lam * (1 - lam)))) hprod.le
    have hcancel : (1 / (lam * (1 - lam))) * (lam * (1 - lam)) = 1 :=
      div_mul_cancel₀ 1 hprod.ne'
    linarith
  have hmul : (k : ℝ) ≤ (k : ℝ) * ((stepScaleBound lam : ℝ) * (lam * (1 - lam))) :=
    le_mul_of_one_le_right (Nat.cast_nonneg k) hΛ
  push_cast
  nlinarith [hprod.le]

private lemma example1_error_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : ℕ} (hL : 1 ≤ L) (r_star : X) :
    IsSeriesCauchyModulus (fun n ↦ ‖(1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star‖)
        (fun k ↦ Nat.ceil ‖r_star‖ * (k + 1)) ∧
      ∑' n : ℕ, ‖(1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star‖ ≤
        ((2 * Nat.ceil ‖r_star‖ : ℕ) : ℝ) := by
  have hnorm_eq : (fun n : ℕ ↦ ‖(1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star‖) =
      fun n : ℕ ↦ ‖r_star‖ / ((n : ℝ) + (L : ℝ)) ^ 2 := by
    ext n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hnorm_eq]
  refine ⟨isSeriesCauchyModulus_invShiftSq (norm_nonneg r_star) hL, ?_⟩
  exact (tsum_invShiftSq_le (norm_nonneg r_star) hL).trans
    (Nat.cast_le.mpr (invShiftSqBound_le_two_mul_ceil (norm_nonneg r_star) hL))

private lemma example1_rate_identities (Λ : ℕ) (r_norm_ceil : ℕ) (Ω_star : ℕ → ℕ) :
    inexactKMRateT (fun k ↦ k * Λ) (fun k ↦ r_norm_ceil * (k + 1)) Ω_star =
        (fun k ↦ Λ * (Ω_star (2 * k + 1) + 8 * r_norm_ceil * (k + 1) + 1)) ∧
      inexactKMRate (fun k ↦ k * Λ) (fun k ↦ r_norm_ceil * (k + 1)) Ω_star =
        (fun k ↦ Λ * (Ω_star (4 * k + 3) + 16 * r_norm_ceil * (k + 1) + 1)) := by
  constructor
  · ext k
    rw [inexactKMRateT_apply]
    ring
  · ext k
    rw [inexactKMRate_apply, inexactKMRateT_apply]
    have hidx : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
    rw [hidx]
    ring

/-- Uniform rates $\Phi^*$ and $\Psi^*$ for Example 1 ($\alpha_n = 1 - \lambda$,
$\beta_n = \lambda$, $r_n = (n + L)^{-2} r^*$) in a uniformly convex normed space with modulus
$\eta$. -/
theorem rates_example1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {L : ℕ} (hL : 1 ≤ L) (r_star : X)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
          (inexactKMOmega η b (2 * Nat.ceil ‖r_star‖) (2 * k + 1) +
            8 * Nat.ceil ‖r_star‖ * (k + 1) + 1)) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
          (inexactKMOmega η b (2 * Nat.ceil ‖r_star‖) (4 * k + 3) +
            16 * Nat.ceil ‖r_star‖ * (k + 1) + 1)) := by
  obtain ⟨hC3, hM_r⟩ := example1_error_bounds hL r_star
  have hβ : ∀ _n : ℕ, lam ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨hlam.1.le, hlam.2.le⟩
  have hres := rates_inexactKM hη hT hβ hz (isRateOfDivergence_const_stepScale hlam)
    hC3 hM_r hb_pos hb
  obtain ⟨heqT, heq⟩ := example1_rate_identities (stepScaleBound lam) (Nat.ceil ‖r_star‖)
    (inexactKMOmega η b (2 * Nat.ceil ‖r_star‖))
  rwa [heqT, heq] at hres

/-- Refined uniform rates $\Phi^*$ and $\Psi^*$ for Example 1 when
$\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone on
$(0, 2]$. -/
theorem rates_example1_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η η_tilde : ℝ → ℝ} (hη : IsUniformConvexModulus X η)
    (hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, η ε = ε * η_tilde ε)
    (hmono : MonotoneOn η_tilde (Set.Ioc (0 : ℝ) 2))
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {L : ℕ} (hL : 1 ≤ L) (r_star : X)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
          (inexactKMOmegaSpecial η_tilde b (2 * Nat.ceil ‖r_star‖) (2 * k + 1) +
            8 * Nat.ceil ‖r_star‖ * (k + 1) + 1)) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
          (inexactKMOmegaSpecial η_tilde b (2 * Nat.ceil ‖r_star‖) (4 * k + 3) +
            16 * Nat.ceil ‖r_star‖ * (k + 1) + 1)) := by
  obtain ⟨hC3, hM_r⟩ := example1_error_bounds hL r_star
  have hβ : ∀ _n : ℕ, lam ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨hlam.1.le, hlam.2.le⟩
  have hres := rates_inexactKM_special hη hdecomp hmono hT hβ hz
    (isRateOfDivergence_const_stepScale hlam) hC3 hM_r hb_pos hb
  obtain ⟨heqT, heq⟩ := example1_rate_identities (stepScaleBound lam) (Nat.ceil ‖r_star‖)
    (inexactKMOmegaSpecial η_tilde b (2 * Nat.ceil ‖r_star‖))
  rwa [heqT, heq] at hres

/-- Quadratic rates of ($T$-)asymptotic regularity for Example 1 in a real inner product space. -/
theorem rates_example1_innerProductSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {L : ℕ} (hL : 1 ≤ L) (r_star : X)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦
          16 * stepScaleBound lam * (b + 2 * Nat.ceil ‖r_star‖) *
              (b + 4 * Nat.ceil ‖r_star‖ + 1) * (k + 1) ^ 2 +
            8 * stepScaleBound lam * Nat.ceil ‖r_star‖ * (k + 1) +
            stepScaleBound lam) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦
          64 * stepScaleBound lam * (b + 2 * Nat.ceil ‖r_star‖) *
              (b + 4 * Nat.ceil ‖r_star‖ + 1) * (k + 1) ^ 2 +
            16 * stepScaleBound lam * Nat.ceil ‖r_star‖ * (k + 1) +
            stepScaleBound lam) := by
  obtain ⟨hC3, hM_r⟩ := example1_error_bounds hL r_star
  have hβ : ∀ _n : ℕ, lam ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨hlam.1.le, hlam.2.le⟩
  have hres := rates_inexactKM_innerProductSpace hT hβ hz
    (isRateOfDivergence_const_stepScale hlam) hC3 hM_r hb_pos hb
  obtain ⟨heqT, heq⟩ := example1_rate_identities (stepScaleBound lam) (Nat.ceil ‖r_star‖)
    (inexactKMOmegaHilbert b (2 * Nat.ceil ‖r_star‖))
  rw [heqT, heq] at hres
  have hpolyT : (fun k ↦ stepScaleBound lam *
      (inexactKMOmegaHilbert b (2 * Nat.ceil ‖r_star‖) (2 * k + 1) +
        8 * Nat.ceil ‖r_star‖ * (k + 1) + 1)) =
      fun k ↦
        16 * stepScaleBound lam * (b + 2 * Nat.ceil ‖r_star‖) *
            (b + 4 * Nat.ceil ‖r_star‖ + 1) * (k + 1) ^ 2 +
          8 * stepScaleBound lam * Nat.ceil ‖r_star‖ * (k + 1) +
          stepScaleBound lam := by
    ext k
    rw [inexactKMOmegaHilbert_apply]
    ring
  have hpoly : (fun k ↦ stepScaleBound lam *
      (inexactKMOmegaHilbert b (2 * Nat.ceil ‖r_star‖) (4 * k + 3) +
        16 * Nat.ceil ‖r_star‖ * (k + 1) + 1)) =
      fun k ↦
        64 * stepScaleBound lam * (b + 2 * Nat.ceil ‖r_star‖) *
            (b + 4 * Nat.ceil ‖r_star‖ + 1) * (k + 1) ^ 2 +
          16 * stepScaleBound lam * Nat.ceil ‖r_star‖ * (k + 1) +
          stepScaleBound lam := by
    ext k
    rw [inexactKMOmegaHilbert_apply]
    ring
  rwa [hpolyT, hpoly] at hres

/-- Error-free Hilbert-space specialization ($r^* = 0$) of Example 1, giving the quadratic
Krasnoselskii--Mann rates $\Phi^*(k) = 16 \Lambda b (b + 1)(k + 1)^2 + \Lambda$ and
$\Psi^*(k) = 64 \Lambda b (b + 1)(k + 1)^2 + \Lambda$. -/
theorem rates_example1_innerProductSpace_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {L : ℕ} (hL : 1 ≤ L)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • (0 : X)) x)
        (fun k ↦ 16 * stepScaleBound lam * b * (b + 1) * (k + 1) ^ 2 + stepScaleBound lam) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ 1 - lam) (fun _ ↦ lam)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • (0 : X)) x)
        (fun k ↦ 64 * stepScaleBound lam * b * (b + 1) * (k + 1) ^ 2 + stepScaleBound lam) := by
  have hres := rates_example1_innerProductSpace hT hlam hL (0 : X) hz hb_pos hb
  simpa [norm_zero] using hres

end Example1

section Example2

/-- Parameter-range bounds for Example 2 ($\alpha_n = \lambda$,
$\beta_n = 1 - \lambda - (n + J)^{-2}$ with $J \ge 2$ and
$\lambda \in (0, (J^2 - 1) / J^2)$): for every $n \in \mathbb{N}$, $\alpha_n \in [0, 1]$,
$\beta_n \ge (J^2 - 1) / J^2 - \lambda > 0$, $\beta_n \in [0, 1]$, and
$0 < \alpha_n + \beta_n = 1 - (n + J)^{-2} < 1$. -/
theorem example2_param_bounds {J : ℕ} (hJ : 2 ≤ J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2)) (n : ℕ) :
    lam ∈ Set.Icc (0 : ℝ) 1 ∧
      ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 - lam ≤ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2 ∧
      0 < ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 - lam ∧
      1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < lam + (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2) ∧
      lam + (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2) < 1 := by
  have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ_sq : (4 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
  have hfrac_lt_one : ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hlam_lt_one : lam < 1 := hlam.2.trans hfrac_lt_one
  have hnJ_ge : (J : ℝ) ≤ (n : ℝ) + (J : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnJ_sq : (J : ℝ) ^ 2 ≤ ((n : ℝ) + (J : ℝ)) ^ 2 := by nlinarith
  have hinv_le : 1 / ((n : ℝ) + (J : ℝ)) ^ 2 ≤ 1 / (J : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hnJ_sq
  have hinv_pos : 0 < 1 / ((n : ℝ) + (J : ℝ)) ^ 2 := by positivity
  have hinv_lt_one : 1 / ((n : ℝ) + (J : ℝ)) ^ 2 < 1 :=
    hinv_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hβ0_eq : 1 - lam - 1 / (J : ℝ) ^ 2 = ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 - lam := by
    field_simp [(by positivity : (J : ℝ) ^ 2 ≠ 0)]
    ring
  have hβ_ge : ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 - lam ≤
      1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2 := by linarith
  have hβ0_pos : 0 < ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 - lam := sub_pos.mpr hlam.2
  refine ⟨⟨hlam.1.le, hlam_lt_one.le⟩, hβ_ge, hβ0_pos,
    ⟨by linarith, by linarith [hlam.1, hinv_pos]⟩, by linarith, by linarith⟩

/-- Divergence-rate claim for Example 2: `(C2)` holds with rate of divergence
$\sigma_2(n) = \Lambda (n + 2) - 1$, where $\Lambda = \lceil (\lambda (1 - \lambda))^{-1} \rceil$.
-/
theorem isRateOfDivergence_example2 {J : ℕ} (hJ : 2 ≤ J) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2)) :
    IsRateOfDivergence
      (fun i ↦ (lam * (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) /
        (lam + (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)))
      (fun n ↦ stepScaleBound lam * (n + 2) - 1) := by
  rw [isRateOfDivergence_iff]
  intro n
  have hbounds := fun i ↦ example2_param_bounds hJ hlam i
  have hlam_lt_one : lam < 1 := by
    have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hfrac : ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 < 1 :=
      (div_lt_one (by nlinarith)).mpr (by linarith)
    exact hlam.2.trans hfrac
  have hprod_pos : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam_lt_one)
  have hΛ_pos : 1 ≤ stepScaleBound lam := by
    rw [stepScaleBound_apply]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  set N : ℕ := stepScaleBound lam * (n + 2) - 1
  have hN1 : N + 1 = stepScaleBound lam * (n + 2) := by
    dsimp only [N]
    have hpos : 1 ≤ stepScaleBound lam * (n + 2) := Nat.mul_pos hΛ_pos (by omega)
    omega
  have hterm_ge : ∀ i : ℕ, lam * (1 - lam) - lam * (1 / ((i : ℝ) + (J : ℝ)) ^ 2) ≤
      (lam * (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) /
        (lam + (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) := by
    intro i
    obtain ⟨hα, _, _, hβ, hpos, hlt1⟩ := hbounds i
    have hnum_nn : 0 ≤ lam * (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2) :=
      mul_nonneg hα.1 hβ.1
    calc lam * (1 - lam) - lam * (1 / ((i : ℝ) + (J : ℝ)) ^ 2)
        = (lam * (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) / 1 := by ring
      _ ≤ (lam * (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) /
            (lam + (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) :=
          div_le_div_of_nonneg_left hnum_nn hpos hlt1.le
  have hsum_ge : ∑ i ∈ Finset.range (N + 1),
      (lam * (1 - lam) - lam * (1 / ((i : ℝ) + (J : ℝ)) ^ 2)) ≤
      ∑ i ∈ Finset.range (N + 1),
        (lam * (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) /
          (lam + (1 - lam - 1 / ((i : ℝ) + (J : ℝ)) ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ hterm_ge i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_ge
  have hinv_sum_le : ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i : ℝ) + (J : ℝ)) ^ 2 ≤ 2 := by
    have hC := isSeriesCauchyModulus_invShiftSq (t := 1) zero_le_one (by omega : 1 ≤ J)
    have htsum : ∑' i : ℕ, (1 : ℝ) / ((i : ℝ) + (J : ℝ)) ^ 2 ≤ (2 : ℝ) := by
      calc ∑' i : ℕ, (1 : ℝ) / ((i : ℝ) + (J : ℝ)) ^ 2
          ≤ (invShiftSqBound 1 J : ℝ) := tsum_invShiftSq_le zero_le_one (by omega : 1 ≤ J)
        _ ≤ ((2 * Nat.ceil (1 : ℝ) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (invShiftSqBound_le_two_mul_ceil zero_le_one (by omega : 1 ≤ J))
        _ = 2 := by norm_num
    exact sum_le_of_isSeriesCauchyModulus_of_tsum_le (fun _ ↦ by positivity) hC htsum _
  have hΛ_ge : 1 ≤ (stepScaleBound lam : ℝ) * (lam * (1 - lam)) := by
    rw [stepScaleBound_apply]
    have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / (lam * (1 - lam)))) hprod_pos.le
    have hcancel : (1 / (lam * (1 - lam))) * (lam * (1 - lam)) = 1 :=
      div_mul_cancel₀ 1 hprod_pos.ne'
    linarith
  have hN1_real : ((N + 1 : ℕ) : ℝ) * (lam * (1 - lam)) ≥ (n : ℝ) + 2 := by
    rw [hN1]
    have hm := mul_le_mul_of_nonneg_left hΛ_ge (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)
    push_cast
    linarith [show ((n : ℝ) + 2) * ((stepScaleBound lam : ℝ) * (lam * (1 - lam))) =
      ((stepScaleBound lam : ℝ) * ((n : ℝ) + 2)) * (lam * (1 - lam)) by ring]
  have hlam_sum : lam * (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i : ℝ) + (J : ℝ)) ^ 2) ≤
      2 * lam := by nlinarith [hlam.1]
  linarith

private lemma example2_series_and_rate_identities {X : Type*} [NormedAddCommGroup X]
    {J b : ℕ} (hJ : 2 ≤ J) (hb_pos : 1 ≤ b)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (r_star : X) (Ω : ℕ → ℕ) :
    IsSeriesCauchyModulus
        (fun n ↦ 1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) (fun k ↦ k + 1) ∧
      ∑' n : ℕ, (1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) ≤ ((2 : ℕ) : ℝ) ∧
      genKMRateT (fun k ↦ k + 1) (fun n ↦ stepScaleBound lam * (n + 2) - 1)
          (fun k ↦ Nat.ceil ‖r_star‖ * (k + 1)) Ω (4 * b + 2 * Nat.ceil ‖r_star‖) =
        (fun k ↦ stepScaleBound lam * Ω (2 * k + 1) +
          16 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) ∧
      genKMRate (fun k ↦ k + 1) (fun n ↦ stepScaleBound lam * (n + 2) - 1)
          (fun k ↦ Nat.ceil ‖r_star‖ * (k + 1)) Ω (4 * b + 2 * Nat.ceil ‖r_star‖) =
        (fun k ↦ stepScaleBound lam * Ω (4 * k + 3) +
          32 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) := by
  have h1_eq : (fun n : ℕ ↦ 1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (J : ℝ)) ^ 2 := by ext n; ring
  have hmod_eq : invShiftSqModulus (1 : ℝ) = fun k ↦ k + 1 := by
    ext k; simp [invShiftSqModulus_apply]
  have hC1 : IsSeriesCauchyModulus
      (fun n ↦ 1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) (fun k ↦ k + 1) := by
    rw [h1_eq, ← hmod_eq]
    exact isSeriesCauchyModulus_invShiftSq zero_le_one (by omega : 1 ≤ J)
  have hM_αβ : ∑' n : ℕ, (1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) ≤ ((2 : ℕ) : ℝ) := by
    rw [h1_eq]
    calc ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + (J : ℝ)) ^ 2
        ≤ (invShiftSqBound 1 J : ℝ) := tsum_invShiftSq_le zero_le_one (by omega : 1 ≤ J)
      _ ≤ ((2 * Nat.ceil (1 : ℝ) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (invShiftSqBound_le_two_mul_ceil zero_le_one (by omega : 1 ≤ J))
      _ = ((2 : ℕ) : ℝ) := by norm_num
  have hprod_pos : 0 < lam * (1 - lam) := mul_pos hlam_pos (sub_pos.mpr hlam_lt)
  have hΛ_pos : 1 ≤ stepScaleBound lam := by
    rw [stepScaleBound_apply]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  set R : ℕ := Nat.ceil ‖r_star‖
  set Λ : ℕ := stepScaleBound lam
  have hrateT : genKMRateT (fun k ↦ k + 1) (fun n ↦ Λ * (n + 2) - 1)
      (fun k ↦ R * (k + 1)) Ω (4 * b + 2 * R) =
      fun k ↦ Λ * Ω (2 * k + 1) + 16 * Λ * (2 * b + R) * (k + 1) + 3 * Λ - 1 := by
    ext k
    rw [genKMRateT_apply]
    have hM_pos : 1 ≤ 8 * (4 * b + 2 * R) * (k + 1) := by nlinarith
    have hs1 : (8 * (4 * b + 2 * R) * (k + 1) - 1) + 1 = 16 * (2 * b + R) * (k + 1) := by
      have hm : 8 * (4 * b + 2 * R) * (k + 1) = 16 * (2 * b + R) * (k + 1) := by ring
      omega
    have hs3 : R * (8 * k + 7 + 1) = 8 * R * (k + 1) := by ring
    have hmax : max ((8 * (4 * b + 2 * R) * (k + 1) - 1) + 1) (R * (8 * k + 7 + 1)) =
        16 * (2 * b + R) * (k + 1) := by
      rw [hs1, hs3]
      exact max_eq_left (by nlinarith)
    rw [hmax]
    have hmul : Λ * (Ω (2 * k + 1) + 16 * (2 * b + R) * (k + 1) + 1 + 2) =
        Λ * Ω (2 * k + 1) + 16 * Λ * (2 * b + R) * (k + 1) + 3 * Λ := by ring
    rw [hmul]
  have hrate : genKMRate (fun k ↦ k + 1) (fun n ↦ Λ * (n + 2) - 1)
      (fun k ↦ R * (k + 1)) Ω (4 * b + 2 * R) =
      fun k ↦ Λ * Ω (4 * k + 3) + 32 * Λ * (2 * b + R) * (k + 1) + 3 * Λ - 1 := by
    ext k
    rw [genKMRate_apply, hrateT]
    dsimp only
    have hidx : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
    have hlin : 16 * Λ * (2 * b + R) * (2 * k + 1 + 1) = 32 * Λ * (2 * b + R) * (k + 1) := by ring
    rw [hidx, hlin]
  exact ⟨hC1, hM_αβ, hrateT, hrate⟩

private lemma example2_all_hyps {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J L b : ℕ} (hJ : 2 ≤ J) (hL : 1 ≤ L) (hb_pos : 1 ≤ b)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2))
    (r_star : X) (Ω : ℕ → ℕ) :
    (∀ _ : ℕ, lam ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, lam + (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2) ≤ 1) ∧
      (∀ n : ℕ, 0 < lam + (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) ∧
      IsSeriesCauchyModulus
        (fun n ↦ 1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) (fun k ↦ k + 1) ∧
      ∑' n : ℕ, (1 - lam - (1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)) ≤ ((2 : ℕ) : ℝ) ∧
      IsSeriesCauchyModulus (fun n ↦ ‖(1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star‖)
        (fun k ↦ Nat.ceil ‖r_star‖ * (k + 1)) ∧
      ∑' n : ℕ, ‖(1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star‖ ≤
        ((2 * Nat.ceil ‖r_star‖ : ℕ) : ℝ) ∧
      genKMRateT (fun k ↦ k + 1) (fun n ↦ stepScaleBound lam * (n + 2) - 1)
          (fun k ↦ Nat.ceil ‖r_star‖ * (k + 1)) Ω (4 * b + 2 * Nat.ceil ‖r_star‖) =
        (fun k ↦ stepScaleBound lam * Ω (2 * k + 1) +
          16 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) ∧
      genKMRate (fun k ↦ k + 1) (fun n ↦ stepScaleBound lam * (n + 2) - 1)
          (fun k ↦ Nat.ceil ‖r_star‖ * (k + 1)) Ω (4 * b + 2 * Nat.ceil ‖r_star‖) =
        (fun k ↦ stepScaleBound lam * Ω (4 * k + 3) +
          32 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) := by
  have hbounds := fun n ↦ example2_param_bounds hJ hlam n
  have hlam_lt : lam < 1 := by
    have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hf : ((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2 < 1 :=
      (div_lt_one (by nlinarith)).mpr (by linarith)
    exact hlam.2.trans hf
  obtain ⟨hC1, hM_αβ, hrateT, hrate⟩ :=
    example2_series_and_rate_identities hJ hb_pos lam hlam.1 hlam_lt r_star Ω
  obtain ⟨hC3, hM_r⟩ := example1_error_bounds hL r_star
  exact ⟨fun n ↦ (hbounds n).1, fun n ↦ (hbounds n).2.2.2.1,
    fun n ↦ (hbounds n).2.2.2.2.2.le, fun n ↦ (hbounds n).2.2.2.2.1,
    hC1, hM_αβ, hC3, hM_r, hrateT, hrate⟩

/-- Uniform rates $\Phi$ and $\Psi$ for Example 2 ($\alpha_n = \lambda$,
$\beta_n = 1 - \lambda - (n + J)^{-2}$, $r_n = (n + L)^{-2} r^*$) in a uniformly convex normed
space with modulus $\eta$. -/
theorem rates_example2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ → ℝ} (hη : IsUniformConvexModulus X η) {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {J L : ℕ} (hJ : 2 ≤ J) (hL : 1 ≤ L)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2)) (r_star : X)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ lam) (fun n ↦ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
            genKMOmega η b 2 (2 * Nat.ceil ‖r_star‖)
              (3 * b + 2 * Nat.ceil ‖r_star‖) (2 * k + 1) +
          16 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ lam) (fun n ↦ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
            genKMOmega η b 2 (2 * Nat.ceil ‖r_star‖)
              (3 * b + 2 * Nat.ceil ‖r_star‖) (4 * k + 3) +
          32 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) := by
  obtain ⟨hα, hβ, hαβ, hpos, hC1, hM_αβ, hC3, hM_r, hrateT, hrate⟩ :=
    example2_all_hyps hJ hL hb_pos hlam r_star
      (genKMOmega η b 2 (2 * Nat.ceil ‖r_star‖) (3 * b + 2 * Nat.ceil ‖r_star‖))
  have hmain := rates_genKM hη hT hα hβ hαβ hz hC1 hpos
    (isRateOfDivergence_example2 hJ hlam) hC3 hM_αβ hM_r hb_pos hb
    (M₀ := 3 * b + 2 * Nat.ceil ‖r_star‖) (M := 4 * b + 2 * Nat.ceil ‖r_star‖)
    (by omega) (by omega)
  rwa [hrateT, hrate] at hmain

/-- Refined uniform rates $\Phi$ and $\Psi$ for Example 2 when
$\eta(\varepsilon) = \varepsilon \tilde{\eta}(\varepsilon)$ with $\tilde{\eta}$ monotone on
$(0, 2]$. -/
theorem rates_example2_special {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η η_tilde : ℝ → ℝ} (hη : IsUniformConvexModulus X η)
    (hdecomp : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, η ε = ε * η_tilde ε)
    (hmono : MonotoneOn η_tilde (Set.Ioc (0 : ℝ) 2))
    {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {J L : ℕ} (hJ : 2 ≤ J) (hL : 1 ≤ L)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2)) (r_star : X)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ lam) (fun n ↦ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
            genKMOmegaSpecial η_tilde b 2 (2 * Nat.ceil ‖r_star‖)
              (3 * b + 2 * Nat.ceil ‖r_star‖) (2 * k + 1) +
          16 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ lam) (fun n ↦ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦ stepScaleBound lam *
            genKMOmegaSpecial η_tilde b 2 (2 * Nat.ceil ‖r_star‖)
              (3 * b + 2 * Nat.ceil ‖r_star‖) (4 * k + 3) +
          32 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
          3 * stepScaleBound lam - 1) := by
  obtain ⟨hα, hβ, hαβ, hpos, hC1, hM_αβ, hC3, hM_r, hrateT, hrate⟩ :=
    example2_all_hyps hJ hL hb_pos hlam r_star
      (genKMOmegaSpecial η_tilde b 2 (2 * Nat.ceil ‖r_star‖) (3 * b + 2 * Nat.ceil ‖r_star‖))
  have hmain := rates_genKM_special hη hdecomp hmono hT hα hβ hαβ hz hC1 hpos
    (isRateOfDivergence_example2 hJ hlam) hC3 hM_αβ hM_r hb_pos hb
    (M₀ := 3 * b + 2 * Nat.ceil ‖r_star‖) (M := 4 * b + 2 * Nat.ceil ‖r_star‖)
    (by omega) (by omega)
  rwa [hrateT, hrate] at hmain

/-- Quadratic rates of ($T$-)asymptotic regularity for Example 2 in a real inner product space,
with $M_1 = (3 b + 2 \lceil \|r^*\| \rceil)(5 b + 4 \lceil \|r^*\| \rceil + 1)$ and
$M_2 = 2 b + \lceil \|r^*\| \rceil$. -/
theorem rates_example2_innerProductSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : X → X} (hT : IsNonexpansiveOn Set.univ T)
    {J L : ℕ} (hJ : 2 ≤ J) (hL : 1 ≤ L)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (((J : ℝ) ^ 2 - 1) / (J : ℝ) ^ 2)) (r_star : X)
    {x z : X} (hz : z ∈ Function.fixedPoints T)
    {b : ℕ} (hb_pos : 1 ≤ b) (hb : max ‖x - z‖ ‖z‖ ≤ (b : ℝ)) :
    IsRateOfTAsymptoticRegularity T
        (genKM T (fun _ ↦ lam) (fun n ↦ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦
          16 * stepScaleBound lam *
              ((3 * b + 2 * Nat.ceil ‖r_star‖) * (5 * b + 4 * Nat.ceil ‖r_star‖ + 1)) *
              (k + 1) ^ 2 +
            16 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
            3 * stepScaleBound lam - 1) ∧
      IsRateOfAsymptoticRegularity
        (genKM T (fun _ ↦ lam) (fun n ↦ 1 - lam - 1 / ((n : ℝ) + (J : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (L : ℝ)) ^ 2) • r_star) x)
        (fun k ↦
          64 * stepScaleBound lam *
              ((3 * b + 2 * Nat.ceil ‖r_star‖) * (5 * b + 4 * Nat.ceil ‖r_star‖ + 1)) *
              (k + 1) ^ 2 +
            32 * stepScaleBound lam * (2 * b + Nat.ceil ‖r_star‖) * (k + 1) +
            3 * stepScaleBound lam - 1) := by
  obtain ⟨hα, hβ, hαβ, hpos, hC1, hM_αβ, hC3, hM_r, hrateT, hrate⟩ :=
    example2_all_hyps hJ hL hb_pos hlam r_star
      (genKMOmegaHilbert b 2 (2 * Nat.ceil ‖r_star‖) (3 * b + 2 * Nat.ceil ‖r_star‖))
  have hmain := rates_genKM_innerProductSpace hT hα hβ hαβ hz hC1 hpos
    (isRateOfDivergence_example2 hJ hlam) hC3 hM_αβ hM_r hb_pos hb
    (M₀ := 3 * b + 2 * Nat.ceil ‖r_star‖) (M := 4 * b + 2 * Nat.ceil ‖r_star‖)
    (by omega) (by omega)
  rw [hrateT, hrate] at hmain
  set R : ℕ := Nat.ceil ‖r_star‖
  set Λ : ℕ := stepScaleBound lam
  have hpolyT : (fun k ↦ Λ * genKMOmegaHilbert b 2 (2 * R) (3 * b + 2 * R) (2 * k + 1) +
      16 * Λ * (2 * b + R) * (k + 1) + 3 * Λ - 1) =
      fun k ↦ 16 * Λ * ((3 * b + 2 * R) * (5 * b + 4 * R + 1)) * (k + 1) ^ 2 +
        16 * Λ * (2 * b + R) * (k + 1) + 3 * Λ - 1 := by
    ext k
    rw [genKMOmegaHilbert_apply]
    congr 1
    ring
  have hpoly : (fun k ↦ Λ * genKMOmegaHilbert b 2 (2 * R) (3 * b + 2 * R) (4 * k + 3) +
      32 * Λ * (2 * b + R) * (k + 1) + 3 * Λ - 1) =
      fun k ↦ 64 * Λ * ((3 * b + 2 * R) * (5 * b + 4 * R + 1)) * (k + 1) ^ 2 +
        32 * Λ * (2 * b + R) * (k + 1) + 3 * Λ - 1 := by
    ext k
    rw [genKMOmegaHilbert_apply]
    congr 1
    ring
  rwa [hpolyT, hpoly] at hmain

end Example2

section InfiniteDimensionalHilbertWitness

private lemma isNonexpansiveOn_neg_lp :
    IsNonexpansiveOn Set.univ (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v) := by
  rw [isNonexpansiveOn_iff]
  intro u _ v _
  rw [neg_sub_neg, norm_sub_rev]

private lemma mem_fixedPoints_neg_lp_zero :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      Function.fixedPoints (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v) := by
  change -(0 : lp (fun _ : ℕ ↦ ℝ) 2) = 0
  exact neg_zero

private lemma neg_lp_unit_bounds :
    ‖(lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 ∧
      max ‖(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) - 0‖
        ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ ((1 : ℕ) : ℝ) ∧
      stepScaleBound (1 / 2 : ℝ) = 4 := by
  have he₀ : ‖(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  have he₁ : ‖(lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  refine ⟨he₁, ?_, ?_⟩
  · rw [sub_zero, he₀, norm_zero]; norm_num
  · rw [stepScaleBound_apply]; norm_num

/-- On the infinite-dimensional Hilbert space $\ell^2(\mathbb{N})$, the unaveraged Picard iterates
$T^{[n]}(e_0)$ of the reflection $T(v) = -v$ at $e_0 = \mathrm{single}(0, 1)$ fail to be
asymptotically regular (`‖T^[n+1] e₀ - T^[n] e₀‖ = 2` for every $n$). -/
theorem not_isAsymptoticallyRegular_picard_neg_lp :
    ¬ IsAsymptoticallyRegular
      (fun n ↦ (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)^[n] (lp.single 2 0 (1 : ℝ))) := by
  rw [isAsymptoticallyRegular_iff_norm_succ_sub]
  set T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun v ↦ -v
  set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    norm_num
  have hconst : ∀ n : ℕ, ‖T^[n + 1] e₀ - T^[n] e₀‖ = 2 := by
    intro n
    induction n with
    | zero =>
      change ‖-e₀ - e₀‖ = 2
      rw [show -e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, he₀_norm]
      norm_num
    | succ n ih =>
      have h1 : T^[n + 2] e₀ = -(T^[n + 1] e₀) := Function.iterate_succ_apply' T (n + 1) e₀
      have h2 : T^[n + 1] e₀ = -(T^[n] e₀) := Function.iterate_succ_apply' T n e₀
      calc ‖T^[n + 2] e₀ - T^[n + 1] e₀‖
          = ‖-(T^[n + 1] e₀) - -(T^[n] e₀)‖ := by rw [h1]; nth_rw 2 [h2]
        _ = ‖T^[n + 1] e₀ - T^[n] e₀‖ := by rw [neg_sub_neg, norm_sub_rev]
        _ = 2 := ih
  intro htend
  have hfun : (fun n : ℕ ↦ ‖T^[n + 1] e₀ - T^[n] e₀‖) = fun _ : ℕ ↦ (2 : ℝ) := by
    ext n; exact hconst n
  rw [hfun] at htend
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at heq

/-- Concrete infinite-dimensional instantiation of Example 1 on $\ell^2(\mathbb{N})$ for the
reflection $T(v) = -v$ with $\lambda = 1 / 2$, $L = 1$, $x_0 = e_0$, and $r^* = e_1$, yielding
closed-form quadratic rates $\Phi^*(k) = 1152 (k + 1)^2 + 32 (k + 1) + 4$ and
$\Psi^*(k) = 4608 (k + 1)^2 + 64 (k + 1) + 4$. -/
theorem rates_example1_neg_lp :
    IsRateOfTAsymptoticRegularity
        (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)
        (genKM (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)
          (fun _ ↦ 1 - (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
          (fun n ↦ (1 / ((n : ℝ) + (1 : ℝ)) ^ 2) • lp.single 2 1 (1 : ℝ))
          (lp.single 2 0 (1 : ℝ)))
        (fun k ↦ 1152 * (k + 1) ^ 2 + 32 * (k + 1) + 4) ∧
      IsRateOfAsymptoticRegularity
        (genKM (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)
          (fun _ ↦ 1 - (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
          (fun n ↦ (1 / ((n : ℝ) + (1 : ℝ)) ^ 2) • lp.single 2 1 (1 : ℝ))
          (lp.single 2 0 (1 : ℝ)))
        (fun k ↦ 4608 * (k + 1) ^ 2 + 64 * (k + 1) + 4) := by
  obtain ⟨he₁, hb, hΛ⟩ := neg_lp_unit_bounds
  have hres := rates_example1_innerProductSpace isNonexpansiveOn_neg_lp
    (lam := (1 / 2 : ℝ)) (by norm_num) (L := 1) le_rfl (lp.single 2 1 (1 : ℝ))
    mem_fixedPoints_neg_lp_zero (b := 1) le_rfl hb
  rw [he₁, Nat.ceil_one, hΛ] at hres
  have h1 : (fun k : ℕ ↦ 16 * 4 * (1 + 2 * 1) * (1 + 4 * 1 + 1) * (k + 1) ^ 2 +
      8 * 4 * 1 * (k + 1) + 4) = fun k ↦ 1152 * (k + 1) ^ 2 + 32 * (k + 1) + 4 := by
    ext k; ring
  have h2 : (fun k : ℕ ↦ 64 * 4 * (1 + 2 * 1) * (1 + 4 * 1 + 1) * (k + 1) ^ 2 +
      16 * 4 * 1 * (k + 1) + 4) = fun k ↦ 4608 * (k + 1) ^ 2 + 64 * (k + 1) + 4 := by
    ext k; ring
  rw [Nat.cast_one] at hres
  rwa [h1, h2] at hres

/-- Concrete infinite-dimensional instantiation of Example 2 on $\ell^2(\mathbb{N})$ for the
reflection $T(v) = -v$ with $\lambda = 1 / 2$, $J = 2$, $L = 1$, $x_0 = e_0$, and $r^* = e_1$,
yielding closed-form quadratic rates $\Phi(k) = 3200 (k + 1)^2 + 192 (k + 1) + 11$ and
$\Psi(k) = 12800 (k + 1)^2 + 384 (k + 1) + 11$. -/
theorem rates_example2_neg_lp :
    IsRateOfTAsymptoticRegularity
        (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)
        (genKM (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)
          (fun _ ↦ (1 / 2 : ℝ))
          (fun n ↦ 1 - (1 / 2 : ℝ) - 1 / ((n : ℝ) + (2 : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (1 : ℝ)) ^ 2) • lp.single 2 1 (1 : ℝ))
          (lp.single 2 0 (1 : ℝ)))
        (fun k ↦ 3200 * (k + 1) ^ 2 + 192 * (k + 1) + 11) ∧
      IsRateOfAsymptoticRegularity
        (genKM (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -v)
          (fun _ ↦ (1 / 2 : ℝ))
          (fun n ↦ 1 - (1 / 2 : ℝ) - 1 / ((n : ℝ) + (2 : ℝ)) ^ 2)
          (fun n ↦ (1 / ((n : ℝ) + (1 : ℝ)) ^ 2) • lp.single 2 1 (1 : ℝ))
          (lp.single 2 0 (1 : ℝ)))
        (fun k ↦ 12800 * (k + 1) ^ 2 + 384 * (k + 1) + 11) := by
  obtain ⟨he₁, hb, hΛ⟩ := neg_lp_unit_bounds
  have hres := rates_example2_innerProductSpace isNonexpansiveOn_neg_lp
    (J := 2) le_rfl (L := 1) le_rfl (lam := (1 / 2 : ℝ)) (by norm_num)
    (lp.single 2 1 (1 : ℝ)) mem_fixedPoints_neg_lp_zero (b := 1) le_rfl hb
  rw [he₁, Nat.ceil_one, hΛ] at hres
  have h1 : (fun k : ℕ ↦ 16 * 4 * ((3 * 1 + 2 * 1) * (5 * 1 + 4 * 1 + 1)) * (k + 1) ^ 2 +
      16 * 4 * (2 * 1 + 1) * (k + 1) + 3 * 4 - 1) =
      fun k ↦ 3200 * (k + 1) ^ 2 + 192 * (k + 1) + 11 := by
    ext k
    have hc : 16 * 4 * ((3 * 1 + 2 * 1) * (5 * 1 + 4 * 1 + 1)) * (k + 1) ^ 2 +
        16 * 4 * (2 * 1 + 1) * (k + 1) + 3 * 4 =
        3200 * (k + 1) ^ 2 + 192 * (k + 1) + 12 := by ring
    rw [hc]
    omega
  have h2 : (fun k : ℕ ↦ 64 * 4 * ((3 * 1 + 2 * 1) * (5 * 1 + 4 * 1 + 1)) * (k + 1) ^ 2 +
      32 * 4 * (2 * 1 + 1) * (k + 1) + 3 * 4 - 1) =
      fun k ↦ 12800 * (k + 1) ^ 2 + 384 * (k + 1) + 11 := by
    ext k
    have hc : 64 * 4 * ((3 * 1 + 2 * 1) * (5 * 1 + 4 * 1 + 1)) * (k + 1) ^ 2 +
        32 * 4 * (2 * 1 + 1) * (k + 1) + 3 * 4 =
        12800 * (k + 1) ^ 2 + 384 * (k + 1) + 12 := by ring
    rw [hc]
    omega
  simp only [Nat.cast_one, Nat.cast_ofNat] at hres
  rwa [h1, h2] at hres

end InfiniteDimensionalHilbertWitness

end Papers.arxiv_2501_09523
