module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi He, Peiran Yu, Ziyi Chen, Heng Huang,
   "Revisiting Convergence: Shuffling Complexity Beyond Lipschitz Smoothness", arXiv:2507.08913
   (v1), https://arxiv.org/abs/2507.08913. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08913.Algorithm

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Nonconvex Convergence Analysis for Random Reshuffling and Arbitrary Shuffling

Nonconvex convergence guarantees for shuffling-type gradient methods under subquadratic
generalized $\ell$-smoothness and affine bounded gradient variance
(`icml_2025.tex`, `arXiv:2507.08913v1`), formalized under
standard Lean axioms:

- **Random reshuffling drift and stopping-time bounds**: `expected_epoch_drift_sq_le`,
  `expected_sum_epoch_diff_sq_unweighted_le`, `expected_sum_epoch_diff_sq_le`,
  `expected_stopped_excess_add_grad_sq_le`, `expected_stopped_excess_le`, and `prob_escape_le`.
- **Random reshuffling main theorem**: `nonconvex_random_reshuffling`.
- **Arbitrary shuffling drift and main theorem**: `sum_epoch_drift_sq_le`,
  `sum_epoch_drift_sq_le_of_hasLipschitzGrad`, `escapeTime_eq_of_arbitrary_shuffling`, and
  `nonconvex_arbitrary_shuffling`.
- **Intended-domain non-vacuity witness**: `nonconvex_hypotheses_nonempty`.

## Main declarations

- `Papers.arxiv_2507_08913.expected_epoch_drift_sq_le`
- `Papers.arxiv_2507_08913.expected_sum_epoch_diff_sq_unweighted_le`
- `Papers.arxiv_2507_08913.expected_sum_epoch_diff_sq_le`
- `Papers.arxiv_2507_08913.expected_stopped_excess_add_grad_sq_le`
- `Papers.arxiv_2507_08913.expected_stopped_excess_le`
- `Papers.arxiv_2507_08913.prob_escape_le`
- `Papers.arxiv_2507_08913.nonconvex_random_reshuffling`
- `Papers.arxiv_2507_08913.sum_epoch_drift_sq_le`
- `Papers.arxiv_2507_08913.sum_epoch_drift_sq_le_of_hasLipschitzGrad`
- `Papers.arxiv_2507_08913.escapeTime_eq_of_arbitrary_shuffling`
- `Papers.arxiv_2507_08913.nonconvex_arbitrary_shuffling`
- `Papers.arxiv_2507_08913.nonconvex_hypotheses_nonempty`

## Source correspondence

From `icml_2025.tex` (`arXiv:2507.08913v1`):
- Equation (8) (`icml_2025.tex:800-802`): `expected_epoch_drift_sq_le`,
  `expected_sum_epoch_diff_sq_unweighted_le`, `expected_sum_epoch_diff_sq_le`.
- Lemma A.5 and stopped Lyapunov inequality (`icml_2025.tex:746-816`):
  `expected_stopped_excess_add_grad_sq_le`, `expected_stopped_excess_le`.
- Lemma A.6 (`icml_2025.tex:820-831`): `prob_escape_le`.
- Theorem 4.4 (`icml_2025.tex:311-316`, proof `836-861`):
  `nonconvex_random_reshuffling`.
- Lemma A.7 (`icml_2025.tex:897-901`): `sum_epoch_drift_sq_le`,
  `sum_epoch_drift_sq_le_of_hasLipschitzGrad`.
- Theorem 4.6 (`icml_2025.tex:329-333`, proof `903-924`):
  `escapeTime_eq_of_arbitrary_shuffling`, `nonconvex_arbitrary_shuffling`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2507_08913

/-! ### Private algebraic and prefix-sum helpers -/

section Helpers

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 := (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg (a + b + c)) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma sum_range_cast_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_fin_cast_le_sq_div_two (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) n, sum_range_cast_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma sum_range_cast_sq_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_fin_cast_sq_le_cube_div_three (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) n, sum_range_cast_sq_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    nlinarith [sq_nonneg (n : ℝ)]

private lemma sum_gradient_sub_eq_zero {d n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (gradient (f i) w - gradient (finiteSumObj f) w) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n, gradient_finiteSumObj f w fun i ↦ hf i w,
    smul_inv_smul₀ hn0, sub_self]

private noncomputable def prefixCenterNormSq {d n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, if 0 < (k : ℕ) then
    ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ),
      (gradient (f (π (Fin.castLE k.isLt.le j))) w₀ - gradient (finiteSumObj f) w₀)‖ ^ 2
  else 0

private lemma sum_epoch_drift_sq_core_le {d n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    {w₀ : EuclideanSpace ℝ (Fin d)} {L η : ℝ} (hη0 : 0 ≤ η) (hηL : 3 * η ^ 2 * L ^ 2 ≤ 1)
    (π : Equiv.Perm (Fin n))
    (hlip : ∀ j : Fin n,
      ‖gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀‖ ≤
        L * ‖shufflingEpoch f η π w₀ j - w₀‖) :
    ∑ k : Fin n, ‖shufflingEpoch f η π w₀ k - w₀‖ ^ 2 ≤
      6 * η ^ 2 * prefixCenterNormSq f w₀ π +
        2 * (n : ℝ) * η ^ 2 * ‖gradient (finiteSumObj f) w₀‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set c := gradient (finiteSumObj f) w₀
  set S := ∑ k : Fin n, ‖shufflingEpoch f η π w₀ k - w₀‖ ^ 2
  have hterm (k : Fin n) :
      ‖shufflingEpoch f η π w₀ k - w₀‖ ^ 2 ≤
        (3 * η ^ 2 * (if 0 < (k : ℕ) then ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ),
            (gradient (f (π (Fin.castLE k.isLt.le j))) w₀ - c)‖ ^ 2 else 0) +
        (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 * ‖c‖ ^ 2) +
        (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) * L ^ 2 * S := by
    rw [shufflingEpoch_sub_init_eq f η π w₀ k.isLt.le, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hη0 hn_pos.le), mul_pow]
    let d₀ : Fin (k : ℕ) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ gradient (f (π (Fin.castLE k.isLt.le j))) w₀ - c
    let gDiff : Fin (k : ℕ) → EuclideanSpace ℝ (Fin d) := fun j ↦
      gradient (f (π (Fin.castLE k.isLt.le j))) (shufflingEpoch f η π w₀ j) -
        gradient (f (π (Fin.castLE k.isLt.le j))) w₀
    set s₁ := ∑ j : Fin (k : ℕ), d₀ j
    set s₂ := ∑ _ : Fin (k : ℕ), c
    set s₃ := ∑ j : Fin (k : ℕ), gDiff j
    have hsplit : (∑ j : Fin (k : ℕ), gradient (f (π (Fin.castLE k.isLt.le j)))
        (shufflingEpoch f η π w₀ j)) = s₁ + s₂ + s₃ := by
      simp only [s₁, s₂, s₃, d₀, gDiff, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    have hs₁ : (η / (n : ℝ)) ^ 2 * (3 * ‖s₁‖ ^ 2) = 3 * η ^ 2 * (if 0 < (k : ℕ) then
        ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖((k : ℝ)⁻¹) • s₁‖ ^ 2 else 0) := by
      by_cases hk0 : 0 < (k : ℕ)
      · have hs1' : s₁ = (k : ℝ) • (((k : ℝ)⁻¹) • s₁) :=
          (smul_inv_smul₀ (Nat.cast_ne_zero.2 hk0.ne') s₁).symm
        have hsmul : ‖s₁‖ ^ 2 = (k : ℝ) ^ 2 * ‖((k : ℝ)⁻¹) • s₁‖ ^ 2 := by
          conv_lhs => rw [hs1', norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
        simp only [hk0, ↓reduceIte, hsmul]; field_simp [hn0]
      · have hkz : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0
        have hs1z : s₁ = 0 := by simp [s₁, hkz]
        simp [hk0, hs1z]
    have hs₂ : (η / (n : ℝ)) ^ 2 * (3 * ‖s₂‖ ^ 2) =
        (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 * ‖c‖ ^ 2 := by
      have hs2' : s₂ = (k : ℝ) • c := by
        simp [s₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ]
      rw [hs2', norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]; field_simp [hn0]
    have hs₃ : (η / (n : ℝ)) ^ 2 * (3 * ‖s₃‖ ^ 2) ≤
        (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) * L ^ 2 * S := by
      have htri : ‖s₃‖ ^ 2 ≤ (∑ j : Fin (k : ℕ), ‖gDiff j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (k : ℕ))))
        (f := fun j ↦ ‖gDiff j‖)
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      have hsub_sum : ∑ j : Fin (k : ℕ),
          ‖shufflingEpoch f η π w₀ (Fin.castLE k.isLt.le j : ℕ) - w₀‖ ^ 2 ≤ S := by
        calc ∑ j : Fin (k : ℕ), ‖shufflingEpoch f η π w₀ (Fin.castLE k.isLt.le j : ℕ) - w₀‖ ^ 2
            = ∑ j ∈ Finset.univ.map (Fin.castLEEmb k.isLt.le),
                ‖shufflingEpoch f η π w₀ (j : ℕ) - w₀‖ ^ 2 := by rw [Finset.sum_map]; rfl
          _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _
      have hlip_sum : ∑ j : Fin (k : ℕ), ‖gDiff j‖ ^ 2 ≤ L ^ 2 * S := by
        have h1 : ∑ j : Fin (k : ℕ), ‖gDiff j‖ ^ 2 ≤ ∑ j : Fin (k : ℕ),
            L ^ 2 * ‖shufflingEpoch f η π w₀ (Fin.castLE k.isLt.le j : ℕ) - w₀‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            have := pow_le_pow_left₀ (norm_nonneg _) (hlip (Fin.castLE k.isLt.le j)) 2
            rwa [mul_pow] at this
        rw [← Finset.mul_sum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg L))
      have hs3_sq : ‖s₃‖ ^ 2 ≤ (k : ℝ) * (L ^ 2 * S) :=
        (htri.trans hcs).trans (mul_le_mul_of_nonneg_left hlip_sum (Nat.cast_nonneg _))
      calc (η / (n : ℝ)) ^ 2 * (3 * ‖s₃‖ ^ 2)
          ≤ (η / (n : ℝ)) ^ 2 * (3 * ((k : ℝ) * (L ^ 2 * S))) := by gcongr
        _ = (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) * L ^ 2 * S := by ring
    rw [hsplit]
    have hadd := mul_le_mul_of_nonneg_left (norm_add_three_sq_le s₁ s₂ s₃) (sq_nonneg (η / n))
    linarith [hs₁, hs₂, hs₃, hadd]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h1 : (∑ k : Fin n, 3 * η ^ 2 * (if 0 < (k : ℕ) then ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ),
          (gradient (f (π (Fin.castLE k.isLt.le j))) w₀ - c)‖ ^ 2 else 0)) =
      3 * η ^ 2 * prefixCenterNormSq f w₀ π := by rw [← Finset.mul_sum]; rfl
  have h2 : ∑ k : Fin n, (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 * ‖c‖ ^ 2 ≤
      (n : ℝ) * η ^ 2 * ‖c‖ ^ 2 := by
    rw [show (∑ k : Fin n, (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 * ‖c‖ ^ 2) =
        (3 * η ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ) ^ 2) * ‖c‖ ^ 2 by
      simp only [Finset.sum_mul, Finset.mul_sum]]
    calc (3 * η ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ) ^ 2) * ‖c‖ ^ 2
        ≤ (3 * η ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 3 / 3) * ‖c‖ ^ 2 := by
          gcongr; exact sum_fin_cast_sq_le_cube_div_three n
      _ = (n : ℝ) * η ^ 2 * ‖c‖ ^ 2 := by field_simp [hn0]
  have h3 : ∑ k : Fin n, (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) * L ^ 2 * S ≤ (1 / 2) * S := by
    have hfac : (∑ k : Fin n, (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) * L ^ 2 * S) =
        (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ)) * S := by
      simp only [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    rw [hfac]
    calc (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ)) * S
        ≤ (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / 2) * S := by
          gcongr; exact sum_fin_cast_le_sq_div_two n
      _ = (3 * η ^ 2 * L ^ 2 / 2) * S := by field_simp [hn0]
      _ ≤ (1 / 2) * S := by gcongr
  change S ≤ _ at hsum; rw [h1] at hsum; linarith

private lemma sum_epoch_drift_sq_of_lipschitz {d n : ℕ} {A σ L η : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hvar : HasBoundedGradientVariance A σ f) {w₀ : EuclideanSpace ℝ (Fin d)}
    (hη0 : 0 ≤ η) (hηL : 3 * η ^ 2 * L ^ 2 ≤ 1) (π : Equiv.Perm (Fin n))
    (hlip : ∀ j : Fin n,
      ‖gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀‖ ≤
        L * ‖shufflingEpoch f η π w₀ j - w₀‖) :
    ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 ≤
      (n : ℝ) * η ^ 2 * ((3 * A + 2) * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + 3 * σ ^ 2) := by
  have hcore := sum_epoch_drift_sq_core_le (w₀ := w₀) hn hη0 hηL π hlip
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let dVec : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ gradient (f i) w₀ - gradient (finiteSumObj f) w₀
  have hsum_var : ∑ i : Fin n, ‖dVec i‖ ^ 2 ≤
      (n : ℝ) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (hvar.bound w₀) hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hmul
  have hcs_sum : prefixCenterNormSq f w₀ π ≤
      ((n : ℝ) / 2) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by
    have hk_le (k : Fin n) :
        (if 0 < (k : ℕ) then ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 else 0) ≤
          ((k : ℝ) / (n : ℝ)) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by
      by_cases hk0 : 0 < (k : ℕ)
      · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
        have hsmul : ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 =
            ((k : ℝ) ^ 2)⁻¹ * ‖∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow, inv_pow]
        have htri : ‖∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 ≤
            (∑ j : Fin (k : ℕ), ‖dVec (π (Fin.castLE k.isLt.le j))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (k : ℕ))))
          (f := fun j ↦ ‖dVec (π (Fin.castLE k.isLt.le j))‖)
        simp only [Finset.card_univ, Fintype.card_fin] at hcs
        have hsub_var : ∑ j : Fin (k : ℕ), ‖dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 ≤
            ∑ i : Fin n, ‖dVec i‖ ^ 2 := by
          calc ∑ j : Fin (k : ℕ), ‖dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2
              = ∑ j ∈ Finset.univ.map (Fin.castLEEmb k.isLt.le), ‖dVec (π j)‖ ^ 2 := by
                rw [Finset.sum_map]; rfl
            _ ≤ ∑ j : Fin n, ‖dVec (π j)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ sq_nonneg _
            _ = ∑ i : Fin n, ‖dVec i‖ ^ 2 := Equiv.sum_comp π (fun i ↦ ‖dVec i‖ ^ 2)
        have hbd : ‖∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 ≤
            (k : ℝ) * ((n : ℝ) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2)) :=
          (htri.trans hcs).trans
            (mul_le_mul_of_nonneg_left (hsub_var.trans hsum_var) (Nat.cast_nonneg _))
        simp only [hk0, ↓reduceIte, hsmul]
        calc ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) * (((k : ℝ) ^ 2)⁻¹ *
              ‖∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2)
            = ((n : ℝ) ^ 2)⁻¹ *
                ‖∑ j : Fin (k : ℕ), dVec (π (Fin.castLE k.isLt.le j))‖ ^ 2 := by
              field_simp [hn0, hk_ne]
          _ ≤ ((n : ℝ) ^ 2)⁻¹ *
                ((k : ℝ) * ((n : ℝ) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2))) := by
              gcongr
          _ = ((k : ℝ) / (n : ℝ)) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by
              field_simp [hn0]
      · simp [Nat.eq_zero_of_not_pos hk0]
    have hA := hvar.pos_A.le; have hσ := hvar.pos_sigma.le
    calc prefixCenterNormSq f w₀ π
        ≤ ∑ k : Fin n, ((k : ℝ) / (n : ℝ)) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = ((∑ k : Fin n, (k : ℝ)) / (n : ℝ)) *
            (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ (((n : ℝ) ^ 2 / 2) / (n : ℝ)) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by
          gcongr; exact sum_fin_cast_le_sq_div_two n
      _ = ((n : ℝ) / 2) * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2) := by field_simp [hn0]
  calc ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2
      ≤ 6 * η ^ 2 * prefixCenterNormSq f w₀ π +
          2 * (n : ℝ) * η ^ 2 * ‖gradient (finiteSumObj f) w₀‖ ^ 2 := hcore
    _ ≤ 6 * η ^ 2 * ((n : ℝ) / 2 * (A * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + σ ^ 2)) +
          2 * (n : ℝ) * η ^ 2 * ‖gradient (finiteSumObj f) w₀‖ ^ 2 := by gcongr
    _ = (n : ℝ) * η ^ 2 * ((3 * A + 2) * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + 3 * σ ^ 2) := by
        ring

private lemma eta_sq_mul_le_quarter {η L : ℝ} (hη0 : 0 ≤ η) (hL0 : 0 < L)
    (hη : η ≤ 1 / (2 * L)) : 3 * η ^ 2 * L ^ 2 ≤ 1 := by
  have h1 : η * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη
  have h2 : 4 * η ^ 2 * L ^ 2 ≤ 1 := by
    calc 4 * η ^ 2 * L ^ 2 = (η * (2 * L)) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 := one_pow 2
  nlinarith [sq_nonneg (η * L)]

private lemma eta_sq_mul_le_third {η L : ℝ} (hη0 : 0 ≤ η) (hL0 : 0 ≤ L)
    (hη : η ≤ 1 / (L * Real.sqrt 3)) : 3 * η ^ 2 * L ^ 2 ≤ 1 := by
  rcases hL0.eq_or_lt with rfl | hL_pos
  · simp
  · have h1 : η * (L * Real.sqrt 3) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη
    calc 3 * η ^ 2 * L ^ 2 = (η * (L * Real.sqrt 3)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 := one_pow 2

private lemma inv_two_mul_sqrt_le_inv_two {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    1 / (2 * L * Real.sqrt (a + 1)) ≤ 1 / (2 * L) := by
  have hsq : 1 ≤ Real.sqrt (a + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma inv_mul_sqrt_le_inv_two {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    1 / (L * Real.sqrt (2 * (3 * A + 2))) ≤ 1 / (2 * L) := by
  have hsq : 2 ≤ Real.sqrt (2 * (3 * A + 2)) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * (3 * A + 2)) := Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma measurableSet_rrMeasure {T n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (s : Set (Fin T → Equiv.Perm (Fin n))) : MeasurableSet s := by
  classical
  have _ : MeasurableSingletonClass (Fin T → Equiv.Perm (Fin n)) := ⟨fun x ↦ by
    have hx : ({x} : Set (Fin T → Equiv.Perm (Fin n))) = Set.univ.pi fun i ↦ {x i} := by
      ext y; simp [funext_iff]
    rw [hx]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)⟩
  exact s.toFinite.measurableSet

private lemma ell_two_mul_grad_pos {n : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    (hsmooth : Optimization.IsSubquadraticModulus ℓ) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (H : ℝ) :
    0 < ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
      Real.sqrt (2 * (n : ℝ)) * σ)) := by
  have hG := Optimization.gradSublevelSup_nonneg ℓ H
  exact hsmooth.pos (by positivity)

end Helpers

/-! ### Random reshuffling drift, stopped descent, and convergence theorem -/

section RandomReshuffling

/-- Per-epoch conditional expected drift bound (per-epoch form of Equation (8),
`icml_2025.tex:800-802`): conditioning on `t < escapeTime` yields
`E[1_{t < τ₀} ∑_{j < n} ‖w_j^{(t)} - w_0^{(t)}‖^2] ≤ E[1_{t < τ₀} (2 η_t^2 σ^2 +
2 n η_t^2 (A / n + 1) ‖∇ F(w_0^{(t)})‖^2)]`. -/
theorem expected_epoch_drift_sq_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ} (t : Fin T)
    (hη0 : 0 ≤ ηSeq t)
    (hη : ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
      Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)))) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        ∑ j : Fin n, ‖epochIter f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t j -
          shufflingIterate f ηSeq
            (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t‖ ^ 2
      else 0) ∂(rrMeasure T n) ≤
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        2 * (ηSeq t) ^ 2 * σ ^ 2 +
          2 * (n : ℝ) * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1) *
            ‖gradient (finiteSumObj f)
              (shufflingIterate f ηSeq
                (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2
      else 0) ∂(rrMeasure T n) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · refine integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_
    split_ifs
    · rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, epochIter_zero, sub_self, norm_zero, zero_pow two_ne_zero]
      have hA := hvar.pos_A.le; have hσ := hvar.pos_sigma.le; positivity
    · exact le_rfl
  · set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
      Real.sqrt (2 * (n : ℝ)) * σ))
    have hL_pos : 0 < L :=
      ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
    have hηL : 3 * (ηSeq t) ^ 2 * L ^ 2 ≤ 1 := eta_sq_mul_le_quarter hη0 hL_pos hη
    let P : (Fin T → Equiv.Perm (Fin n)) → ℕ → Equiv.Perm (Fin n) :=
      fun πSeq k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
    let τ (πSeq : Fin T → Equiv.Perm (Fin n)) : ℕ := escapeTime f ηSeq (P πSeq) w₀ T H
    let W (πSeq : Fin T → Equiv.Perm (Fin n)) (s : ℕ) := shufflingIterate f ηSeq (P πSeq) w₀ s
    let g : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun σ w ↦ 6 * (ηSeq t) ^ 2 * prefixCenterNormSq f w σ
    have hpt (πSeq : Fin T → Equiv.Perm (Fin n)) :
        (if (t : ℕ) < τ πSeq then ∑ j : Fin n, ‖epochIter f ηSeq (P πSeq) w₀ t j - W πSeq t‖ ^ 2
          else 0) ≤
        (if (t : ℕ) < τ πSeq then g (πSeq t) (W πSeq t) else 0) +
        (if (t : ℕ) < τ πSeq then 2 * (n : ℝ) * (ηSeq t) ^ 2 *
          ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2 else 0) := by
      by_cases ht : (t : ℕ) < τ πSeq
      · simp only [ht, ↓reduceIte]
        have hcomp := norm_component_grad_le_of_lt_escapeTime hn hlow hsmooth hvar ht
        have hπt : P πSeq t = πSeq t := by simp [P, t.isLt]
        have hlip : ∀ j : Fin n,
            ‖gradient (f (πSeq t j)) (shufflingEpoch f (ηSeq t) (πSeq t) (W πSeq t) j) -
              gradient (f (πSeq t j)) (W πSeq t)‖ ≤
              L * ‖shufflingEpoch f (ηSeq t) (πSeq t) (W πSeq t) j - W πSeq t‖ := fun j ↦
          norm_gradient_shufflingEpoch_sub_le hn hsmooth.comp_smooth hcomp hη0 hη
            (πSeq t) j.isLt.le (πSeq t j)
        have hrew : (∑ j : Fin n, ‖epochIter f ηSeq (P πSeq) w₀ t j - W πSeq t‖ ^ 2) =
            ∑ j : Fin n, ‖shufflingEpoch f (ηSeq t) (πSeq t) (W πSeq t) j - W πSeq t‖ ^ 2 := by
          simp only [epochIter_def, hπt, W]
        rw [hrew]
        exact sum_epoch_drift_sq_core_le (w₀ := W πSeq t) hn hη0 hηL (πSeq t) hlip
      · simp [ht]
    have hstep1 := (integral_mono (integrable_rrMeasure _)
      ((integrable_rrMeasure _).add (integrable_rrMeasure _)) hpt).trans_eq
      (integral_add (integrable_rrMeasure _) (integrable_rrMeasure _))
    have hcond :
        (∫ πSeq, (if (t : ℕ) < τ πSeq then g (πSeq t) (W πSeq t) else 0) ∂(rrMeasure T n)) =
        ∫ πSeq, (if (t : ℕ) < τ πSeq then
          ∫ σ : Equiv.Perm (Fin n), g σ (W πSeq t) ∂(Equiv.Perm.uniformMeasure (Fin n))
          else 0) ∂(rrMeasure T n) := integral_ite_lt_escapeTime_eq f ηSeq w₀ H t g
    have hperm_bound (w : EuclideanSpace ℝ (Fin d)) :
        (∫ σ : Equiv.Perm (Fin n), g σ w ∂(Equiv.Perm.uniformMeasure (Fin n))) ≤
          2 * (ηSeq t) ^ 2 * σ ^ 2 +
            2 * (n : ℝ) * (ηSeq t) ^ 2 * (A / (n : ℝ)) * ‖gradient (finiteSumObj f) w‖ ^ 2 := by
      have hg_eq : (fun σ : Equiv.Perm (Fin n) ↦ g σ w) =
          fun σ ↦ 6 * (ηSeq t) ^ 2 * prefixCenterNormSq f w σ := rfl
      rw [hg_eq, integral_const_mul]
      have hprefix : (∫ σ : Equiv.Perm (Fin n), prefixCenterNormSq f w σ
            ∂(Equiv.Perm.uniformMeasure (Fin n))) =
          ∑ k : Fin n, if 0 < (k : ℕ) then ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            ∫ σ : Equiv.Perm (Fin n), ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ),
              (gradient (f (σ (Fin.castLE k.isLt.le j))) w - gradient (finiteSumObj f) w)‖ ^ 2
              ∂(Equiv.Perm.uniformMeasure (Fin n)) else 0 := by
        simp only [prefixCenterNormSq]
        rw [integral_finsetSum _ fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk0 : 0 < (k : ℕ)
        · simp [hk0, integral_const_mul]
        · simp [hk0]
      rw [hprefix]
      have hq := Equiv.Perm.integral_sum_prefixMean_sub_sq_le_quarter hn2
        (fun i ↦ gradient (f i) w) (gradient (finiteSumObj f) w)
        (sum_gradient_sub_eq_zero hn f (fun i ↦ (hsmooth.comp_smooth i).differentiable) w)
      have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      have hcomb : 6 * (ηSeq t) ^ 2 * (∑ k : Fin n, if 0 < (k : ℕ) then
            ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) * ∫ σ : Equiv.Perm (Fin n),
              ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), (gradient (f (σ (Fin.castLE k.isLt.le j))) w -
                gradient (finiteSumObj f) w)‖ ^ 2 ∂(Equiv.Perm.uniformMeasure (Fin n)) else 0) ≤
          6 * (ηSeq t) ^ 2 * ((1 / 4 : ℝ) * (A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2)) := by
        gcongr; exact hq.trans (mul_le_mul_of_nonneg_left (hvar.bound w) (by positivity))
      have hnn : 0 ≤ (ηSeq t) ^ 2 * (A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2) := by
        have hA := hvar.pos_A.le; have hσ := hvar.pos_sigma.le; positivity
      have h2 :
          6 * (ηSeq t) ^ 2 * ((1 / 4 : ℝ) * (A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2)) ≤
          2 * (ηSeq t) ^ 2 * (A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2) := by nlinarith
      refine (hcomb.trans h2).trans_eq ?_; field_simp [hn0]; ring
    have hstep2 :
        (∫ πSeq, (if (t : ℕ) < τ πSeq then g (πSeq t) (W πSeq t) else 0) ∂(rrMeasure T n)) ≤
        ∫ πSeq, (if (t : ℕ) < τ πSeq then 2 * (ηSeq t) ^ 2 * σ ^ 2 +
          2 * (n : ℝ) * (ηSeq t) ^ 2 * (A / (n : ℝ)) * ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2
          else 0) ∂(rrMeasure T n) := by
      rw [hcond]
      refine integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_
      split_ifs
      · exact hperm_bound _
      · exact le_rfl
    have hstep3 :
        (∫ πSeq, (if (t : ℕ) < τ πSeq then 2 * (ηSeq t) ^ 2 * σ ^ 2 +
          2 * (n : ℝ) * (ηSeq t) ^ 2 * (A / (n : ℝ)) * ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2
          else 0) ∂(rrMeasure T n)) +
        (∫ πSeq, (if (t : ℕ) < τ πSeq then 2 * (n : ℝ) * (ηSeq t) ^ 2 *
          ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2 else 0) ∂(rrMeasure T n)) =
        ∫ πSeq, (if (t : ℕ) < τ πSeq then 2 * (ηSeq t) ^ 2 * σ ^ 2 +
          2 * (n : ℝ) * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1) *
            ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2 else 0) ∂(rrMeasure T n) := by
      rw [← integral_add (integrable_rrMeasure _) (integrable_rrMeasure _)]
      refine integral_congr_ae (Eventually.of_forall fun πSeq ↦ ?_)
      dsimp only; split_ifs <;> ring
    linarith

/-- Unweighted stopped drift sum bound (Equation (8), `icml_2025.tex:800-802`). -/
theorem expected_sum_epoch_diff_sq_unweighted_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hη : ∀ t < T, 0 ≤ ηSeq t ∧
      ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)))) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (∑ t : Fin T, if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        ∑ j : Fin n, ‖epochIter f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t j -
          shufflingIterate f ηSeq
            (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t‖ ^ 2
      else 0) ∂(rrMeasure T n) ≤
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (∑ t : Fin T, if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        2 * (ηSeq t) ^ 2 * σ ^ 2 +
          2 * (n : ℝ) * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1) *
            ‖gradient (finiteSumObj f)
              (shufflingIterate f ηSeq
                (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2
      else 0) ∂(rrMeasure T n) := by
  rw [integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _,
    integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _]
  exact Finset.sum_le_sum fun t _ ↦
    expected_epoch_drift_sq_le (w₀ := w₀) hn hlow hsmooth hvar t
      (hη t t.isLt).1 (hη t t.isLt).2

/-- Stepsize-weighted stopped drift sum bound
(Equation (8), `icml_2025.tex:800-802`, weighted by `ηSeq t`). -/
theorem expected_sum_epoch_diff_sq_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hη : ∀ t < T, 0 ≤ ηSeq t ∧
      ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)))) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (∑ t : Fin T, if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        ηSeq t * ∑ j : Fin n, ‖epochIter f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t j -
          shufflingIterate f ηSeq
            (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t‖ ^ 2
      else 0) ∂(rrMeasure T n) ≤
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (∑ t : Fin T, if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        2 * (ηSeq t) ^ 3 * σ ^ 2 +
          2 * (n : ℝ) * (ηSeq t) ^ 3 * (A / (n : ℝ) + 1) *
            ‖gradient (finiteSumObj f)
              (shufflingIterate f ηSeq
                (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2
      else 0) ∂(rrMeasure T n) := by
  rw [integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _,
    integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have ht := hη t t.isLt
  have h1 := mul_le_mul_of_nonneg_left
    (expected_epoch_drift_sq_le (w₀ := w₀) hn hlow hsmooth hvar t ht.1 ht.2) ht.1
  rw [← integral_const_mul, ← integral_const_mul] at h1
  refine (integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_).trans
    (h1.trans (integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_))
  · split_ifs <;> simp
  · split_ifs
    · apply le_of_eq; ring
    · simp

private lemma stopped_excess_pointwise_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    {ηSeq : ℕ → ℝ} (w₀ : EuclideanSpace ℝ (Fin d)) (H : ℝ)
    (hη_half : ∀ t < T, 0 ≤ ηSeq t ∧
      ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ))))
    (πSeq : Fin T → Equiv.Perm (Fin n)) :
    finiteSumObj f (shufflingIterate f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀
        (escapeTime f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H)) -
      objInf (finiteSumObj f) +
    ∑ t : Fin T, (if (t : ℕ) < escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
      (ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2 else 0) ≤
    (finiteSumObj f w₀ - objInf (finiteSumObj f)) +
    ∑ t : Fin T, (if (t : ℕ) < escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
      -(ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2 else 0) +
    (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
        Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 / (2 * (n : ℝ))) *
      ∑ t : Fin T, (if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        ηSeq t * ∑ j : Fin n, ‖epochIter f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t j -
          shufflingIterate f ηSeq
            (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t‖ ^ 2 else 0) := by
  set π : ℕ → Equiv.Perm (Fin n) := fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
  set τ : ℕ := escapeTime f ηSeq π w₀ T H
  set L : ℝ := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
    Real.sqrt (2 * (n : ℝ)) * σ))
  have hτ_le : τ ≤ T := escapeTime_le f ηSeq π w₀ T H
  have hdiff_tel : finiteSumObj f (shufflingIterate f ηSeq π w₀ τ) - finiteSumObj f w₀ =
      ∑ t ∈ Finset.range τ, (finiteSumObj f (shufflingIterate f ηSeq π w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq π w₀ t)) := by
    rw [Finset.sum_range_sub (fun t ↦ finiteSumObj f (shufflingIterate f ηSeq π w₀ t)) τ,
      shufflingIterate_zero]
  have hsum_eq : (∑ t ∈ Finset.range τ, (finiteSumObj f (shufflingIterate f ηSeq π w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq π w₀ t))) =
      ∑ t : Fin T, if (t : ℕ) < τ then
        finiteSumObj f (shufflingIterate f ηSeq π w₀ (t + 1)) -
          finiteSumObj f (shufflingIterate f ηSeq π w₀ t) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ if t < τ then
      finiteSumObj f (shufflingIterate f ηSeq π w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq π w₀ t) else 0) T, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ ⟨h.trans_le hτ_le, h⟩, And.right⟩
  have hdesc : ∑ t : Fin T, (if (t : ℕ) < τ then
        finiteSumObj f (shufflingIterate f ηSeq π w₀ (t + 1)) -
          finiteSumObj f (shufflingIterate f ηSeq π w₀ t) else 0) ≤
      ∑ t : Fin T, (if (t : ℕ) < τ then
        -(ηSeq t / 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq π w₀ t)‖ ^ 2 +
          (L ^ 2 / (2 * (n : ℝ))) * (ηSeq t * ∑ j : Fin n,
            ‖epochIter f ηSeq π w₀ t j - shufflingIterate f ηSeq π w₀ t‖ ^ 2) else 0) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with ht
    · have hed := epoch_descent_le hn hlow hsmooth hvar ht
        (hη_half t t.isLt).1 (hη_half t t.isLt).2
      refine hed.trans_eq ?_; dsimp only [L]; ring
    · exact le_rfl
  have hsplit_ite :
      (∑ t : Fin T, if (t : ℕ) < τ then
        -(ηSeq t / 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq π w₀ t)‖ ^ 2 +
          (L ^ 2 / (2 * (n : ℝ))) * (ηSeq t * ∑ j : Fin n,
            ‖epochIter f ηSeq π w₀ t j - shufflingIterate f ηSeq π w₀ t‖ ^ 2) else 0) +
      (∑ t : Fin T, if (t : ℕ) < τ then
        (ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq π w₀ t)‖ ^ 2 else 0) =
      (∑ t : Fin T, if (t : ℕ) < τ then
        -(ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq π w₀ t)‖ ^ 2 else 0) +
      (L ^ 2 / (2 * (n : ℝ))) * ∑ t : Fin T, (if (t : ℕ) < τ then ηSeq t * ∑ j : Fin n,
        ‖epochIter f ηSeq π w₀ t j - shufflingIterate f ηSeq π w₀ t‖ ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
  have hobj_split : finiteSumObj f (shufflingIterate f ηSeq π w₀ τ) - objInf (finiteSumObj f) =
      (finiteSumObj f w₀ - objInf (finiteSumObj f)) +
        (finiteSumObj f (shufflingIterate f ηSeq π w₀ τ) - finiteSumObj f w₀) := by ring
  linarith [hobj_split, hdiff_tel, hsum_eq, hdesc, hsplit_ite]

/-- Expected stopped objective excess plus gradient-norm sum
(stopped Lyapunov inequality, `icml_2025.tex:809`): for `0 ≤ H` and
`0 ≤ η_t ≤ 1 / (2 L √(A/n + 1))`,
`E[F(w_{τ₀}) - F^* + ∑_{t < τ₀} (η_t / 4) ‖∇ F(w_t)‖^2] ≤ Δ₁ + (L^2 σ^2 / n) ∑_{t < T} η_t^3`. -/
theorem expected_stopped_excess_add_grad_sq_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hη : ∀ t < T, 0 ≤ ηSeq t ∧
      ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)) *
        Real.sqrt (A / (n : ℝ) + 1))) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (finiteSumObj f (shufflingIterate f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀
          (escapeTime f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H)) -
        objInf (finiteSumObj f) +
      ∑ t : Fin T, if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        (ηSeq t / 4) * ‖gradient (finiteSumObj f)
          (shufflingIterate f ηSeq
            (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2
      else 0) ∂(rrMeasure T n) ≤
    (finiteSumObj f w₀ - objInf (finiteSumObj f)) +
      (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 * σ ^ 2 / (n : ℝ)) *
        ∑ t : Fin T, (ηSeq t) ^ 3 := by
  set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
    Real.sqrt (2 * (n : ℝ)) * σ))
  set Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
  have hL_pos : 0 < L :=
    ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_half : ∀ t < T, 0 ≤ ηSeq t ∧ ηSeq t ≤ 1 / (2 * L) := fun t ht ↦
    ⟨(hη t ht).1, (hη t ht).2.trans
      (inv_two_mul_sqrt_le_inv_two hL_pos (div_nonneg hvar.pos_A.le hn_pos.le))⟩
  let P : (Fin T → Equiv.Perm (Fin n)) → ℕ → Equiv.Perm (Fin n) :=
    fun πSeq k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
  let τ (πSeq : Fin T → Equiv.Perm (Fin n)) : ℕ := escapeTime f ηSeq (P πSeq) w₀ T H
  let W (πSeq : Fin T → Equiv.Perm (Fin n)) (s : ℕ) := shufflingIterate f ηSeq (P πSeq) w₀ s
  let gnSq (πSeq : Fin T → Equiv.Perm (Fin n)) (s : ℕ) :=
    ‖gradient (finiteSumObj f) (W πSeq s)‖ ^ 2
  have hint1 := integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _)
    (stopped_excess_pointwise_le hn hlow hsmooth hvar w₀ H hη_half)
  have hsplit_int :
      (∫ πSeq, (Δ₁ + ∑ t : Fin T, (if (t : ℕ) < τ πSeq then -(ηSeq t / 4) * gnSq πSeq t else 0) +
        (L ^ 2 / (2 * (n : ℝ))) * ∑ t : Fin T, (if (t : ℕ) < τ πSeq then
          ηSeq t * ∑ j : Fin n, ‖epochIter f ηSeq (P πSeq) w₀ t j - W πSeq t‖ ^ 2 else 0))
          ∂(rrMeasure T n)) =
      Δ₁ + (∫ πSeq, (∑ t : Fin T, if (t : ℕ) < τ πSeq then -(ηSeq t / 4) * gnSq πSeq t else 0)
          ∂(rrMeasure T n)) +
      (L ^ 2 / (2 * (n : ℝ))) * ∫ πSeq, (∑ t : Fin T, if (t : ℕ) < τ πSeq then
          ηSeq t * ∑ j : Fin n, ‖epochIter f ηSeq (P πSeq) w₀ t j - W πSeq t‖ ^ 2 else 0)
          ∂(rrMeasure T n) := by
    rw [integral_add (integrable_rrMeasure _) (integrable_rrMeasure _),
      integral_add (integrable_const Δ₁) (integrable_rrMeasure _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
  rw [hsplit_int] at hint1
  have hdrift := mul_le_mul_of_nonneg_left
    (expected_sum_epoch_diff_sq_le (w₀ := w₀) hn hlow hsmooth hvar hη_half)
    (by positivity : 0 ≤ L ^ 2 / (2 * (n : ℝ)))
  have hsum_le :
      (∫ πSeq, (∑ t : Fin T, if (t : ℕ) < τ πSeq then -(ηSeq t / 4) * gnSq πSeq t else 0)
          ∂(rrMeasure T n)) +
      (L ^ 2 / (2 * (n : ℝ))) * ∫ πSeq, (∑ t : Fin T, if (t : ℕ) < τ πSeq then
          2 * (ηSeq t) ^ 3 * σ ^ 2 + 2 * (n : ℝ) * (ηSeq t) ^ 3 * (A / (n : ℝ) + 1) * gnSq πSeq t
          else 0) ∂(rrMeasure T n) ≤
      (L ^ 2 * σ ^ 2 / (n : ℝ)) * ∑ t : Fin T, (ηSeq t) ^ 3 := by
    rw [← integral_const_mul, ← integral_add (integrable_rrMeasure _) (integrable_rrMeasure _)]
    have hconst : (L ^ 2 * σ ^ 2 / (n : ℝ)) * ∑ t : Fin T, (ηSeq t) ^ 3 =
        ∫ _ : Fin T → Equiv.Perm (Fin n),
          (L ^ 2 * σ ^ 2 / (n : ℝ)) * ∑ t : Fin T, (ηSeq t) ^ 3 ∂(rrMeasure T n) := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [hconst]
    refine integral_mono (integrable_rrMeasure _) (integrable_const _) fun πSeq ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hηt := hη t t.isLt
    have hterm0 : 0 ≤ (L ^ 2 * σ ^ 2 / (n : ℝ)) * (ηSeq t) ^ 3 := by
      have hη0 := hηt.1; positivity
    by_cases ht : (t : ℕ) < τ πSeq
    · simp only [ht, ↓reduceIte]
      have hstep_sq : L ^ 2 * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1) ≤ 1 / 4 := by
        have hden : 0 < 2 * L * Real.sqrt (A / (n : ℝ) + 1) := by
          have hA := hvar.pos_A.le; positivity
        have hmul : ηSeq t * (2 * L * Real.sqrt (A / (n : ℝ) + 1)) ≤ 1 :=
          (le_div_iff₀ hden).1 hηt.2
        have hsq : (ηSeq t * (2 * L * Real.sqrt (A / (n : ℝ) + 1))) ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (mul_nonneg hηt.1 hden.le) hmul 2
        have hsqrt_sq : Real.sqrt (A / (n : ℝ) + 1) ^ 2 = A / (n : ℝ) + 1 :=
          Real.sq_sqrt (by have hA := hvar.pos_A.le; positivity)
        have h4 : 4 * (L ^ 2 * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1)) ≤ 1 := by
          calc 4 * (L ^ 2 * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1))
              = (ηSeq t * (2 * L * Real.sqrt (A / (n : ℝ) + 1))) ^ 2 := by
                rw [mul_pow, mul_pow, hsqrt_sq]; ring
            _ ≤ 1 := hsq
        linarith
      have halg : -(ηSeq t / 4) + (L ^ 2 / (2 * (n : ℝ))) *
            (2 * (n : ℝ) * (ηSeq t) ^ 3 * (A / (n : ℝ) + 1)) =
          ηSeq t * (L ^ 2 * (ηSeq t) ^ 2 * (A / (n : ℝ) + 1) - 1 / 4) := by
        field_simp [hn_pos.ne']; ring
      have hcoef : -(ηSeq t / 4) + (L ^ 2 / (2 * (n : ℝ))) *
            (2 * (n : ℝ) * (ηSeq t) ^ 3 * (A / (n : ℝ) + 1)) ≤ 0 := by
        rw [halg]; exact mul_nonpos_of_nonneg_of_nonpos hηt.1 (sub_nonpos.2 hstep_sq)
      have hgrad_le :=
        mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg ‖gradient (finiteSumObj f) (W πSeq t)‖)
      have hnoise : (L ^ 2 / (2 * (n : ℝ))) * (2 * (ηSeq t) ^ 3 * σ ^ 2) =
          (L ^ 2 * σ ^ 2 / (n : ℝ)) * (ηSeq t) ^ 3 := by field_simp [hn_pos.ne']
      linarith [hgrad_le, hnoise]
    · simpa [ht] using hterm0
  linarith [hint1, hdrift, hsum_le]

/-- Expected stopped suboptimality bound (Lemma A.5, `icml_2025.tex:746-750`):
`E[F(w_{τ₀}) - F^*] ≤ 2 Δ₁` under `∑_{t < T} η_t^3 ≤ n Δ₁ / (L^2 σ^2)`. -/
theorem expected_stopped_excess_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hη : ∀ t < T, 0 ≤ ηSeq t ∧
      ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)) *
        Real.sqrt (A / (n : ℝ) + 1)))
    (hη_cub : ∑ t : Fin T, (ηSeq t) ^ 3 ≤
      (n : ℝ) * (finiteSumObj f w₀ - objInf (finiteSumObj f)) /
        (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 * σ ^ 2)) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (finiteSumObj f (shufflingIterate f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀
          (escapeTime f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H)) -
        objInf (finiteSumObj f)) ∂(rrMeasure T n) ≤
      2 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) := by
  set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
    Real.sqrt (2 * (n : ℝ)) * σ))
  set Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
  have hL_pos : 0 < L :=
    ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
  have hσ_pos : 0 < σ := hvar.pos_sigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hdrop :
      (∫ πSeq : Fin T → Equiv.Perm (Fin n), (finiteSumObj f (shufflingIterate f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀
          (escapeTime f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H)) -
        objInf (finiteSumObj f)) ∂(rrMeasure T n)) ≤
      ∫ πSeq : Fin T → Equiv.Perm (Fin n), (finiteSumObj f (shufflingIterate f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀
          (escapeTime f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H)) -
        objInf (finiteSumObj f) + ∑ t : Fin T, if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        (ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)‖ ^ 2
          else 0) ∂(rrMeasure T n) := by
    refine integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (div_nonneg (hη t t.isLt).1 (by norm_num)) (sq_nonneg _)
    · exact le_rfl
  have hexp := expected_stopped_excess_add_grad_sq_le (w₀ := w₀) hn hlow hsmooth hvar hη
  have hcub_mul : (L ^ 2 * σ ^ 2 / (n : ℝ)) * ∑ t : Fin T, (ηSeq t) ^ 3 ≤ Δ₁ := by
    have hmul := mul_le_mul_of_nonneg_left hη_cub (by positivity : 0 ≤ L ^ 2 * σ ^ 2 / (n : ℝ))
    refine hmul.trans_eq ?_; field_simp [hn_pos.ne', hL_pos.ne', hσ_pos.ne']
  linarith [hdrop, hexp, hcub_mul]

/-- Escape-time probability bound (Lemma A.6, `icml_2025.tex:820-824`):
`(rrMeasure T n).real {πSeq | escapeTime ... < T} ≤ δ / 2`. -/
theorem prob_escape_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ δ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hδ0 : 0 < δ) (hH_pos : 0 < H)
    (hH_lb : 4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ ≤ H)
    (hη : ∀ t < T, 0 ≤ ηSeq t ∧
      ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)) *
        Real.sqrt (A / (n : ℝ) + 1)))
    (hη_cub : ∑ t : Fin T, (ηSeq t) ^ 3 ≤
      (n : ℝ) * (finiteSumObj f w₀ - objInf (finiteSumObj f)) /
        (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 * σ ^ 2)) :
    (rrMeasure T n).real {πSeq | escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H < T} ≤ δ / 2 := by
  let X : (Fin T → Equiv.Perm (Fin n)) → ℝ := fun πSeq ↦
    finiteSumObj f (shufflingIterate f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀
        (escapeTime f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H)) -
      objInf (finiteSumObj f)
  have hX_nonneg : 0 ≤ᵐ[rrMeasure T n] X :=
    Eventually.of_forall fun πSeq ↦ sub_nonneg.2 (objInf_le hlow _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hX_nonneg (integrable_rrMeasure X) H
  have hexp := expected_stopped_excess_le hn hlow hsmooth hvar hη hη_cub
  have hsub : {πSeq : Fin T → Equiv.Perm (Fin n) | escapeTime f ηSeq
      (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H < T} ⊆ {πSeq | H ≤ X πSeq} :=
    fun _ hlt ↦ (lt_sub_objInf_of_escapeTime_lt hlt).le
  have hmono := measureReal_mono hsub (measure_ne_top (rrMeasure T n) _)
  have hH_mul : H * (rrMeasure T n).real {πSeq | escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H < T} ≤
      2 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) :=
    (mul_le_mul_of_nonneg_left hmono hH_pos.le).trans (hmarkov.trans hexp)
  have hprob_le : (rrMeasure T n).real {πSeq | escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H < T} ≤
      (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) / H :=
    (le_div_iff₀ hH_pos).2 (by linarith)
  have h4 : 4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) ≤ H * δ := (div_le_iff₀ hδ0).1 hH_lb
  have hdiv_le : (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) / H ≤ δ / 2 := by
    rw [div_le_div_iff₀ hH_pos (by norm_num)]; linarith
  exact hprob_le.trans hdiv_le

/-- Nonconvex random reshuffling convergence theorem
(Theorem 4.4, `icml_2025.tex:311-316`): with probability at least `1 - δ`, all outer iterates
stay in the `G`-gradient region and satisfy `T⁻¹ ∑_{t < T} ‖∇ F(w_0^{(t)})‖^2 ≤ ε^2`. -/
theorem nonconvex_random_reshuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ δ ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hδ : 0 < δ ∧ δ < 1) (hε : 0 < ε) (hT : 0 < T)
    (hη_pos : ∀ t < T, 0 < ηSeq t) (hη_anti : AntitoneOn ηSeq (Set.Iio T))
    (hη_ub : ∀ t < T, ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
        Real.sqrt (2 * (n : ℝ)) * σ)) * Real.sqrt (A / (n : ℝ) + 1)))
    (hη_cub : ∑ t : Fin T, (ηSeq t) ^ 3 ≤
      (n : ℝ) * (finiteSumObj f w₀ - objInf (finiteSumObj f)) /
        (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 * σ ^ 2))
    (hT_lb : (32 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
        (ηSeq (T - 1) * δ * ε ^ 2) ≤ (T : ℝ)) :
    1 - δ ≤ (rrMeasure T n).real {πSeq |
      let π := fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
      (∀ t : Fin T, ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq π w₀ t)‖ ≤
        Optimization.gradSublevelSup ℓ
          (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ)) ∧
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq π w₀ t)‖ ^ 2 ≤ ε ^ 2} := by
  have hδ0 : 0 < δ := hδ.1
  set Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
  set H := 4 * Δ₁ / δ
  set G := Optimization.gradSublevelSup ℓ H
  set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * G + Real.sqrt (2 * (n : ℝ)) * σ))
  have hL_pos : 0 < L :=
    ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
  have hσ_pos : 0 < σ := hvar.pos_sigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hcub_pos : 0 < ∑ t : Fin T, (ηSeq t) ^ 3 :=
    (pow_pos (hη_pos 0 hT) 3).trans_le (Finset.single_le_sum
      (f := fun t : Fin T ↦ (ηSeq (t : ℕ)) ^ 3)
      (fun t _ ↦ pow_nonneg (hη_pos t t.isLt).le 3) (Finset.mem_univ ⟨0, hT⟩))
  have hΔ₁_pos : 0 < Δ₁ :=
    (mul_pos_iff_of_pos_left hn_pos).1
      ((div_pos_iff_of_pos_right (by positivity)).1 (hcub_pos.trans_le hη_cub))
  have hH_pos : 0 < H := by positivity
  have hη : ∀ t < T, 0 ≤ ηSeq t ∧ ηSeq t ≤ 1 / (2 * L * Real.sqrt (A / (n : ℝ) + 1)) :=
    fun t ht ↦ ⟨(hη_pos t ht).le, hη_ub t ht⟩
  have hprob_esc := prob_escape_le hn hlow hsmooth hvar hδ0 hH_pos le_rfl hη hη_cub
  have hexp := expected_stopped_excess_add_grad_sq_le (w₀ := w₀) hn hlow hsmooth hvar hη
  have hcub_mul : (L ^ 2 * σ ^ 2 / (n : ℝ)) * ∑ t : Fin T, (ηSeq t) ^ 3 ≤ Δ₁ := by
    have hmul := mul_le_mul_of_nonneg_left hη_cub (by positivity : 0 ≤ L ^ 2 * σ ^ 2 / (n : ℝ))
    refine hmul.trans_eq ?_; field_simp [hn_pos.ne', hL_pos.ne', hσ_pos.ne']
  have hηT_pos : 0 < ηSeq (T - 1) := hη_pos (T - 1) (Nat.sub_lt hT zero_lt_one)
  let P : (Fin T → Equiv.Perm (Fin n)) → ℕ → Equiv.Perm (Fin n) :=
    fun πSeq k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
  let τ (πSeq : Fin T → Equiv.Perm (Fin n)) : ℕ := escapeTime f ηSeq (P πSeq) w₀ T H
  let W (πSeq : Fin T → Equiv.Perm (Fin n)) (s : ℕ) := shufflingIterate f ηSeq (P πSeq) w₀ s
  let gnSq (πSeq : Fin T → Equiv.Perm (Fin n)) (s : ℕ) :=
    ‖gradient (finiteSumObj f) (W πSeq s)‖ ^ 2
  let Y : (Fin T → Equiv.Perm (Fin n)) → ℝ := fun πSeq ↦
    if τ πSeq = T then (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t else 0
  have hY_nonneg : 0 ≤ᵐ[rrMeasure T n] Y := Eventually.of_forall fun πSeq ↦ by
    dsimp only [Y]; split_ifs <;> positivity
  have hY_bound (πSeq : Fin T → Equiv.Perm (Fin n)) :
      (T : ℝ) * (ηSeq (T - 1) / 4) * Y πSeq ≤
        finiteSumObj f (W πSeq (τ πSeq)) - objInf (finiteSumObj f) +
        ∑ t : Fin T, if (t : ℕ) < τ πSeq then (ηSeq t / 4) * gnSq πSeq t else 0 := by
    have hobj_nonneg : 0 ≤ finiteSumObj f (W πSeq (τ πSeq)) - objInf (finiteSumObj f) :=
      sub_nonneg.2 (objInf_le hlow _)
    by_cases hτ : τ πSeq = T
    · have hY_eq : Y πSeq = (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t := by
        dsimp only [Y]; split_ifs; rfl
      have hmul_eq : (T : ℝ) * (ηSeq (T - 1) / 4) * Y πSeq =
          ∑ t : Fin T, (ηSeq (T - 1) / 4) * gnSq πSeq t := by
        rw [hY_eq, ← Finset.mul_sum]; field_simp [hT_pos.ne']
      have hsum_le : ∑ t : Fin T, (ηSeq (T - 1) / 4) * gnSq πSeq t ≤
          ∑ t : Fin T, if (t : ℕ) < τ πSeq then (ηSeq t / 4) * gnSq πSeq t else 0 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have ht : (t : ℕ) < τ πSeq := by rw [hτ]; exact t.isLt
        simp only [ht, ↓reduceIte]
        have := hη_anti t.isLt (Nat.sub_lt hT zero_lt_one) (Nat.le_pred_of_lt t.isLt)
        gcongr
      linarith
    · have hY0 : Y πSeq = 0 := by
        dsimp only [Y]; split_ifs; rfl
      rw [hY0, mul_zero]
      refine add_nonneg hobj_nonneg (Finset.sum_nonneg fun t _ ↦ ?_)
      split_ifs
      · exact mul_nonneg (div_nonneg (hη_pos t t.isLt).le (by norm_num)) (sq_nonneg _)
      · exact le_rfl
  have hEY_le : (T : ℝ) * (ηSeq (T - 1) / 4) * ∫ πSeq, Y πSeq ∂(rrMeasure T n) ≤ 2 * Δ₁ := by
    rw [← integral_const_mul]
    exact (integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) hY_bound).trans
      (hexp.trans (by linarith))
  have hmarkovY := mul_meas_ge_le_integral_of_nonneg hY_nonneg (integrable_rrMeasure Y) (ε ^ 2)
  have hbad2_sub :
      {πSeq : Fin T → Equiv.Perm (Fin n) |
          τ πSeq = T ∧ ε ^ 2 < (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t} ⊆
        {πSeq | ε ^ 2 ≤ Y πSeq} := fun πSeq ⟨hτ, hgt⟩ ↦ by
    change ε ^ 2 ≤ Y πSeq; dsimp only [Y]; split_ifs; exact hgt.le
  have hprob_bad2 :
      (rrMeasure T n).real
        {πSeq | τ πSeq = T ∧ ε ^ 2 < (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t} ≤ δ / 2 := by
    have hm1 := measureReal_mono hbad2_sub (measure_ne_top (rrMeasure T n) _)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hm2 : (rrMeasure T n).real {πSeq | ε ^ 2 ≤ Y πSeq} ≤
        (∫ πSeq, Y πSeq ∂(rrMeasure T n)) / ε ^ 2 := (le_div_iff₀ hε2).2 (by linarith)
    have hm3 : (∫ πSeq, Y πSeq ∂(rrMeasure T n)) ≤ (8 * Δ₁) / ((T : ℝ) * ηSeq (T - 1)) := by
      have hd := (le_div_iff₀' (by positivity : 0 < (T : ℝ) * (ηSeq (T - 1) / 4))).2 hEY_le
      refine hd.trans_eq ?_; field_simp [hT_pos.ne', hηT_pos.ne']; ring
    have hm4 : (8 * Δ₁) / ((T : ℝ) * ηSeq (T - 1)) / ε ^ 2 ≤ δ / 4 := by
      have hT_mul : 32 * Δ₁ ≤ (T : ℝ) * (ηSeq (T - 1) * δ * ε ^ 2) :=
        (div_le_iff₀ (by positivity)).1 hT_lb
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (rrMeasure T n).real {πSeq | τ πSeq = T ∧ ε ^ 2 < (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t}
        ≤ (rrMeasure T n).real {πSeq | ε ^ 2 ≤ Y πSeq} := hm1
      _ ≤ (∫ πSeq, Y πSeq ∂(rrMeasure T n)) / ε ^ 2 := hm2
      _ ≤ ((8 * Δ₁) / ((T : ℝ) * ηSeq (T - 1))) / ε ^ 2 := div_le_div_of_nonneg_right hm3 hε2.le
      _ ≤ δ / 4 := hm4
      _ ≤ δ / 2 := by linarith
  let Egood : Set (Fin T → Equiv.Perm (Fin n)) :=
    {πSeq | (∀ t : Fin T, ‖gradient (finiteSumObj f) (W πSeq t)‖ ≤ G) ∧
      (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t ≤ ε ^ 2}
  have hcompl_sub : Egoodᶜ ⊆ {πSeq | τ πSeq < T} ∪
      {πSeq | τ πSeq = T ∧ ε ^ 2 < (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t} := by
    intro πSeq hnot
    by_cases hlt : τ πSeq < T
    · exact Or.inl hlt
    · right
      have hτ_eq := le_antisymm (escapeTime_le f ηSeq (P πSeq) w₀ T H) (not_lt.1 hlt)
      refine ⟨hτ_eq, ?_⟩
      have hgrad_all : ∀ t : Fin T, ‖gradient (finiteSumObj f) (W πSeq t)‖ ≤ G := fun t ↦
        norm_gradient_finiteSumObj_le_of_lt_escapeTime hlow hsmooth
          (Nat.lt_of_lt_of_eq t.isLt hτ_eq.symm)
      by_contra! hle
      exact hnot ⟨hgrad_all, hle⟩
  have hcompl_le : (rrMeasure T n).real Egoodᶜ ≤ δ := by
    have h1 := measureReal_mono hcompl_sub (measure_ne_top (rrMeasure T n) _)
    have h2 := measureReal_union_le {πSeq | τ πSeq < T}
      {πSeq | τ πSeq = T ∧ ε ^ 2 < (T : ℝ)⁻¹ * ∑ t : Fin T, gnSq πSeq t} (μ := rrMeasure T n)
    linarith [h1, h2, hprob_esc, hprob_bad2]
  have hcompl_eq : (rrMeasure T n).real Egoodᶜ = 1 - (rrMeasure T n).real Egood := by
    rw [measureReal_compl (measurableSet_rrMeasure Egood), probReal_univ]
  change 1 - δ ≤ (rrMeasure T n).real Egood
  linarith [hcompl_le, hcompl_eq]

end RandomReshuffling

/-! ### Deterministic drift bounds and arbitrary shuffling theorem -/

section ArbitraryShuffling

private lemma norm_shufflingEpoch_sub_le_of_le_inv_sqrt_three {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    {w₀ : EuclideanSpace ℝ (Fin d)} {G' η : ℝ}
    (hgrad : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (ℓ (2 * G') * Real.sqrt 3)) (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k ≤ n) :
    ‖shufflingEpoch f η π w₀ k - w₀‖ ≤ G' / ℓ (2 * G') := by
  set L := ℓ (2 * G'); set r := η * L / (n : ℝ); let w := shufflingEpoch f η π w₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hgrad ⟨0, hn⟩)
  have hL_pos : 0 < L := (hsmooth ⟨0, hn⟩).pos (by positivity)
  have hηL_le : η * L ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ (by positivity)).1 hη]
  have hpow_le_two : ∀ m ≤ n, (1 + r) ^ m ≤ 2 := fun m hm ↦ by
    have h2 : (1 + r) ^ m ≤ Real.exp ((m : ℝ) * r) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) m
    have hmn : (m : ℝ) * r ≤ η * L :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (by positivity)).trans_eq
        (mul_div_cancel₀ _ hn_pos.ne')
    have hinv3 : 1 / Real.sqrt 3 ≤ (2 / 3 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3 : ℝ)]
    exact h2.trans ((Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])).trans_eq
      (Real.exp_log zero_lt_two))
  have hgronwall : ∀ m ≤ n, ‖w m - w₀‖ ≤ (G' / L) * ((1 + r) ^ m - 1) := by
    intro m hm
    induction m with
    | zero => simp [w]
    | succ m ih =>
      have hm_lt : m < n := hm
      have hprev := ih hm_lt.le
      have hball : ‖w m - w₀‖ ≤ G' / L := by
        have hp := hpow_le_two m hm_lt.le
        have := mul_le_mul_of_nonneg_left (show (1 + r) ^ m - 1 ≤ 1 by linarith)
          (by positivity : 0 ≤ G' / L)
        linarith
      set i : Fin n := π ⟨m, hm_lt⟩
      have hlip : ‖gradient (f i) (w m) - gradient (f i) w₀‖ ≤ L * ‖w m - w₀‖ := by
        simpa only [dist_eq_norm] using (hsmooth i).lipschitz_on_closedBall (hgrad i)
          (by rwa [Metric.mem_closedBall, dist_eq_norm])
          (Metric.mem_closedBall_self (by positivity))
      have hgrad_m : ‖gradient (f i) (w m)‖ ≤ G' * (1 + r) ^ m := by
        have htri := norm_add_le (gradient (f i) w₀) (gradient (f i) (w m) - gradient (f i) w₀)
        rw [add_sub_cancel] at htri
        have hLprev := mul_le_mul_of_nonneg_left hprev hL_pos.le
        have hcancel : L * ((G' / L) * ((1 + r) ^ m - 1)) = G' * ((1 + r) ^ m - 1) := by
          field_simp [hL_pos.ne']
        linarith [hgrad i]
      have hsub_eq : w (m + 1) - w₀ = (w m - w₀) - (η / (n : ℝ)) • gradient (f i) (w m) := by
        dsimp only [w]; rw [shufflingEpoch_succ_of_lt f η π w₀ hm_lt]; abel
      have hstep : ‖w (m + 1) - w₀‖ ≤ ‖w m - w₀‖ + (η / (n : ℝ)) * ‖gradient (f i) (w m)‖ := by
        rw [hsub_eq]; refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hmul_g := mul_le_mul_of_nonneg_left hgrad_m (by positivity : 0 ≤ η / (n : ℝ))
      have halg : (G' / L) * ((1 + r) ^ m - 1) + (η / (n : ℝ)) * (G' * (1 + r) ^ m) =
          (G' / L) * ((1 + r) ^ (m + 1) - 1) := by
        rw [pow_succ]; dsimp only [r]; field_simp [hL_pos.ne', hn_pos.ne']; ring
      linarith
  have hmul := mul_le_mul_of_nonneg_left
    (show (1 + r) ^ k - 1 ≤ 1 by linarith [hpow_le_two k hk]) (by positivity : 0 ≤ G' / L)
  linarith [hgronwall k hk]

/-- Pointwise epoch drift bound under generalized smoothness (Lemma A.7, `icml_2025.tex:897-901`):
for `0 ≤ η ≤ 1 / (L √3)` where `L = ℓ(2 G')`,
`∑_{j < n} ‖w_j - w₀‖^2 ≤ n η^2 ((3 A + 2) ‖∇ F(w₀)‖^2 + 3 σ^2)`. -/
theorem sum_epoch_drift_sq_le {d n : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    (hvar : HasBoundedGradientVariance A σ f) {w₀ : EuclideanSpace ℝ (Fin d)} {G' η : ℝ}
    (hgrad : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (ℓ (2 * G') * Real.sqrt 3)) (π : Equiv.Perm (Fin n)) :
    ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 ≤
      (n : ℝ) * η ^ 2 * ((3 * A + 2) * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + 3 * σ ^ 2) := by
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hgrad ⟨0, hn⟩)
  have hL_pos : 0 < ℓ (2 * G') := (hsmooth ⟨0, hn⟩).pos (by positivity)
  refine sum_epoch_drift_sq_of_lipschitz hn hvar hη0
    (eta_sq_mul_le_third hη0 hL_pos.le hη) π fun j ↦ ?_
  have hball := norm_shufflingEpoch_sub_le_of_le_inv_sqrt_three hn hsmooth hgrad hη0 hη π j.isLt.le
  simpa only [dist_eq_norm] using
    (hsmooth (π j)).lipschitz_on_closedBall (hgrad (π j))
      (by rwa [Metric.mem_closedBall, dist_eq_norm])
      (Metric.mem_closedBall_self (by positivity))

/-- Global Lipschitz-gradient epoch drift bound (Lemma A.7, `icml_2025.tex:897-901`):
for `0 ≤ η ≤ 1 / (L √3)` and `∀ i, TauCeti.HasLipschitzGrad L (f i) (∇ f_i)`,
`∑_{j < n} ‖w_j - w₀‖^2 ≤ n η^2 ((3 A + 2) ‖∇ F(w₀)‖^2 + 3 σ^2)`. -/
theorem sum_epoch_drift_sq_le_of_hasLipschitzGrad {d n : ℕ} {L A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hvar : HasBoundedGradientVariance A σ f) {w₀ : EuclideanSpace ℝ (Fin d)} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (L * Real.sqrt 3)) (π : Equiv.Perm (Fin n)) :
    ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 ≤
      (n : ℝ) * η ^ 2 * ((3 * A + 2) * ‖gradient (finiteSumObj f) w₀‖ ^ 2 + 3 * σ ^ 2) :=
  sum_epoch_drift_sq_of_lipschitz hn hvar hη0
    (eta_sq_mul_le_third hη0 (hsmooth ⟨0, hn⟩).nonneg hη) π
    fun j ↦ (hsmooth (π j)).lipschitz _ _

private lemma arbitrary_shuffling_step_descent {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    {ηSeq : ℕ → ℝ} (πSeq : ℕ → Equiv.Perm (Fin n)) {w₀ : EuclideanSpace ℝ (Fin d)}
    {t : ℕ} (ht : t < escapeTime f ηSeq πSeq w₀ T
      (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))))
    (hη0 : 0 ≤ ηSeq t)
    (hη : ηSeq t ≤ 1 / (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
        Real.sqrt (2 * (n : ℝ)) * σ)) * Real.sqrt (2 * (3 * A + 2)))) :
    finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t) ≤
      -(ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
        (3 / 2) * (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
          Real.sqrt (2 * (n : ℝ)) * σ))) ^ 2 * σ ^ 2 * (ηSeq t) ^ 3 := by
  set H := 2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))
  set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
    Real.sqrt (2 * (n : ℝ)) * σ))
  have hL_pos : 0 < L :=
    ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
  have hη_half : ηSeq t ≤ 1 / (2 * L) := hη.trans (inv_mul_sqrt_le_inv_two hL_pos hvar.pos_A)
  have hη_sqrt3 : ηSeq t ≤ 1 / (L * Real.sqrt 3) :=
    hη_half.trans (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [show Real.sqrt 3 ≤ 2 by rw [Real.sqrt_le_left (by norm_num)]; norm_num]))
  have hed := epoch_descent_le hn hlow hsmooth hvar ht hη0 hη_half
  have hgrad := norm_component_grad_le_of_lt_escapeTime hn hlow hsmooth hvar ht
  have hdrift := sum_epoch_drift_sq_le hn hsmooth.comp_smooth hvar hgrad hη0 hη_sqrt3 (πSeq t)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη2L : (ηSeq t) ^ 2 * L ^ 2 * (3 * A + 2) / 2 ≤ 1 / 4 := by
    have hA := hvar.pos_A.le; have hden : 0 < L * Real.sqrt (2 * (3 * A + 2)) := by positivity
    have hmul : ηSeq t * (L * Real.sqrt (2 * (3 * A + 2))) ≤ 1 := (le_div_iff₀ hden).1 hη
    have hsq : (ηSeq t * (L * Real.sqrt (2 * (3 * A + 2)))) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hmul 2
    have hsqrt_sq : Real.sqrt (2 * (3 * A + 2)) ^ 2 = 2 * (3 * A + 2) :=
      Real.sq_sqrt (by positivity)
    have h2 : 2 * ((ηSeq t) ^ 2 * L ^ 2 * (3 * A + 2)) ≤ 1 := by
      calc 2 * ((ηSeq t) ^ 2 * L ^ 2 * (3 * A + 2))
          = (ηSeq t * (L * Real.sqrt (2 * (3 * A + 2)))) ^ 2 := by
            rw [mul_pow, mul_pow, hsqrt_sq]; ring
        _ ≤ 1 := hsq
    linarith
  have hfac :
      -(ηSeq t / 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
        (ηSeq t * L ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * (ηSeq t) ^ 2 *
          ((3 * A + 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
            3 * σ ^ 2)) =
      ηSeq t * ((ηSeq t) ^ 2 * L ^ 2 * (3 * A + 2) / 2 - 1 / 4) *
        ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 -
      (ηSeq t / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
      (3 / 2) * L ^ 2 * σ ^ 2 * (ηSeq t) ^ 3 := by field_simp [hn_pos.ne']; ring
  have hnonpos : ηSeq t * ((ηSeq t) ^ 2 * L ^ 2 * (3 * A + 2) / 2 - 1 / 4) *
      ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη0 (sub_nonpos.2 hη2L))
      (sq_nonneg _)
  have hed' : finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t) ≤
      -(ηSeq t / 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
        (ηSeq t * L ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * (ηSeq t) ^ 2 *
          ((3 * A + 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
            3 * σ ^ 2)) := by
    refine hed.trans ?_; gcongr; simpa only [epochIter_def] using hdrift
  linarith

/-- Non-escape theorem for arbitrary shuffling (Theorem 4.6, `icml_2025.tex:329-333`):
an arbitrary permutation sequence never escapes the `2 Δ₁` sublevel before `T`. -/
theorem escapeTime_eq_of_arbitrary_shuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hη0 : ∀ t < T, 0 ≤ ηSeq t)
    (hη_ub : ∀ t < T, ηSeq t ≤ 1 / (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
        Real.sqrt (2 * (n : ℝ)) * σ)) * Real.sqrt (2 * (3 * A + 2))))
    (hη_cub : ∑ t : Fin T, (ηSeq t) ^ 3 ≤
      (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
        (3 * σ ^ 2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2))
    (πSeq : ℕ → Equiv.Perm (Fin n)) :
    escapeTime f ηSeq πSeq w₀ T (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) = T := by
  set Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
  set H := 2 * Δ₁
  set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
    Real.sqrt (2 * (n : ℝ)) * σ))
  set τ := escapeTime f ηSeq πSeq w₀ T H
  have hL_pos : 0 < L :=
    ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
  have hσ_pos : 0 < σ := hvar.pos_sigma
  have hτ_le : τ ≤ T := escapeTime_le f ηSeq πSeq w₀ T H
  rcases hτ_le.eq_or_lt with h_eq | h_lt
  · exact h_eq
  · exfalso
    have hgt := lt_sub_objInf_of_escapeTime_lt h_lt
    have htel : finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ τ) - finiteSumObj f w₀ =
        ∑ t ∈ Finset.range τ, (finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (t + 1)) -
          finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) := by
      rw [Finset.sum_range_sub (fun t ↦ finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) τ,
        shufflingIterate_zero]
    have hsum_le :
        ∑ t ∈ Finset.range τ, (finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (t + 1)) -
          finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) ≤
        (3 / 2) * L ^ 2 * σ ^ 2 * ∑ t ∈ Finset.range τ, (ηSeq t) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have htτ := Finset.mem_range.1 ht
      have hdesc := arbitrary_shuffling_step_descent hn hlow hsmooth hvar πSeq htτ
        (hη0 t (htτ.trans h_lt)) (hη_ub t (htτ.trans h_lt))
      have hnonpos : -(ηSeq t / 4) *
          ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (div_nonneg (hη0 t (htτ.trans h_lt)) (by norm_num))) (sq_nonneg _)
      linarith
    have hrange_le : ∑ t ∈ Finset.range τ, (ηSeq t) ^ 3 ≤ ∑ t : Fin T, (ηSeq t) ^ 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ (ηSeq t) ^ 3) T]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hτ_le)
        fun t ht _ ↦ pow_nonneg (hη0 t (Finset.mem_range.1 ht)) 3
    have hcub_le : (3 / 2) * L ^ 2 * σ ^ 2 * ∑ t ∈ Finset.range τ, (ηSeq t) ^ 3 ≤ Δ₁ := by
      calc (3 / 2) * L ^ 2 * σ ^ 2 * ∑ t ∈ Finset.range τ, (ηSeq t) ^ 3
          ≤ (3 / 2) * L ^ 2 * σ ^ 2 * ∑ t : Fin T, (ηSeq t) ^ 3 := by gcongr
        _ ≤ (3 / 2) * L ^ 2 * σ ^ 2 * (H / (3 * σ ^ 2 * L ^ 2)) := by gcongr
        _ = Δ₁ := by dsimp only [H]; field_simp [hσ_pos.ne', hL_pos.ne']
    linarith

/-- Nonconvex arbitrary shuffling convergence theorem (Theorem 4.6, `icml_2025.tex:329-333`):
for ANY permutation sequence `πSeq : ℕ → Equiv.Perm (Fin n)`, all outer iterates stay in the
`G`-gradient region and satisfy `T⁻¹ ∑_{t < T} ‖∇ F(w_0^{(t)})‖^2 ≤ ε^2`. -/
theorem nonconvex_arbitrary_shuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ηSeq : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    (hε : 0 < ε) (hT_pos : 0 < T)
    (hη_pos : ∀ t < T, 0 < ηSeq t) (hη_anti : AntitoneOn ηSeq (Set.Iio T))
    (hη_ub : ∀ t < T, ηSeq t ≤ 1 / (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
        Real.sqrt (2 * (n : ℝ)) * σ)) * Real.sqrt (2 * (3 * A + 2))))
    (hη_cub : ∑ t : Fin T, (ηSeq t) ^ 3 ≤
      (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
        (3 * σ ^ 2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2))
    (hT_lb : (8 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
        (ηSeq (T - 1) * ε ^ 2) ≤ (T : ℝ))
    (πSeq : ℕ → Equiv.Perm (Fin n)) :
    (∀ t : Fin T, ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ≤
      Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f)))) ∧
    (T : ℝ)⁻¹ * ∑ t : Fin T,
      ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 ≤ ε ^ 2 := by
  set Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
  set H := 2 * Δ₁
  set L := ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
    Real.sqrt (2 * (n : ℝ)) * σ))
  have hL_pos : 0 < L :=
    ell_two_mul_grad_pos hsmooth.subquadratic hvar.pos_A.le hvar.pos_sigma.le H
  have hσ_pos : 0 < σ := hvar.pos_sigma
  have hτ_eq := escapeTime_eq_of_arbitrary_shuffling hn hlow hsmooth hvar
    (fun t ht ↦ (hη_pos t ht).le) hη_ub hη_cub πSeq
  have htτ (t : Fin T) : (t : ℕ) < escapeTime f ηSeq πSeq w₀ T H := by rw [hτ_eq]; exact t.isLt
  refine ⟨fun t ↦ norm_gradient_finiteSumObj_le_of_lt_escapeTime hlow hsmooth (htτ t), ?_⟩
  have htel : finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ T) - finiteSumObj f w₀ =
      ∑ t : Fin T, (finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ ((t : ℕ) + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (t + 1)) -
          finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) T,
      Finset.sum_range_sub (fun t ↦ finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) T,
      shufflingIterate_zero]
  have hsum_le : ∑ t : Fin T, (finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ ((t : ℕ) + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t)) ≤
      -(∑ t : Fin T, (ηSeq t / 4) *
        ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2) +
        (3 / 2) * L ^ 2 * σ ^ 2 * ∑ t : Fin T, (ηSeq t) ^ 3 := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
      arbitrary_shuffling_step_descent hn hlow hsmooth hvar πSeq (htτ t)
        (hη_pos t t.isLt).le (hη_ub t t.isLt)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    refine h1.trans_eq ?_
    simp only [neg_mul, Finset.sum_neg_distrib]; rfl
  have hcub_mul : (3 / 2) * L ^ 2 * σ ^ 2 * ∑ t : Fin T, (ηSeq t) ^ 3 ≤ Δ₁ := by
    have hmul := mul_le_mul_of_nonneg_left hη_cub (by positivity : 0 ≤ (3 / 2) * L ^ 2 * σ ^ 2)
    refine hmul.trans_eq ?_; field_simp [hσ_pos.ne', hL_pos.ne']; ring
  have hlow_T := objInf_le hlow (shufflingIterate f ηSeq πSeq w₀ T)
  have hgrad_sum_le : ∑ t : Fin T, (ηSeq t / 4) *
      ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 ≤ 2 * Δ₁ := by
    linarith [htel, hsum_le, hcub_mul, hlow_T]
  have hηT_pos : 0 < ηSeq (T - 1) := hη_pos (T - 1) (Nat.sub_lt hT_pos zero_lt_one)
  have hη_lower : (ηSeq (T - 1) / 4) * ∑ t : Fin T,
      ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 ≤ 2 * Δ₁ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun t _ ↦ ?_).trans hgrad_sum_le
    have := hη_anti t.isLt (Nat.sub_lt hT_pos zero_lt_one) (Nat.le_pred_of_lt t.isLt)
    gcongr
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.2 hT_pos
  have havg_le : (T : ℝ)⁻¹ * ∑ t : Fin T,
      ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 ≤
      (8 * Δ₁) / ((T : ℝ) * ηSeq (T - 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : ((T : ℝ)⁻¹ * ∑ t : Fin T,
          ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2) *
          ((T : ℝ) * ηSeq (T - 1)) =
        4 * ((ηSeq (T - 1) / 4) * ∑ t : Fin T,
          ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2) := by
      field_simp [hT_real.ne']
    linarith
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hfinal : (8 * Δ₁) / ((T : ℝ) * ηSeq (T - 1)) ≤ ε ^ 2 := by
    have hT_mul : 8 * Δ₁ ≤ (T : ℝ) * (ηSeq (T - 1) * ε ^ 2) :=
      (div_le_iff₀ (by positivity)).1 hT_lb
    rw [div_le_iff₀ (by positivity)]; linarith
  exact havg_le.trans hfinal

end ArbitraryShuffling

/-! ### Joint non-vacuity witness -/

section NonVacuity

/-- Concrete intended-domain (`n = 2`, `d = 1`) witness proving joint satisfiability of all
hypotheses of both `nonconvex_random_reshuffling` and `nonconvex_arbitrary_shuffling`. -/
theorem nonconvex_hypotheses_nonempty :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ : ℝ → ℝ) (A σ δ ε : ℝ)
      (ηSeq : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      BddBelow (Set.range (finiteSumObj f)) ∧
      HasSubquadraticComponentSmoothness ℓ f ∧
      HasBoundedGradientVariance A σ f ∧
      (∃ (m : MeasurableSpace (Equiv.Perm (Fin 2))),
        @MeasurableSingletonClass (Equiv.Perm (Fin 2)) m) ∧
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < T ∧
      (∀ t < T, 0 < ηSeq t) ∧ AntitoneOn ηSeq (Set.Iio T) ∧
      (∀ t < T, ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (2 : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
          Real.sqrt (2 * (2 : ℝ)) * σ)) * Real.sqrt (A / (2 : ℝ) + 1))) ∧
      (∑ t : Fin T, (ηSeq t) ^ 3 ≤
        (2 : ℝ) * (finiteSumObj f w₀ - objInf (finiteSumObj f)) /
          (ℓ (2 * (Real.sqrt (2 * (1 + (2 : ℝ) * A)) *
            Optimization.gradSublevelSup ℓ
              (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
            Real.sqrt (2 * (2 : ℝ)) * σ)) ^ 2 * σ ^ 2)) ∧
      ((32 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
          (ηSeq (T - 1) * δ * ε ^ 2) ≤ (T : ℝ)) ∧
      (∀ t < T, ηSeq t ≤ 1 / (ℓ (2 * (Real.sqrt (2 * (1 + (2 : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
          Real.sqrt (2 * (2 : ℝ)) * σ)) * Real.sqrt (2 * (3 * A + 2)))) ∧
      (∑ t : Fin T, (ηSeq t) ^ 3 ≤
        (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
          (3 * σ ^ 2 * ℓ (2 * (Real.sqrt (2 * (1 + (2 : ℝ) * A)) *
            Optimization.gradSublevelSup ℓ (2 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) +
            Real.sqrt (2 * (2 : ℝ)) * σ)) ^ 2)) ∧
      ((8 * (finiteSumObj f w₀ - objInf (finiteSumObj f))) /
          (ηSeq (T - 1) * ε ^ 2) ≤ (T : ℝ)) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![fun w ↦ ‖w‖ ^ 2 / 2 + w 0, fun w ↦ ‖w‖ ^ 2 / 2 - w 0]
  let ℓ : ℝ → ℝ := fun _ ↦ 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let ηSeq : ℕ → ℝ := fun _ ↦ 1 / 20
  have hc_inner : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪c, w⟫ = w 0 := fun w ↦ by
    simp [c, PiLp.inner_apply]
  have hc_norm : ‖c‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [c]
  have hobj_eq : finiteSumObj f = fun w ↦ ‖w‖ ^ 2 / 2 := by
    ext w; simp [finiteSumObj_apply, f, Fin.sum_univ_two]; ring
  have hgrad_half : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ w) w :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt
  have hlin_fd : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (innerSL ℝ c) w := fun w ↦
    ((innerSL ℝ c).hasFDerivAt (x := w)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by rw [innerSL_apply_apply, hc_inner])
  have hf0_fd : ∀ w : EuclideanSpace ℝ (Fin 1), HasFDerivAt (f 0) (innerSL ℝ (w + c)) w :=
    fun w ↦ by
      have heq : f 0 = fun x ↦ ‖x‖ ^ 2 / 2 + x 0 := rfl
      rw [heq]; exact ((hgrad_half w).add (hlin_fd w)).congr_fderiv (by ext v; simp)
  have hf1_fd : ∀ w : EuclideanSpace ℝ (Fin 1), HasFDerivAt (f 1) (innerSL ℝ (w - c)) w :=
    fun w ↦ by
      have heq : f 1 = fun x ↦ ‖x‖ ^ 2 / 2 - x 0 := rfl
      rw [heq]; exact ((hgrad_half w).sub (hlin_fd w)).congr_fderiv (by ext v; simp)
  have hf0_grad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient (f 0) w = w + c := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.2 (hf0_fd w)).gradient
  have hf1_grad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient (f 1) w = w - c := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.2 (hf1_fd w)).gradient
  have hobj_grad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient (finiteSumObj f) w = w := fun w ↦ by
    rw [hobj_eq]; exact (hasGradientAt_iff_hasFDerivAt.2 (hgrad_half w)).gradient
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨0, fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity⟩
  have hinf : objInf (finiteSumObj f) = 0 := by
    rw [objInf_def]
    refine le_antisymm (csInf_le hlow ⟨0, by rw [hobj_eq]; simp⟩)
      (le_csInf (Set.range_nonempty _) fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity)
  have hsmooth : HasSubquadraticComponentSmoothness ℓ f := by
    rw [hasSubquadraticComponentSmoothness_iff]
    refine ⟨Optimization.isSubquadraticModulus_const zero_lt_one, ?_, fun i ↦ ?_⟩
    · rw [hobj_eq]; exact Optimization.isBallLSmooth_half_norm_sq
    · fin_cases i
      · exact Optimization.isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one
          ⟨zero_le_one, hf0_fd, fun x y ↦ by simp⟩
      · exact Optimization.isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one
          ⟨zero_le_one, hf1_fd, fun x y ↦ by simp⟩
  have hvar : HasBoundedGradientVariance 1 1 f := by
    rw [hasBoundedGradientVariance_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun w ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, hf0_grad, hf1_grad, hobj_grad, add_sub_cancel_left,
      sub_sub_cancel_left, norm_neg, hc_norm, one_pow]
    norm_num
  have hΔ₁ : finiteSumObj f w₀ - objInf (finiteSumObj f) = 2 := by
    rw [hinf, hobj_eq, sub_zero]
    have hw₀ : ‖w₀‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [w₀]
    change ‖w₀‖ ^ 2 / 2 = 2; rw [hw₀]; norm_num
  let m : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  have hms : @MeasurableSingletonClass (Equiv.Perm (Fin 2)) m := ⟨fun _ ↦ trivial⟩
  refine ⟨f, ℓ, 1, 1, 1 / 2, 1, ηSeq, w₀, 3000, hlow, hsmooth, hvar,
    ⟨m, hms⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ by norm_num [ηSeq], fun _ _ _ _ _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    dsimp only [ℓ, ηSeq]
    have hsq : Real.sqrt (1 / (2 : ℝ) + 1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · simp only [ℓ, hΔ₁, ηSeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [hΔ₁, ηSeq]; norm_num
  · intro t _
    dsimp only [ℓ, ηSeq]
    have hsq : Real.sqrt (2 * (3 * (1 : ℝ) + 2)) < 20 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · simp only [ℓ, hΔ₁, ηSeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [hΔ₁, ηSeq]; norm_num

end NonVacuity

end Papers.arxiv_2507_08913
