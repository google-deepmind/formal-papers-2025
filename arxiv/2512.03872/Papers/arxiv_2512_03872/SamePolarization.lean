module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Movable
   Signals with Dual-Polarized Fixed Intelligent Surfaces: Beyond Diagonal Reflection Matrices",
   arXiv:2512.03872 (v1), https://arxiv.org/abs/2512.03872. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03872.ChannelModel
public import Papers.arxiv_2512_03872.ComplexGaussianMoments

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Same-Polarization Analysis for Dual-Polarized RIS and FIS

This module formalizes Section III of Nerini and Clerckx (`arXiv:2512.03872v2`), analyzing SISO
wireless systems aided by a dual-polarized surface of `N = 2 * M` elements when the transmitter
and receiver have the same polarization (vertical or horizontal, without loss of generality) and
inverse cross-polar discrimination `χ ≥ 0`. All results are proved under standard Lean axioms.

## Main declarations

- `samePol_sum_entry_norm`: sum of entrywise channel-product moduli
  `∑ n, ‖[h_R]_n [h_T]_n‖ = (1 + χ) * M`.
- `samePol_channel_inner_eq`: dual-polarized inner product
  `(h_R * h_T) 0 0 = (1 + χ) * (g_R * g_T) 0 0`.
- `samePol_channelRx_sqNorm`, `samePol_channelTx_sqNorm`: squared Euclidean norms
  `‖h_R‖^2 = ‖h_T‖^2 = (1 + χ) * M`.
- `samePol_dris_receivedPower`, `samePol_dris_receivedPower_eq_simplified`: instantaneous D-RIS
  received power `P_R^{DRIS} = (1 + χ)^2 / 4 * (N + 2 |g_R g_T|)^2`.
- `samePolDrisAvgPower`, `samePol_dris_avgReceivedPower`: average D-RIS received power under the
  circularly symmetric complex Gaussian approximation `g_R g_T ~ CN(0, M)`.
- `samePol_bdris_receivedPower_le`, `samePol_bdris_receivedPower_eq`, `samePolBdrisAvgPower`:
  instantaneous and average BD-RIS received power matching D-RIS in the same-polarization regime.
- `samePol_dfis_receivedPower_le`, `samePol_neg_one_receivedPower`, `samePolDfisPower`,
  `samePol_dfis_optimal_receivedPower`, `samePol_dfis_optimal_receivedPower_of_sin_add_eq_zero`:
  D-FIS upper bound `(1 + χ)^2 * (2 * M)^2` and exact achievability via `Θ = -I` and movable
  wavelength reconfiguration.
- `samePol_bdfis_receivedPower_le`, `samePol_bdfis_optimal_receivedPower`: BD-FIS upper bound and
  optimality of `Θ = -I` with movable wavelength reconfiguration.

## Source correspondence

- `main.tex` (`arXiv:2512.03872v2`), Section III (`eq:PR-same-DRIS`,
  `eq:E-same-DRIS`, `eq:PR-BDRIS`, `eq:up-same-DFIS2`, `eq:E-same-DFIS`, `eq:f`,
  `eq:up-same-BDFIS2`, `eq:E-same-BDFIS`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03872

open Complex Matrix MeasureTheory

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (f : Fin (2 * M) → α) :
    (∑ n : Fin (2 * M), f n) =
      (∑ k : Fin M, f ((Fin.castAdd M k).cast (two_mul M).symm)) +
        ∑ k : Fin M, f ((Fin.natAdd M k).cast (two_mul M).symm) := by
  rw [← Equiv.sum_comp (finCongr (two_mul M)).symm f, Fin.sum_univ_add]
  rfl

private lemma norm_ofReal_sqrt_mul_unit (χ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(Real.sqrt χ : ℂ) * z‖ = Real.sqrt χ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg χ), hz, mul_one]

/-- When transmitter and receiver share the same polarization `pol`, the sum of moduli of the
entrywise channel products satisfies `∑_n |[h_R]_n [h_T]_n| = (1 + χ) * M`. -/
theorem samePol_sum_entry_norm (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    ∑ n : Fin (2 * M),
        ‖dualPolChannelRx M pol χ dR dA θR lam 0 n *
          dualPolChannelTx M pol χ dT dA θT lam n 0‖ =
      (1 + χ) * (M : ℝ) := by
  rw [sum_fin_two_mul]
  cases pol
  · have hfst :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
                ((Fin.castAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .vertical χ dT dA θT lam
                ((Fin.castAdd M k).cast (two_mul M).symm) 0‖) =
          (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
              ((Fin.castAdd M k).cast (two_mul M).symm) *
            dualPolChannelTx M .vertical χ dT dA θT lam
              ((Fin.castAdd M k).cast (two_mul M).symm) 0‖ = 1 := by
        intro k _
        rw [dualPolChannelRx_apply_fst, dualPolChannelTx_apply_fst,
          polarizationVecRx_vertical_zero, polarizationVecTx_vertical_zero, one_mul, one_mul,
          norm_mul, norm_losChannelRx_apply, norm_losChannelTx_apply, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hsnd :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
                ((Fin.natAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .vertical χ dT dA θT lam
                ((Fin.natAdd M k).cast (two_mul M).symm) 0‖) =
          χ * (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
              ((Fin.natAdd M k).cast (two_mul M).symm) *
            dualPolChannelTx M .vertical χ dT dA θT lam
              ((Fin.natAdd M k).cast (two_mul M).symm) 0‖ = χ := by
        intro k _
        rw [dualPolChannelRx_apply_snd, dualPolChannelTx_apply_snd,
          polarizationVecRx_vertical_one, polarizationVecTx_vertical_one, norm_mul,
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelRx_apply _ _ _ _ _ _),
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelTx_apply _ _ _ _ _ _),
          Real.mul_self_sqrt hχ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    rw [hfst, hsnd]
    ring
  · have hfst :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
                ((Fin.castAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .horizontal χ dT dA θT lam
                ((Fin.castAdd M k).cast (two_mul M).symm) 0‖) =
          χ * (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
              ((Fin.castAdd M k).cast (two_mul M).symm) *
            dualPolChannelTx M .horizontal χ dT dA θT lam
              ((Fin.castAdd M k).cast (two_mul M).symm) 0‖ = χ := by
        intro k _
        rw [dualPolChannelRx_apply_fst, dualPolChannelTx_apply_fst,
          polarizationVecRx_horizontal_zero, polarizationVecTx_horizontal_zero, norm_mul,
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelRx_apply _ _ _ _ _ _),
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelTx_apply _ _ _ _ _ _),
          Real.mul_self_sqrt hχ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    have hsnd :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
                ((Fin.natAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .horizontal χ dT dA θT lam
                ((Fin.natAdd M k).cast (two_mul M).symm) 0‖) =
          (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
              ((Fin.natAdd M k).cast (two_mul M).symm) *
            dualPolChannelTx M .horizontal χ dT dA θT lam
              ((Fin.natAdd M k).cast (two_mul M).symm) 0‖ = 1 := by
        intro k _
        rw [dualPolChannelRx_apply_snd, dualPolChannelTx_apply_snd,
          polarizationVecRx_horizontal_one, polarizationVecTx_horizontal_one, one_mul, one_mul,
          norm_mul, norm_losChannelRx_apply, norm_losChannelTx_apply, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hfst, hsnd]
    ring

/-- When transmitter and receiver have the same polarization `pol`, the dual-polarized inner
product satisfies `h_R h_T = (1 + χ) * g_R g_T`. -/
theorem samePol_channel_inner_eq (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    (dualPolChannelRx M pol χ dR dA θR lam * dualPolChannelTx M pol χ dT dA θT lam) 0 0 =
      ((1 + χ : ℝ) : ℂ) *
        (losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0 := by
  simp only [Matrix.mul_apply]
  rw [sum_fin_two_mul]
  have hsqrt : (Real.sqrt χ : ℂ) * (Real.sqrt χ : ℂ) = (χ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hχ]
  cases pol
  · have hfst :
        (∑ k : Fin M,
            dualPolChannelRx M .vertical χ dR dA θR lam 0
                ((Fin.castAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .vertical χ dT dA θT lam
                ((Fin.castAdd M k).cast (two_mul M).symm) 0) =
          ∑ k : Fin M,
            losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dualPolChannelRx_apply_fst, dualPolChannelTx_apply_fst,
        polarizationVecRx_vertical_zero, polarizationVecTx_vertical_zero, one_mul, one_mul]
    have hsnd :
        (∑ k : Fin M,
            dualPolChannelRx M .vertical χ dR dA θR lam 0
                ((Fin.natAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .vertical χ dT dA θT lam
                ((Fin.natAdd M k).cast (two_mul M).symm) 0) =
          (χ : ℂ) *
            ∑ k : Fin M,
              losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dualPolChannelRx_apply_snd, dualPolChannelTx_apply_snd,
        polarizationVecRx_vertical_one, polarizationVecTx_vertical_one]
      calc
        (Real.sqrt χ : ℂ) * losChannelRx M dR dA θR lam 0 k *
            ((Real.sqrt χ : ℂ) * losChannelTx M dT dA θT lam k 0)
            = ((Real.sqrt χ : ℂ) * (Real.sqrt χ : ℂ)) *
                (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by ring
        _ = (χ : ℂ) *
              (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by
            rw [hsqrt]
    rw [hfst, hsnd]
    push_cast
    ring
  · have hfst :
        (∑ k : Fin M,
            dualPolChannelRx M .horizontal χ dR dA θR lam 0
                ((Fin.castAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .horizontal χ dT dA θT lam
                ((Fin.castAdd M k).cast (two_mul M).symm) 0) =
          (χ : ℂ) *
            ∑ k : Fin M,
              losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dualPolChannelRx_apply_fst, dualPolChannelTx_apply_fst,
        polarizationVecRx_horizontal_zero, polarizationVecTx_horizontal_zero]
      calc
        (Real.sqrt χ : ℂ) * losChannelRx M dR dA θR lam 0 k *
            ((Real.sqrt χ : ℂ) * losChannelTx M dT dA θT lam k 0)
            = ((Real.sqrt χ : ℂ) * (Real.sqrt χ : ℂ)) *
                (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by ring
        _ = (χ : ℂ) *
              (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by
            rw [hsqrt]
    have hsnd :
        (∑ k : Fin M,
            dualPolChannelRx M .horizontal χ dR dA θR lam 0
                ((Fin.natAdd M k).cast (two_mul M).symm) *
              dualPolChannelTx M .horizontal χ dT dA θT lam
                ((Fin.natAdd M k).cast (two_mul M).symm) 0) =
          ∑ k : Fin M,
            losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dualPolChannelRx_apply_snd, dualPolChannelTx_apply_snd,
        polarizationVecRx_horizontal_one, polarizationVecTx_horizontal_one, one_mul, one_mul]
    rw [hfst, hsnd]
    push_cast
    ring

/-- Squared Euclidean norm of the dual-polarized receiver channel vector `‖h_R‖^2 = (1 + χ) * M`. -/
theorem samePol_channelRx_sqNorm (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dA θR lam : ℝ) :
    ∑ n : Fin (2 * M), ‖dualPolChannelRx M pol χ dR dA θR lam 0 n‖ ^ 2 = (1 + χ) * (M : ℝ) := by
  rw [sum_fin_two_mul]
  cases pol
  · have hfst :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
              ((Fin.castAdd M k).cast (two_mul M).symm)‖ ^ 2) =
          (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
            ((Fin.castAdd M k).cast (two_mul M).symm)‖ ^ 2 = 1 := by
        intro k _
        rw [dualPolChannelRx_apply_fst, polarizationVecRx_vertical_zero, one_mul,
          norm_losChannelRx_apply, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hsnd :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
              ((Fin.natAdd M k).cast (two_mul M).symm)‖ ^ 2) =
          χ * (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .vertical χ dR dA θR lam 0
            ((Fin.natAdd M k).cast (two_mul M).symm)‖ ^ 2 = χ := by
        intro k _
        rw [dualPolChannelRx_apply_snd, polarizationVecRx_vertical_one,
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelRx_apply _ _ _ _ _ _), Real.sq_sqrt hχ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    rw [hfst, hsnd]
    ring
  · have hfst :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
              ((Fin.castAdd M k).cast (two_mul M).symm)‖ ^ 2) =
          χ * (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
            ((Fin.castAdd M k).cast (two_mul M).symm)‖ ^ 2 = χ := by
        intro k _
        rw [dualPolChannelRx_apply_fst, polarizationVecRx_horizontal_zero,
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelRx_apply _ _ _ _ _ _), Real.sq_sqrt hχ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    have hsnd :
        (∑ k : Fin M,
            ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
              ((Fin.natAdd M k).cast (two_mul M).symm)‖ ^ 2) =
          (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelRx M .horizontal χ dR dA θR lam 0
            ((Fin.natAdd M k).cast (two_mul M).symm)‖ ^ 2 = 1 := by
        intro k _
        rw [dualPolChannelRx_apply_snd, polarizationVecRx_horizontal_one, one_mul,
          norm_losChannelRx_apply, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hfst, hsnd]
    ring

/-- Squared Euclidean norm of the dual-polarized transmitter channel vector
`‖h_T‖^2 = (1 + χ) * M`. -/
theorem samePol_channelTx_sqNorm (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dT dA θT lam : ℝ) :
    ∑ n : Fin (2 * M), ‖dualPolChannelTx M pol χ dT dA θT lam n 0‖ ^ 2 = (1 + χ) * (M : ℝ) := by
  rw [sum_fin_two_mul]
  cases pol
  · have hfst :
        (∑ k : Fin M,
            ‖dualPolChannelTx M .vertical χ dT dA θT lam
              ((Fin.castAdd M k).cast (two_mul M).symm) 0‖ ^ 2) =
          (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelTx M .vertical χ dT dA θT lam
            ((Fin.castAdd M k).cast (two_mul M).symm) 0‖ ^ 2 = 1 := by
        intro k _
        rw [dualPolChannelTx_apply_fst, polarizationVecTx_vertical_zero, one_mul,
          norm_losChannelTx_apply, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hsnd :
        (∑ k : Fin M,
            ‖dualPolChannelTx M .vertical χ dT dA θT lam
              ((Fin.natAdd M k).cast (two_mul M).symm) 0‖ ^ 2) =
          χ * (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelTx M .vertical χ dT dA θT lam
            ((Fin.natAdd M k).cast (two_mul M).symm) 0‖ ^ 2 = χ := by
        intro k _
        rw [dualPolChannelTx_apply_snd, polarizationVecTx_vertical_one,
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelTx_apply _ _ _ _ _ _), Real.sq_sqrt hχ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    rw [hfst, hsnd]
    ring
  · have hfst :
        (∑ k : Fin M,
            ‖dualPolChannelTx M .horizontal χ dT dA θT lam
              ((Fin.castAdd M k).cast (two_mul M).symm) 0‖ ^ 2) =
          χ * (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelTx M .horizontal χ dT dA θT lam
            ((Fin.castAdd M k).cast (two_mul M).symm) 0‖ ^ 2 = χ := by
        intro k _
        rw [dualPolChannelTx_apply_fst, polarizationVecTx_horizontal_zero,
          norm_ofReal_sqrt_mul_unit χ (norm_losChannelTx_apply _ _ _ _ _ _), Real.sq_sqrt hχ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    have hsnd :
        (∑ k : Fin M,
            ‖dualPolChannelTx M .horizontal χ dT dA θT lam
              ((Fin.natAdd M k).cast (two_mul M).symm) 0‖ ^ 2) =
          (M : ℝ) := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          ‖dualPolChannelTx M .horizontal χ dT dA θT lam
            ((Fin.natAdd M k).cast (two_mul M).symm) 0‖ ^ 2 = 1 := by
        intro k _
        rw [dualPolChannelTx_apply_snd, polarizationVecTx_horizontal_one, one_mul,
          norm_losChannelTx_apply, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hfst, hsnd]
    ring

private lemma samePol_channel_inner_norm (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    ‖(dualPolChannelRx M pol χ dR dA θR lam * dualPolChannelTx M pol χ dT dA θT lam) 0 0‖ =
      (1 + χ) * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ := by
  rw [samePol_channel_inner_eq M pol hχ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- Instantaneous received power achieved by optimal D-RIS in the same-polarization regime:
`P_R^{DRIS} = (1 + χ)^2 / 4 * (2 * M + 2 |g_R g_T|)^2`. -/
theorem samePol_dris_receivedPower (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    receivedPower
        (drisOptimalMatrix (dualPolChannelRx M pol χ dR dA θR lam)
          (dualPolChannelTx M pol χ dT dA θT lam))
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) =
      (1 + χ) ^ 2 / 4 *
        ((2 * (M : ℝ)) +
          2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  rw [receivedPower_drisOptimalMatrix, samePol_sum_entry_norm M pol hχ,
    samePol_channel_inner_norm M pol hχ]
  ring

/-- Simplified form of the instantaneous D-RIS received power in the same-polarization regime:
`P_R^{DRIS} = (1 + χ)^2 * (M + |g_R g_T|)^2`. -/
theorem samePol_dris_receivedPower_eq_simplified (M : ℕ) (pol : Polarization) {χ : ℝ}
    (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ) :
    receivedPower
        (drisOptimalMatrix (dualPolChannelRx M pol χ dR dA θR lam)
          (dualPolChannelTx M pol χ dT dA θT lam))
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) =
      (1 + χ) ^ 2 *
        ((M : ℝ) +
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  rw [samePol_dris_receivedPower M pol hχ]
  ring

/-- Closed-form average D-RIS received power in the same-polarization regime under the
circularly symmetric complex Gaussian approximation `g_R g_T ~ CN(0, M)`:
`\bar{P}_R^{DRIS} = (1 + χ)^2 / 4 * (N^2 + √(2 π N) N + 2 N)` with `N = 2 M`. -/
@[expose] noncomputable def samePolDrisAvgPower (M : ℕ) (χ : ℝ) : ℝ :=
  (1 + χ) ^ 2 / 4 *
    ((2 * (M : ℝ)) ^ 2 + Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
      2 * (2 * (M : ℝ)))

theorem samePolDrisAvgPower_def (M : ℕ) (χ : ℝ) :
    samePolDrisAvgPower M χ =
      (1 + χ) ^ 2 / 4 *
        ((2 * (M : ℝ)) ^ 2 + Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
          2 * (2 * (M : ℝ))) := rfl

/-- Simplified expression for `samePolDrisAvgPower` in terms of `M = N / 2`. -/
theorem samePolDrisAvgPower_eq_simplified (M : ℕ) (χ : ℝ) :
    samePolDrisAvgPower M χ =
      (1 + χ) ^ 2 * ((M : ℝ) ^ 2 + Real.sqrt (Real.pi * (M : ℝ)) * (M : ℝ) + (M : ℝ)) := by
  rw [samePolDrisAvgPower_def]
  have hsqrt :
      Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) = 2 * Real.sqrt (Real.pi * (M : ℝ)) := by
    have hmul : 2 * Real.pi * (2 * (M : ℝ)) = 2 ^ 2 * (Real.pi * (M : ℝ)) := by ring
    rw [hmul, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num),
      Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hsqrt]
  ring

/-- Expectation of the D-RIS received power formula when `g_R g_T` is distributed as
`complexGaussian1D 0 M` (`CN(0, N/2)`) yields `samePolDrisAvgPower M χ`. -/
theorem samePol_dris_avgReceivedPower (M : ℕ) (χ : ℝ) :
    ∫ z : ℂ, (1 + χ) ^ 2 / 4 * ((2 * (M : ℝ)) + 2 * ‖z‖) ^ 2
        ∂InformationTheory.complexGaussian1D 0 (M : ℝ) =
      samePolDrisAvgPower M χ := by
  rw [MeasureTheory.integral_const_mul,
    integral_linear_norm_sq_complexGaussian1D (2 * (M : ℝ)) 2 (Nat.cast_nonneg M),
    samePolDrisAvgPower_def]
  have hsqrt :
      4 * Real.sqrt (Real.pi * (M : ℝ) / 4) = Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) := by
    have hdiv :
        Real.sqrt (Real.pi * (M : ℝ) / 4) = Real.sqrt (Real.pi * (M : ℝ)) / 2 := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    have hmul : 2 * Real.pi * (2 * (M : ℝ)) = 2 ^ 2 * (Real.pi * (M : ℝ)) := by ring
    rw [hdiv, hmul, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num),
      Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  calc
    (1 + χ) ^ 2 / 4 *
        ((2 * (M : ℝ)) ^ 2 +
          2 * (2 * (M : ℝ)) * 2 * Real.sqrt (Real.pi * (M : ℝ) / 4) + 2 ^ 2 * (M : ℝ))
        = (1 + χ) ^ 2 / 4 *
            ((2 * (M : ℝ)) ^ 2 +
              (4 * Real.sqrt (Real.pi * (M : ℝ) / 4)) * (2 * (M : ℝ)) + 2 * (2 * (M : ℝ))) := by
          ring
    _ = (1 + χ) ^ 2 / 4 *
          ((2 * (M : ℝ)) ^ 2 + Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
            2 * (2 * (M : ℝ))) := by
          rw [hsqrt]

private lemma samePol_bdris_bound_eq (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    (Real.sqrt
          (∑ n : Fin (2 * M), ‖dualPolChannelRx M pol χ dR dA θR lam 0 n‖ ^ 2) *
        Real.sqrt
          (∑ n : Fin (2 * M), ‖dualPolChannelTx M pol χ dT dA θT lam n 0‖ ^ 2) +
        ‖(dualPolChannelRx M pol χ dR dA θR lam *
            dualPolChannelTx M pol χ dT dA θT lam) 0 0‖) ^ 2 =
      (1 + χ) ^ 2 / 4 *
        ((2 * (M : ℝ)) +
          2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  rw [samePol_channelRx_sqNorm M pol hχ, samePol_channelTx_sqNorm M pol hχ,
    Real.mul_self_sqrt (by positivity), samePol_channel_inner_norm M pol hχ]
  ring

/-- Upper bound on received power for any unitary BD-RIS reflection matrix `Θ ∈ U(2M)` in the
same-polarization regime: `P_R ≤ (1 + χ)^2 / 4 * (2 * M + 2 |g_R g_T|)^2`. -/
theorem samePol_bdris_receivedPower_le (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ)
    (dR dT dA θR θT lam : ℝ) :
    receivedPower Θ
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) ≤
      (1 + χ) ^ 2 / 4 *
        ((2 * (M : ℝ)) +
          2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  refine (receivedPower_le_bdrisBound hΘ _ _).trans_eq ?_
  exact samePol_bdris_bound_eq M pol hχ dR dT dA θR θT lam

/-- Achievability of the same-polarization BD-RIS received power bound by a unitary matrix
`Θ ∈ U(2M)`, matching the D-RIS received power. -/
theorem samePol_bdris_receivedPower_eq (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    ∃ Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ,
      receivedPower Θ
          (dualPolChannelRx M pol χ dR dA θR lam)
          (dualPolChannelTx M pol χ dT dA θT lam) =
        (1 + χ) ^ 2 / 4 *
          ((2 * (M : ℝ)) +
            2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  obtain ⟨Θ, hΘ, hpow⟩ :=
    exists_unitary_receivedPower_eq_bdrisBound
      (dualPolChannelRx M pol χ dR dA θR lam)
      (dualPolChannelTx M pol χ dT dA θT lam)
  exact ⟨Θ, hΘ, hpow.trans (samePol_bdris_bound_eq M pol hχ dR dT dA θR θT lam)⟩

/-- Average BD-RIS received power in the same-polarization regime under
`g_R g_T ~ complexGaussian1D 0 M`. -/
@[expose] noncomputable def samePolBdrisAvgPower (M : ℕ) (χ : ℝ) : ℝ :=
  ∫ z : ℂ, (1 + χ) ^ 2 / 4 * ((2 * (M : ℝ)) + 2 * ‖z‖) ^ 2
    ∂InformationTheory.complexGaussian1D 0 (M : ℝ)

theorem samePolBdrisAvgPower_def (M : ℕ) (χ : ℝ) :
    samePolBdrisAvgPower M χ =
      ∫ z : ℂ, (1 + χ) ^ 2 / 4 * ((2 * (M : ℝ)) + 2 * ‖z‖) ^ 2
        ∂InformationTheory.complexGaussian1D 0 (M : ℝ) := rfl

/-- In the same-polarization regime, BD-RIS achieves the exact same average received power as
D-RIS: `\bar{P}_R^{BDRIS} = \bar{P}_R^{DRIS}`. -/
theorem samePolBdrisAvgPower_eq_samePolDrisAvgPower (M : ℕ) (χ : ℝ) :
    samePolBdrisAvgPower M χ = samePolDrisAvgPower M χ :=
  samePol_dris_avgReceivedPower M χ

/-- Intermediate D-FIS upper bound in terms of `|g_R g_T|`: for any diagonal phase-shift
matrix `Θ` and wavelength `lam`, `P_R ≤ (1 + χ)^2 * (M + |g_R g_T|)^2`. -/
theorem samePol_dfis_receivedPower_le_inner (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ} (hΘ : IsDiagonalPhaseMatrix Θ)
    (dR dT dA θR θT lam : ℝ) :
    receivedPower Θ
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) ≤
      (1 + χ) ^ 2 *
        ((M : ℝ) +
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  refine (receivedPower_le_drisBound hΘ _ _).trans_eq ?_
  rw [samePol_sum_entry_norm M pol hχ, samePol_channel_inner_norm M pol hχ]
  ring

/-- Universal upper bound on received power for D-FIS in the same-polarization regime over all
diagonal phase-shift matrices `Θ` and wavelengths `lam`: `P_R ≤ (1 + χ)^2 * (2 * M)^2`. -/
theorem samePol_dfis_receivedPower_le (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ} (hΘ : IsDiagonalPhaseMatrix Θ)
    (dR dT dA θR θT lam : ℝ) :
    receivedPower Θ
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) ≤
      (1 + χ) ^ 2 * (2 * (M : ℝ)) ^ 2 := by
  refine (samePol_dfis_receivedPower_le_inner M pol hχ hΘ dR dT dA θR θT lam).trans ?_
  have hinner :
      ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤ (M : ℝ) :=
    losChannel_inner_norm_le M dR dT dA θR θT lam
  have hsum :
      (M : ℝ) + ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤
        2 * (M : ℝ) := by
    linarith
  have hnonneg :
      0 ≤ (M : ℝ) + ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ :=
    by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hsum 2) (sq_nonneg _)

/-- With fixed reflection matrix `Θ = -I_{2M}`, the controlled reflection aligns with specular
scattering so `P_R = 4 * (1 + χ)^2 * |g_R g_T|^2`. -/
theorem samePol_neg_one_receivedPower (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (dR dT dA θR θT lam : ℝ) :
    receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) =
      4 * (1 + χ) ^ 2 *
        ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ^ 2 := by
  rw [receivedPower_def]
  have hmat :
      (dualPolChannelRx M pol χ dR dA θR lam *
          (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) *
          dualPolChannelTx M pol χ dT dA θT lam -
        dualPolChannelRx M pol χ dR dA θR lam *
          dualPolChannelTx M pol χ dT dA θT lam) 0 0 =
        (-2 : ℂ) *
          (dualPolChannelRx M pol χ dR dA θR lam *
            dualPolChannelTx M pol χ dT dA θT lam) 0 0 := by
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.sub_apply, Matrix.neg_apply]
    ring
  rw [hmat, norm_mul, norm_neg, Complex.norm_ofNat, samePol_channel_inner_norm M pol hχ]
  ring

/-- Maximum same-polarization FIS received power
`P_R^{DFIS} = P_R^{BDFIS} = (1 + χ)^2 * (2 * M)^2`. -/
@[expose] noncomputable def samePolDfisPower (M : ℕ) (χ : ℝ) : ℝ :=
  (1 + χ) ^ 2 * (2 * (M : ℝ)) ^ 2

theorem samePolDfisPower_def (M : ℕ) (χ : ℝ) :
    samePolDfisPower M χ = (1 + χ) ^ 2 * (2 * (M : ℝ)) ^ 2 := rfl

/-- In the same-polarization regime, movable signals with FIS achieve four times the asymptotic
`(1 + χ)^2 * (2 * M)^2 / 4` scaling of RIS. -/
theorem samePolDfisPower_eq_four_mul_asymptoticRis (M : ℕ) (χ : ℝ) :
    samePolDfisPower M χ = 4 * ((1 + χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2) := by
  rw [samePolDfisPower_def]
  ring

/-- Optimality of D-FIS with fixed reflection matrix `Θ = -I_{2M}` and movable wavelength
`λ^* = d_A |sin θ_R + sin θ_T|` when `d_A > 0` and `sin θ_R + sin θ_T ≠ 0`. -/
theorem samePol_dfis_optimal_receivedPower (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {dA θR θT : ℝ} (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) (dR dT : ℝ) :
    receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
        (dualPolChannelRx M pol χ dR dA θR (optimalWavelength dA θR θT))
        (dualPolChannelTx M pol χ dT dA θT (optimalWavelength dA θR θT)) =
      samePolDfisPower M χ := by
  rw [samePol_neg_one_receivedPower M pol hχ,
    losChannel_inner_norm_eq_of_optimalWavelength M dR dT dA θR θT hd hθ, samePolDfisPower_def]
  ring

/-- When `sin θ_R + sin θ_T = 0`, fixed reflection matrix `Θ = -I_{2M}` achieves the D-FIS upper
bound `samePolDfisPower M χ` for every wavelength `lam`. -/
theorem samePol_dfis_optimal_receivedPower_of_sin_add_eq_zero (M : ℕ) (pol : Polarization)
    {χ : ℝ} (hχ : 0 ≤ χ) {θR θT : ℝ} (hθ : Real.sin θR + Real.sin θT = 0)
    (dR dT dA lam : ℝ) :
    receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) =
      samePolDfisPower M χ := by
  rw [samePol_neg_one_receivedPower M pol hχ,
    losChannel_inner_norm_eq_of_sin_add_eq_zero M dR dT dA θR θT lam hθ, samePolDfisPower_def]
  ring

/-- Universal upper bound on received power for BD-FIS in the same-polarization regime over all
unitary reflection matrices `Θ ∈ U(2M)` and wavelengths `lam`: `P_R ≤ (1 + χ)^2 * (2 * M)^2`. -/
theorem samePol_bdfis_receivedPower_le (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ)
    (dR dT dA θR θT lam : ℝ) :
    receivedPower Θ
        (dualPolChannelRx M pol χ dR dA θR lam)
        (dualPolChannelTx M pol χ dT dA θT lam) ≤
      (1 + χ) ^ 2 * (2 * (M : ℝ)) ^ 2 := by
  have h1 :
      receivedPower Θ
          (dualPolChannelRx M pol χ dR dA θR lam)
          (dualPolChannelTx M pol χ dT dA θT lam) ≤
        (1 + χ) ^ 2 *
          ((M : ℝ) +
            ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
    refine (samePol_bdris_receivedPower_le M pol hχ hΘ dR dT dA θR θT lam).trans_eq ?_
    ring
  refine h1.trans ?_
  have hinner :
      ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤ (M : ℝ) :=
    losChannel_inner_norm_le M dR dT dA θR θT lam
  have hsum :
      (M : ℝ) + ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤
        2 * (M : ℝ) := by
    linarith
  have hnonneg :
      0 ≤ (M : ℝ) + ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ :=
    by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hsum 2) (sq_nonneg _)

/-- Global optimality of `Θ = -I_{2M} ∈ U(2M)` for BD-FIS in the same-polarization regime:
with movable wavelength `λ^* = d_A |sin θ_R + sin θ_T|` (`d_A > 0`, `sin θ_R + sin θ_T ≠ 0`),
`-I_{2M}` attains the universal unitary BD-FIS upper bound `samePolDfisPower M χ`. -/
theorem samePol_bdfis_optimal_receivedPower (M : ℕ) (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    {dA θR θT : ℝ} (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) (dR dT : ℝ) :
    (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ ∧
      receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
          (dualPolChannelRx M pol χ dR dA θR (optimalWavelength dA θR θT))
          (dualPolChannelTx M pol χ dT dA θT (optimalWavelength dA θR θT)) =
        samePolDfisPower M χ :=
  ⟨neg_one_mem_unitaryGroup (2 * M),
    samePol_dfis_optimal_receivedPower M pol hχ hd hθ dR dT⟩

/-- When `sin θ_R + sin θ_T = 0`, `-I_{2M} ∈ U(2M)` achieves the BD-FIS upper bound
`samePolDfisPower M χ` for every wavelength `lam`. -/
theorem samePol_bdfis_optimal_receivedPower_of_sin_add_eq_zero (M : ℕ) (pol : Polarization)
    {χ : ℝ} (hχ : 0 ≤ χ) {θR θT : ℝ} (hθ : Real.sin θR + Real.sin θT = 0)
    (dR dT dA lam : ℝ) :
    (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ ∧
      receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
          (dualPolChannelRx M pol χ dR dA θR lam)
          (dualPolChannelTx M pol χ dT dA θT lam) =
        samePolDfisPower M χ :=
  ⟨neg_one_mem_unitaryGroup (2 * M),
    samePol_dfis_optimal_receivedPower_of_sin_add_eq_zero M pol hχ hθ dR dT dA lam⟩

end Papers.arxiv_2512_03872

end
