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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Opposite-Polarization Dual-Polarized RIS/FIS Received Power Analysis

This module formalizes Section IV ("Opposite Polarization at the Tx and Rx") of
Nerini and Clerckx (`arXiv:2512.03872v2`), covering diagonal RIS (D-RIS), beyond-diagonal RIS
(BD-RIS), movable signals with diagonal FIS (D-FIS), and movable signals with beyond-diagonal FIS
(BD-FIS) when the transmitter and receiver employ opposite antenna polarizations (`polR ≠ polT`).

## Main declarations

- `oppoPol_sum_entry_norm`, `oppoPol_channel_inner_eq`: elementwise and total inner-product
  identities for opposite-polarized dual-polarized channels (`N = 2 * M`).
- `oppoPol_dris_receivedPower`, `oppoPolDrisAvgPower`, `oppoPol_dris_avgReceivedPower`:
  instantaneous and average received power for D-RIS (`eq:PR-oppo-DRIS`, `eq:E-oppo-DRIS`).
- `oppoPol_bdris_receivedPower_le`, `oppoPol_bdris_receivedPower_eq`, `oppoPolBdrisAvgPower`,
  `oppoPol_bdris_avgReceivedPower`, `oppoPol_drisAvgPower_lt_bdrisAvgPower`:
  instantaneous received power, average received power, and strict superiority of BD-RIS over
  D-RIS for `χ ≠ 1` (`eq:PR-oppo-BDRIS`, `eq:E-oppo-BDRIS`).
- `oppoPol_dfis_receivedPower_le`, `oppoPol_neg_one_receivedPower`, `oppoPolDfisPower`,
  `oppoPol_dfis_optimal_receivedPower`, `oppoPol_dfis_optimal_receivedPower_of_sin_add_eq_zero`:
  upper bound and optimal `Θ = -I`, `λ = λ^*` (plus `sin θ_R + sin θ_T = 0`) attainment
  for movable signals with D-FIS (`eq:E-oppo-DFIS`).
- `bdFisAntiDiagMatrix`, `bdFisAntiDiagMatrix_mem_unitaryGroup`, `piPhaseShifterBlock`,
  `bdFisAntiDiagMatrix_perm_blockDiagonal`, `bdFisAntiDiagMatrix_colPerm_neg_one`:
  anti-diagonal polarization-converting unitary BD-FIS reflection matrix `[[0, -I_M], [-I_M, 0]]`
  (`eq:T`), symmetric permutation equivalence with a block-diagonal matrix of `2 × 2`
  `π`-phase-shifter blocks, and column-swap equivalence with `-I_{2M}`.
- `oppoPol_bdfis_receivedPower_le`, `oppoPol_bdFisAntiDiagMatrix_receivedPower`,
  `oppoPolBdfisPower`, `oppoPol_bdfis_optimal_receivedPower`,
  `oppoPol_bdfis_optimal_receivedPower_of_sin_add_eq_zero`, `oppoPol_dfisPower_lt_bdfisPower`,
  `oppoPol_bdrisAvgPower_le_bdfisPower`, `oppoPol_bdrisAvgPower_lt_bdfisPower`:
  upper bound, optimal attainment, and comparisons with D-FIS and BD-RIS (`eq:E-oppo-BDFIS`).
- `oppoPol_entry_product_norm_erratum_witness`, `oppoPol_bdfis_vs_bdris_strict_erratum_witness`:
  concrete counterexamples for Section IV-C (`main.tex:350`) and Section IV-D (`main.tex:412`).

## Source correspondence

- `main.tex` (`arXiv:2512.03872v2`), Section IV (`eq:PR-oppo-DRIS`
  through `eq:T`) and schematic illustration `fig:schematic`.

## Formalization Notes

Two statements in Section IV of `arXiv:2512.03872v2` have discrepancies documented in
`README.md#formalization-notes` and witnessed by compiling counterexamples in this module:

- Section IV-C (`main.tex:350`) states `|[h_R]_n [h_T]_n| = 1` for `n ≤ N/2` and `χ` for
  `n > N/2`, whereas opposite polarization gives `|[h_R]_n [h_T]_n| = √χ` for all `n` (matching
  Eq. (25)); witnessed by `oppoPol_entry_product_norm_erratum_witness`.
- Section IV-D (`main.tex:412`) states `P_R^{BDFIS}` is "always higher than the received power of
  BD-RIS", whereas equality holds at `χ = 0` for average power and instantaneously whenever
  `sin θ_R + sin θ_T = 0`; witnessed by `oppoPol_bdfis_vs_bdris_strict_erratum_witness` and
  repaired via `oppoPol_bdrisAvgPower_le_bdfisPower` and `oppoPol_bdrisAvgPower_lt_bdfisPower`.
-/

public section

namespace Papers.arxiv_2512_03872

open Complex Matrix MeasureTheory
open scoped NNReal

private lemma finProdFinEquiv_zero {M : ℕ} (k : Fin M) :
    (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)) (0, k) =
      (Fin.castAdd M k).cast (two_mul M).symm := by
  ext
  simp [finProdFinEquiv]

private lemma finProdFinEquiv_one {M : ℕ} (k : Fin M) :
    (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)) (1, k) =
      (Fin.natAdd M k).cast (two_mul M).symm := by
  ext
  simp [finProdFinEquiv, add_comm]

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (M : ℕ) (f : Fin (2 * M) → α) :
    ∑ n : Fin (2 * M), f n =
      (∑ k : Fin M, f ((Fin.castAdd M k).cast (two_mul M).symm)) +
        ∑ k : Fin M, f ((Fin.natAdd M k).cast (two_mul M).symm) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [finProdFinEquiv_zero, finProdFinEquiv_one]

private lemma oppoPol_entry_mul_fst {M : ℕ} {polR polT : Polarization} (hpol : polR ≠ polT)
    (χ dR dT dA θR θT lam : ℝ) (k : Fin M) :
    dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.castAdd M k).cast (two_mul M).symm) *
        dualPolChannelTx M polT χ dT dA θT lam ((Fin.castAdd M k).cast (two_mul M).symm) 0 =
      (Real.sqrt χ : ℂ) *
        (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by
  rw [dualPolChannelRx_apply_fst, dualPolChannelTx_apply_fst]
  cases polR <;> cases polT <;> simp at hpol ⊢ <;> ring

private lemma oppoPol_entry_mul_snd {M : ℕ} {polR polT : Polarization} (hpol : polR ≠ polT)
    (χ dR dT dA θR θT lam : ℝ) (k : Fin M) :
    dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.natAdd M k).cast (two_mul M).symm) *
        dualPolChannelTx M polT χ dT dA θT lam ((Fin.natAdd M k).cast (two_mul M).symm) 0 =
      (Real.sqrt χ : ℂ) *
        (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by
  rw [dualPolChannelRx_apply_snd, dualPolChannelTx_apply_snd]
  cases polR <;> cases polT <;> simp at hpol ⊢ <;> ring

private lemma oppoPol_entry_cross_sum {M : ℕ} {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ) (k : Fin M) :
    dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.castAdd M k).cast (two_mul M).symm) *
          dualPolChannelTx M polT χ dT dA θT lam ((Fin.natAdd M k).cast (two_mul M).symm) 0 +
        dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.natAdd M k).cast (two_mul M).symm) *
          dualPolChannelTx M polT χ dT dA θT lam ((Fin.castAdd M k).cast (two_mul M).symm) 0 =
      ((1 + χ : ℝ) : ℂ) *
        (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by
  rw [dualPolChannelRx_apply_fst, dualPolChannelTx_apply_snd,
    dualPolChannelRx_apply_snd, dualPolChannelTx_apply_fst]
  have hsq : ((Real.sqrt χ : ℂ)) ^ 2 = (χ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hχ
  cases polR <;> cases polT
  · exact False.elim (hpol rfl)
  · simp only [polarizationVecRx_vertical_zero, polarizationVecRx_vertical_one,
      polarizationVecTx_horizontal_zero, polarizationVecTx_horizontal_one, one_mul,
      Complex.ofReal_add, Complex.ofReal_one]
    calc
      losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 +
          (Real.sqrt χ : ℂ) * losChannelRx M dR dA θR lam 0 k *
            ((Real.sqrt χ : ℂ) * losChannelTx M dT dA θT lam k 0)
          = (1 + ((Real.sqrt χ : ℂ)) ^ 2) *
              (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by ring
      _ = (1 + (χ : ℂ)) *
            (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by rw [hsq]
  · simp only [polarizationVecRx_horizontal_zero, polarizationVecRx_horizontal_one,
      polarizationVecTx_vertical_zero, polarizationVecTx_vertical_one, one_mul,
      Complex.ofReal_add, Complex.ofReal_one]
    calc
      (Real.sqrt χ : ℂ) * losChannelRx M dR dA θR lam 0 k *
            ((Real.sqrt χ : ℂ) * losChannelTx M dT dA θT lam k 0) +
          losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0
          = (1 + ((Real.sqrt χ : ℂ)) ^ 2) *
              (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by ring
      _ = (1 + (χ : ℂ)) *
            (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by rw [hsq]
  · exact False.elim (hpol rfl)

private lemma dualPolChannelRx_sq_norm (M : ℕ) (polR : Polarization)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dA θR lam : ℝ) :
    ∑ n : Fin (2 * M), ‖dualPolChannelRx M polR χ dR dA θR lam 0 n‖ ^ 2 =
      (1 + χ) * (M : ℝ) := by
  rw [sum_fin_two_mul]
  simp only [dualPolChannelRx_apply_fst, dualPolChannelRx_apply_snd, norm_mul,
    norm_losChannelRx_apply, mul_one]
  have hsq : Real.sqrt χ ^ 2 = χ := Real.sq_sqrt hχ
  cases polR <;> simp [hsq] <;> ring

private lemma dualPolChannelTx_sq_norm (M : ℕ) (polT : Polarization)
    {χ : ℝ} (hχ : 0 ≤ χ) (dT dA θT lam : ℝ) :
    ∑ n : Fin (2 * M), ‖dualPolChannelTx M polT χ dT dA θT lam n 0‖ ^ 2 =
      (1 + χ) * (M : ℝ) := by
  rw [sum_fin_two_mul]
  simp only [dualPolChannelTx_apply_fst, dualPolChannelTx_apply_snd, norm_mul,
    norm_losChannelTx_apply, mul_one]
  have hsq : Real.sqrt χ ^ 2 = χ := Real.sq_sqrt hχ
  cases polT <;> simp [hsq] <;> ring

/-! ### Diagonal RIS under opposite polarization -/

/-- When the transmitter and receiver have opposite polarizations (`polR ≠ polT`), every entry
product `[h_R]_n [h_T]_n` has modulus `√χ`, so `∑_{n=1}^{2M} |[h_R]_n [h_T]_n| = √χ · (2M)`. -/
theorem oppoPol_sum_entry_norm (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    (χ dR dT dA θR θT lam : ℝ) :
    ∑ n : Fin (2 * M),
      ‖dualPolChannelRx M polR χ dR dA θR lam 0 n *
        dualPolChannelTx M polT χ dT dA θT lam n 0‖ =
      Real.sqrt χ * (2 * (M : ℝ)) := by
  rw [sum_fin_two_mul]
  simp only [oppoPol_entry_mul_fst hpol, oppoPol_entry_mul_snd hpol, norm_mul,
    norm_losChannelRx_apply, norm_losChannelTx_apply, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg χ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- When `polR ≠ polT`, the dual-polarized direct product `h_R h_T` equals `2 √χ (g_R g_T)`. -/
theorem oppoPol_channel_inner_eq (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    (χ dR dT dA θR θT lam : ℝ) :
    (dualPolChannelRx M polR χ dR dA θR lam *
      dualPolChannelTx M polT χ dT dA θT lam) 0 0 =
      (2 * (Real.sqrt χ : ℂ)) *
        (losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0 := by
  simp only [Matrix.mul_apply]
  rw [sum_fin_two_mul]
  simp only [oppoPol_entry_mul_fst hpol, oppoPol_entry_mul_snd hpol, ← Finset.mul_sum]
  ring

/-- Instantaneous received power `P_R^{DRIS} = χ (2M + 2 |g_R g_T|)^2` achieved by the optimal
D-RIS matrix when the transmitter and receiver have opposite polarizations (`eq:PR-oppo-DRIS`). -/
theorem oppoPol_dris_receivedPower (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ) :
    receivedPower
        (drisOptimalMatrix
          (dualPolChannelRx M polR χ dR dA θR lam)
          (dualPolChannelTx M polT χ dT dA θT lam))
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) =
      χ * ((2 * (M : ℝ)) +
        2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  rw [receivedPower_drisOptimalMatrix, oppoPol_sum_entry_norm M hpol,
    oppoPol_channel_inner_eq M hpol]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg χ)]
  calc
    (Real.sqrt χ * (2 * (M : ℝ)) +
        2 * Real.sqrt χ *
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2
      = Real.sqrt χ ^ 2 * ((2 * (M : ℝ)) +
          2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by ring
    _ = χ * ((2 * (M : ℝ)) +
          2 * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
        rw [Real.sq_sqrt hχ]

/-- Average D-RIS received power `\bar{P}_R^{DRIS} = χ (N^2 + √(2πN) N + 2N)` for `N = 2M`
under opposite Tx/Rx polarizations (`eq:E-oppo-DRIS`). -/
@[expose] noncomputable def oppoPolDrisAvgPower (M : ℕ) (χ : ℝ) : ℝ :=
  χ * ((2 * (M : ℝ)) ^ 2 + Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
    2 * (2 * (M : ℝ)))

theorem oppoPolDrisAvgPower_def (M : ℕ) (χ : ℝ) :
    oppoPolDrisAvgPower M χ =
      χ * ((2 * (M : ℝ)) ^ 2 + Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
        2 * (2 * (M : ℝ))) := rfl

/-- Simplified expression `\bar{P}_R^{DRIS} = 4 χ (M^2 + √(π M) M + M)` in terms of `M = N / 2`. -/
theorem oppoPolDrisAvgPower_eq_simplified (M : ℕ) (χ : ℝ) :
    oppoPolDrisAvgPower M χ =
      4 * χ * ((M : ℝ) ^ 2 + Real.sqrt (Real.pi * (M : ℝ)) * (M : ℝ) + (M : ℝ)) := by
  rw [oppoPolDrisAvgPower_def]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * (M : ℝ))) = 2 * Real.sqrt (Real.pi * (M : ℝ)) := by
    have h4 : 2 * Real.pi * (2 * (M : ℝ)) = 4 * (Real.pi * (M : ℝ)) := by ring
    rw [h4, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  ring

/-- Integrating the D-RIS received power over `g_R g_T ~ complexGaussian1D 0 M` (`CN(0, N/2)`)
yields `oppoPolDrisAvgPower M χ` (`eq:E-oppo-DRIS`). -/
theorem oppoPol_dris_avgReceivedPower (M : ℕ) (χ : ℝ) :
    (∫ z : ℂ, χ * ((2 * (M : ℝ)) + 2 * ‖z‖) ^ 2
        ∂InformationTheory.complexGaussian1D 0 (M : ℝ)) =
      oppoPolDrisAvgPower M χ := by
  rw [integral_const_mul,
    integral_linear_norm_sq_complexGaussian1D (2 * (M : ℝ)) 2 (Nat.cast_nonneg M),
    oppoPolDrisAvgPower_eq_simplified]
  have hsqrt : Real.sqrt (Real.pi * (M : ℝ) / 4) = Real.sqrt (Real.pi * (M : ℝ)) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  ring

/-! ### Beyond-diagonal RIS under opposite polarization -/

/-- Upper bound `P_R ≤ ((1 + χ) M + 2 √χ |g_R g_T|)^2` on received power for any unitary BD-RIS
reflection matrix `Θ ∈ U(2M)` under opposite Tx/Rx polarizations (`eq:PR-oppo-BDRIS`). -/
theorem oppoPol_bdris_receivedPower_le (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ) :
    receivedPower Θ
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) ≤
      ((1 + χ) * (M : ℝ) +
        2 * Real.sqrt χ *
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  refine (receivedPower_le_bdrisBound hΘ _ _).trans_eq ?_
  rw [dualPolChannelRx_sq_norm M polR hχ, dualPolChannelTx_sq_norm M polT hχ,
    Real.mul_self_sqrt (by positivity), oppoPol_channel_inner_eq M hpol]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg χ)]

/-- Achievability of the BD-RIS upper bound `P_R^{BDRIS} = ((1 + χ) M + 2 √χ |g_R g_T|)^2` by a
unitary matrix `Θ ∈ U(2M)` under opposite Tx/Rx polarizations (`eq:PR-oppo-BDRIS`). -/
theorem oppoPol_bdris_receivedPower_eq (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ) :
    ∃ Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ,
      receivedPower Θ
          (dualPolChannelRx M polR χ dR dA θR lam)
          (dualPolChannelTx M polT χ dT dA θT lam) =
        ((1 + χ) * (M : ℝ) +
          2 * Real.sqrt χ *
            ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2 := by
  obtain ⟨Θ, hΘ, heq⟩ := exists_unitary_receivedPower_eq_bdrisBound
    (dualPolChannelRx M polR χ dR dA θR lam) (dualPolChannelTx M polT χ dT dA θT lam)
  refine ⟨Θ, hΘ, heq.trans ?_⟩
  rw [dualPolChannelRx_sq_norm M polR hχ, dualPolChannelTx_sq_norm M polT hχ,
    Real.mul_self_sqrt (by positivity), oppoPol_channel_inner_eq M hpol]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg χ)]

/-- Average BD-RIS received power
`\bar{P}_R^{BDRIS} = (1 + χ)^2 / 4 · N^2 + (1 + χ) √(π / 2 · χ N) N + 2 χ N` for `N = 2M`
under opposite Tx/Rx polarizations (`eq:E-oppo-BDRIS`). -/
@[expose] noncomputable def oppoPolBdrisAvgPower (M : ℕ) (χ : ℝ) : ℝ :=
  (1 + χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 +
    (1 + χ) * Real.sqrt (Real.pi / 2 * χ * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
    2 * χ * (2 * (M : ℝ))

theorem oppoPolBdrisAvgPower_def (M : ℕ) (χ : ℝ) :
    oppoPolBdrisAvgPower M χ =
      (1 + χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 +
        (1 + χ) * Real.sqrt (Real.pi / 2 * χ * (2 * (M : ℝ))) * (2 * (M : ℝ)) +
        2 * χ * (2 * (M : ℝ)) := rfl

/-- Simplified expression `\bar{P}_R^{BDRIS} = (1 + χ)^2 M^2 + 2(1 + χ) √(π χ M) M + 4 χ M`. -/
theorem oppoPolBdrisAvgPower_eq_simplified (M : ℕ) (χ : ℝ) :
    oppoPolBdrisAvgPower M χ =
      (1 + χ) ^ 2 * (M : ℝ) ^ 2 +
        2 * (1 + χ) * Real.sqrt (Real.pi * χ * (M : ℝ)) * (M : ℝ) +
        4 * χ * (M : ℝ) := by
  rw [oppoPolBdrisAvgPower_def]
  have harg : Real.pi / 2 * χ * (2 * (M : ℝ)) = Real.pi * χ * (M : ℝ) := by ring
  rw [harg]
  ring

/-- Integrating the BD-RIS received power over `g_R g_T ~ complexGaussian1D 0 M` (`CN(0, N/2)`)
yields `oppoPolBdrisAvgPower M χ` (`eq:E-oppo-BDRIS`). -/
theorem oppoPol_bdris_avgReceivedPower (M : ℕ) {χ : ℝ} (hχ : 0 ≤ χ) :
    (∫ z : ℂ, ((1 + χ) * (M : ℝ) + 2 * Real.sqrt χ * ‖z‖) ^ 2
        ∂InformationTheory.complexGaussian1D 0 (M : ℝ)) =
      oppoPolBdrisAvgPower M χ := by
  rw [integral_linear_norm_sq_complexGaussian1D _ _ (Nat.cast_nonneg M),
    oppoPolBdrisAvgPower_eq_simplified]
  have hsqrt1 : Real.sqrt (Real.pi * (M : ℝ) / 4) = Real.sqrt (Real.pi * (M : ℝ)) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ)) =
      Real.sqrt (Real.pi * χ * (M : ℝ)) := by
    rw [← Real.sqrt_mul hχ]
    congr 1
    ring
  rw [hsqrt1]
  calc
    ((1 + χ) * (M : ℝ)) ^ 2 +
        2 * ((1 + χ) * (M : ℝ)) * (2 * Real.sqrt χ) * (Real.sqrt (Real.pi * (M : ℝ)) / 2) +
        (2 * Real.sqrt χ) ^ 2 * (M : ℝ)
      = (1 + χ) ^ 2 * (M : ℝ) ^ 2 +
          2 * (1 + χ) * (Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ))) * (M : ℝ) +
          4 * Real.sqrt χ ^ 2 * (M : ℝ) := by ring
    _ = (1 + χ) ^ 2 * (M : ℝ) ^ 2 +
          2 * (1 + χ) * Real.sqrt (Real.pi * χ * (M : ℝ)) * (M : ℝ) +
          4 * χ * (M : ℝ) := by rw [hsqrt2, Real.sq_sqrt hχ]

/-- Under opposite Tx/Rx polarizations, the average BD-RIS received power strictly exceeds the
average D-RIS received power whenever `M ≥ 1`, `0 ≤ χ`, and `χ ≠ 1`. -/
theorem oppoPol_drisAvgPower_lt_bdrisAvgPower {M : ℕ} (hM : 1 ≤ M)
    {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ_ne : χ ≠ 1) :
    oppoPolDrisAvgPower M χ < oppoPolBdrisAvgPower M χ := by
  rw [oppoPolDrisAvgPower_eq_simplified, oppoPolBdrisAvgPower_eq_simplified]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt : Real.sqrt (Real.pi * χ * (M : ℝ)) =
      Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ)) := by
    rw [show Real.pi * χ * (M : ℝ) = χ * (Real.pi * (M : ℝ)) by ring, Real.sqrt_mul hχ0]
  rw [hsqrt]
  have hquad : 0 < (1 - χ) ^ 2 * (M : ℝ) ^ 2 := by
    have hne : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ_ne)
    positivity
  have hlin : 0 ≤ 2 * Real.sqrt χ * (1 - Real.sqrt χ) ^ 2 *
      Real.sqrt (Real.pi * (M : ℝ)) * (M : ℝ) := by
    positivity
  have hdiff :
      ((1 + χ) ^ 2 * (M : ℝ) ^ 2 +
          2 * (1 + χ) * (Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ))) * (M : ℝ) +
          4 * χ * (M : ℝ)) -
        4 * χ * ((M : ℝ) ^ 2 + Real.sqrt (Real.pi * (M : ℝ)) * (M : ℝ) + (M : ℝ)) =
      (1 - χ) ^ 2 * (M : ℝ) ^ 2 +
        2 * Real.sqrt χ * (1 - Real.sqrt χ) ^ 2 * Real.sqrt (Real.pi * (M : ℝ)) * (M : ℝ) := by
    set s : ℝ := Real.sqrt χ
    have hs : s ^ 2 = χ := Real.sq_sqrt hχ0
    rw [← hs]
    ring
  linarith

/-! ### Movable signals with diagonal FIS under opposite polarization -/

/-- Upper bound `P_R ≤ 4 χ (2M)^2` on received power for movable signals with any diagonal FIS
reflection matrix under opposite Tx/Rx polarizations (`eq:E-oppo-DFIS`). -/
theorem oppoPol_dfis_receivedPower_le (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ} (hΘ : IsDiagonalPhaseMatrix Θ) :
    receivedPower Θ
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) ≤
      4 * χ * (2 * (M : ℝ)) ^ 2 := by
  refine (receivedPower_le_drisBound hΘ _ _).trans ?_
  rw [oppoPol_sum_entry_norm M hpol, oppoPol_channel_inner_eq M hpol]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg χ)]
  have hg : ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤ (M : ℝ) :=
    losChannel_inner_norm_le M dR dT dA θR θT lam
  have h1 : Real.sqrt χ * (2 * (M : ℝ)) +
      2 * Real.sqrt χ *
        ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤
      4 * Real.sqrt χ * (M : ℝ) := by
    nlinarith [Real.sqrt_nonneg χ]
  calc
    (Real.sqrt χ * (2 * (M : ℝ)) +
        2 * Real.sqrt χ *
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2
      ≤ (4 * Real.sqrt χ * (M : ℝ)) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) h1 2
    _ = 16 * Real.sqrt χ ^ 2 * (M : ℝ) ^ 2 := by ring
    _ = 4 * χ * (2 * (M : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hχ]
        ring

/-- With `Θ = -I_{2M}`, the received power under opposite Tx/Rx polarizations simplifies to
`P_R = 16 χ |g_R g_T|^2`. -/
theorem oppoPol_neg_one_receivedPower (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ) :
    receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) =
      16 * χ * ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ^ 2 := by
  rw [receivedPower_def]
  have hsub :
      (dualPolChannelRx M polR χ dR dA θR lam *
          (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) *
          dualPolChannelTx M polT χ dT dA θT lam -
        dualPolChannelRx M polR χ dR dA θR lam *
          dualPolChannelTx M polT χ dT dA θT lam) 0 0 =
        -(4 * (Real.sqrt χ : ℂ)) *
          (losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0 := by
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.sub_apply, Matrix.neg_apply,
      oppoPol_channel_inner_eq M hpol]
    ring
  rw [hsub]
  simp only [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg χ)]
  calc
    (4 * Real.sqrt χ *
        ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2
      = 16 * Real.sqrt χ ^ 2 *
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ^ 2 := by ring
    _ = 16 * χ *
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ^ 2 := by
        rw [Real.sq_sqrt hχ]

/-- Maximum received power `P_R^{DFIS} = 4 χ N^2` (`N = 2M`) achieved by movable signals with a
diagonal FIS under opposite Tx/Rx polarizations. -/
@[expose] noncomputable def oppoPolDfisPower (M : ℕ) (χ : ℝ) : ℝ :=
  4 * χ * (2 * (M : ℝ)) ^ 2

theorem oppoPolDfisPower_def (M : ℕ) (χ : ℝ) :
    oppoPolDfisPower M χ = 4 * χ * (2 * (M : ℝ)) ^ 2 := rfl

/-- Fixing `Θ = -I_{2M}` and reconfiguring the wavelength to `λ^* = optimalWavelength dA θR θT`
achieves the D-FIS upper bound `oppoPolDfisPower M χ`. -/
theorem oppoPol_dfis_optimal_receivedPower (M : ℕ) {polR polT : Polarization}
    (hpol : polR ≠ polT) {χ : ℝ} (hχ : 0 ≤ χ) {dA θR θT : ℝ}
    (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) (dR dT : ℝ) :
    receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
        (dualPolChannelRx M polR χ dR dA θR (optimalWavelength dA θR θT))
        (dualPolChannelTx M polT χ dT dA θT (optimalWavelength dA θR θT)) =
      oppoPolDfisPower M χ := by
  rw [oppoPol_neg_one_receivedPower M hpol hχ,
    losChannel_inner_norm_eq_of_optimalWavelength M dR dT dA θR θT hd hθ, oppoPolDfisPower_def]
  ring

/-- When `sin θ_R + sin θ_T = 0`, fixing `Θ = -I_{2M}` achieves `oppoPolDfisPower M χ` for
every wavelength `lam`. -/
theorem oppoPol_dfis_optimal_receivedPower_of_sin_add_eq_zero (M : ℕ) {polR polT : Polarization}
    (hpol : polR ≠ polT) {χ : ℝ} (hχ : 0 ≤ χ) {θR θT : ℝ}
    (hθ : Real.sin θR + Real.sin θT = 0) (dR dT dA lam : ℝ) :
    receivedPower (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) =
      oppoPolDfisPower M χ := by
  rw [oppoPol_neg_one_receivedPower M hpol hχ,
    losChannel_inner_norm_eq_of_sin_add_eq_zero M dR dT dA θR θT lam hθ, oppoPolDfisPower_def]
  ring

/-! ### Movable signals with beyond-diagonal FIS under opposite polarization -/

private lemma antiDiag_cond_iff {M : ℕ} (p q : Fin 2 × Fin M) :
    (p.1 ≠ q.1 ∧ p.2 = q.2) ↔ q = (1 - p.1, p.2) := by
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff, eq_comm]

private lemma antiDiag_partner_eq_iff {M : ℕ} (p r : Fin 2 × Fin M) :
    ((1 - p.1, p.2) : Fin 2 × Fin M) = (1 - r.1, r.2) ↔ p = r := by
  rcases p with ⟨i, k⟩
  rcases r with ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff]

/-- Anti-diagonal polarization-converting BD-FIS reflection matrix
`Θ = [[0, -I_M], [-I_M, 0]]` (`eq:T`), mapping `(0, k)` to `-1` at `(1, k)` and `(1, k)` to
`-1` at `(0, k)` under `finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)`. -/
@[expose] noncomputable def bdFisAntiDiagMatrix (M : ℕ) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  (Matrix.of fun (p q : Fin 2 × Fin M) ↦
    if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℂ) else 0).reindex
    (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))
    (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))

theorem bdFisAntiDiagMatrix_def (M : ℕ) :
    bdFisAntiDiagMatrix M =
      (Matrix.of fun (p q : Fin 2 × Fin M) ↦
        if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℂ) else 0).reindex
        (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))
        (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)) := rfl

@[simp]
theorem bdFisAntiDiagMatrix_reindex_apply (M : ℕ) (p q : Fin 2 × Fin M) :
    bdFisAntiDiagMatrix M (finProdFinEquiv p) (finProdFinEquiv q) =
      if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℂ) else 0 := by
  rw [bdFisAntiDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.of_apply]

/-- The anti-diagonal BD-FIS matrix `[[0, -I_M], [-I_M, 0]]` is unitary (`Θ ∈ U(2M)`). -/
theorem bdFisAntiDiagMatrix_mem_unitaryGroup (M : ℕ) :
    bdFisAntiDiagMatrix M ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  obtain ⟨p, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).surjective i
  obtain ⟨r, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).surjective k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))]
  simp only [bdFisAntiDiagMatrix_reindex_apply, antiDiag_cond_iff]
  let q₀ : Fin 2 × Fin M := (1 - p.1, p.2)
  rw [Finset.sum_eq_single q₀]
  · simp only [q₀, ↓reduceIte, antiDiag_partner_eq_iff]
    split_ifs <;> norm_num
  · intro q _ hq
    simp [q₀, hq]
  · intro hq0
    exact False.elim (hq0 (Finset.mem_univ q₀))

/-- Two-by-two `π`-phase-shifter scattering matrix `[[0, -1], [-1, 0]]`. -/
@[expose] noncomputable def piPhaseShifterBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else -1

/-- Definitional unfolding of `piPhaseShifterBlock`. -/
theorem piPhaseShifterBlock_def :
    piPhaseShifterBlock = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else -1 := rfl

@[simp]
theorem piPhaseShifterBlock_apply (i j : Fin 2) :
    piPhaseShifterBlock i j = if i = j then 0 else -1 := rfl

/-- Grouping co-located vertical/horizontal element pairs via `finProdFinEquiv` brings
`bdFisAntiDiagMatrix M` into block-diagonal form with `M` identical `2 × 2` `π`-phase-shifter
blocks `[[0, -1], [-1, 0]]` (`fig:schematic`, `main.tex:396`). -/
theorem bdFisAntiDiagMatrix_perm_blockDiagonal (M : ℕ) :
    (bdFisAntiDiagMatrix M).reindex
        (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).symm
        (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).symm =
      Matrix.blockDiagonal (fun _ : Fin M ↦ piPhaseShifterBlock) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    bdFisAntiDiagMatrix_reindex_apply, Matrix.blockDiagonal_apply, piPhaseShifterBlock_def,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Swapping only the vertical and horizontal column blocks via
`finProdFinEquiv.symm.trans (((Equiv.swap 0 1).prodCongr (Equiv.refl (Fin M))).trans
finProdFinEquiv)` sends `bdFisAntiDiagMatrix M` to `-I_{2M}` (whereas permuting both rows and
columns into co-located pairs yields the `2 × 2` block-diagonal form
`bdFisAntiDiagMatrix_perm_blockDiagonal`). -/
theorem bdFisAntiDiagMatrix_colPerm_neg_one (M : ℕ) :
    let σ : Fin (2 * M) ≃ Fin (2 * M) :=
      finProdFinEquiv.symm.trans
        ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin M)) |>.trans finProdFinEquiv)
    Matrix.submatrix (bdFisAntiDiagMatrix M) id σ =
      (-1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) := by
  intro σ
  ext i j
  obtain ⟨p, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).surjective i
  obtain ⟨q, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).surjective j
  have hσ : σ (finProdFinEquiv q) = finProdFinEquiv (1 - q.1, q.2) := by
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    congr 1
    rcases q with ⟨j, l⟩
    fin_cases j <;> simp
  rw [Matrix.submatrix_apply, id_eq, hσ, bdFisAntiDiagMatrix_reindex_apply, Matrix.neg_apply,
    Matrix.one_apply]
  have heq : (finProdFinEquiv p = finProdFinEquiv q) ↔ p = q := finProdFinEquiv.apply_eq_iff_eq
  rw [if_congr heq rfl rfl]
  rcases p with ⟨a, k⟩
  rcases q with ⟨b, l⟩
  fin_cases a <;> fin_cases b <;> simp [Prod.ext_iff] <;> split_ifs <;> simp

/-- Upper bound `P_R ≤ (1 + χ + 2 √χ)^2 / 4 · (2M)^2` on received power for movable signals with
any unitary BD-FIS reflection matrix under opposite Tx/Rx polarizations (`eq:E-oppo-BDFIS`). -/
theorem oppoPol_bdfis_receivedPower_le (M : ℕ) {polR polT : Polarization} (hpol : polR ≠ polT)
    {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ)
    {Θ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ) :
    receivedPower Θ
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) ≤
      (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 := by
  refine (oppoPol_bdris_receivedPower_le M hpol hχ dR dT dA θR θT lam hΘ).trans ?_
  have hg : ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤ (M : ℝ) :=
    losChannel_inner_norm_le M dR dT dA θR θT lam
  have h1 : (1 + χ) * (M : ℝ) +
      2 * Real.sqrt χ *
        ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤
      (1 + χ + 2 * Real.sqrt χ) * (M : ℝ) := by
    nlinarith [Real.sqrt_nonneg χ]
  calc
    ((1 + χ) * (M : ℝ) +
        2 * Real.sqrt χ *
          ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖) ^ 2
      ≤ ((1 + χ + 2 * Real.sqrt χ) * (M : ℝ)) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) h1 2
    _ = (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 := by ring

/-- With the anti-diagonal BD-FIS matrix `Θ = [[0, -I_M], [-I_M, 0]]`, the received power under
opposite Tx/Rx polarizations equals `(1 + χ + 2 √χ)^2 |g_R g_T|^2`. -/
theorem oppoPol_bdFisAntiDiagMatrix_receivedPower (M : ℕ) {polR polT : Polarization}
    (hpol : polR ≠ polT) {χ : ℝ} (hχ : 0 ≤ χ) (dR dT dA θR θT lam : ℝ) :
    receivedPower (bdFisAntiDiagMatrix M)
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) =
      (1 + χ + 2 * Real.sqrt χ) ^ 2 *
        ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ^ 2 := by
  rw [receivedPower_def]
  have hquad :
      (dualPolChannelRx M polR χ dR dA θR lam * bdFisAntiDiagMatrix M *
        dualPolChannelTx M polT χ dT dA θT lam) 0 0 =
        -((1 + χ : ℝ) : ℂ) *
          (losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0 := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))]
    have hinner : ∀ p : Fin 2 × Fin M,
        (∑ j : Fin (2 * M),
          bdFisAntiDiagMatrix M (finProdFinEquiv p) j *
            dualPolChannelTx M polT χ dT dA θT lam j 0) =
          -dualPolChannelTx M polT χ dT dA θT lam (finProdFinEquiv (1 - p.1, p.2)) 0 := by
      intro p
      rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))]
      simp only [bdFisAntiDiagMatrix_reindex_apply, antiDiag_cond_iff]
      let q₀ : Fin 2 × Fin M := (1 - p.1, p.2)
      rw [Finset.sum_eq_single q₀]
      · simp [q₀]
      · intro q _ hq
        simp [q₀, hq]
      · intro hq0
        exact False.elim (hq0 (Finset.mem_univ q₀))
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : (1 - (0 : Fin 2)) = 1 := rfl
    have h1 : (1 - (1 : Fin 2)) = 0 := rfl
    simp only [h0, h1, finProdFinEquiv_zero, finProdFinEquiv_one]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin M,
        dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.castAdd M k).cast (two_mul M).symm) *
              -dualPolChannelTx M polT χ dT dA θT lam ((Fin.natAdd M k).cast (two_mul M).symm) 0 +
            dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.natAdd M k).cast (two_mul M).symm) *
              -dualPolChannelTx M polT χ dT dA θT lam ((Fin.castAdd M k).cast (two_mul M).symm) 0 =
          -((1 + χ : ℝ) : ℂ) *
            (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by
      intro k
      calc
        dualPolChannelRx M polR χ dR dA θR lam 0
              ((Fin.castAdd M k).cast (two_mul M).symm) *
              -dualPolChannelTx M polT χ dT dA θT lam ((Fin.natAdd M k).cast (two_mul M).symm) 0 +
            dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.natAdd M k).cast (two_mul M).symm) *
              -dualPolChannelTx M polT χ dT dA θT lam ((Fin.castAdd M k).cast (two_mul M).symm) 0
          = -(dualPolChannelRx M polR χ dR dA θR lam 0
                ((Fin.castAdd M k).cast (two_mul M).symm) *
                dualPolChannelTx M polT χ dT dA θT lam ((Fin.natAdd M k).cast (two_mul M).symm) 0 +
              dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.natAdd M k).cast (two_mul M).symm) *
                dualPolChannelTx M polT χ dT dA θT lam
                  ((Fin.castAdd M k).cast (two_mul M).symm) 0) := by
              ring
        _ = -(((1 + χ : ℝ) : ℂ) *
              (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0)) := by
              rw [oppoPol_entry_cross_sum hpol hχ]
        _ = -((1 + χ : ℝ) : ℂ) *
              (losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0) := by ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hsub :
      (dualPolChannelRx M polR χ dR dA θR lam * bdFisAntiDiagMatrix M *
          dualPolChannelTx M polT χ dT dA θT lam -
        dualPolChannelRx M polR χ dR dA θR lam *
          dualPolChannelTx M polT χ dT dA θT lam) 0 0 =
        -((1 + χ + 2 * Real.sqrt χ : ℝ) : ℂ) *
          (losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0 := by
    rw [Matrix.sub_apply, hquad, oppoPol_channel_inner_eq M hpol]
    push_cast
    ring
  rw [hsub, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + χ + 2 * Real.sqrt χ)]
  ring

/-- Maximum received power `P_R^{BDFIS} = (1 + χ + 2 √χ)^2 / 4 · N^2` (`N = 2M`) achieved by
movable signals with a BD-FIS under opposite Tx/Rx polarizations. -/
@[expose] noncomputable def oppoPolBdfisPower (M : ℕ) (χ : ℝ) : ℝ :=
  (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2

theorem oppoPolBdfisPower_def (M : ℕ) (χ : ℝ) :
    oppoPolBdfisPower M χ =
      (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 := rfl

/-- Fixing `Θ = bdFisAntiDiagMatrix M` and reconfiguring the wavelength to
`λ^* = optimalWavelength dA θR θT` achieves the BD-FIS upper bound `oppoPolBdfisPower M χ`. -/
theorem oppoPol_bdfis_optimal_receivedPower (M : ℕ) {polR polT : Polarization}
    (hpol : polR ≠ polT) {χ : ℝ} (hχ : 0 ≤ χ) {dA θR θT : ℝ}
    (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) (dR dT : ℝ) :
    receivedPower (bdFisAntiDiagMatrix M)
        (dualPolChannelRx M polR χ dR dA θR (optimalWavelength dA θR θT))
        (dualPolChannelTx M polT χ dT dA θT (optimalWavelength dA θR θT)) =
      oppoPolBdfisPower M χ := by
  rw [oppoPol_bdFisAntiDiagMatrix_receivedPower M hpol hχ,
    losChannel_inner_norm_eq_of_optimalWavelength M dR dT dA θR θT hd hθ, oppoPolBdfisPower_def]
  ring

/-- When `sin θ_R + sin θ_T = 0`, fixing `Θ = bdFisAntiDiagMatrix M` achieves
`oppoPolBdfisPower M χ` for every wavelength `lam`. -/
theorem oppoPol_bdfis_optimal_receivedPower_of_sin_add_eq_zero (M : ℕ)
    {polR polT : Polarization} (hpol : polR ≠ polT) {χ : ℝ} (hχ : 0 ≤ χ) {θR θT : ℝ}
    (hθ : Real.sin θR + Real.sin θT = 0) (dR dT dA lam : ℝ) :
    receivedPower (bdFisAntiDiagMatrix M)
        (dualPolChannelRx M polR χ dR dA θR lam)
        (dualPolChannelTx M polT χ dT dA θT lam) =
      oppoPolBdfisPower M χ := by
  rw [oppoPol_bdFisAntiDiagMatrix_receivedPower M hpol hχ,
    losChannel_inner_norm_eq_of_sin_add_eq_zero M dR dT dA θR θT lam hθ, oppoPolBdfisPower_def]
  ring

/-- Under opposite Tx/Rx polarizations, BD-FIS strictly outperforms D-FIS whenever `M ≥ 1`,
`0 ≤ χ`, and `χ ≠ 1`. -/
theorem oppoPol_dfisPower_lt_bdfisPower {M : ℕ} (hM : 1 ≤ M)
    {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ_ne : χ ≠ 1) :
    oppoPolDfisPower M χ < oppoPolBdfisPower M χ := by
  rw [oppoPolDfisPower_def, oppoPolBdfisPower_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt χ ≠ 1 := by
    intro h1
    have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h1
    rw [Real.sq_sqrt hχ0, one_pow] at hsq
    exact hχ_ne hsq
  have hbase : 4 * Real.sqrt χ < 1 + χ + 2 * Real.sqrt χ := by
    have hdiff : (1 + χ + 2 * Real.sqrt χ) - 4 * Real.sqrt χ = (1 - Real.sqrt χ) ^ 2 := by
      calc
        (1 + χ + 2 * Real.sqrt χ) - 4 * Real.sqrt χ
          = 1 + Real.sqrt χ ^ 2 - 2 * Real.sqrt χ := by rw [Real.sq_sqrt hχ0]; ring
        _ = (1 - Real.sqrt χ) ^ 2 := by ring
    have hpos : 0 < (1 - Real.sqrt χ) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hsqrt_ne))
    linarith
  have hsq_lt : 16 * χ < (1 + χ + 2 * Real.sqrt χ) ^ 2 := by
    have hpow := pow_lt_pow_left₀ hbase (by positivity : 0 ≤ 4 * Real.sqrt χ) (by decide : 2 ≠ 0)
    calc
      16 * χ = (4 * Real.sqrt χ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hχ0]; ring
      _ < (1 + χ + 2 * Real.sqrt χ) ^ 2 := hpow
  have hN2 : 0 < (2 * (M : ℝ)) ^ 2 := by positivity
  nlinarith

/-- Under opposite Tx/Rx polarizations, BD-FIS received power is at least the average BD-RIS
received power for all `M : ℕ` and `0 ≤ χ` (with equality at `χ = 0` or `M = 0`). -/
theorem oppoPol_bdrisAvgPower_le_bdfisPower (M : ℕ) {χ : ℝ} (hχ0 : 0 ≤ χ) :
    oppoPolBdrisAvgPower M χ ≤ oppoPolBdfisPower M χ := by
  rw [oppoPolBdrisAvgPower_eq_simplified, oppoPolBdfisPower_def]
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · norm_num
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hpos
      nlinarith
  have hsqrt : Real.sqrt (Real.pi * χ * (M : ℝ)) =
      Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ)) := by
    rw [show Real.pi * χ * (M : ℝ) = χ * (Real.pi * (M : ℝ)) by ring, Real.sqrt_mul hχ0]
  rw [hsqrt]
  have hpiM : Real.sqrt (Real.pi * (M : ℝ)) ≤ 2 * (M : ℝ) := by
    have hsq_le : Real.pi * (M : ℝ) ≤ (2 * (M : ℝ)) ^ 2 := by
      have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      calc
        Real.pi * (M : ℝ) ≤ 4 * (M : ℝ) := mul_le_mul_of_nonneg_right hpi hM_nonneg
        _ ≤ 4 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hM_le_sq (by norm_num)
        _ = (2 * (M : ℝ)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have hcross : 2 * (1 + χ) * (Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ))) * (M : ℝ) ≤
      4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ 2 * (1 + χ) * Real.sqrt χ * (M : ℝ) := by positivity
    calc
      2 * (1 + χ) * (Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ))) * (M : ℝ)
        = (2 * (1 + χ) * Real.sqrt χ * (M : ℝ)) * Real.sqrt (Real.pi * (M : ℝ)) := by ring
      _ ≤ (2 * (1 + χ) * Real.sqrt χ * (M : ℝ)) * (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hpiM hnonneg
      _ = 4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 := by ring
  have hlin : 4 * χ * (M : ℝ) ≤ 4 * χ * (M : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hM_le_sq (by positivity)
  have hrhs : (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 =
      (1 + χ) ^ 2 * (M : ℝ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 +
        4 * χ * (M : ℝ) ^ 2 := by
    calc
      (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2
        = ((1 + χ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ + 4 * Real.sqrt χ ^ 2) * (M : ℝ) ^ 2 := by
            ring
      _ = ((1 + χ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ + 4 * χ) * (M : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hχ0]
      _ = (1 + χ) ^ 2 * (M : ℝ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 +
            4 * χ * (M : ℝ) ^ 2 := by ring
  linarith

/-- Under opposite Tx/Rx polarizations, BD-FIS strictly outperforms average BD-RIS whenever
`M ≥ 1` (`N ≥ 2`) and `0 < χ`. -/
theorem oppoPol_bdrisAvgPower_lt_bdfisPower {M : ℕ} (hM : 1 ≤ M) {χ : ℝ} (hχ0 : 0 < χ) :
    oppoPolBdrisAvgPower M χ < oppoPolBdfisPower M χ := by
  have hχ_nonneg : 0 ≤ χ := le_of_lt hχ0
  rw [oppoPolBdrisAvgPower_eq_simplified, oppoPolBdfisPower_def]
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (Real.pi * χ * (M : ℝ)) =
      Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ)) := by
    rw [show Real.pi * χ * (M : ℝ) = χ * (Real.pi * (M : ℝ)) by ring, Real.sqrt_mul hχ_nonneg]
  rw [hsqrt]
  have hpiM : Real.sqrt (Real.pi * (M : ℝ)) < 2 * (M : ℝ) := by
    have hsq_lt : Real.pi * (M : ℝ) < (2 * (M : ℝ)) ^ 2 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      calc
        Real.pi * (M : ℝ) < 4 * (M : ℝ) := mul_lt_mul_of_pos_right hpi hM_pos
        _ ≤ 4 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hM_le_sq (by norm_num)
        _ = (2 * (M : ℝ)) ^ 2 := by ring
    exact (Real.sqrt_lt' (by positivity)).mpr hsq_lt
  have hcross : 2 * (1 + χ) * (Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ))) * (M : ℝ) <
      4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 := by
    have hpos : 0 < 2 * (1 + χ) * Real.sqrt χ * (M : ℝ) := by positivity
    calc
      2 * (1 + χ) * (Real.sqrt χ * Real.sqrt (Real.pi * (M : ℝ))) * (M : ℝ)
        = (2 * (1 + χ) * Real.sqrt χ * (M : ℝ)) * Real.sqrt (Real.pi * (M : ℝ)) := by ring
      _ < (2 * (1 + χ) * Real.sqrt χ * (M : ℝ)) * (2 * (M : ℝ)) :=
          mul_lt_mul_of_pos_left hpiM hpos
      _ = 4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 := by ring
  have hlin : 4 * χ * (M : ℝ) ≤ 4 * χ * (M : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hM_le_sq (by positivity)
  have hrhs : (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2 =
      (1 + χ) ^ 2 * (M : ℝ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 +
        4 * χ * (M : ℝ) ^ 2 := by
    calc
      (1 + χ + 2 * Real.sqrt χ) ^ 2 / 4 * (2 * (M : ℝ)) ^ 2
        = ((1 + χ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ + 4 * Real.sqrt χ ^ 2) * (M : ℝ) ^ 2 := by
            ring
      _ = ((1 + χ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ + 4 * χ) * (M : ℝ) ^ 2 := by
            rw [Real.sq_sqrt hχ_nonneg]
      _ = (1 + χ) ^ 2 * (M : ℝ) ^ 2 + 4 * (1 + χ) * Real.sqrt χ * (M : ℝ) ^ 2 +
            4 * χ * (M : ℝ) ^ 2 := by ring
  linarith

/-! ### Source discrepancy witnesses (arXiv:2512.03872v2) -/

/-- Counterexample to the opposite-polarization entry-product norm claim in `main.tex:350`
(`|[h_R]_n [h_T]_n| = 1` for `n ≤ N/2` and `χ` for `n > N/2`): at `M = 1, χ = 1/4, polR = V,
polT = H`, the first-half entry norm is `1/2 ≠ 1` and the second-half entry norm is `1/2 ≠ 1/4`. -/
theorem oppoPol_entry_product_norm_erratum_witness (dR dT dA θR θT lam : ℝ) :
    ‖dualPolChannelRx 1 .vertical (1 / 4 : ℝ) dR dA θR lam 0 0 *
        dualPolChannelTx 1 .horizontal (1 / 4 : ℝ) dT dA θT lam 0 0‖ = 1 / 2 ∧
      (‖dualPolChannelRx 1 .vertical (1 / 4 : ℝ) dR dA θR lam 0 0 *
          dualPolChannelTx 1 .horizontal (1 / 4 : ℝ) dT dA θT lam 0 0‖ ≠ 1 ∧
        ‖dualPolChannelRx 1 .vertical (1 / 4 : ℝ) dR dA θR lam 0 1 *
            dualPolChannelTx 1 .horizontal (1 / 4 : ℝ) dT dA θT lam 1 0‖ ≠ (1 / 4 : ℝ)) := by
  have h0 : (0 : Fin (2 * 1)) = (Fin.castAdd 1 (0 : Fin 1)).cast (two_mul 1).symm := rfl
  have h1 : (1 : Fin (2 * 1)) = (Fin.natAdd 1 (0 : Fin 1)).cast (two_mul 1).symm := rfl
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn0 : ‖dualPolChannelRx 1 .vertical (1 / 4 : ℝ) dR dA θR lam 0 0 *
      dualPolChannelTx 1 .horizontal (1 / 4 : ℝ) dT dA θT lam 0 0‖ = 1 / 2 := by
    rw [h0, oppoPol_entry_mul_fst (by decide : Polarization.vertical ≠ .horizontal)]
    simp only [norm_mul, norm_losChannelRx_apply, norm_losChannelTx_apply, mul_one,
      Complex.norm_real, hsqrt]
    norm_num
  have hn1 : ‖dualPolChannelRx 1 .vertical (1 / 4 : ℝ) dR dA θR lam 0 1 *
      dualPolChannelTx 1 .horizontal (1 / 4 : ℝ) dT dA θT lam 1 0‖ = 1 / 2 := by
    rw [h1, oppoPol_entry_mul_snd (by decide : Polarization.vertical ≠ .horizontal)]
    simp only [norm_mul, norm_losChannelRx_apply, norm_losChannelTx_apply, mul_one,
      Complex.norm_real, hsqrt]
    norm_num
  refine ⟨hn0, ?_, ?_⟩
  · linarith
  · linarith

/-- Counterexamples to the strict inequality claim in `main.tex:412` (`P_R^{BDFIS}` is
"always higher than the received power of BD-RIS") under `0 ≤ χ ≤ 1`: (1) at `χ = 0`, average
BD-RIS and BD-FIS powers are equal (`M ^ 2`); (2) instantaneously at any `(M, χ)` with
`sin θ_R + sin θ_T = 0` (maximal `|g_R g_T| = M`), the BD-RIS upper bound equals `P_R^{BDFIS}`
and is attained by a unitary BD-RIS matrix. -/
theorem oppoPol_bdfis_vs_bdris_strict_erratum_witness (M : ℕ) {polR polT : Polarization}
    (hpol : polR ≠ polT) {χ : ℝ} (hχ : 0 ≤ χ) {θR θT : ℝ}
    (hθ : Real.sin θR + Real.sin θT = 0) (dR dT dA lam : ℝ) :
    oppoPolBdrisAvgPower M 0 = oppoPolBdfisPower M 0 ∧
      ∃ Θ ∈ Matrix.unitaryGroup (Fin (2 * M)) ℂ,
        receivedPower Θ
            (dualPolChannelRx M polR χ dR dA θR lam)
            (dualPolChannelTx M polT χ dT dA θT lam) =
          oppoPolBdfisPower M χ := by
  refine ⟨?_, ?_⟩
  · rw [oppoPolBdrisAvgPower_eq_simplified, oppoPolBdfisPower_def]
    simp
    ring
  · obtain ⟨Θ, hΘ, heq⟩ := oppoPol_bdris_receivedPower_eq M hpol hχ dR dT dA θR θT lam
    refine ⟨Θ, hΘ, heq.trans ?_⟩
    rw [losChannel_inner_norm_eq_of_sin_add_eq_zero M dR dT dA θR θT lam hθ,
      oppoPolBdfisPower_def]
    ring

end Papers.arxiv_2512_03872

end
