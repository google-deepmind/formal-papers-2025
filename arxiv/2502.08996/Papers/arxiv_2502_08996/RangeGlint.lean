module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Junsheng Mu, Shuangyang Li,
   Marco Lops, Jianhua Zhang, "Masked Modulation: High-Throughput Half-Duplex ISAC Transmission
   Waveform Design", arXiv:2502.08996 (v2), https://arxiv.org/abs/2502.08996. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_08996.Defs

/-!
# Range Glint Effect, Fourier Identities, and Difference-Set Characterization

This module formalizes the deterministic and mask-level mainlobe fluctuation results of
Xiong, Mu, Li, Lops, and Zhang (`arXiv:2502.08996v2`, Sections II.C and III) under standard
Lean axioms.

## Main declarations

- **ARGI invariants and blind range (`ssec:metric`)**: `argi_neg`, `argi_smul`,
  `argi_eq_sum_rgi`, `argi_nonneg`, `argi_eq_zero_iff`, `argi_add_const`,
  `cyclicMainlobe_zero`.
- **Energy accumulation efficiency & throughput (`ssec:metric`)**: `maskCrossCorr_zero`,
  `periodicACF_zero_of_isBinaryMask`, `maskCrossCorr_eq_sub_periodicACF`, `sum_periodicACF`,
  `sum_maskCrossCorr`, `sum_Ico_maskCrossCorr`, `energyAccumulationEfficiency_eq`,
  `energyAccumulationEfficiency_le_quarter`, `energyAccumulationEfficiency_eq_quarter_iff`,
  `commThroughput_eq_dutyCycle_mul_logb`.
- **Unitary DFT Parseval & ACF identities**: `dft_plancherel`, `sum_norm_dft_sq`,
  `sum_norm_unitaryDFT_sq`, `sum_norm_unitaryDFT_sq_of_isBinaryMask`, `periodicACF_neg`,
  `dft_periodicACF`, `periodicACF_eq_dft_norm_sq`, `sum_periodicACF_sq`.
- **Deterministic ARGI, PSV, and alternative form (`sec:range_glint`)**:
  `argi_periodicACF_eq`, `argi_maskCrossCorr_eq`, `argi_cyclicMainlobe_eq`,
  `powerSpectralVariance_eq`, `powerSpectralVariance_nonneg`,
  `argi_cyclicMainlobe_eq_powerSpectralVariance`,
  `argi_cyclicMainlobe_le_iff_powerSpectralVariance_le`, `eargi_alternative`,
  `isMainlobeFluctuationIdeal_iff_argi_maskCrossCorr_eq_zero`.
- **Binary sequence ACF shift & difference-set characterization (`ssec:solving_rgm`)**:
  `one_sub_two_mul_mem_pm_one`, `periodicACF_one_sub_two_mul`, `argi_periodicACF_one_sub_two_mul`,
  `isMainlobeFluctuationIdeal_of_isDifferenceSet`,
  `isDifferenceSet_of_isMainlobeFluctuationIdeal`,
  `isMainlobeFluctuationIdeal_indicator_iff`,
  `isMainlobeFluctuationIdeal_iff_exists_isDifferenceSet`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Remark on ARGI as conditional variance (`main.tex:235-241`): `argi_eq_sum_rgi`.
  - Blind range at `k = 0` (`main.tex:226`): `cyclicMainlobe_zero`, `maskCrossCorr_zero`.
  - Proposition `\label{prop:irgi_property}` (`main.tex:244-250`): `argi_neg`, `argi_add_const`.
  - Energy accumulation efficiency & throughput (`main.tex:269-309`):
    `energyAccumulationEfficiency_eq`, `energyAccumulationEfficiency_le_quarter`,
    `commThroughput_eq_dutyCycle_mul_logb`.
  - Proposition `\label{prop:det_irgi}` (`main.tex:350-358`, `806-822`):
    `argi_cyclicMainlobe_eq`, `argi_maskCrossCorr_eq`.
  - Power spectral variance `\eqref{psv}` (`main.tex:362-367`): `powerSpectralVariance_eq`.
  - Lemma `\label{lem:eargi_alternative}` (`main.tex:421-439`): `eargi_alternative`.
  - Lemma `\label{lem:zo2pm}` (`main.tex:458-474`): `one_sub_two_mul_mem_pm_one`,
    `periodicACF_one_sub_two_mul`, `argi_periodicACF_one_sub_two_mul`.
  - Difference-set characterization (`main.tex:478-490`):
    `isMainlobeFluctuationIdeal_of_isDifferenceSet`,
    `isDifferenceSet_of_isMainlobeFluctuationIdeal`.
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators

section RangeGlintProperties

private lemma card_Ico_one_cast {N : ℕ} (hN : 1 < N) :
    ((Finset.Ico 1 N).card : ℝ) = (N : ℝ) - 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.le_of_lt hN), Nat.cast_one]

private lemma sub_one_ne_zero {N : ℕ} (hN : 1 < N) : (N : ℝ) - 1 ≠ 0 := by
  have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Negating the mainlobe sequence preserves ARGI (Proposition 1, `prop:irgi_property`, part 1). -/
theorem argi_neg (N : ℕ) (r : ℕ → ℝ) : argi N (-r) = argi N r := by
  simp only [argi_def, Pi.neg_apply, neg_sq, Finset.sum_neg_distrib]
  ring

/-- Scaling the mainlobe sequence by `c` scales ARGI by `c^2`. -/
theorem argi_smul (N : ℕ) (c : ℝ) (r : ℕ → ℝ) :
    argi N (fun k ↦ c * r k) = c ^ 2 * argi N r := by
  simp only [argi_def, mul_pow, ← Finset.mul_sum]
  ring

/-- Conditional-variance formula expressing ARGI as the average RGI over non-blind bins
`1 ≤ k ≤ N - 1` (`main.tex:235-241`). -/
theorem argi_eq_sum_rgi (N : ℕ) (hN : 1 < N) (r : ℕ → ℝ) :
    argi N r = (∑ k ∈ Finset.Ico 1 N, rgi N r k) / ((N : ℝ) - 1) := by
  set μ : ℝ := (∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1)
  have hm : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  have hsum_eq : ∑ k ∈ Finset.Ico 1 N, r k = ((N : ℝ) - 1) * μ := by
    dsimp [μ]
    field_simp [hm]
  have hcard : ((Finset.Ico 1 N).card : ℝ) = (N : ℝ) - 1 := card_Ico_one_cast hN
  have hexp : ∑ k ∈ Finset.Ico 1 N, rgi N r k =
      (∑ k ∈ Finset.Ico 1 N, (r k) ^ 2) - ((N : ℝ) - 1) * μ ^ 2 := by
    calc ∑ k ∈ Finset.Ico 1 N, rgi N r k
        = ∑ k ∈ Finset.Ico 1 N, ((r k) ^ 2 - 2 * μ * r k + μ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [rgi_def]
          change (r k - μ) ^ 2 = _
          ring
      _ = (∑ k ∈ Finset.Ico 1 N, (r k) ^ 2) - 2 * μ * (∑ k ∈ Finset.Ico 1 N, r k) +
            ((Finset.Ico 1 N).card : ℝ) * μ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ = (∑ k ∈ Finset.Ico 1 N, (r k) ^ 2) - ((N : ℝ) - 1) * μ ^ 2 := by
          rw [hsum_eq, hcard]
          ring
  rw [argi_def, hexp]
  change _ - μ ^ 2 = _
  field_simp [hm]

/-- ARGI is always nonnegative. -/
theorem argi_nonneg (N : ℕ) (r : ℕ → ℝ) : 0 ≤ argi N r := by
  by_cases hN : 1 < N
  · rw [argi_eq_sum_rgi N hN r]
    refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) ?_
    · rw [rgi_def]
      exact sq_nonneg _
    · have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith
  · have hle : N ≤ 1 := Nat.le_of_not_lt hN
    have hIco : Finset.Ico 1 N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [argi_def, hIco, Finset.sum_empty, Finset.sum_empty]
    norm_num

/-- ARGI vanishes for `1 < N` iff `r` is constant on `1 ≤ k ≤ N - 1`. -/
theorem argi_eq_zero_iff (N : ℕ) (hN : 1 < N) (r : ℕ → ℝ) :
    argi N r = 0 ↔ ∃ c : ℝ, ∀ k ∈ Finset.Ico 1 N, r k = c := by
  have hm_pos : 0 < (N : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  constructor
  · intro h
    rw [argi_eq_sum_rgi N hN r, div_eq_zero_iff] at h
    have hsum : ∑ k ∈ Finset.Ico 1 N, rgi N r k = 0 :=
      h.resolve_right (ne_of_gt hm_pos)
    have hzero : ∀ k ∈ Finset.Ico 1 N, rgi N r k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by rw [rgi_def]; exact sq_nonneg _).mp hsum
    refine ⟨(∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1), fun k hk ↦ ?_⟩
    have hsq := hzero k hk
    rw [rgi_def, sq_eq_zero_iff, sub_eq_zero] at hsq
    exact hsq
  · rintro ⟨c, hc⟩
    rw [argi_eq_sum_rgi N hN r]
    have hmean : (∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1) = c := by
      have hsum : ∑ l ∈ Finset.Ico 1 N, r l = ((N : ℝ) - 1) * c := by
        rw [Finset.sum_congr rfl fun l hl ↦ hc l hl, Finset.sum_const, nsmul_eq_mul,
          card_Ico_one_cast hN]
      rw [hsum, mul_div_cancel_left₀ c (ne_of_gt hm_pos)]
    have hrgi : ∑ k ∈ Finset.Ico 1 N, rgi N r k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [rgi_def, hmean, hc k hk, sub_self, sq, mul_zero]
    rw [hrgi, zero_div]

/-- Adding a constant shift `c` preserves ARGI when `1 < N` (Proposition 1, `prop:irgi_property`,
part 2). -/
theorem argi_add_const (N : ℕ) (hN : 1 < N) (r : ℕ → ℝ) (c : ℝ) :
    argi N (fun k ↦ r k + c) = argi N r := by
  rw [argi_eq_sum_rgi N hN, argi_eq_sum_rgi N hN]
  have hm : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  have hmean :
      (∑ l ∈ Finset.Ico 1 N, (r l + c)) / ((N : ℝ) - 1) =
        (∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1) + c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_Ico_one_cast hN]
    field_simp [hm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rgi_def, rgi_def, hmean]
  ring

/-- Blind range at `k = 0`: the cyclic mainlobe vanishes at zero delay for every binary mask
(`main.tex:226`). -/
theorem cyclicMainlobe_zero {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    (x : ZMod N → ℂ) : cyclicMainlobe m x 0 = 0 := by
  rw [cyclicMainlobe_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sub_zero]
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

end RangeGlintProperties

section EfficiencyAndThroughput

private lemma isBinaryMask_one_sub_mul {N : ℕ} {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    (n : ZMod N) : (1 - m n) * m n = 0 := by
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

private lemma isBinaryMask_sq {N : ℕ} {m : ZMod N → ℝ} (hm : IsBinaryMask m) (n : ZMod N) :
    (m n) ^ 2 = m n := by
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

private lemma sum_zmod_sub {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : ZMod N → M)
    (k : ZMod N) : ∑ n : ZMod N, f (n - k) = ∑ n : ZMod N, f n :=
  Fintype.sum_equiv (Equiv.subRight k) _ _ fun _ ↦ rfl

private lemma sum_range_eq_sum_zmod {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ k ∈ Finset.range N, f (k : ZMod N) = ∑ k : ZMod N, f k := by
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ZMod N)) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hval : (a : ZMod N).val = (b : ZMod N).val := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  · intro y _
    exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
  · intro _ _
    rfl

/-- Mask cross-correlation vanishes at the zero-delay blind range bin `k = 0`. -/
theorem maskCrossCorr_zero {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m) :
    maskCrossCorr m 0 = 0 := by
  rw [maskCrossCorr_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sub_zero]
  exact isBinaryMask_one_sub_mul hm n

/-- For a binary mask `m`, `[r_m]_0 = ρ * N`. -/
theorem periodicACF_zero_of_isBinaryMask {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) : periodicACF m 0 = dutyCycle m * (N : ℝ) :=
  Complex.cyclicAutoCorr_zero_of_isBinaryUnitSeq hm

/-- Mask cross-correlation identity `a_k = ρ * N - [r_m]_k` (`\eqref{expected_mainlobe}`,
`main.tex:275`). -/
theorem maskCrossCorr_eq_sub_periodicACF {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) :
    maskCrossCorr m k = dutyCycle m * (N : ℝ) - periodicACF m k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [maskCrossCorr_apply, periodicACF_apply, dutyCycle_def, div_mul_cancel₀ _ hN]
  have hexp : ∑ n : ZMod N, (1 - m n) * m (n - k) =
      (∑ n : ZMod N, m (n - k)) - ∑ n : ZMod N, m n * m (n - k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hexp, sum_zmod_sub]

/-- Total sum of the periodic ACF: `∑_k [r_m]_k = (ρ * N)^2`. -/
theorem sum_periodicACF {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    ∑ k : ZMod N, periodicACF m k = (dutyCycle m * (N : ℝ)) ^ 2 :=
  Complex.sum_cyclicAutoCorr m

/-- Total mask cross-correlation sum `∑_k a_k = ρ (1 - ρ) N^2` (`main.tex:293-297`). -/
theorem sum_maskCrossCorr {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    ∑ k : ZMod N, maskCrossCorr m k = dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 := by
  simp_rw [maskCrossCorr_eq_sub_periodicACF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    sum_periodicACF]
  ring

/-- Non-blind mask cross-correlation sum `∑_{k=1}^{N-1} a_k = ρ (1 - ρ) N^2`. -/
theorem sum_Ico_maskCrossCorr {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m) :
    ∑ k ∈ Finset.Ico 1 N, maskCrossCorr m (k : ZMod N) =
      dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 := by
  rw [Finset.sum_Ico_eq_sub _ (NeZero.pos N), Finset.sum_range_one, Nat.cast_zero,
    maskCrossCorr_zero hm, sub_zero, sum_range_eq_sum_zmod, sum_maskCrossCorr]

/-- Energy accumulation efficiency `η_S = ρ (1 - ρ)` (`main.tex:301`). -/
theorem energyAccumulationEfficiency_eq {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    energyAccumulationEfficiency N (fun k ↦ maskCrossCorr m (k : ZMod N)) =
      dutyCycle m * (1 - dutyCycle m) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [energyAccumulationEfficiency_def, sum_range_eq_sum_zmod, sum_maskCrossCorr]
  field_simp [hN]

/-- Upper bound `ρ (1 - ρ) ≤ 1 / 4` (`main.tex:303`). -/
theorem energyAccumulationEfficiency_le_quarter {ρ : ℝ} : ρ * (1 - ρ) ≤ 1 / 4 := by
  have h : 0 ≤ (ρ - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Energy accumulation efficiency equals `1 / 4` iff `ρ = 1 / 2` (`main.tex:303`). -/
theorem energyAccumulationEfficiency_eq_quarter_iff {ρ : ℝ} :
    ρ * (1 - ρ) = 1 / 4 ↔ ρ = 1 / 2 := by
  have h : 1 / 4 - ρ * (1 - ρ) = (ρ - 1 / 2) ^ 2 := by ring
  constructor
  · intro heq
    have hsq : (ρ - 1 / 2) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro heq
    subst heq
    norm_num

/-- Mask-level energy accumulation efficiency bound `η_S ≤ 1 / 4`. -/
theorem energyAccumulationEfficiency_maskCrossCorr_le_quarter {N : ℕ} [NeZero N]
    (m : ZMod N → ℝ) :
    energyAccumulationEfficiency N (fun k ↦ maskCrossCorr m (k : ZMod N)) ≤ 1 / 4 := by
  rw [energyAccumulationEfficiency_eq]
  exact energyAccumulationEfficiency_le_quarter

/-- Communication throughput `T = ρ log_2 |S|` (`main.tex:308`). -/
theorem commThroughput_eq_dutyCycle_mul_logb {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (S : ℕ) :
    commThroughput m S = dutyCycle m * Real.logb 2 (S : ℝ) := by
  rw [commThroughput_def, dutyCycle_def]

end EfficiencyAndThroughput

section FourierAndParseval

private lemma starRingEnd_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

/-- Plancherel identity for `ZMod.dft` derived from `ZMod.dft_dft` and `ZMod.dft_apply`. -/
theorem dft_plancherel {N : ℕ} [NeZero N] (Φ Ψ : ZMod N → ℂ) :
    ∑ k : ZMod N, ZMod.dft Φ k * starRingEnd ℂ (ZMod.dft Ψ k) =
      (N : ℂ) * ∑ j : ZMod N, Φ j * starRingEnd ℂ (Ψ j) := by
  have hconj : ∀ k : ZMod N,
      starRingEnd ℂ (ZMod.dft Ψ k) =
        ∑ j : ZMod N, ZMod.stdAddChar (-(k * (-j))) * starRingEnd ℂ (Ψ j) := by
    intro k
    rw [ZMod.dft_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, map_mul, starRingEnd_stdAddChar]
    have heq : -(j * k) = k * (-j) := by ring
    rw [heq]
  simp_rw [hconj]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ j : ZMod N, ∑ k : ZMod N,
        ZMod.dft Φ k * (ZMod.stdAddChar (-(k * (-j))) * starRingEnd ℂ (Ψ j))
      = ∑ j : ZMod N, starRingEnd ℂ (Ψ j) *
          ∑ k : ZMod N, ZMod.stdAddChar (-(k * (-j))) * ZMod.dft Φ k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : ZMod N, starRingEnd ℂ (Ψ j) * ZMod.dft (ZMod.dft Φ) (-j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ZMod.dft_apply]
        simp_rw [smul_eq_mul]
    _ = ∑ j : ZMod N, starRingEnd ℂ (Ψ j) * ((N : ℂ) * Φ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [congr_fun (ZMod.dft_dft Φ) (-j), neg_neg, smul_eq_mul]
    _ = (N : ℂ) * ∑ j : ZMod N, Φ j * starRingEnd ℂ (Ψ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Parseval identity for `ZMod.dft`. -/
theorem sum_norm_dft_sq {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  have h := dft_plancherel Φ Φ
  have hnorm : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm] at h
  have hcast : ((∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using h
  exact Complex.ofReal_injective hcast

private lemma norm_unitaryDFT_sq {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) :
    ‖unitaryDFT m k‖ ^ 2 = (N : ℝ)⁻¹ * ‖ZMod.dft (fun j ↦ (m j : ℂ)) k‖ ^ 2 := by
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [unitaryDFT_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hNpos]

/-- Parseval identity for `unitaryDFT`: `∑_k ‖(F m)_k‖^2 = ∑_n (m n)^2`. -/
theorem sum_norm_unitaryDFT_sq {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    ∑ k : ZMod N, ‖unitaryDFT m k‖ ^ 2 = ∑ n : ZMod N, (m n) ^ 2 :=
  Complex.sum_norm_unitaryDFT_sq m

/-- Parseval specialization for binary masks: `∑_k ‖(F m)_k‖^2 = ρ * N`. -/
theorem sum_norm_unitaryDFT_sq_of_isBinaryMask {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) :
    ∑ k : ZMod N, ‖unitaryDFT m k‖ ^ 2 = dutyCycle m * (N : ℝ) :=
  Complex.sum_norm_unitaryDFT_sq_of_isBinaryUnitSeq hm

/-- Convolution-ACF theorem: `ZMod.dft` of `periodicACF m` equals `N * ‖unitaryDFT m‖^2`
(`main.tex:278-297`, `332`). -/
theorem dft_periodicACF {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun j ↦ (periodicACF m j : ℂ)) k = (N : ℂ) * (‖unitaryDFT m k‖ ^ 2 : ℂ) :=
  Complex.dft_cyclicAutoCorr m k

/-- The periodic autocorrelation of a real sequence is even: `[r_m]_{-k} = [r_m]_k`. -/
theorem periodicACF_neg {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) :
    periodicACF m (-k) = periodicACF m k :=
  Complex.cyclicAutoCorr_neg m k

/-- Frequency-domain representation of the periodic ACF (`main.tex:279, 332`). -/
theorem periodicACF_eq_dft_norm_sq {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (j : ZMod N) :
    (periodicACF m j : ℂ) = ZMod.dft (fun k ↦ (‖unitaryDFT m k‖ ^ 2 : ℂ)) j :=
  Complex.cyclicAutoCorr_eq_dft_norm_sq m j

/-- Fourth-norm identity `∑_k [r_m]_k^2 = N * ‖F m‖_4^4` (`main.tex:812`). -/
theorem sum_periodicACF_sq {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    ∑ k : ZMod N, (periodicACF m k) ^ 2 = (N : ℝ) * dftFourthNormPow m :=
  Complex.sum_cyclicAutoCorr_sq m

end FourierAndParseval

section DeterministicRangeGlint

/-- ARGI of the periodic autocorrelation sequence of a binary mask `m`. -/
theorem argi_periodicACF_eq {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) :
    argi N (fun k ↦ periodicACF m (k : ZMod N)) =
      (N : ℝ) / ((N : ℝ) - 1) * dftFourthNormPow m -
        ((dutyCycle m) ^ 2 * (N : ℝ) ^ 3 *
          ((dutyCycle m) ^ 2 * (N : ℝ) - 2 * dutyCycle m + 1)) / ((N : ℝ) - 1) ^ 2 := by
  have hm_ne : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  have hsum2 : ∑ k ∈ Finset.Ico 1 N, (periodicACF m (k : ZMod N)) ^ 2 =
      (N : ℝ) * dftFourthNormPow m - (dutyCycle m * (N : ℝ)) ^ 2 := by
    rw [Finset.sum_Ico_eq_sub _ (NeZero.pos N), Finset.sum_range_one, Nat.cast_zero,
      periodicACF_zero_of_isBinaryMask hm,
      sum_range_eq_sum_zmod (fun k : ZMod N ↦ (periodicACF m k) ^ 2), sum_periodicACF_sq]
  have hsum1 : ∑ l ∈ Finset.Ico 1 N, periodicACF m (l : ZMod N) =
      (dutyCycle m * (N : ℝ)) ^ 2 - dutyCycle m * (N : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ (NeZero.pos N), Finset.sum_range_one, Nat.cast_zero,
      periodicACF_zero_of_isBinaryMask hm, sum_range_eq_sum_zmod, sum_periodicACF]
  rw [argi_def, hsum2, hsum1]
  field_simp [hm_ne]
  ring

/-- Pure-mask ARGI formula for `r k = maskCrossCorr m (k : ZMod N)` (Proposition 2,
`prop:det_irgi`, `main.tex:353`, `429-430`). -/
theorem argi_maskCrossCorr_eq {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) :
    argi N (fun k ↦ maskCrossCorr m (k : ZMod N)) =
      (N : ℝ) / ((N : ℝ) - 1) * dftFourthNormPow m -
        ((dutyCycle m) ^ 2 * (N : ℝ) ^ 3 *
          ((dutyCycle m) ^ 2 * (N : ℝ) - 2 * dutyCycle m + 1)) / ((N : ℝ) - 1) ^ 2 := by
  have hfun : (fun k : ℕ ↦ maskCrossCorr m (k : ZMod N)) =
      (fun k : ℕ ↦ -periodicACF m (k : ZMod N) + dutyCycle m * (N : ℝ)) := by
    ext k
    rw [maskCrossCorr_eq_sub_periodicACF]
    ring
  rw [hfun, argi_add_const N hN]
  change argi N (-(fun k : ℕ ↦ periodicACF m (k : ZMod N))) = _
  rw [argi_neg, argi_periodicACF_eq hN hm]

/-- For constant-modulus signals `∀ n, ‖x n‖ = 1`, `cyclicMainlobe m x k = maskCrossCorr m k`. -/
theorem cyclicMainlobe_eq_maskCrossCorr_of_norm_eq_one {N : ℕ} [NeZero N] (m : ZMod N → ℝ)
    {x : ZMod N → ℂ} (hx : ∀ n : ZMod N, ‖x n‖ = 1) (k : ZMod N) :
    cyclicMainlobe m x k = maskCrossCorr m k := by
  rw [cyclicMainlobe_apply, maskCrossCorr_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hx (n - k), one_pow, mul_one]

/-- **Proposition 2 (`prop:det_irgi`, `main.tex:350-358`)**: ARGI of deterministic
constant-modulus waveforms (`∀ n, ‖x n‖ = 1`). -/
theorem argi_cyclicMainlobe_eq {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) {x : ZMod N → ℂ} (hx : ∀ n : ZMod N, ‖x n‖ = 1) :
    argi N (fun k ↦ cyclicMainlobe m x (k : ZMod N)) =
      (N : ℝ) / ((N : ℝ) - 1) * dftFourthNormPow m -
        ((dutyCycle m) ^ 2 * (N : ℝ) ^ 3 *
          ((dutyCycle m) ^ 2 * (N : ℝ) - 2 * dutyCycle m + 1)) / ((N : ℝ) - 1) ^ 2 := by
  have hfun : (fun k : ℕ ↦ cyclicMainlobe m x (k : ZMod N)) =
      (fun k : ℕ ↦ maskCrossCorr m (k : ZMod N)) := by
    ext k
    exact cyclicMainlobe_eq_maskCrossCorr_of_norm_eq_one m hx (k : ZMod N)
  rw [hfun, argi_maskCrossCorr_eq hN hm]

/-- Power spectral variance identity `PSV(m) = (1 / N) ‖F m‖_4^4 - ρ^2` (`\eqref{psv}`,
`main.tex:362-367`). -/
theorem powerSpectralVariance_eq {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m) :
    powerSpectralVariance m = dftFourthNormPow m / (N : ℝ) - (dutyCycle m) ^ 2 :=
  Complex.powerSpectralVariance_eq_of_isBinaryUnitSeq hm

/-- Power spectral variance is always nonnegative. -/
theorem powerSpectralVariance_nonneg {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    0 ≤ powerSpectralVariance m :=
  Complex.powerSpectralVariance_nonneg m

/-- Deterministic constant-modulus ARGI expressed directly via `powerSpectralVariance`. -/
theorem argi_cyclicMainlobe_eq_powerSpectralVariance {N : ℕ} [NeZero N] (hN : 1 < N)
    {m : ZMod N → ℝ} (hm : IsBinaryMask m) {x : ZMod N → ℂ} (hx : ∀ n : ZMod N, ‖x n‖ = 1) :
    argi N (fun k ↦ cyclicMainlobe m x (k : ZMod N)) =
      (N : ℝ) ^ 2 / ((N : ℝ) - 1) * powerSpectralVariance m -
        (dutyCycle m * (N : ℝ) * (dutyCycle m * (N : ℝ) - 1)) ^ 2 / ((N : ℝ) - 1) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm_ne : (N : ℝ) - 1 ≠ 0 := sub_one_ne_zero hN
  have hdft : dftFourthNormPow m = (N : ℝ) * (powerSpectralVariance m + (dutyCycle m) ^ 2) := by
    have hpsv := powerSpectralVariance_eq hm
    field_simp [hN_ne] at hpsv
    linarith
  rw [argi_cyclicMainlobe_eq hN hm hx, hdft]
  field_simp [hm_ne]
  ring

/-- At fixed duty cycle, minimizing deterministic ARGI is equivalent to minimizing PSV
(`main.tex:368`). -/
theorem argi_cyclicMainlobe_le_iff_powerSpectralVariance_le {N : ℕ} [NeZero N] (hN : 1 < N)
    {m₁ m₂ : ZMod N → ℝ} (hm₁ : IsBinaryMask m₁) (hm₂ : IsBinaryMask m₂)
    (hρ : dutyCycle m₁ = dutyCycle m₂) {x : ZMod N → ℂ} (hx : ∀ n : ZMod N, ‖x n‖ = 1) :
    argi N (fun k ↦ cyclicMainlobe m₁ x (k : ZMod N)) ≤
        argi N (fun k ↦ cyclicMainlobe m₂ x (k : ZMod N)) ↔
      powerSpectralVariance m₁ ≤ powerSpectralVariance m₂ := by
  have hc : 0 < (N : ℝ) ^ 2 / ((N : ℝ) - 1) := by
    refine div_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2) ?_
    have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [argi_cyclicMainlobe_eq_powerSpectralVariance hN hm₁ hx,
    argi_cyclicMainlobe_eq_powerSpectralVariance hN hm₂ hx, hρ]
  constructor <;> intro h
  · have hmul : (N : ℝ) ^ 2 / ((N : ℝ) - 1) * powerSpectralVariance m₁ ≤
        (N : ℝ) ^ 2 / ((N : ℝ) - 1) * powerSpectralVariance m₂ := by linarith
    exact (mul_le_mul_iff_right₀ hc).mp hmul
  · have hmul : (N : ℝ) ^ 2 / ((N : ℝ) - 1) * powerSpectralVariance m₁ ≤
        (N : ℝ) ^ 2 / ((N : ℝ) - 1) * powerSpectralVariance m₂ :=
      (mul_le_mul_iff_right₀ hc).mpr h
    linarith

/-- **Lemma 1 (`lem:eargi_alternative`, `main.tex:421-439`)**: time-domain variance expression for
the deterministic ARGI formula. -/
theorem eargi_alternative {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) :
    (N : ℝ) / ((N : ℝ) - 1) * dftFourthNormPow m -
        ((dutyCycle m) ^ 2 * (N : ℝ) ^ 3 *
          ((dutyCycle m) ^ 2 * (N : ℝ) - 2 * dutyCycle m + 1)) / ((N : ℝ) - 1) ^ 2 =
      (∑ k ∈ Finset.Ico 1 N,
        (maskCrossCorr m (k : ZMod N) -
          (∑ l ∈ Finset.Ico 1 N, maskCrossCorr m (l : ZMod N)) / ((N : ℝ) - 1)) ^ 2) /
        ((N : ℝ) - 1) := by
  rw [← argi_maskCrossCorr_eq hN hm, argi_eq_sum_rgi N hN]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rgi_def]

/-- A mask is mainlobe-fluctuation-ideal iff the mask-level ARGI vanishes when `1 < N`. -/
theorem isMainlobeFluctuationIdeal_iff_argi_maskCrossCorr_eq_zero {N : ℕ} [NeZero N] (hN : 1 < N)
    (m : ZMod N → ℝ) :
    IsMainlobeFluctuationIdeal m ↔ argi N (fun k ↦ maskCrossCorr m (k : ZMod N)) = 0 := by
  rw [isMainlobeFluctuationIdeal_def, argi_eq_zero_iff N hN]

end DeterministicRangeGlint

section ZeroOneToPlusMinusOne

/-- When `x` is a `(0, 1)`-binary mask, `y = 1 - 2x` is a `(±1)`-binary sequence
(Lemma 2, `lem:zo2pm`, `main.tex:459`). -/
theorem one_sub_two_mul_mem_pm_one {N : ℕ} {x : ZMod N → ℝ} (hx : IsBinaryMask x) (n : ZMod N) :
    1 - 2 * x n = 1 ∨ 1 - 2 * x n = -1 :=
  Complex.one_sub_two_mul_mem_pm_one hx n

/-- **Lemma 2 (`lem:zo2pm`, `main.tex:458-474`)**: periodic ACF of the `(±1)`-sequence
`y = 1 - 2x` associated with a sequence `x`. -/
theorem periodicACF_one_sub_two_mul {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    periodicACF (fun n ↦ 1 - 2 * x n) k =
      (N : ℝ) * (1 - 4 * dutyCycle x) + 4 * periodicACF x k :=
  Complex.cyclicAutoCorr_one_sub_two_mul x k

/-- ARGI scaling between the `(0, 1)`-binary ACF and the `(±1)`-binary ACF (`main.tex:476`). -/
theorem argi_periodicACF_one_sub_two_mul {N : ℕ} [NeZero N] (hN : 1 < N) (x : ZMod N → ℝ) :
    argi N (fun k ↦ periodicACF (fun n ↦ 1 - 2 * x n) (k : ZMod N)) =
      16 * argi N (fun k ↦ periodicACF x (k : ZMod N)) := by
  have hfun : (fun k : ℕ ↦ periodicACF (fun n ↦ 1 - 2 * x n) (k : ZMod N)) =
      (fun k : ℕ ↦ 4 * periodicACF x (k : ZMod N) + (N : ℝ) * (1 - 4 * dutyCycle x)) := by
    ext k
    rw [periodicACF_one_sub_two_mul]
    ring
  rw [hfun, argi_add_const N hN, argi_smul]
  norm_num

/-- Consequently, the `(±1)`-sequence ACF has zero ARGI iff the `(0, 1)`-sequence ACF does. -/
theorem argi_periodicACF_one_sub_two_mul_eq_zero_iff {N : ℕ} [NeZero N] (hN : 1 < N)
    (x : ZMod N → ℝ) :
    argi N (fun k ↦ periodicACF (fun n ↦ 1 - 2 * x n) (k : ZMod N)) = 0 ↔
      argi N (fun k ↦ periodicACF x (k : ZMod N)) = 0 := by
  rw [argi_periodicACF_one_sub_two_mul hN]
  constructor <;> intro h <;> linarith

end ZeroOneToPlusMinusOne

section DifferenceSetCharacterization

/-- Indicator function of a finite subset `C ⊆ ZMod N` is a binary mask. -/
theorem isBinaryMask_indicator {N : ℕ} (C : Finset (ZMod N)) :
    IsBinaryMask (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) :=
  Complex.isBinaryUnitSeq_indicator C

/-- Duty cycle of the indicator mask of `C ⊆ ZMod N` equals `C.card / N`. -/
theorem dutyCycle_indicator {N : ℕ} [NeZero N] (C : Finset (ZMod N)) :
    dutyCycle (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) / (N : ℝ) :=
  Complex.cyclicMean_indicator C

/-- Periodic ACF of an indicator mask counts representations `x - y = k` in `C × C`. -/
theorem periodicACF_indicator {N : ℕ} [NeZero N] (C : Finset (ZMod N)) (k : ZMod N) :
    periodicACF (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) k =
      (((C ×ˢ C).filter fun p ↦ p.1 - p.2 = k).card : ℝ) :=
  Complex.cyclicAutoCorr_indicator C k

/-- Mask cross-correlation of an indicator mask equals
`C.card - #{(x, y) ∈ C × C | x - y = k}`. -/
theorem maskCrossCorr_indicator {N : ℕ} [NeZero N] (C : Finset (ZMod N)) (k : ZMod N) :
    maskCrossCorr (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) k =
      (C.card : ℝ) - (((C ×ˢ C).filter fun p ↦ p.1 - p.2 = k).card : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [maskCrossCorr_eq_sub_periodicACF, dutyCycle_indicator, div_mul_cancel₀ _ hN,
    periodicACF_indicator]

/-- For an `(N, K, L)`-difference set `C`, the indicator mask has constant non-blind mask
cross-correlation `a_k = K - L` (`main.tex:482`). -/
theorem maskCrossCorr_indicator_eq_of_isDifferenceSet {N K L : ℕ} [NeZero N]
    {C : Finset (ZMod N)} (hC : C.IsDifferenceSet N K L) {k : ℕ} (hk : k ∈ Finset.Ico 1 N) :
    maskCrossCorr (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) (k : ZMod N) =
      (K : ℝ) - (L : ℝ) := by
  rw [Finset.mem_Ico] at hk
  have hk_ne : (k : ZMod N) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2
  rw [maskCrossCorr_indicator, hC.card, hC.card_filter_sub_eq hk_ne]

/-- Every `(N, K, L)`-difference set in `ZMod N` yields a mainlobe-fluctuation-ideal indicator
mask (`main.tex:478-490`). -/
theorem isMainlobeFluctuationIdeal_of_isDifferenceSet {N K L : ℕ} [NeZero N]
    {C : Finset (ZMod N)} (hC : C.IsDifferenceSet N K L) :
    IsMainlobeFluctuationIdeal (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) := by
  rw [isMainlobeFluctuationIdeal_def]
  exact ⟨(K : ℝ) - (L : ℝ), fun k hk ↦ maskCrossCorr_indicator_eq_of_isDifferenceSet hC hk⟩

/-- Converse (`main.tex:478-490`): when `1 < N`, any subset `C ⊆ ZMod N` whose indicator mask
is mainlobe-fluctuation-ideal is an `(N, C.card, L)`-difference set. -/
theorem isDifferenceSet_of_isMainlobeFluctuationIdeal {N : ℕ} [NeZero N] (hN : 1 < N)
    {C : Finset (ZMod N)}
    (hm : IsMainlobeFluctuationIdeal (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0)) :
    ∃ L : ℕ, C.IsDifferenceSet N C.card L := by
  rw [isMainlobeFluctuationIdeal_def] at hm
  rcases hm with ⟨c, hc⟩
  let L : ℕ := ((C ×ˢ C).filter fun p ↦ p.1 - p.2 = (1 : ZMod N)).card
  have hc1 : c = (C.card : ℝ) - (L : ℝ) := by
    have h1mem : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, hN⟩
    have h1 := hc 1 h1mem
    rw [Nat.cast_one, maskCrossCorr_indicator] at h1
    exact h1.symm
  refine ⟨L, Finset.isDifferenceSet_iff.mpr ⟨ZMod.card N, rfl, fun d hd ↦ ?_⟩⟩
  have hk_mem : d.val ∈ Finset.Ico 1 N := by
    refine Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt d⟩
    exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero d).mpr hd)
  have hd_eq := hc d.val hk_mem
  rw [ZMod.natCast_zmod_val, maskCrossCorr_indicator, hc1] at hd_eq
  have hcast : (((C ×ˢ C).filter fun p ↦ p.1 - p.2 = d).card : ℝ) = (L : ℝ) := by linarith
  exact Nat.cast_injective hcast

/-- Equivalence between mainlobe-fluctuation ideality of the indicator mask of `C ⊆ ZMod N` and
the difference-set property when `1 < N` (`main.tex:478-490`). -/
theorem isMainlobeFluctuationIdeal_indicator_iff {N : ℕ} [NeZero N] (hN : 1 < N)
    (C : Finset (ZMod N)) :
    IsMainlobeFluctuationIdeal (fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0) ↔
      ∃ L : ℕ, C.IsDifferenceSet N C.card L :=
  ⟨isDifferenceSet_of_isMainlobeFluctuationIdeal hN,
    fun ⟨_, hC⟩ ↦ isMainlobeFluctuationIdeal_of_isDifferenceSet hC⟩

/-- Difference-set characterization for arbitrary binary masks `m : ZMod N → ℝ` when `1 < N`. -/
theorem isMainlobeFluctuationIdeal_iff_exists_isDifferenceSet {N : ℕ} [NeZero N] (hN : 1 < N)
    {m : ZMod N → ℝ} (hm : IsBinaryMask m) :
    IsMainlobeFluctuationIdeal m ↔
      ∃ C : Finset (ZMod N),
        (∀ n : ZMod N, m n = if n ∈ C then (1 : ℝ) else 0) ∧
          ∃ L : ℕ, C.IsDifferenceSet N C.card L := by
  let C : Finset (ZMod N) := Finset.univ.filter fun n ↦ m n = 1
  have hrep : m = fun n : ZMod N ↦ if n ∈ C then (1 : ℝ) else 0 := by
    ext n
    by_cases hn : m n = 1
    · have hmem : n ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩
      simp [hmem, hn]
    · have hnot : n ∉ C := fun h ↦ hn (Finset.mem_filter.mp h).2
      rcases (isBinaryMask_iff.mp hm) n with h0 | h1
      · simp [hnot, h0]
      · exact False.elim (hn h1)
  constructor
  · intro hm_ideal
    rw [hrep] at hm_ideal
    refine ⟨C, fun n ↦ congrFun hrep n, ?_⟩
    exact isDifferenceSet_of_isMainlobeFluctuationIdeal hN hm_ideal
  · rintro ⟨D, hD, L, hDL⟩
    have hfun : m = fun n : ZMod N ↦ if n ∈ D then (1 : ℝ) else 0 := funext hD
    rw [hfun]
    exact isMainlobeFluctuationIdeal_of_isDifferenceSet hDL

end DifferenceSetCharacterization

end Papers.arxiv_2502_08996
