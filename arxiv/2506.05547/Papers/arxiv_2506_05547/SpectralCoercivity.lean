module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.Spectral.CompactCoercive
public import Papers.arxiv_2506_05547.ConstrainedIndex
public import Papers.arxiv_2506_05547.ConstrainedSpectrum
public import Papers.arxiv_2506_05547.PeriodicWaves

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Spectral Gap for $\mathcal{L}_1$, Lemma 3.3, and Constrained Coercivity (`arXiv:2506.05547`)

This module formalizes the bridges between the abstract definitions (`Defs`, `PeriodicWaves`) and
the explicit Lamé realization (`LameSpectrum`), the Sturm–Picone spectral gap for $\mathcal{L}_1$
on $\{f_0, h'\}^\perp$, the repaired Lemma 3.3 (`\label{2eigenvalues}`), and the constrained
coercivity and simple zero eigenvalue of $\mathcal{L}_\Pi$ in Section 3.2 Proposition
`\ref{leman1}` of `klein-gordon-cubic4.tex`, all under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05547».snoidalWaveCont_eq_snoidalWaveCMap`,
  `snoidalOmega_eq_snoidalWaveSpeedSq`, `linearizedOpL1_eq_lameOpL1`,
  `linearizedOpL_eq_lameOpL`, `constrainedOpLPi_eq_lameOpLPi`,
  `dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2`, `lameFun1HPer2M`, `lameFun1DerivHPer1M`:
  identification of `Defs` / `PeriodicWaves` operators and profiles with `LameSpectrum`.
* `Papers.«arxiv-2506.05547».l2Inner_lameOpL1_coercive_on_orth`,
  `l2Inner_lameOpL1_hPer1_coercive_on_orth`: $L^2_{\mathrm{per}}$ and $H^1_{\mathrm{per}}$
  spectral gap for $\mathcal{L}_1$ on $\{f_0, h'\}^\perp$ via `CompactCoercive` and Sturm–Picone.
* `Papers.«arxiv-2506.05547».lameOpL_symm`, `ker_lameOpL_eq_span`, `lemma_2eigenvalues`:
  repaired Lemma 3.3 (`\label{2eigenvalues}`, lines 641–647), proving the unique simple negative
  eigenvalue, simple zero eigenvalue $\ker(\mathcal{L}) = \mathrm{span}\{(h', c h'')\}$,
  nonnegativity on $\{(f_0, 0)\}^\perp$, and $H^1 \times L^2$ coercivity on
  $\{(f_0, 0), (h', c h'')\}^\perp$.
* `Papers.«arxiv-2506.05547».lameOpLPi_nonneg`, `ker_lameOpLPi_eq_span`,
  `l2Inner_lameOpLPi_coercive`, `l2Inner_lameOpLPi_l2_coercive`, `prop_leman1`:
  Section 3.2 Proposition `\ref{leman1}` (lines 678–782) via the Vakhitov–Kolokolov
  Cauchy–Schwarz estimate from $D_1 < 0$, establishing nonnegativity on zero-mean perturbations,
  simple zero eigenvalue, and $H^1 \times L^2$ (and $\mathbb{L}^2$) coercivity on
  $\{(h', c h'')\}^\perp$.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Section 3.2, Lemma 3.3 (`\label{2eigenvalues}`, lines 641–647):
    `l2Inner_lameOpL1_coercive_on_orth`, `lameOpL_symm`, `ker_lameOpL_eq_span`,
    `lemma_2eigenvalues`.
  * Section 3.2, Proposition `\ref{leman1}` (lines 678–782) and `\eqref{positiveL12}`:
    `lameOpLPi_nonneg`, `ker_lameOpLPi_eq_span`, `l2Inner_lameOpLPi_coercive`,
    `l2Inner_lameOpLPi_l2_coercive`, `prop_leman1`.

## Formalization notes

None in this module; see `Papers.«arxiv-2506.05547».ErrataSemigroup` for Lemma 2.1
(`\label{lemmaC0}`), `Papers.«arxiv-2506.05547».Errata`, and `snoidalSpeedDomain` in
`Papers.«arxiv-2506.05547».SnoidalCurve`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Real Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. Bridges Between `Defs` / `PeriodicWaves` and `LameSpectrum` -/

private theorem dxCLM_toLower_eq {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (u : HPer L (m₂ + 1)) :
    dxCLM L m₁ (PeriodicSobolev.toLower (Nat.add_le_add_right hle 1) u) =
      PeriodicSobolev.toLower hle (dxCLM L m₂ u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private theorem inner_l2Per_eq_l2Inner {L : ℝ} [hL : Fact (0 < L)] (u v : L2Per L) :
    ⟪u, v⟫_ℝ = l2Inner L u v := by
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  refine (PeriodicSobolev.hasSum_inner u v).unique ?_
  simpa only [pow_zero, mul_one] using hasSum_inner_periodicBoxMeasure hL.out u.val v.val

private theorem inner_l2Per_eq_toL2 {L : ℝ} [hL : Fact (0 < L)] (u v : L2Per L) :
    ⟪u, v⟫_ℝ = ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [inner_l2Per_eq_l2Inner, l2Inner_def]

/-- Identification of `snoidalWaveCont L k hk` (`PeriodicWaves`) with `snoidalWaveCMap`
(`LameSpectrum`). -/
theorem snoidalWaveCont_eq_snoidalWaveCMap (L k : ℝ) [hL : Fact (0 < L)]
    (hk : k ∈ Ioo 0 1) :
    snoidalWaveCont L k hk = snoidalWaveCMap L k (by nlinarith [hk.1, hk.2]) := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  ext z; obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
  have hz_div : z = fun _ : Fin 1 ↦ (((L * t) / L : ℝ) : UnitAddCircle) := by
    rw [hz]; ext i; congr 1; field_simp [hL.out.ne']
  conv_lhs => rw [hz_div, snoidalWaveCont_apply hk (L * t)]
  rw [hz, snoidalWaveCMap_apply, liftPeriodicTorus_coe,
    snoidalWaveFun_def, snoidalWaveProfile_def, snoidalScale_def]
  congr 2; ring_nf

/-- Identification of `snoidalOmega L k` (`LameSpectrum`) with `snoidalWaveSpeedSq L k`
(`PeriodicWaves`). -/
theorem snoidalOmega_eq_snoidalWaveSpeedSq (L k : ℝ) :
    snoidalOmega L k = snoidalWaveSpeedSq L k := by
  rw [snoidalOmega_def, snoidalWaveSpeedSq_apply]

/-- Identification of `linearizedOpL1` (`Defs`) with `lameOpL1` (`LameSpectrum`). -/
theorem linearizedOpL1_eq_lameOpL1 (L ω : ℝ) [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (p : HPer L 2) :
    linearizedOpL1 L ω h p = lameOpL1 L ω h p := by
  apply PeriodicSobolev.ext; apply Lp.ext
  rw [lameOpL1_apply, PeriodicSobolev.val_add, PeriodicSobolev.val_sub, PeriodicSobolev.val_smul]
  filter_upwards [linearizedOpL1_val_ae_eq h p,
    coeFn_potentialMulL2Per h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p),
    Lp.coeFn_add ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val -
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p).val)
      (potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)).val,
    Lp.coeFn_sub ((-ω) • (dxCLM L 0 (dxCLM L 1 p)).val)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p).val,
    Lp.coeFn_smul (-ω) (dxCLM L 0 (dxCLM L 1 p)).val] with z hzL hzp hadd hsub hsm
  rw [hzL, hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hzp,
    PeriodicSobolev.val_toLower]

/-- Identification of `linearizedOpL` (`Defs`) with `lameOpL` (`LameSpectrum`). -/
theorem linearizedOpL_eq_lameOpL (L c : ℝ) [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (pq : HPer L 2 × HPer L 1) :
    linearizedOpL L c h pq = lameOpL L c h pq := by
  simp only [linearizedOpL_apply, lameOpL_apply, linearizedOpL1_eq_lameOpL1]

/-- Identification of `constrainedOpLPi` (`Defs`) with `lameOpLPi` (`LameSpectrum`). -/
theorem constrainedOpLPi_eq_lameOpLPi (L c : ℝ) [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (pq : HPerM L 2 × HPerM L 1) :
    constrainedOpLPi L c h pq = lameOpLPi L c h pq := by
  ext1 <;> apply Subtype.ext <;>
    simp only [constrainedOpLPi_apply, lameOpLPi_apply, linearizedOpL_eq_lameOpL]

/-- `snoidalWaveHPer` lowers cleanly across Sobolev orders. -/
theorem snoidalWaveHPer_toLower {L k : ℝ} [hL : Fact (0 < L)] (hk : k ∈ Ioo 0 1)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    PeriodicSobolev.toLower hle (snoidalWaveHPer L k hk m₂).1 =
      (snoidalWaveHPer L k hk m₁).1 := by
  apply PeriodicSobolev.ext; apply Lp.ext
  rw [PeriodicSobolev.val_toLower, snoidalWaveHPer_coe, snoidalWaveHPer_coe]
  exact (smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k)
    (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) m₂).trans
    (smoothPeriodicToHPer_val_ae_eq (snoidalWaveFun L k) (contDiff_snoidalWaveFun L k)
      (snoidalWaveFun_periodic hL.out (by nlinarith [hk.1, hk.2])) m₁).symm

/-- `dxCLM L 2 (snoidalWaveHPer L k hk 3).1` equals `lameFun1HPer2 L k _`. -/
theorem dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 {L k : ℝ} [hL : Fact (0 < L)]
    (hk : k ∈ Ioo 0 1) :
    dxCLM L 2 (snoidalWaveHPer L k hk 3).1 = lameFun1HPer2 L k (by nlinarith [hk.1, hk.2]) := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hper := snoidalWaveFun_periodic hL.out hk2; have hdiff := contDiff_snoidalWaveFun L k
  apply PeriodicSobolev.toLower_injective (by omega : 0 ≤ 2)
  rw [← dxCLM_toLower_eq (by omega : 0 ≤ 2), snoidalWaveHPer_toLower hk (by omega : 1 ≤ 3),
    snoidalWaveHPer_coe, dxCLM_smoothPeriodicToHPer hdiff hper 0, toLower_lameFun1HPer2]
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [smoothPeriodicToHPer_val_ae_eq (deriv (snoidalWaveFun L k))
      (contDiff_deriv_of_top hdiff) (periodic_deriv hper) 0,
    coeFn_l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.1
      (continuous_snoidalAndLame L k).2.2.1] with z hz1 hz2
  rw [hz1, hz2]; obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
  have hz_div : z = fun _ : Fin 1 ↦ (((L * t) / L : ℝ) : UnitAddCircle) := by
    rw [hz]; ext i; congr 1; field_simp [hL.out.ne']
  conv_lhs => rw [hz_div, periodicLiftTorus_apply hL.out (periodic_deriv hper)]
  rw [hz, liftPeriodicTorus_coe, (hasDerivAt_snoidalWaveFun (L := L) hk2 (L * t)).deriv,
    lameFun1_def, snoidalWaveDerivProfile_def, snoidalScale_def]; ring_nf

/-- `dxCLM L 1 (snoidalWaveHPer L k hk 2).1` equals the $H^1$ lowering of `lameFun1HPer2`. -/
theorem dxCLM_snoidalWaveHPer_two_eq_toLower_lameFun1HPer2 {L k : ℝ} [Fact (0 < L)]
    (hk : k ∈ Ioo 0 1) :
    dxCLM L 1 (snoidalWaveHPer L k hk 2).1 =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2)
        (lameFun1HPer2 L k (by nlinarith [hk.1, hk.2])) := by
  rw [← snoidalWaveHPer_toLower hk (by omega : 2 ≤ 3), dxCLM_toLower_eq (by omega : 1 ≤ 2),
    dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2]

/-- `dxCLM L 0 (snoidalWaveHPer L k hk 1).1` equals the $L^2$ lowering of `lameFun1HPer2`. -/
theorem dxCLM_snoidalWaveHPer_one_eq_toLower_lameFun1HPer2 {L k : ℝ} [Fact (0 < L)]
    (hk : k ∈ Ioo 0 1) :
    dxCLM L 0 (snoidalWaveHPer L k hk 1).1 =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameFun1HPer2 L k (by nlinarith [hk.1, hk.2])) := by
  rw [← snoidalWaveHPer_toLower hk (by omega : 1 ≤ 3), dxCLM_toLower_eq (by omega : 0 ≤ 2),
    dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2]

/-- Second spatial derivative of `snoidalWaveHPer L k hk 3` equals `lameFun1DerivHPer1`. -/
theorem dxCLM_dxCLM_snoidalWaveHPer_eq_lameFun1DerivHPer1 {L k : ℝ} [Fact (0 < L)]
    (hk : k ∈ Ioo 0 1) :
    dxCLM L 1 (dxCLM L 2 (snoidalWaveHPer L k hk 3).1) =
      lameFun1DerivHPer1 L k (by nlinarith [hk.1, hk.2]) := by
  rw [dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2, lameFun1DerivHPer1_def]

/-- `lameFun1HPer2` has zero spatial mean. -/
theorem isPeriodicZeroMean_lameFun1HPer2 {L k : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (lameFun1HPer2 L k (by nlinarith))) := by
  rw [← dxCLM_snoidalWaveHPer_three_eq_lameFun1HPer2 ⟨hk0, hk1⟩]; exact isPeriodicZeroMean_dxCLM _

/-- `lameFun1DerivHPer1` has zero spatial mean. -/
theorem isPeriodicZeroMean_lameFun1DerivHPer1 {L k : ℝ} [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (lameFun1DerivHPer1 L k hk2)) := by
  rw [lameFun1DerivHPer1_def]; exact isPeriodicZeroMean_dxCLM _

/-- Zero-mean bundled $H^2_{\mathrm{per}, m}$ representative of $h'$. -/
def lameFun1HPer2M (L k : ℝ) [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1) : HPerM L 2 :=
  ⟨lameFun1HPer2 L k (by nlinarith),
    (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_lameFun1HPer2 hk0 hk1)⟩

/-- Zero-mean bundled $H^1_{\mathrm{per}, m}$ representative of $h''$. -/
def lameFun1DerivHPer1M (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPerM L 1 :=
  ⟨lameFun1DerivHPer1 L k hk2,
    (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_lameFun1DerivHPer1 hk2)⟩

/-- Coercion of `lameFun1HPer2M` to `HPer L 2`. -/
@[simp]
theorem coe_lameFun1HPer2M (L k : ℝ) [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1) :
    (lameFun1HPer2M L k hk0 hk1 : HPer L 2) = lameFun1HPer2 L k (by nlinarith) := by
  simp only [lameFun1HPer2M]

/-- Coercion of `lameFun1DerivHPer1M` to `HPer L 1`. -/
@[simp]
theorem coe_lameFun1DerivHPer1M (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    (lameFun1DerivHPer1M L k hk2 : HPer L 1) = lameFun1DerivHPer1 L k hk2 := by
  simp only [lameFun1DerivHPer1M]

/-! ### 2. Sturm–Picone Spectral Gap for $\mathcal{L}_1$ (`l2Inner_lameOpL1_coercive_on_orth`) -/

private theorem neg_mode1_ne_self {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦ hk <| by
  ext i; fin_cases i
  have hc := congrFun h 0; simp only [Pi.neg_apply] at hc; change k 0 = 0; omega

private theorem torusCoeff_l2ConstOne {L : ℝ} [hL : Fact (0 < L)] (k : Fin 1 → ℤ) :
    torusCosCoeff (l2ConstOne L).val k = (if k = 0 then 1 else 0) ∧
    torusSinCoeff (l2ConstOne L).val k = 0 := by
  have hae := (ae_periodicBoxMeasure_iff hL.out).1 (coeFn_l2ConstOne L)
  have hi : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-k) z) :=
    (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : (∫ z, (mFourier (-k) z).re • (1 : ℝ)) = Complex.reCLM (∫ z, mFourier (-k) z) :=
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans
      (Complex.reCLM.integral_comp_comm hi)
  have him : (∫ z, (mFourier (-k) z).im • (1 : ℝ)) = Complex.imCLM (∫ z, mFourier (-k) z) :=
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans
      (Complex.imCLM.integral_comp_comm hi)
  rw [torusCosCoeff_congr_ae hae k, torusCosCoeff_def, hre,
    torusSinCoeff_congr_ae hae k, torusSinCoeff_def, him, TauCeti.UnitAddTorus.integral_mFourier]
  by_cases hk : k = 0 <;> simp [hk]

private theorem l2Inner_constOne_eq {L : ℝ} [hL : Fact (0 < L)] (v : L2Per L) :
    l2Inner L v (l2ConstOne L) = L * torusCosCoeff v.val 0 := by
  rw [l2Inner_def, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
    ← (hasSum_inner_periodicBoxMeasure hL.out v.val (l2ConstOne L).val).tsum_eq,
    tsum_eq_single (0 : Fin 1 → ℤ) fun j hj ↦ by
      simp [(torusCoeff_l2ConstOne j).1, (torusCoeff_l2ConstOne j).2, hj]]
  simp [(torusCoeff_l2ConstOne 0).1, (torusCoeff_l2ConstOne 0).2]

private theorem l2Inner_constOne_eq_zero_of_isPeriodicZeroMean {L : ℝ} [Fact (0 < L)]
    {v : L2Per L} (hv : IsPeriodicZeroMean (PeriodicSobolev.toL2 v)) :
    l2Inner L v (l2ConstOne L) = 0 := by
  rw [l2Inner_constOne_eq, ← PeriodicSobolev.toL2_apply, (isPeriodicZeroMean_iff _).1 hv,
    mul_zero]

private theorem dxCLM_hPer1ConstOne {L : ℝ} [Fact (0 < L)] :
    dxCLM L 0 (hPer1ConstOne L) = 0 := by
  let zC := continuousMapOfPeriodic L (f := fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ rfl) continuous_const
  have h0 := congrArg Prod.fst (lameOpL_zero_one (L := L) 1 zC)
  have hl0 : lameOpL1 L 1 zC 0 = 0 := by rw [← zero_smul ℝ (0 : HPer L 2), lameOpL1_smul, zero_smul]
  rw [lameOpL_apply, hl0, zero_add, one_smul] at h0; exact h0

private theorem periodicFreqSq_eq (L : ℝ) (k : Fin 1 → ℤ) :
    periodicFreqSq L k = (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 := by
  simp [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

private def cosModeHPer1 (L : ℝ) [Fact (0 < L)] (k : Fin 1 → ℤ) : HPer L 1 :=
  let c : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = k ∨ j = -k then 1 else 0
  PeriodicSobolev.ofRealFourierCoeffs c 0
    (fun j ↦ by dsimp only [c]; split_ifs <;> simp_all [neg_eq_iff_eq_neg]) (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [c, hj.1, hj.2])

private def sinModeHPer1 (L : ℝ) [Fact (0 < L)] (k : Fin 1 → ℤ) (hk : k ≠ 0) : HPer L 1 :=
  let _ := neg_mode1_ne_self hk
  let s : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = k then 1 else if j = -k then -1 else 0
  PeriodicSobolev.ofRealFourierCoeffs 0 s (fun _ ↦ by simp)
    (fun j ↦ by dsimp only [s]; split_ifs <;> simp_all [neg_eq_iff_eq_neg])
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [s, hj.1, hj.2])

private theorem memPeriodicSobolev_one_of_weakDeriv {L : ℝ} [hL : Fact (0 < L)] (w0 h0 : L2Per L)
    (hweak : ∀ η : HPer L 1, ⟪PeriodicSobolev.toL2 w0, PeriodicSobolev.toL2 (dxCLM L 0 η)⟫_ℝ =
      -⟪PeriodicSobolev.toL2 h0, PeriodicSobolev.toL2 η⟫_ℝ) :
    MemPeriodicSobolev L 1 w0.val ∧ ∀ k : Fin 1 → ℤ,
      torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff w0.val k ∧
      torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff w0.val k := by
  have hh0_zeroMean : torusCosCoeff h0.val 0 = 0 := by
    have hw := hweak (hPer1ConstOne L)
    rw [dxCLM_hPer1ConstOne, map_zero, inner_zero_right, ← PeriodicSobolev.toL2_toLower
      (by omega : 0 ≤ 1) (hPer1ConstOne L), toLower_hPer1ConstOne, ← l2Inner_def,
      l2Inner_constOne_eq] at hw
    exact (mul_eq_zero.1 (by linarith : L * torusCosCoeff h0.val 0 = 0)).resolve_left hL.out.ne'
  have hrel (k : Fin 1 → ℤ) :
      torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff w0.val k ∧
      torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff w0.val k := by
    by_cases hk : k = 0
    · subst hk; simp [hh0_zeroMean, torusSinCoeff_zero]
    · have hkne := neg_mode1_ne_self hk
      have hmode (η : HPer L 1) (hs : ∀ j ∉ ({k, -k} : Finset (Fin 1 → ℤ)),
          torusCosCoeff η.val j = 0 ∧ torusSinCoeff η.val j = 0) :
          torusCosCoeff w0.val k * torusCosCoeff (dxCLM L 0 η).val k +
            torusSinCoeff w0.val k * torusSinCoeff (dxCLM L 0 η).val k +
            (torusCosCoeff w0.val (-k) * torusCosCoeff (dxCLM L 0 η).val (-k) +
              torusSinCoeff w0.val (-k) * torusSinCoeff (dxCLM L 0 η).val (-k)) =
          -(torusCosCoeff h0.val k * torusCosCoeff η.val k +
            torusSinCoeff h0.val k * torusSinCoeff η.val k +
            (torusCosCoeff h0.val (-k) * torusCosCoeff η.val (-k) +
              torusSinCoeff h0.val (-k) * torusSinCoeff η.val (-k))) := by
        have hw := hweak η; simp only [PeriodicSobolev.toL2_apply] at hw
        have heq := (hasSum_inner_periodicBoxMeasure hL.out w0.val (dxCLM L 0 η).val).tsum_eq.trans
          (hw.trans (hasSum_inner_periodicBoxMeasure hL.out h0.val η.val).neg.tsum_eq.symm)
        rw [tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, (hs j hj).1, (hs j hj).2]; ring,
            tsum_eq_sum (s := {k, -k}) fun j hj ↦ by rw [(hs j hj).1, (hs j hj).2]; ring,
            Finset.sum_pair hkne, Finset.sum_pair hkne] at heq
        exact mul_left_cancel₀ (pow_ne_zero 1 hL.out.ne') (by linear_combination heq)
      constructor
      · have hm := hmode (cosModeHPer1 L k) fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [cosModeHPer1, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2]
        simp [cosModeHPer1, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, torusCosCoeff_neg,
          torusSinCoeff_neg] at hm; linarith
      · have hm := hmode (sinModeHPer1 L k hk) fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [sinModeHPer1, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2]
        simp [sinModeHPer1, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, torusCosCoeff_neg,
          torusSinCoeff_neg] at hm; linarith
  refine ⟨(memPeriodicSobolev_iff L 1 w0.val).2 ?_, hrel⟩
  refine ((memPeriodicSobolev_iff L 0 w0.val).1 w0.mem |>.add
    ((memPeriodicSobolev_iff L 0 h0.val).1 h0.mem)).of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 1 k).le (by positivity)) fun k ↦ ?_
  have hsq : torusCosCoeff h0.val k ^ 2 + torusSinCoeff h0.val k ^ 2 =
      periodicFreqSq L k * (torusCosCoeff w0.val k ^ 2 + torusSinCoeff w0.val k ^ 2) := by
    rw [(hrel k).1, (hrel k).2, periodicFreqSq_eq]; ring
  simp only [pow_one, pow_zero, one_mul]; exact le_of_eq (by linear_combination -hsq)

private theorem potentialMulL2Per_add' {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u v : L2Per L) :
    potentialMulL2Per L h (u + v) = potentialMulL2Per L h u + potentialMulL2Per L h v := by
  apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_add]
  filter_upwards [coeFn_potentialMulL2Per h (u + v), coeFn_potentialMulL2Per h u,
    coeFn_potentialMulL2Per h v, Lp.coeFn_add u.val v.val,
    Lp.coeFn_add (potentialMulL2Per L h u).val
      (potentialMulL2Per L h v).val] with z h1 h2 h3 huv hp
  rw [h1, hp, Pi.add_apply, h2, h3, PeriodicSobolev.val_add, huv, Pi.add_apply]; ring

private theorem potentialMulL2Per_smul' {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (r : ℝ) (u : L2Per L) :
    potentialMulL2Per L h (r • u) = r • potentialMulL2Per L h u := by
  apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_smul]
  filter_upwards [coeFn_potentialMulL2Per h (r • u), coeFn_potentialMulL2Per h u,
    Lp.coeFn_smul r u.val, Lp.coeFn_smul r (potentialMulL2Per L h u).val] with z h1 h2 hu hp
  rw [h1, hp, Pi.smul_apply, smul_eq_mul, h2, PeriodicSobolev.val_smul, hu, Pi.smul_apply,
    smul_eq_mul]; ring

private theorem norm_potentialMulL2Per_le {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u : L2Per L) :
    ‖PeriodicSobolev.toL2 (potentialMulL2Per L h u)‖ ≤
      (3 * ‖h‖ ^ 2) * ‖PeriodicSobolev.toL2 u‖ := by
  have hnsq (v : Lp ℝ 2 (periodicBoxMeasure 1 L)) :
      ‖v‖ ^ 2 = ∫ z, v z ^ 2 ∂(periodicBoxMeasure 1 L) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sq])
  have hsq : ‖(potentialMulL2Per L h u).val‖ ^ 2 ≤ ((3 * ‖h‖ ^ 2) * ‖u.val‖) ^ 2 := by
    rw [hnsq, mul_pow, hnsq, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((Lp.memLp u.val).integrable_sq).const_mul _) ?_
    filter_upwards [coeFn_potentialMulL2Per h u] with z hz
    have hhz : h z ^ 2 ≤ ‖h‖ ^ 2 :=
      (sq_abs (h z)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (h.norm_coe_le_norm z) 2
    rw [hz, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
      (sq_nonneg _)
  rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply]
  nlinarith [norm_nonneg (potentialMulL2Per L h u).val,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * ‖h‖ ^ 2) (norm_nonneg u.val)]

private theorem inner_potentialMulL2Per_nonneg {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u : L2Per L) :
    0 ≤ ⟪PeriodicSobolev.toL2 (potentialMulL2Per L h u), PeriodicSobolev.toL2 u⟫_ℝ := by
  rw [PeriodicSobolev.toL2_apply, L2.inner_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_potentialMulL2Per h u] with z hz
  simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial, hz, PeriodicSobolev.toL2_apply]
  have hsq : (u.val : UnitAddTorus (Fin 1) → ℝ) z *
      (3 * h z ^ 2 * (u.val : UnitAddTorus (Fin 1) → ℝ) z) =
      3 * (h z * (u.val : UnitAddTorus (Fin 1) → ℝ) z) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

private theorem inner_potentialMulL2Per_symm {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (u v : L2Per L) :
    ⟪PeriodicSobolev.toL2 (potentialMulL2Per L h u), PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (potentialMulL2Per L h v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_potentialMulL2Per h u, coeFn_potentialMulL2Per h v] with z h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring

private theorem denseRange_toLower_zero_one {L : ℝ} [hL : Fact (0 < L)] :
    DenseRange (PeriodicSobolev.toLower (d := 1) (L := L) (by omega : 0 ≤ 1)) := by
  intro x; refine mem_closure_of_tendsto (PeriodicSobolev.tendsto_freqTrunc x)
    (Eventually.of_forall fun S ↦ ?_)
  let T := S ∪ S.image Neg.neg
  have hsymm (k : Fin 1 → ℤ) : -k ∈ T ↔ k ∈ T := by
    simp only [T, Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
        (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
      fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩)
        (fun ⟨j, hj, hjk⟩ ↦ .inl (by rw [← hjk, neg_neg]; exact hj))⟩
  refine ⟨PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ if k ∈ T then torusCosCoeff x.val k else 0)
      (fun k ↦ if k ∈ T then torusSinCoeff x.val k else 0)
      (fun k ↦ by by_cases hk : k ∈ T <;> simp [hk, hsymm k, torusCosCoeff_neg])
      (fun k ↦ by by_cases hk : k ∈ T <;> simp [hk, hsymm k, torusSinCoeff_neg])
      (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [hk]), ?_⟩
  exact PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hL.out (fun _ ↦ by
    simp [T, PeriodicSobolev.val_toLower, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusCosCoeff_freqTrunc]) (fun _ ↦ by
    simp [T, PeriodicSobolev.val_toLower, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_freqTrunc]))

private theorem not_finiteDimensional_l2Per {L : ℝ} [hL : Fact (0 < L)] :
    ¬ FiniteDimensional ℝ (L2Per L) := by
  intro _
  let kn (n : ℕ) : Fin 1 → ℤ := fun _ ↦ (n : ℤ) + 1
  let e (n : ℕ) : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) (cosModeHPer1 L (kn n))
  have he_ne (n : ℕ) : e n ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : L2Per L ↦ torusCosCoeff v.val (kn n)) h
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out] at hc
    simp [e, PeriodicSobolev.val_toLower, cosModeHPer1,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs] at hc
  have he_orth {m n : ℕ} (hmn : m ≠ n) : ⟪e m, e n⟫_ℝ = 0 := by
    rw [← (PeriodicSobolev.hasSum_inner (e m) (e n)).tsum_eq,
      tsum_eq_sum (s := {kn m, -kn m}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [e, PeriodicSobolev.val_toLower, cosModeHPer1,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2]]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hdisj : ¬(j = kn n ∨ j = -kn n) := fun h1 ↦ hmn <| by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> rcases h1 with h1 | h1 <;>
        (have h0 := congrFun h1 0; simp only [kn, Pi.neg_apply] at h0; omega)
    simp [e, PeriodicSobolev.val_toLower, cosModeHPer1,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hdisj]
  have hli : LinearIndependent ℝ e := linearIndependent_iff'.2 fun s g hg i hi ↦ by
    have h0 : ⟪∑ j ∈ s, g j • e j, e i⟫_ℝ = 0 := by rw [hg, inner_zero_left]
    rw [sum_inner, Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [inner_smul_left, he_orth hj, mul_zero]) fun hni ↦ absurd hi hni,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h0
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (he_ne i)))
  exact (not_lt_of_ge (by simpa [Cardinal.mk_nat] using hli.cardinal_le_rank))
    (Module.rank_lt_aleph0 ℝ (L2Per L))

private def lameShiftedForm {L : ℝ} [Fact (0 < L)] (h : C(UnitAddTorus (Fin 1), ℝ))
    (ω a : ℝ) : HPer L 1 →ₗ[ℝ] HPer L 1 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        ω * ⟪PeriodicSobolev.toL2 (dxCLM L 0 u), PeriodicSobolev.toL2 (dxCLM L 0 v)⟫_ℝ +
          a * ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ +
          ⟪PeriodicSobolev.toL2
              (potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)),
            PeriodicSobolev.toL2 v⟫_ℝ
      map_add' := fun _ _ ↦ by simp only [map_add, inner_add_right]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' u₁ u₂ := by
    ext v; have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (u₁ + u₂) =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) u₁ +
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) u₂ := PeriodicSobolev.ext (by simp)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, hlow,
      potentialMulL2Per_add', inner_add_left]; ring
  map_smul' r u := by
    ext v; have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 1) (r • u) =
        r • PeriodicSobolev.toLower (by omega : 0 ≤ 1) u := PeriodicSobolev.ext (by simp)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, map_smul, hlow, potentialMulL2Per_smul', inner_smul_left,
      RCLike.conj_to_real]; ring

private theorem lameShiftedForm_apply_hPer2 {L : ℝ} [Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) (ω a : ℝ) (p : HPer L 2) (v : HPer L 1) :
    lameShiftedForm h ω a (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p) v =
      ⟪PeriodicSobolev.toL2
          (lameOpL1 L ω h p + (a + 1) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) p),
        PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [lameShiftedForm]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, lameOpL1_apply, map_add, map_sub, map_smul,
    inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    PeriodicSobolev.toL2_toLower, PeriodicSobolev.toLower_toLower]
  rw [dxCLM_toLower_eq (by omega : 0 ≤ 1), PeriodicSobolev.toL2_toLower,
    inner_toL2_dxCLM_skew (dxCLM L 1 p) v]; ring

private theorem norm_toL2_dxCLM_le {L : ℝ} [Fact (0 < L)] (w : HPer L 1) :
    ‖PeriodicSobolev.toL2 (dxCLM L 0 w)‖ ≤ ‖w‖ := by
  have hsq : ‖PeriodicSobolev.toL2 (dxCLM L 0 w)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_toL2_dxCLM_sq_eq_periodicGradEnergy, norm_sq_one_eq_L2_add_periodicGradEnergy]
    linarith [sq_nonneg ‖PeriodicSobolev.toL2 w‖]
  nlinarith [norm_nonneg (PeriodicSobolev.toL2 (dxCLM L 0 w)), norm_nonneg w]

private theorem exists_lameShifted_spectral_data {L : ℝ} [hL : Fact (0 < L)]
    (h : C(UnitAddTorus (Fin 1), ℝ)) {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Per L)) (eigval : ℕ → ℝ) (eH2 : ℕ → HPer L 2),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, PeriodicSobolev.toLower (by omega : 0 ≤ 2) (eH2 n) = basis n) ∧
      (∀ n, lameOpL1 L ω h (eH2 n) = (eigval n - (a + 1)) • basis n) ∧
      (∀ (n : ℕ) (p : HPer L 2),
        ⟪PeriodicSobolev.toL2
            (lameOpL1 L ω h p + (a + 1) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) p),
          PeriodicSobolev.toL2 (basis n)⟫_ℝ =
          eigval n * ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p),
            PeriodicSobolev.toL2 (basis n)⟫_ℝ) := by
  let B := lameShiftedForm (L := L) h ω a
  have hbound (u v : HPer L 1) : B u v ≤ (ω + a + 3 * ‖h‖ ^ 2) * ‖u‖ * ‖v‖ := by
    have h1 := (real_inner_le_norm (PeriodicSobolev.toL2 (dxCLM L 0 u))
      (PeriodicSobolev.toL2 (dxCLM L 0 v))).trans (mul_le_mul (norm_toL2_dxCLM_le u)
      (norm_toL2_dxCLM_le v) (norm_nonneg _) (norm_nonneg _))
    have h2 := (real_inner_le_norm (PeriodicSobolev.toL2 u) (PeriodicSobolev.toL2 v)).trans
      (mul_le_mul (PeriodicSobolev.norm_toL2_le u) (PeriodicSobolev.norm_toL2_le v)
      (norm_nonneg _) (norm_nonneg _))
    have hnp := norm_potentialMulL2Per_le h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)
    rw [PeriodicSobolev.toL2_toLower] at hnp
    have h3 : ⟪PeriodicSobolev.toL2 (potentialMulL2Per L h
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)), PeriodicSobolev.toL2 v⟫_ℝ ≤
        (3 * ‖h‖ ^ 2) * (‖u‖ * ‖v‖) := (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hnp (norm_nonneg _)).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul
          (PeriodicSobolev.norm_toL2_le u) (PeriodicSobolev.norm_toL2_le v)
          (norm_nonneg _) (norm_nonneg _)) (by positivity)))
    change ω * _ + a * _ + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h1 hω.le, mul_le_mul_of_nonneg_left h2 ha.le]
  have hcoerc (u : HPer L 1) : min ω a * ‖u‖ ^ 2 ≤ B u u := by
    change min ω a * ‖u‖ ^ 2 ≤ ω * _ + a * _ + _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_sq_one_eq_L2_add_periodicGradEnergy, ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy u]
    have hp := inner_potentialMulL2Per_nonneg h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)
    rw [PeriodicSobolev.toL2_toLower] at hp
    nlinarith [min_le_left ω a, min_le_right ω a,
      sq_nonneg ‖PeriodicSobolev.toL2 u‖, sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 u)‖]
  have hsymm (u v : HPer L 1) : B u v = B v u := by
    change ω * _ + a * _ + _ = ω * _ + a * _ + _
    have h3 := (inner_potentialMulL2Per_symm h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)).trans (real_inner_comm _ _)
    simp only [PeriodicSobolev.toL2_toLower] at h3
    rw [real_inner_comm (PeriodicSobolev.toL2 (dxCLM L 0 u)),
      real_inner_comm (PeriodicSobolev.toL2 u), h3]
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig⟩ :=
    IsCoercive.exists_hilbertBasis_nat_of_linear_oneSidedBound B (lt_min hω ha) hbound hcoerc
      hsymm (PeriodicSobolev.isCompactOperator_toLower (d := 1) (L := L) (by omega : 0 < 1))
      denseRange_toLower_zero_one not_finiteDimensional_l2Per
  have hweak_all (n : ℕ) : let u := eigvec n; let w0 : L2Per L := dxCLM L 0 u
      let u₀ : L2Per L := PeriodicSobolev.toLower (by omega : 0 ≤ 1) u
      let h0 : L2Per L := ω⁻¹ • (a • u₀ + potentialMulL2Per L h u₀ - eigval n • u₀)
      MemPeriodicSobolev L 1 w0.val ∧ ∀ k : Fin 1 → ℤ,
        torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff w0.val k ∧
        torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff w0.val k := by
    intro u w0 u₀ h0; refine memPeriodicSobolev_one_of_weakDeriv w0 h0 fun v ↦ ?_
    have he := heig n v
    rw [inner_l2Per_eq_toL2, PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower] at he
    dsimp only [B, lameShiftedForm, LinearMap.coe_mk, AddHom.coe_mk] at he
    rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) u] at he
    have hrhs : ⟪PeriodicSobolev.toL2 h0, PeriodicSobolev.toL2 v⟫_ℝ =
        ω⁻¹ * (a * ⟪PeriodicSobolev.toL2 u₀, PeriodicSobolev.toL2 v⟫_ℝ +
          ⟪PeriodicSobolev.toL2 (potentialMulL2Per L h u₀), PeriodicSobolev.toL2 v⟫_ℝ -
          eigval n * ⟪PeriodicSobolev.toL2 u₀, PeriodicSobolev.toL2 v⟫_ℝ) := by
      simp only [h0, map_smul, map_sub, map_add, inner_smul_left, inner_sub_left, inner_add_left,
        RCLike.conj_to_real]
    have hmul : ω * ⟪PeriodicSobolev.toL2 w0, PeriodicSobolev.toL2 (dxCLM L 0 v)⟫_ℝ =
        -(a * ⟪PeriodicSobolev.toL2 u₀, PeriodicSobolev.toL2 v⟫_ℝ +
          ⟪PeriodicSobolev.toL2 (potentialMulL2Per L h u₀), PeriodicSobolev.toL2 v⟫_ℝ -
          eigval n * ⟪PeriodicSobolev.toL2 u₀, PeriodicSobolev.toL2 v⟫_ℝ) := by
      change ω * _ + a * _ + _ = _ at he; linarith
    rw [← inv_mul_cancel_left₀ hω.ne'
      ⟪PeriodicSobolev.toL2 w0, PeriodicSobolev.toL2 (dxCLM L 0 v)⟫_ℝ, hmul, hrhs]; ring
  let eH2 : ℕ → HPer L 2 := fun n ↦ ⟨(eigvec n).val, by
    rw [memPeriodicSobolev_iff]
    refine (((memPeriodicSobolev_iff L 1 (eigvec n).val).1 (eigvec n).mem).add
      ((memPeriodicSobolev_iff L 1 (dxCLM L 0 (eigvec n)).val).1
        (hweak_all n).1)).congr fun k ↦ ?_
    have hsq : torusCosCoeff (dxCLM L 0 (eigvec n)).val k ^ 2 +
        torusSinCoeff (dxCLM L 0 (eigvec n)).val k ^ 2 = periodicFreqSq L k *
        (torusCosCoeff (eigvec n).val k ^ 2 + torusSinCoeff (eigvec n).val k ^ 2) := by
      rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, periodicFreqSq_eq]; ring
    rw [hsq, pow_one, pow_two]; ring⟩
  have heH2_low1 (n : ℕ) : PeriodicSobolev.toLower (by omega : 1 ≤ 2) (eH2 n) = eigvec n :=
    PeriodicSobolev.ext (PeriodicSobolev.val_toLower _ _)
  refine ⟨basis, eigval, eH2, hpos, hmono, htend, fun n ↦ ?_, fun n ↦ ?_, fun n p ↦ ?_⟩
  · change PeriodicSobolev.toLower (by omega : 0 ≤ 2) (eH2 n) = basis n
    rw [← PeriodicSobolev.toLower_toLower (by omega : 0 ≤ 1) (by omega : 1 ≤ 2),
      heH2_low1 n, hJeq n]
  · have hdx2 : dxCLM L 0 (dxCLM L 1 (eH2 n)) =
        ω⁻¹ • (a • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (eigvec n) +
          potentialMulL2Per L h (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (eigvec n)) -
          eigval n • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (eigvec n)) := by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_dxCLM, ← PeriodicSobolev.val_toLower (by omega : 0 ≤ 1),
          ← dxCLM_toLower_eq (by omega : 0 ≤ 1), heH2_low1 n]; exact ((hweak_all n).2 k).1.symm
      · rw [torusSinCoeff_dxCLM, ← PeriodicSobolev.val_toLower (by omega : 0 ≤ 1),
          ← dxCLM_toLower_eq (by omega : 0 ≤ 1), heH2_low1 n]; exact ((hweak_all n).2 k).2.symm
    have hlow2 : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (eH2 n) =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1) (eigvec n) :=
      PeriodicSobolev.ext (by simp [eH2])
    rw [lameOpL1_apply, hdx2, hlow2, smul_smul, show (-ω) * ω⁻¹ = -1 by field_simp [hω.ne'],
      neg_one_smul, hJeq n]; simp only [sub_smul, add_smul, neg_sub, one_smul]; abel_nf
  · have hsym := hsymm (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p) (eigvec n)
    rw [lameShiftedForm_apply_hPer2, ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) (eigvec n),
      hJeq n] at hsym
    have he := heig n (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)
    rw [hJeq n, PeriodicSobolev.toLower_toLower, inner_l2Per_eq_toL2,
      PeriodicSobolev.toL2_toLower] at he
    rw [hsym, he, real_inner_comm, PeriodicSobolev.toL2_toLower]

private theorem continuous_periodic_eq_of_l2PerOfPeriodic_eq {L : ℝ} [hL : Fact (0 < L)]
    {f g : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f)
    (hg : Function.Periodic g L) (hgc : Continuous g)
    (heq : l2PerOfPeriodic L hf hfc = l2PerOfPeriodic L hg hgc) (x : ℝ) : f x = g x := by
  have hae : liftPeriodicTorus L hf =ᵐ[volume] liftPeriodicTorus L hg := by
    filter_upwards [(ae_periodicBoxMeasure_iff hL.out).1 (coeFn_l2PerOfPeriodic L hf hfc),
      (ae_periodicBoxMeasure_iff hL.out).1 (coeFn_l2PerOfPeriodic L hg hgc)] with z hz1 hz2
    rw [← hz1, ← hz2, congrArg (fun u : L2Per L ↦ (u.val : UnitAddTorus (Fin 1) → ℝ)) heq]
  simpa [liftPeriodicTorus_coe, mul_div_cancel₀ x hL.out.ne'] using congrFun
    ((Continuous.ae_eq_iff_eq (μ := volume) (continuous_liftPeriodicTorus L hf hfc)
      (continuous_liftPeriodicTorus L hg hgc)).1 hae)
    (fun _ : Fin 1 ↦ ((x / L : ℝ) : UnitAddCircle))

private theorem periodic_primitive {L : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hfc : Continuous f) (hz : ∫ t in (0 : ℝ)..L, f t = 0) :
    let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, f t
    Function.Periodic F L ∧ Continuous F ∧ ∀ y : ℝ, HasDerivAt F (f y) y := by
  refine ⟨fun y ↦ ?_, intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hfc.intervalIntegrable a b) 0, fun y ↦ intervalIntegral.integral_hasDerivAt_right
    (hfc.intervalIntegrable 0 y) (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt⟩
  have hs := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hfc.intervalIntegrable 0 y) (hfc.intervalIntegrable y (y + L))).symm
  have h2 : ∫ t in (0 : ℝ)..L, f t = ∫ t in L..(L + L), f t := by
    simpa only [zero_add] using hf.intervalIntegral_add_eq 0 L
  dsimp only; rw [hs, (hf.intervalIntegral_add_eq y L).trans h2.symm, hz, add_zero]

private theorem sturmLiouville_of_lameOpL1_eq_smul {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (μ₀ : ℝ) (p : HPer L 2)
    (hpeq : lameOpL1 L ω₀ (snoidalWaveCMap L k (by nlinarith)) p =
      μ₀ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) :
    ∃ (u u₁ : ℝ → ℝ) (hu_per : Function.Periodic u L) (hu_cont : Continuous u),
      l2PerOfPeriodic L hu_per hu_cont = PeriodicSobolev.toLower (by omega : 0 ≤ 2) p ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω₀)
        (fun x ↦ 1 + μ₀ - 3 * snoidalWaveProfile L k x ^ 2) u u₁ univ := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  obtain ⟨_, _, hrep⟩ :=
    PeriodicSobolev.exists_continuous_rep_and_eLpNorm_bounds_of_two (d := 1) (by omega) L
  obtain ⟨uCont, hu_ae, _⟩ := hrep p
  let u : ℝ → ℝ := fun x ↦ uCont (fun _ : Fin 1 ↦ ((x / L : ℝ) : UnitAddCircle))
  have hu_per : Function.Periodic u L := fun x ↦ by
    dsimp only [u]; congr 1; ext i; rw [QuotientAddGroup.eq_iff_sub_mem]
    rw [show (x + L) / L - x / L = (1 : ℤ) • (1 : ℝ) by
      rw [zsmul_eq_mul, mul_one]; field_simp [hL.out.ne']; ring]
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  have hu_cont : Continuous u := uCont.continuous.comp
    (continuous_pi fun _ ↦ QuotientAddGroup.continuous_mk.comp (continuous_id.div_const L))
  have hu_l2 :
      l2PerOfPeriodic L hu_per hu_cont = PeriodicSobolev.toLower (by omega : 0 ≤ 2) p := by
    apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_toLower]
    filter_upwards [coeFn_l2PerOfPeriodic L hu_per hu_cont, hu_ae] with z hz1 hz2
    rw [hz1, hz2]; obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
    have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
    conv_lhs => rw [hz, liftPeriodicTorus_coe]
    dsimp only [u]; congr 1; rw [hz]; ext i; congr 1; field_simp [hL.out.ne']
  have hu_ae' : (p.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicTorus L hu_per := by
    simpa only [← PeriodicSobolev.val_toLower (by omega : 0 ≤ 2) p, ← hu_l2] using
      coeFn_l2PerOfPeriodic L hu_per hu_cont
  let g : ℝ → ℝ := fun x ↦ ω₀⁻¹ * ((-1 - μ₀ + 3 * snoidalWaveProfile L k x ^ 2) * u x)
  have hg_per : Function.Periodic g L := fun x ↦ by
    dsimp only [g]; rw [(periodic_snoidalAndLame hL.out.ne' hk2).1 x, hu_per x]
  have hg_cont : Continuous g := by have := (continuous_snoidalAndLame L k).1; fun_prop
  have hdx0 : dxCLM L 0 (dxCLM L 1 p) = l2PerOfPeriodic L hg_per hg_cont := by
    apply PeriodicSobolev.ext; apply Lp.ext
    have h0 := congrArg (fun q : L2Per L ↦ (q.val : UnitAddTorus (Fin 1) → ℝ)) hpeq
    simp only [lameOpL1_apply, PeriodicSobolev.val_add, PeriodicSobolev.val_sub,
      PeriodicSobolev.val_smul] at h0
    let p₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 2) p
    filter_upwards [Filter.EventuallyEq.of_eq h0, hu_ae', coeFn_l2PerOfPeriodic L hg_per hg_cont,
      coeFn_potentialMulL2Per (snoidalWaveCMap L k hk2) p₀,
      Lp.coeFn_add ((-ω₀) • (dxCLM L 0 (dxCLM L 1 p)).val - p₀.val)
        (potentialMulL2Per L (snoidalWaveCMap L k hk2) p₀).val,
      Lp.coeFn_sub ((-ω₀) • (dxCLM L 0 (dxCLM L 1 p)).val) p₀.val,
      Lp.coeFn_smul (-ω₀) (dxCLM L 0 (dxCLM L 1 p)).val,
      Lp.coeFn_smul μ₀ p₀.val] with z hz0 hzp hzg hzpot hadd hsub hsm hsmr
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hzpot,
      hsmr, Pi.smul_apply, smul_eq_mul] at hz0
    simp only [p₀, PeriodicSobolev.val_toLower] at hz0; rw [hzp] at hz0; rw [hzg]
    obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
    have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
    rw [hz, liftPeriodicTorus_coe, snoidalWaveCMap_apply, liftPeriodicTorus_coe] at hz0
    rw [hz, liftPeriodicTorus_coe]; exact (eq_inv_mul_iff_mul_eq₀ hω₀.ne').mpr (by linarith)
  have hint_zero : ∫ t in (0 : ℝ)..L, g t = 0 := by
    have hz :=
      l2Inner_constOne_eq_zero_of_isPeriodicZeroMean (isPeriodicZeroMean_dxCLM (dxCLM L 1 p))
    rwa [hdx0, l2Inner_l2PerOfPeriodic_constOne hg_per hg_cont] at hz
  obtain ⟨hF_per, hF_cont, hF_deriv⟩ := periodic_primitive hg_per hg_cont hint_zero
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, g t
  let c₀ : ℝ := -L⁻¹ * ∫ t in (0 : ℝ)..L, F t
  let v : ℝ → ℝ := fun y ↦ F y + c₀
  have hv_per : Function.Periodic v L := fun y ↦ congrArg (· + c₀) (hF_per y)
  have hv_cont : Continuous v := hF_cont.add continuous_const
  have hv_deriv : ∀ y : ℝ, HasDerivAt v (g y) y := fun y ↦ (hF_deriv y).add_const c₀
  have hv_int0 : ∫ t in (0 : ℝ)..L, v t = 0 := by
    rw [show (∫ t in (0 : ℝ)..L, v t) = (∫ t in (0 : ℝ)..L, F t) + ∫ _t in (0 : ℝ)..L, c₀ from
      intervalIntegral.integral_add (hF_cont.intervalIntegrable 0 L)
        (continuous_const.intervalIntegrable 0 L),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [c₀]; field_simp [hL.out.ne']; ring
  obtain ⟨hG_per, hG_cont, hG_deriv⟩ := periodic_primitive hv_per hv_cont hv_int0
  let G : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, v t
  let H := hPer2OfPeriodic L hG_per hG_cont hv_per hv_cont hg_per hg_cont hG_deriv hv_deriv
  have hdxH := dxCLM_hPer2OfPeriodic hG_per hG_cont hv_per hv_cont hg_per hg_cont hG_deriv hv_deriv
  have hpw := poincare_wirtinger_dx ⟨dxCLM L 1 (p - H),
    (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_dxCLM _)⟩
  have hdx_sub0 : dxCLM L 0 (dxCLM L 1 (p - H)) = 0 := by
    rw [map_sub, map_sub, hdxH.1, hdxH.2, hdx0, sub_self]
  rw [hdx_sub0, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hpw
  have hdx1_diff : dxCLM L 1 (p - H) = 0 := by
    have h0 : PeriodicSobolev.toL2 (dxCLM L 1 (p - H)) = 0 := by
      rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 1 (p - H))‖]
    apply PeriodicSobolev.toLower_injective (by omega : 0 ≤ 1); rw [map_zero]
    exact PeriodicSobolev.ext
      (by rw [PeriodicSobolev.val_toLower, PeriodicSobolev.val_zero, ← PeriodicSobolev.toL2_apply]
          exact h0)
  let c₁ : ℝ := torusCosCoeff (p - H).val 0
  have hpH_const : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (p - H) = c₁ • l2ConstOne L := by
    apply PeriodicSobolev.ext
    have hcoeff0 (j : Fin 1 → ℤ) (hj : j ≠ 0) :
        torusCosCoeff (p - H).val j = 0 ∧ torusSinCoeff (p - H).val j = 0 := by
      have hj0 : (2 * Real.pi * (j 0 : ℝ) / L) ≠ 0 := div_ne_zero (mul_ne_zero (by positivity)
        (Int.cast_ne_zero.2 fun h0 ↦ hj (by ext i; fin_cases i; exact h0))) hL.out.ne'
      have hs := congrArg (fun w : HPer L 1 ↦ torusSinCoeff w.val j) hdx1_diff
      have hc := congrArg (fun w : HPer L 1 ↦ torusCosCoeff w.val j) hdx1_diff
      rw [torusSinCoeff_dxCLM, PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out] at hs
      rw [torusCosCoeff_dxCLM, PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out] at hc
      exact ⟨(mul_eq_zero.1 hs).resolve_left hj0,
        (mul_eq_zero.1 (by linarith : (2 * Real.pi * (j 0 : ℝ) / L) *
          torusSinCoeff (p - H).val j = 0)).resolve_left hj0⟩
    refine eq_of_torusCoeff_eq_periodic hL.out (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [PeriodicSobolev.val_toLower, PeriodicSobolev.val_smul,
        torusCosCoeff_smul_periodic hL.out, (torusCoeff_l2ConstOne j).1]
      by_cases hj : j = 0
      · subst hj; simp [c₁]
      · rw [(hcoeff0 j hj).1, ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]
    · rw [PeriodicSobolev.val_toLower, PeriodicSobolev.val_smul,
        torusSinCoeff_smul_periodic hL.out, (torusCoeff_l2ConstOne j).2, mul_zero]
      by_cases hj : j = 0
      · subst hj; simp [torusSinCoeff_zero]
      · exact (hcoeff0 j hj).2
  have hGc_per : Function.Periodic (fun x ↦ G x + c₁) L := fun x ↦ congrArg (· + c₁) (hG_per x)
  have hGc_cont : Continuous (fun x ↦ G x + c₁) := hG_cont.add continuous_const
  have hGc_l2 : l2PerOfPeriodic L hGc_per hGc_cont = l2PerOfPeriodic L hu_per hu_cont := by
    have hsplit : l2PerOfPeriodic L hGc_per hGc_cont =
        l2PerOfPeriodic L hG_per hG_cont + c₁ • l2ConstOne L := by
      apply PeriodicSobolev.ext; apply Lp.ext
      rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul]
      filter_upwards [coeFn_l2PerOfPeriodic L hGc_per hGc_cont,
        coeFn_l2PerOfPeriodic L hG_per hG_cont, coeFn_l2ConstOne L,
        Lp.coeFn_add (l2PerOfPeriodic L hG_per hG_cont).val (c₁ • (l2ConstOne L).val),
        Lp.coeFn_smul c₁ (l2ConstOne L).val] with z h1 h2 h3 h4 h5
      rw [h1, h4, Pi.add_apply, h2, h5, Pi.smul_apply, smul_eq_mul, h3]
      obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
      have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
      rw [hz, liftPeriodicTorus_coe, liftPeriodicTorus_coe]; ring
    have hH_low : PeriodicSobolev.toLower (by omega : 0 ≤ 2) H =
        l2PerOfPeriodic L hG_per hG_cont :=
      toLower_hPer2OfPeriodic_zero L hG_per hG_cont hv_per hv_cont hg_per hg_cont hG_deriv
        hv_deriv
    rw [hsplit, ← hpH_const, ← hH_low, hu_l2, ← map_add, add_sub_cancel]
  have hu_eq : u = fun x ↦ G x + c₁ := funext fun x ↦
    (continuous_periodic_eq_of_l2PerOfPeriodic_eq hGc_per hGc_cont hu_per hu_cont hGc_l2 x).symm
  refine ⟨u, fun x ↦ ω₀ * v x, hu_per, hu_cont, hu_l2,
    (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ ⟨hω₀, ?_, ?_⟩⟩
  · rw [mul_div_cancel_left₀ _ hω₀.ne', hu_eq]
    exact ((hG_deriv x).add_const c₁).hasDerivWithinAt
  · refine ((hv_deriv x).const_mul ω₀).hasDerivWithinAt.congr_deriv ?_
    dsimp only [g]; rw [mul_inv_cancel_left₀ hω₀.ne']; ring

private theorem lameFun1_isSturmLiouvilleSolOn' {L k : ℝ} (hL : 0 < L) (hk2 : k ^ 2 < 1) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ snoidalOmega L k)
      (fun x ↦ 1 - 3 * snoidalWaveProfile L k x ^ 2) (lameFun1 L k)
      (fun x ↦ snoidalOmega L k * snoidalWaveSecondDerivProfile L k x) univ :=
  (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ ⟨snoidalOmega_pos hL hk2,
    by rw [show lameFun1 L k = snoidalWaveDerivProfile L k from funext (lameFun1_def L k),
        mul_div_cancel_left₀ _ (snoidalOmega_pos hL hk2).ne']
       exact (hasDerivAt_snoidalProfiles hk2 x).2.1.hasDerivWithinAt,
    ((hasDerivAt_snoidalProfiles hk2 x).2.2.const_mul (snoidalOmega L k)).hasDerivWithinAt
      |>.congr_deriv (by have hode := lameFun1_ode hL.ne' hk2 x; linarith)⟩

private theorem f2_isSturmLiouvilleSolOn {L k : ℝ} (hL : 0 < L) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ f₂ f₂' : ℝ → ℝ,
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ snoidalOmega L k)
        (fun x ↦ 1 - 3 * snoidalWaveProfile L k x ^ 2 + 3 * k ^ 2 / (1 + k ^ 2)) f₂
        (fun x ↦ snoidalOmega L k * f₂' x) univ ∧
      ∀ x ∈ Ioo 0 (L / 2), f₂ x ≠ 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  let ω := snoidalOmega L k; let b := snoidalScale L k
  have hb_pos : 0 < b := snoidalScale_pos hL hk1 (by linarith)
  have h1k : 1 + k ^ 2 ≠ 0 := by positivity
  have hωb2 : ω * b ^ 2 = 1 / (1 + k ^ 2) := by
    have hrel := snoidalOmega_mul_snoidalScale_sq hL.ne' hk2
    dsimp [ω, b]; field_simp [h1k] at hrel ⊢; linarith
  let f₂ : ℝ → ℝ := fun x ↦ jacobiSn k (b * x) * jacobiDn k (b * x)
  let f₂' : ℝ → ℝ := fun x ↦ b * jacobiCn k (b * x) * (1 - 2 * k ^ 2 * jacobiSn k (b * x) ^ 2)
  refine ⟨f₂, f₂', (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hlin : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
      simpa only [id_eq, mul_one] using HasDerivAt.const_mul b (hasDerivAt_id x)
    have hsn := (hasDerivAt_jacobiSn hk2 (b * x)).comp x hlin
    have hcn := (hasDerivAt_jacobiCn hk2 (b * x)).comp x hlin
    have hdn := (hasDerivAt_jacobiDn hk2 (b * x)).comp x hlin
    refine ⟨snoidalOmega_pos hL hk2, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ (snoidalOmega_pos hL hk2).ne']
      refine (hsn.mul hdn).hasDerivWithinAt.congr_deriv ?_
      have hdn2 := jacobiDn_sq hk2.le (b * x); simp only [Function.comp_apply]; dsimp only [f₂']
      linear_combination b * jacobiCn k (b * x) * hdn2
    · refine (((hcn.const_mul b).mul ((hasDerivAt_const x (1 : ℝ)).sub
          ((hsn.pow 2).const_mul (2 * k ^ 2)))).const_mul ω).hasDerivWithinAt.congr_deriv ?_
      have hcn2 := jacobiSn_sq_add_jacobiCn_sq k (b * x)
      have hsq := snoidalWaveProfile_sq_eq hL hk0 hk1 x
      have halg : -(ω * b ^ 2 * (f₂ x * (1 + 4 * k ^ 2 - 6 * k ^ 2 * jacobiSn k (b * x) ^ 2))) =
          -((1 - 3 * snoidalWaveProfile L k x ^ 2 + 3 * k ^ 2 / (1 + k ^ 2)) * f₂ x) := by
        rw [hωb2, hsq]; dsimp only [f₂, b]; field_simp [h1k]; ring
      simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply]; rw [← halg]; dsimp only [f₂]
      linear_combination -4 * ω * b ^ 2 * k ^ 2 * jacobiSn k (b * x) * jacobiDn k (b * x) * hcn2
  · have hu_lt : b * x < 2 * legendreK k := by
      have hbL : b * (L / 2) = 2 * legendreK k := by
        dsimp only [b]; rw [snoidalScale_def]; field_simp [hL.ne']; ring
      linarith [mul_lt_mul_of_pos_left hx.2 hb_pos]
    have hsn_pos : 0 < jacobiSn k (b * x) := by
      rw [jacobiSn_def]; refine Real.sin_pos_of_pos_of_lt_pi
        (by rw [← jacobiAm_zero]; exact strictMono_jacobiAm k (mul_pos hb_pos hx.1)) ?_
      have h2K := jacobiAm_add_two_mul_legendreK hk2 0
      rw [zero_add, jacobiAm_zero, zero_add] at h2K
      rw [← h2K]; exact strictMono_jacobiAm k hu_lt
    exact mul_ne_zero hsn_pos.ne' (jacobiDn_pos hk2 _).ne'

private theorem sturm_picone_vanish_on_Icc {a b ω : ℝ} (hab : a < b)
    {q₁ q₂ u u₁ v v₁ : ℝ → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hle : ∀ x ∈ Icc a b, q₁ x ≤ q₂ x) (hlt : ∀ x ∈ Icc a b, q₁ x < q₂ x)
    (hsol₁ : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) q₁ u u₁ univ)
    (hsol₂ : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) q₂ v v₁ univ)
    (hua : u a = 0) (hub : u b = 0) (hv : ∀ x ∈ Ioo a b, v x ≠ 0) :
    ∀ x ∈ Icc a b, u x = 0 := by
  by_contra hne; push Not at hne
  rcases ODE.sturm_picone_comparison hab continuousOn_const hq₁.continuousOn
      continuousOn_const hq₂.continuousOn (fun _ _ ↦ le_rfl) hle
      (hsol₁.mono (subset_univ _)) (hsol₂.mono (subset_univ _)) hua hub hne
    with ⟨t, ht, hft⟩ | ⟨_, _, _, _, _, hvan⟩
  · exact hv t ht hft
  · obtain ⟨t₀, ht₀, hut₀⟩ := hne
    exact ((mul_pos (sub_pos.2 (hlt t₀ ht₀)) (sq_pos_of_ne_zero hut₀)).ne') (hvan t₀ ht₀).1

private theorem sturm_comp_affine {ω : ℝ} (hω : 0 < ω) {q u u₁ : ℝ → ℝ}
    (hsol : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) q u u₁ univ)
    (ε δ : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) (fun x ↦ q (ε * x + δ))
      (fun x ↦ u (ε * x + δ)) (fun x ↦ ε * u₁ (ε * x + δ)) univ := by
  refine (ODE.isSturmLiouvilleSolOn_iff).2 fun x _ ↦ ⟨hω,
    (((hsol.hasDerivWithinAt_left (mem_univ _)).hasDerivAt (isOpen_univ.mem_nhds trivial)).comp x
      ((hasDerivAt_id x).const_mul ε |>.add_const δ)
      |>.congr_deriv (by dsimp only [id_eq]; ring)).hasDerivWithinAt,
    ((((hsol.hasDerivWithinAt_right (mem_univ _)).hasDerivAt
      (isOpen_univ.mem_nhds trivial)).comp x
        ((hasDerivAt_id x).const_mul ε |>.add_const δ)).const_mul
        ε |>.congr_deriv (by rcases hε with rfl | rfl <;> simp)).hasDerivWithinAt⟩

private theorem lameOpL1_le_zero_eigenfunc_span {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) {μ : ℝ} (hμ : μ ≤ 0) (p : HPer L 2)
    (hp : lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p =
      μ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
    (horth : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) = 0) :
    ∃ α : ℝ, p = α • lameFun1HPer2 L k (by nlinarith) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  rcases eq_or_lt_of_le hμ with rfl | hμ_neg
  · rw [zero_smul] at hp; exact (ker_lameOpL1_eq_span hk0 hk1 p).1 hp
  set ω := snoidalOmega L k; have hω : 0 < ω := snoidalOmega_pos hL.out hk2
  obtain ⟨u, u₁, hu_per, hu_cont, hu_l2, hsl_u⟩ :=
    sturmLiouville_of_lameOpL1_eq_smul hk0 hk1 hω μ p hp
  let qμ : ℝ → ℝ := fun x ↦ 1 + μ - 3 * snoidalWaveProfile L k x ^ 2
  have hsn_cont := (continuous_snoidalAndLame L k).1
  have hqμ_cont : Continuous qμ := by fun_prop
  have hq_cont : Continuous fun x ↦ 1 - 3 * snoidalWaveProfile L k x ^ 2 := by fun_prop
  have hq2_cont : Continuous fun x ↦
      1 - 3 * snoidalWaveProfile L k x ^ 2 + 3 * k ^ 2 / (1 + k ^ 2) := by fun_prop
  have hq_even (x : ℝ) : snoidalWaveProfile L k (-x) ^ 2 = snoidalWaveProfile L k x ^ 2 := by
    rw [snoidalWaveProfile_sq_eq hL.out hk0 hk1 (-x),
      snoidalWaveProfile_sq_eq hL.out hk0 hk1 x, mul_neg, jacobiSn_neg]; ring
  have hq_half (x : ℝ) :
      snoidalWaveProfile L k (x + L / 2) ^ 2 = snoidalWaveProfile L k x ^ 2 := by
    rw [snoidalWaveProfile_sq_eq hL.out hk0 hk1 (x + L / 2),
      snoidalWaveProfile_sq_eq hL.out hk0 hk1 x,
      show snoidalScale L k * (x + L / 2) = snoidalScale L k * x + 2 * legendreK k by
        rw [snoidalScale_def]; field_simp [hL.out.ne']; ring, jacobiSn_antiperiodic hk2]; ring
  have hsl_neg : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) qμ
      (fun x ↦ u (-x)) (fun x ↦ -u₁ (-x)) univ := by
    convert sturm_comp_affine hω hsl_u (-1) 0 (.inr rfl) using 1 <;> ext x <;>
      simp [qμ, hq_even]
  let uo : ℝ → ℝ := fun x ↦ (u x - u (-x)) / 2
  let uo₁ : ℝ → ℝ := fun x ↦ (u₁ x + u₁ (-x)) / 2
  have hsl_o : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) qμ uo uo₁ univ := by
    convert (hsl_u.sub hsl_neg).const_mul (1 / 2) using 1 <;> ext t <;> dsimp [uo, uo₁] <;> ring
  have hu_even (x : ℝ) : u (-x) = u x := by
    obtain ⟨f₂, f₂', hsl_f₂, hf₂_pos⟩ := f2_isSturmLiouvilleSolOn hL.out hk0 hk1
    have huo_half : uo (L / 2) = 0 := by
      have h1 := hu_per (-L / 2); rw [show -L / 2 + L = L / 2 by ring] at h1
      dsimp only [uo]; rw [← neg_div, h1, sub_self, zero_div]
    have huo_icc : ∀ t ∈ Icc 0 (L / 2), uo t = 0 :=
      sturm_picone_vanish_on_Icc (by linarith [hL.out]) hqμ_cont hq2_cont
        (fun t _ ↦ by dsimp only [qμ]; linarith [show 0 ≤ 3 * k ^ 2 / (1 + k ^ 2) by positivity])
        (fun t _ ↦ by dsimp only [qμ]; linarith [show 0 ≤ 3 * k ^ 2 / (1 + k ^ 2) by positivity])
        hsl_o hsl_f₂ (by simp [uo]) huo_half hf₂_pos
    have huo_per : Function.Periodic uo L := fun t ↦ by
      dsimp only [uo]; rw [hu_per t, show -(t + L) = -t - L by ring,
        ← show -t - L + L = -t by ring, hu_per (-t - L), show -t - L + L = -t by ring]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x - (m : ℝ) * L ∈ Icc (-L / 2) (L / 2) := ⟨⌊(x + L / 2) / L⌋,
      by have h1 := Int.floor_le ((x + L / 2) / L); rw [le_div_iff₀ hL.out] at h1; linarith,
      by have h2 := Int.lt_floor_add_one ((x + L / 2) / L)
         rw [div_lt_iff₀ hL.out] at h2; linarith⟩
    have hsub0 : uo (x - (m : ℝ) * L) = 0 := by
      rcases le_total 0 (x - (m : ℝ) * L) with hge | hle
      · exact huo_icc _ ⟨hge, hm.2⟩
      · have h0 := huo_icc (-(x - (m : ℝ) * L)) ⟨by linarith, by linarith [hm.1]⟩
        dsimp only [uo] at h0 ⊢; rw [neg_neg] at h0; linarith
    have hpm := huo_per.sub_zsmul_eq m (x := x); rw [zsmul_eq_mul] at hpm; rw [hpm] at hsub0
    dsimp only [uo] at hsub0; linarith
  have hu_half_per (x : ℝ) : u (x + L / 2) = u x := by
    have hsl_shift : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) qμ
        (fun x ↦ u (x + L / 2)) (fun x ↦ u₁ (x + L / 2)) univ := by
      convert sturm_comp_affine hω hsl_u 1 (L / 2) (.inl rfl) using 1 <;> ext t <;>
        simp [qμ, hq_half]
    let va : ℝ → ℝ := fun t ↦ (u t - u (t + L / 2)) / 2
    let va₁ : ℝ → ℝ := fun t ↦ (u₁ t - u₁ (t + L / 2)) / 2
    have hsl_va : ODE.IsSturmLiouvilleSolOn (fun _ ↦ ω) qμ va va₁ univ := by
      convert (hsl_u.sub hsl_shift).const_mul (1 / 2) using 1 <;>
        ext t <;> dsimp [va, va₁] <;> ring
    have hva_q1 : va (L / 4) = 0 := by
      dsimp only [va]; rw [show L / 4 + L / 2 = -L / 4 + L by ring, hu_per (-L / 4), neg_div,
        hu_even (L / 4), sub_self, zero_div]
    have hva_q3 : va (3 * L / 4) = 0 := by
      dsimp only [va]; rw [show 3 * L / 4 + L / 2 = L / 4 + L by ring, hu_per (L / 4),
        show 3 * L / 4 = -L / 4 + L by ring, hu_per (-L / 4), neg_div, hu_even (L / 4),
        sub_self, zero_div]
    have hva_icc : ∀ t ∈ Icc (L / 4) (3 * L / 4), va t = 0 :=
      sturm_picone_vanish_on_Icc (by linarith [hL.out]) hqμ_cont hq_cont
        (fun t _ ↦ by dsimp only [qμ]; linarith) (fun t _ ↦ by dsimp only [qμ]; linarith)
        hsl_va (lameFun1_isSturmLiouvilleSolOn' hL.out hk2) hva_q1 hva_q3
        fun t ht ↦ ((lameFun1_sign_on_halves hL.out hk0 hk1).2 t ht).ne
    have hva₁_mid : va₁ (L / 2) = 0 := by
      have hd1 := (hsl_va.hasDerivWithinAt_left (mem_univ (L / 2))).hasDerivAt
        (isOpen_univ.mem_nhds trivial)
      have hev : va =ᶠ[𝓝 (L / 2)] 0 := Filter.eventuallyEq_of_mem
        (isOpen_Ioo.mem_nhds ⟨by linarith [hL.out], by linarith [hL.out]⟩)
        fun t ht ↦ hva_icc t (Ioo_subset_Icc_self ht)
      exact (div_eq_zero_iff.1 (hd1.unique
        ((hasDerivAt_const (L / 2) (0 : ℝ)).congr_of_eventuallyEq hev))).resolve_right hω.ne'
    have h0 := (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn
      (a := min x (L / 2)) (b := max x (L / 2)) continuousOn_const hqμ_cont.continuousOn
      (hsl_va.mono (subset_univ _)) ⟨min_le_right _ _, le_max_right _ _⟩
      (hva_icc (L / 2) ⟨by linarith [hL.out], by linarith [hL.out]⟩) hva₁_mid
      x ⟨min_le_left _ _, le_max_left _ _⟩).1
    dsimp only [va] at h0; linarith
  have hint0 : ∫ x in (0 : ℝ)..L, u x * lameFun0 L k x = 0 := by
    rwa [← hu_l2, toLower_lameFun0HPer2,
      l2Inner_l2PerOfPeriodic_eq_intervalIntegral hu_per hu_cont _ _ 0, zero_add] at horth
  have hx₀_ex : ∃ x₀ ∈ Icc 0 (L / 4), u x₀ = 0 := by
    by_contra hne_q; push Not at hne_q
    have hne_L (x : ℝ) (hx : x ∈ Icc 0 L) : u x ≠ 0 := by
      rcases le_total x (L / 4) with hx1 | hx1
      · exact hne_q x ⟨hx.1, hx1⟩
      rcases le_total x (L / 2) with hx2 | hx2
      · have hy := hne_q (L / 2 - x) ⟨by linarith, by linarith⟩
        rwa [show L / 2 - x = -x + L / 2 by ring, hu_half_per (-x), hu_even x] at hy
      rcases le_total x (3 * L / 4) with hx3 | hx3
      · have hy := hne_q (x - L / 2) ⟨by linarith, by linarith⟩
        rwa [← hu_half_per (x - L / 2), sub_add_cancel] at hy
      · have hy := hne_q (L - x) ⟨by linarith [hx.2], by linarith⟩
        rwa [show L - x = -x + L by ring, hu_per (-x), hu_even x] at hy
    let s : ℝ := if 0 < u 0 then 1 else -1
    have hsu0 : 0 < s * u 0 := by
      dsimp only [s]; split_ifs with h0
      · simpa
      · have hlt := lt_of_le_of_ne (not_lt.1 h0) (hne_L 0 ⟨le_rfl, hL.out.le⟩); nlinarith
    have hspos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < s * u x := by
      by_contra hle; push Not at hle
      obtain ⟨t, ht, hut⟩ := intermediate_value_Icc' hx.1
        (continuous_const.mul hu_cont).continuousOn ⟨hle, hsu0.le⟩
      have hsn : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
      exact hne_L t ⟨ht.1, ht.2.trans hx.2⟩ ((mul_eq_zero.1 hut).resolve_left hsn)
    have hpos : 0 < ∫ x in (0 : ℝ)..L, (s * u x) * lameFun0 L k x :=
      intervalIntegral.integral_pos hL.out
        ((continuous_const.mul hu_cont).mul (continuous_snoidalAndLame L k).2.1).continuousOn
        (fun x hx ↦ mul_nonneg (hspos x (Ioc_subset_Icc_self hx)).le
          (lameFun0_pos L hk0 hk1 x).le)
        ⟨0, ⟨le_rfl, hL.out.le⟩, mul_pos hsu0 (lameFun0_pos L hk0 hk1 0)⟩
    have heq0 : (∫ x in (0 : ℝ)..L, (s * u x) * lameFun0 L k x) =
        s * ∫ x in (0 : ℝ)..L, u x * lameFun0 L k x :=
      (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
        (intervalIntegral.integral_const_mul s _)
    rw [hint0, mul_zero] at heq0; linarith [hpos, heq0]
  obtain ⟨x₀, hx₀_mem, hux₀⟩ := hx₀_ex
  have hu₁_zero : u₁ 0 = 0 := by
    have hd1 :=
      (hsl_u.hasDerivWithinAt_left (mem_univ 0)).hasDerivAt (isOpen_univ.mem_nhds trivial)
    have hd2 := ((hsl_neg.hasDerivWithinAt_left (mem_univ 0)).hasDerivAt
      (isOpen_univ.mem_nhds trivial)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (hu_even x).symm)
    have heq := hd1.unique hd2; simp only [neg_zero] at heq; field_simp [hω.ne'] at heq; linarith
  have hu_at_zero : u 0 = 0 := by
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hx₀_pos
    · exact hux₀
    · exact sturm_picone_vanish_on_Icc (a := -x₀) (b := x₀) (by linarith) hqμ_cont hq_cont
        (fun x _ ↦ by dsimp only [qμ]; linarith) (fun x _ ↦ by dsimp only [qμ]; linarith)
        hsl_u (lameFun1_isSturmLiouvilleSolOn' hL.out hk2) (by rw [hu_even x₀, hux₀]) hux₀
        (fun t ht ↦ ((lameFun1_sign_on_halves hL.out hk0 hk1).1 t
          ⟨by linarith [ht.1, hx₀_mem.2], by linarith [ht.2, hx₀_mem.2]⟩).ne')
        0 ⟨by linarith, hx₀_pos.le⟩
  have hu_zero (x : ℝ) : u x = 0 :=
    (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn (a := min x 0) (b := max x 0)
      continuousOn_const hqμ_cont.continuousOn (hsl_u.mono (subset_univ _))
      ⟨min_le_right _ _, le_max_right _ _⟩ hu_at_zero hu₁_zero x
      ⟨min_le_left _ _, le_max_left _ _⟩).1
  have hp0 : p = 0 := by
    apply PeriodicSobolev.toLower_injective (by omega : 0 ≤ 2)
    rw [← hu_l2, map_zero]; apply PeriodicSobolev.ext; apply Lp.ext; rw [PeriodicSobolev.val_zero]
    filter_upwards [coeFn_l2PerOfPeriodic L hu_per hu_cont,
      Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L)] with z hz1 hz0
    rw [hz1, hz0]
    obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
    have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by ext i; fin_cases i; exact ht.symm
    rw [hz, liftPeriodicTorus_coe, hu_zero]; rfl
  exact ⟨0, by simp [hp0]⟩

private theorem norm_sq_add_le_two {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [norm_add_le u v, sq_nonneg (‖u‖ - ‖v‖),
    norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]

private theorem norm_hPer1_sq {L : ℝ} [Fact (0 < L)] (p : HPer L 2) :
    ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 =
      ‖PeriodicSobolev.toL2 p‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 := by
  rw [norm_sq_one_eq_L2_add_periodicGradEnergy, PeriodicSobolev.toL2_toLower,
    ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy, dxCLM_toLower_eq (by omega : 0 ≤ 1),
    PeriodicSobolev.toL2_toLower]

private theorem norm_toL2_dxCLM_hPer2_le {L : ℝ} [Fact (0 < L)] (p : HPer L 2) :
    ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ≤ ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ := by
  have := norm_toL2_dxCLM_le (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)
  rwa [dxCLM_toLower_eq (by omega : 0 ≤ 1), PeriodicSobolev.toL2_toLower] at this

private theorem l2Inner_lameOpL1_ge_grad_sub_sq {L : ℝ} [Fact (0 < L)] (ω : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) (p : HPer L 2) :
    ω * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 - ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤
      l2Inner L (lameOpL1 L ω h p) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
  have hskew := inner_toL2_dxCLM_skew (dxCLM L 1 p) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p)
  rw [dxCLM_toLower_eq (by omega : 0 ≤ 1), PeriodicSobolev.toL2_toLower,
    PeriodicSobolev.toL2_toLower, real_inner_self_eq_norm_sq] at hskew
  have hpot := inner_potentialMulL2Per_nonneg h (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
  rw [PeriodicSobolev.toL2_toLower] at hpot
  rw [lameOpL1_apply, l2Inner_def, map_add, map_sub, map_smul, inner_add_left, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real, PeriodicSobolev.toL2_toLower,
    real_inner_self_eq_norm_sq, hskew]
  linarith [hpot, show -ω * -‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 =
    ω * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 by ring]

private theorem l2Inner_lameOpL1_split_f1 {L k : ℝ} [Fact (0 < L)] (hk2 : k ^ 2 < 1)
    (p : HPer L 2) (β : ℝ) :
    l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) =
      l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2)
          (p - β • lameFun1HPer2 L k hk2))
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (p - β • lameFun1HPer2 L k hk2)) := by
  set f₁ := lameFun1HPer2 L k hk2; set w := p - β • f₁
  have hp_eq : p = w + β • f₁ := by simp [w]
  have hop : lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) p =
      lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k hk2) w := by
    rw [hp_eq, lameOpL1_add, lameOpL1_smul, lameOpL1_lameFun1HPer2, smul_zero, add_zero]
  have hsym := l2Inner_lameOpL1_symm (snoidalOmega L k) (snoidalWaveCMap L k hk2) w f₁
  rw [lameOpL1_lameFun1HPer2, show l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w) 0 = 0
    from by simp [l2Inner_def]] at hsym
  rw [hop, hp_eq, l2Inner_def, map_add, map_smul, map_add, map_smul, inner_add_right,
    inner_smul_right, ← l2Inner_def, ← l2Inner_def, hsym, mul_zero, add_zero]

private theorem norm_sq_le_of_orth_f1 {L k : ℝ} [Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) (c : ℝ) :
    ∃ C > 0, ∀ (p p_rem : HPer L 2) (q : HPer L 1) (β : ℝ),
      p = β • lameFun1HPer2 L k (by nlinarith) + p_rem →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p_rem)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) = 0 →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) +
        l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) q)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            (c • lameFun1DerivHPer1 L k (by nlinarith))) = 0 →
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2 ≤
        C * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 +
          ‖PeriodicSobolev.toL2 q - c • PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  set f₁ := lameFun1HPer2 L k hk2; set f₁' := lameFun1DerivHPer1 L k hk2
  have hf1_pos : 0 < ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    simpa only [PeriodicSobolev.toL2_toLower] using (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).2.1
  let D := ‖PeriodicSobolev.toL2 f₁‖ ^ 2 + c ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let M₁ := 2 * (c ^ 2 + c ^ 4) * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 / D ^ 2 + 1
  let C₂ := 2 * M₁ * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁‖ ^ 2 + 2
  let C := (1 + 2 * c ^ 2) * C₂ + 2
  refine ⟨C, by dsimp [C, C₂, M₁]; positivity, fun p p_rem q β hp hrem horth ↦ ?_⟩
  let r := PeriodicSobolev.toL2 q - c • PeriodicSobolev.toL2 (dxCLM L 1 p)
  let Np := ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 + ‖r‖ ^ 2
  have hNp : 0 ≤ Np := by dsimp [Np]; positivity
  have hdxp : PeriodicSobolev.toL2 (dxCLM L 1 p) =
      β • PeriodicSobolev.toL2 f₁' + PeriodicSobolev.toL2 (dxCLM L 1 p_rem) := by
    rw [hp, map_add, map_smul, map_add, map_smul, ← lameFun1DerivHPer1_def]
  have hq_eq : PeriodicSobolev.toL2 q =
      r + c • (β • PeriodicSobolev.toL2 f₁' + PeriodicSobolev.toL2 (dxCLM L 1 p_rem)) := by
    dsimp only [r]; rw [← hdxp]; abel
  have h1 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁) = β * ‖PeriodicSobolev.toL2 f₁‖ ^ 2 := by
    rw [hp, l2Inner_def, map_add, map_smul, map_add, map_smul, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
      real_inner_self_eq_norm_sq, ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) p_rem,
      ← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 2) f₁, ← l2Inner_def, hrem, add_zero]
  have h2 : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 1) q)
      (PeriodicSobolev.toLower (by omega : 0 ≤ 1) (c • f₁')) =
      c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ + β * (c ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2) +
        c ^ 2 * ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ := by
    rw [l2Inner_def, map_smul, map_smul, PeriodicSobolev.toL2_toLower,
      PeriodicSobolev.toL2_toLower, hq_eq, inner_smul_right, inner_add_left, inner_smul_left,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]; ring
  have hβD : β * D = -(c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ +
      c ^ 2 * ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ) := by
    rw [h1, h2] at horth; dsimp only [D]; linarith
  have hcs1 : ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 := by
    simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
      (abs_real_inner_le_norm r (PeriodicSobolev.toL2 f₁'))
  have hcs2 : ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 ≤
      ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 :=
    calc ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2
        ≤ (‖PeriodicSobolev.toL2 (dxCLM L 1 p_rem)‖ * ‖PeriodicSobolev.toL2 f₁'‖) ^ 2 := by
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (abs_real_inner_le_norm _ _)
      _ ≤ (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ * ‖PeriodicSobolev.toL2 f₁'‖) ^ 2 :=
          by gcongr; exact norm_toL2_dxCLM_hPer2_le p_rem
      _ = _ := by ring
  have hβ_sq : β ^ 2 ≤ M₁ * Np := by
    have hsq0 : (β * D) ^ 2 ≤ 2 * (c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ) ^ 2 +
        2 * (c ^ 2 *
          ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ) ^ 2 := by
      rw [hβD, neg_sq]; linarith [sq_nonneg (c * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ -
        c ^ 2 * ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ)]
    have hsq : β ^ 2 * D ^ 2 ≤ 2 * (c ^ 2 + c ^ 4) * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 * Np := by
      have h1' : β ^ 2 * D ^ 2 ≤ 2 * c ^ 2 * (‖r‖ ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2) +
          2 * c ^ 4 * (‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 *
            ‖PeriodicSobolev.toL2 f₁'‖ ^ 2) := by
        calc β ^ 2 * D ^ 2 = (β * D) ^ 2 := by ring
          _ ≤ 2 * c ^ 2 * ⟪r, PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 + 2 * c ^ 4 *
                ⟪PeriodicSobolev.toL2 (dxCLM L 1 p_rem), PeriodicSobolev.toL2 f₁'⟫_ℝ ^ 2 :=
              by linear_combination hsq0
          _ ≤ _ := by gcongr
      dsimp only [Np]
      linarith [show 0 ≤ 2 * c ^ 2 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 *
          ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 by positivity,
        show 0 ≤ 2 * c ^ 4 * ‖PeriodicSobolev.toL2 f₁'‖ ^ 2 * ‖r‖ ^ 2 by positivity]
    have hdiv : β ^ 2 ≤ (M₁ - 1) * Np := by
      dsimp only [M₁]; rw [add_sub_cancel_right, ← mul_div_right_comm,
        le_div_iff₀ (sq_pos_of_pos hD_pos)]; exact hsq
    linarith
  have hp_bd : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 ≤ C₂ * Np := by
    have h1' := norm_sq_add_le_two (β • PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1'
    calc ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2
        = ‖β • PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁ +
            PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 := by
          rw [hp, map_add, map_smul]
      _ ≤ 2 * (β ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁‖ ^ 2) +
            2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p_rem‖ ^ 2 := h1'
      _ ≤ 2 * (M₁ * Np * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) f₁‖ ^ 2) + 2 * Np := by
          gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
      _ = C₂ * Np := by dsimp [C₂]; ring
  have hq_bd : ‖PeriodicSobolev.toL2 q‖ ^ 2 ≤
      2 * Np + 2 * c ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 := by
    have h1' := norm_sq_add_le_two r (c • PeriodicSobolev.toL2 (dxCLM L 1 p))
    rw [show r + c • PeriodicSobolev.toL2 (dxCLM L 1 p) = PeriodicSobolev.toL2 q from by
        dsimp [r]; abel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1'
    have hdx := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_toL2_dxCLM_hPer2_le p)
    have hr_le : ‖r‖ ^ 2 ≤ Np := le_add_of_nonneg_left (sq_nonneg _)
    have hdx_le : 2 * c ^ 2 * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 ≤
        2 * c ^ 2 * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdx (by positivity)
    linarith
  calc ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 + ‖PeriodicSobolev.toL2 q‖ ^ 2
      ≤ (1 + 2 * c ^ 2) * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 + 2 * Np := by
        linarith
    _ ≤ (1 + 2 * c ^ 2) * (C₂ * Np) + 2 * Np := by gcongr
    _ = C * Np := by dsimp [C]; ring

/-- Strict $L^2_{\mathrm{per}}([0, L])$ spectral-gap coercivity of $\mathcal{L}_1$ on
$\{f_0, h'\}^\perp$ (implicit in Lemma 3.3, `\label{2eigenvalues}`). -/
theorem l2Inner_lameOpL1_coercive_on_orth {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ γ > 0, ∀ p : HPer L 2,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) = 0 →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) = 0 →
      γ * ‖PeriodicSobolev.toL2 p‖ ^ 2 ≤
        l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  let ω := snoidalOmega L k; let h := snoidalWaveCMap L k hk2
  let f₀ := lameFun0HPer2 L k hk2; let f₁ := lameFun1HPer2 L k hk2
  obtain ⟨basis, eigval, eH2, _, _, htend, heH2_low, heig_op, heig_inner⟩ :=
    exists_lameShifted_spectral_data (L := L) h (snoidalOmega_pos hL.out hk2)
      (by norm_num : (0 : ℝ) < 2)
  rw [tendsto_atTop_atTop] at htend; obtain ⟨N, hN⟩ := htend 4
  let gap : ℕ → ℝ := fun n ↦ if 3 < eigval n then eigval n - 3 else 1
  let S := Finset.range (N + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
  let γ : ℝ := min 1 (S.inf' hS gap)
  have hγ_pos : 0 < γ := lt_min zero_lt_one
    ((Finset.lt_inf'_iff hS).2 fun n _ ↦ by dsimp only [gap]; split_ifs with hgt <;> linarith)
  have hγ_le (n : ℕ) (hn : 3 < eigval n) : γ ≤ eigval n - 3 := by
    rcases le_or_gt n N with hle | hgt
    · exact (min_le_right _ _).trans (by
        simpa only [gap, ite_eq_left_iff.mpr fun hc ↦ absurd hn hc] using
          Finset.inf'_le gap (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
    · exact (min_le_left _ _).trans (by linarith [hN n hgt.le])
  refine ⟨γ, hγ_pos, fun p hp0 hp1 ↦ ?_⟩
  have horth_neg (n : ℕ) (hn : eigval n ≤ 3) :
      ⟪PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p),
        PeriodicSobolev.toL2 (basis n)⟫_ℝ = 0 := by
    let μ := eigval n - 3; have hμ : μ ≤ 0 := by dsimp [μ]; linarith
    have heq_n : lameOpL1 L ω h (eH2 n) =
        μ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (eH2 n) := by
      rw [heH2_low n, heig_op n, show eigval n - (2 + 1) = μ by dsimp [μ]; ring]
    have hf0_norm := (l2Inner_lameOpL1_lameFun0_neg L hk0 hk1).1
    let c₀ : ℝ := if μ = lameEig0 k then
      l2Inner L (basis n) (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) /
        ‖PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀)‖ ^ 2 else 0
    let w : HPer L 2 := eH2 n - c₀ • f₀
    have hw_op : lameOpL1 L ω h w = μ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) w := by
      have hc₀ : (-c₀) • (lameEig0 k • PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) =
          (-c₀) • (μ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) := by
        by_cases hlam : μ = lameEig0 k
        · rw [hlam]
        · simp [c₀, hlam]
      rw [show w = eH2 n + (-c₀) • f₀ by simp [w, neg_smul, sub_eq_add_neg], lameOpL1_add,
        lameOpL1_smul, heq_n, lameOpL1_lameFun0HPer2, hc₀, map_add, map_smul, smul_add,
        smul_smul, smul_smul, mul_comm (-c₀) μ]
    have hw_orth : l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) w)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀) = 0 := by
      have hlow_w : PeriodicSobolev.toLower (by omega : 0 ≤ 2) w =
          basis n - c₀ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀ := by
        rw [← heH2_low n, show w = eH2 n - c₀ • f₀ from rfl, map_sub, map_smul]
      rw [hlow_w, l2Inner_def, map_sub, map_smul, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, ← l2Inner_def]
      by_cases hlam : μ = lameEig0 k
      · simp only [c₀, hlam, ↓reduceIte]; rw [div_mul_cancel₀ _ hf0_norm.ne', sub_self]
      · simp only [c₀, hlam, ↓reduceIte, zero_mul, sub_zero]
        have hsym := l2Inner_lameOpL1_symm ω h (eH2 n) f₀
        rw [heq_n, lameOpL1_lameFun0HPer2, heH2_low n, l2Inner_def, l2Inner_def, map_smul,
          map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
        rw [l2Inner_def]
        exact (mul_eq_zero.1 (by linarith : (μ - lameEig0 k) *
          ⟪PeriodicSobolev.toL2 (basis n), PeriodicSobolev.toL2
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀)⟫_ℝ = 0)).resolve_left
          (sub_ne_zero.2 hlam)
    obtain ⟨α, hα⟩ := lameOpL1_le_zero_eigenfunc_span hk0 hk1 hμ w hw_op hw_orth
    have hbasis_eq : basis n = c₀ • PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₀ +
        α • PeriodicSobolev.toLower (by omega : 0 ≤ 2) f₁ := by
      rw [← heH2_low n, show eH2 n = c₀ • f₀ + w by simp [w], hα, map_add, map_smul, map_smul]
    rw [← l2Inner_def, hbasis_eq, l2Inner_def, map_add, map_smul, map_smul, inner_add_right,
      inner_smul_right, inner_smul_right, ← l2Inner_def, ← l2Inner_def]
    simp only [f₀, f₁] at hp0 hp1 ⊢; rw [hp0, hp1]; ring
  let q₀ := PeriodicSobolev.toLower (by omega : 0 ≤ 2) p
  let Lp : L2Per L := lameOpL1 L ω h p + ((2 : ℝ) + 1) • q₀
  have hterm_le (n : ℕ) :
      (γ + 3) * (⟪q₀, basis n⟫_ℝ * ⟪basis n, q₀⟫_ℝ) ≤ ⟪Lp, basis n⟫_ℝ * ⟪basis n, q₀⟫_ℝ := by
    have h1' : ⟪Lp, basis n⟫_ℝ = eigval n * ⟪q₀, basis n⟫_ℝ := by
      simpa only [Lp, q₀, ω, inner_l2Per_eq_toL2] using heig_inner n p
    rw [h1']
    by_cases hgt : 3 < eigval n
    · have hle : γ + 3 ≤ eigval n := by linarith [hγ_le n hgt]
      rw [real_inner_comm q₀ (basis n)]; nlinarith [sq_nonneg ⟪q₀, basis n⟫_ℝ]
    · have hz : ⟪q₀, basis n⟫_ℝ = 0 := by
        rw [inner_l2Per_eq_toL2]; exact horth_neg n (not_lt.1 hgt)
      rw [real_inner_comm q₀ (basis n), hz]; simp only [mul_zero, le_rfl]
  have hle_sum := hasSum_le hterm_le
    ((basis.hasSum_inner_mul_inner q₀ q₀).mul_left (γ + 3)) (basis.hasSum_inner_mul_inner Lp q₀)
  rw [inner_l2Per_eq_toL2, inner_l2Per_eq_toL2, PeriodicSobolev.toL2_toLower,
    real_inner_self_eq_norm_sq] at hle_sum
  have hLp_inner : ⟪PeriodicSobolev.toL2 Lp, PeriodicSobolev.toL2 p⟫_ℝ =
      l2Inner L (lameOpL1 L ω h p) q₀ + (2 + 1) * ‖PeriodicSobolev.toL2 p‖ ^ 2 := by
    simp only [Lp, q₀, PeriodicSobolev.toL2_apply, PeriodicSobolev.val_add,
      PeriodicSobolev.val_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, l2Inner_def, PeriodicSobolev.val_toLower]
  rw [hLp_inner] at hle_sum; linarith

/-- Strict $H^1_{\mathrm{per}}([0, L])$ spectral-gap coercivity of $\mathcal{L}_1$ on
$\{f_0, h'\}^\perp$. -/
theorem l2Inner_lameOpL1_hPer1_coercive_on_orth {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ γ₁ > 0, ∀ p : HPer L 2,
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k (by nlinarith))) = 0 →
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun1HPer2 L k (by nlinarith))) = 0 →
      γ₁ * ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) p‖ ^ 2 ≤
        l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p)
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  obtain ⟨γ, hγ, hcoerc⟩ := l2Inner_lameOpL1_coercive_on_orth (L := L) hk0 hk1
  let ω := snoidalOmega L k; have hω : 0 < ω := snoidalOmega_pos hL.out hk2
  let θ : ℝ := γ / (γ + 2)
  have hθ_pos : 0 < θ := div_pos hγ (by linarith)
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨θ * min ω 1, mul_pos hθ_pos (lt_min hω zero_lt_one), fun p hp0 hp1 ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left
    (l2Inner_lameOpL1_ge_grad_sub_sq ω (snoidalWaveCMap L k hk2) p) hθ_pos.le
  have h2 := mul_le_mul_of_nonneg_left (hcoerc p hp0 hp1) (sub_nonneg.2 hθ_lt.le)
  have hcoeff : (1 - θ) * γ - θ = θ := by
    dsimp only [θ]; field_simp [show γ + 2 ≠ 0 by linarith]; ring
  have hQ : θ * l2Inner L (lameOpL1 L ω (snoidalWaveCMap L k hk2) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) +
      (1 - θ) * l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) =
      l2Inner L (lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith)) p)
        (PeriodicSobolev.toLower (by omega : 0 ≤ 2) p) := by
    dsimp only [ω]; ring
  rw [norm_hPer1_sq]
  calc θ * min ω 1 * (‖PeriodicSobolev.toL2 p‖ ^ 2 + ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2)
      = θ * min ω 1 * ‖PeriodicSobolev.toL2 p‖ ^ 2 +
          θ * min ω 1 * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 := by ring
    _ ≤ θ * 1 * ‖PeriodicSobolev.toL2 p‖ ^ 2 + θ * ω * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 :=
        by have hm1 : min ω 1 ≤ 1 := min_le_right ω 1
           have hm2 : min ω 1 ≤ ω := min_le_left ω 1; gcongr
    _ = θ * (ω * ‖PeriodicSobolev.toL2 (dxCLM L 1 p)‖ ^ 2 - ‖PeriodicSobolev.toL2 p‖ ^ 2) +
          (1 - θ) * (γ * ‖PeriodicSobolev.toL2 p‖ ^ 2) := by
        linear_combination -‖PeriodicSobolev.toL2 p‖ ^ 2 * hcoeff
    _ ≤ _ := (add_le_add h1 h2).trans_eq hQ

end Papers.arxiv_2506_05547
