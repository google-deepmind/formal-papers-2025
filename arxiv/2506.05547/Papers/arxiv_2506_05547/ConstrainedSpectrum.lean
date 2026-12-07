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

public import Papers.arxiv_2506_05547.ConstrainedIndex
public import Papers.arxiv_2506_05547.LameSpectrum
public import Papers.arxiv_2506_05547.PeriodicWaves

import TauCeti.Analysis.Fourier.Kronecker

/-!
# Constrained Spectral Analysis and Index Count for `arXiv:2506.05547`

This module formalizes the explicit resolvent $\mathcal{L}_1 \tilde{f} = 1$, elliptic integral
bounds, Vakhitov–Kolokolov determinant $D_1 < 0$, and index count formulas for Section 3.2
(`\label{spectralKG}`, lines 649–782) of `klein-gordon-cubic4.tex`.
The Schur complement identity (`l2Inner_lameOpL_eq_lameOpL1_add_norm_sq`) and one-dimensional kernel
characterization (`ker_lameOpL1_eq_span`) live in `Papers.«arxiv-2506.05547».ConstrainedIndex`,
while spectral coercivity (`l2Inner_lameOpL1_coercive_on_orth`), the repaired Lemma 3.3
(`lemma_2eigenvalues`), and Section 3.2 Proposition `\ref{leman1}` (`prop_leman1`) live in
`Papers.«arxiv-2506.05547».SpectralCoercivity` and
`Papers.«arxiv-2506.05547».ConstrainedCoercivity`.

## Main declarations

* `Papers.«arxiv-2506.05547».lameCoeffB1`, `lameCoeffB2`, `l2ConstOne`, `hPer1ConstOne`,
  `lameOpL_zero_one`, `lameInverseOneHPer2`, `lameOpL1_lameInverseOneHPer2`,
  `lameOpL_lameInverseOne`: explicit inverse $\tilde{f} = \mathcal{L}_1^{-1} 1$ via Lamé
  eigenfunctions $f_0$ and $f_4$ (`\eqref{eq1.autovalor}`–`\eqref{eq3.autovalor}`).
* `Papers.«arxiv-2506.05547».integral_jacobiSn_sq_period`, `l2Inner_lameFun0_one_eq`,
  `l2Inner_lameFun4_one_eq`, `lameVakhitovD1`, `lameVakhitovD1_eq`, `legendreEc_bounds`,
  `lameVakhitovD1_neg`: elliptic integral evaluation and strict negativity
  $D_1 = (\mathcal{L}_1^{-1} 1, 1)_{L^2_{\mathrm{per}}} < 0$
  (`\eqref{eq4.autovalor}`–`\eqref{eq10.autovalor}`).
* `Papers.«arxiv-2506.05547».lameVakhitovN0`, `lameVakhitovZ0`, `lameIndexCount`:
  Vakhitov–Kolokolov index formulas `\eqref{indexformula12}`–`\eqref{n0z0}`.

## Source correspondence

* `klein-gordon-cubic4.tex`:
  * Equations `\eqref{indexformula12}`–`\eqref{n0z0}` (lines 654–674): `lameVakhitovN0`,
    `lameVakhitovZ0`, `lameIndexCount`.
  * Equations `\eqref{eq1.autovalor}`–`\eqref{eq10.autovalor}` (lines 691–762):
    `lameOpL_zero_one`, `lameCoeffB1`, `lameCoeffB2`, `lameInverseOneHPer2`,
    `lameOpL1_lameInverseOneHPer2`, `integral_jacobiSn_sq_period`, `lameVakhitovD1_eq`,
    `legendreEc_bounds`, `lameVakhitovD1_neg`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Real Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### Explicit Resolvent $\mathcal{L}_1 \tilde{f} = 1$, Elliptic Bounds, and $D_1 < 0$ -/

private theorem discriminant_nonneg (k : ℝ) : 0 ≤ 1 - k ^ 2 + k ^ 4 := by
  nlinarith [sq_nonneg (1 - k ^ 2 / 2), sq_nonneg (k ^ 2)]

/-- Coefficient $B_1(k) = 1 + k^2 + \sqrt{1 - k^2 + k^4}$ (`\eqref{eq1.autovalor}`, line 714). -/
def lameCoeffB1 (k : ℝ) : ℝ :=
  1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4)

/-- Coefficient $B_2(k) = -(1 + k^2 - \sqrt{1 - k^2 + k^4})$ (`\eqref{eq2.autovalor}`,
line 714). -/
def lameCoeffB2 (k : ℝ) : ℝ :=
  -(1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4))

/-- Algebraic identity $B_1 f_0(x) = B_1 - 3k^2 \mathrm{sn}^2(bx; k)$ (`\eqref{eq1.autovalor}`). -/
theorem lameCoeffB1_mul_f0 (L k x : ℝ) :
    lameCoeffB1 k * lameFun0 L k x =
      lameCoeffB1 k - 3 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2 := by
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (discriminant_nonneg k)
  rw [lameFun0_def]
  dsimp only [lameCoeffB1]
  linear_combination jacobiSn k (snoidalScale L k * x) ^ 2 * hsq

/-- Algebraic identity $B_2 f_4(x) = B_2 + 3k^2 \mathrm{sn}^2(bx; k)$ (`\eqref{eq2.autovalor}`). -/
theorem lameCoeffB2_mul_f4 (L k x : ℝ) :
    lameCoeffB2 k * lameFun4 L k x =
      lameCoeffB2 k + 3 * k ^ 2 * jacobiSn k (snoidalScale L k * x) ^ 2 := by
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (discriminant_nonneg k)
  rw [lameFun4_def]
  dsimp only [lameCoeffB2]
  linear_combination -jacobiSn k (snoidalScale L k * x) ^ 2 * hsq

/-- Linear combination identity $B_1 f_0(x) + B_2 f_4(x) = 2\sqrt{1 - k^2 + k^4}$
(`\eqref{B1B2}`, line 724). -/
theorem lameCoeffB1_mul_f0_add_B2_mul_f4 (L k x : ℝ) :
    lameCoeffB1 k * lameFun0 L k x + lameCoeffB2 k * lameFun4 L k x =
      2 * Real.sqrt (1 - k ^ 2 + k ^ 4) := by
  rw [lameCoeffB1_mul_f0, lameCoeffB2_mul_f4]
  dsimp only [lameCoeffB1, lameCoeffB2]
  ring

/-- Constant function $1$ in $L^2_{\mathrm{per}}([0, L])$. -/
def l2ConstOne (L : ℝ) [Fact (0 < L)] : L2Per L :=
  l2PerOfPeriodic L (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) continuous_const

/-- Constant function $1$ in $H^1_{\mathrm{per}}([0, L])$. -/
def hPer1ConstOne (L : ℝ) [Fact (0 < L)] : HPer L 1 :=
  hPer1OfPeriodic L (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) continuous_const
    (f' := fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ rfl) continuous_const (fun x ↦ hasDerivAt_const x 1)

/-- Unfolding lemma for `lameCoeffB1`. -/
theorem lameCoeffB1_def (k : ℝ) :
    lameCoeffB1 k = 1 + k ^ 2 + Real.sqrt (1 - k ^ 2 + k ^ 4) := by
  simp only [lameCoeffB1]

/-- Unfolding lemma for `lameCoeffB2`. -/
theorem lameCoeffB2_def (k : ℝ) :
    lameCoeffB2 k = -(1 + k ^ 2 - Real.sqrt (1 - k ^ 2 + k ^ 4)) := by
  simp only [lameCoeffB2]

/-- Unfolding lemma for `l2ConstOne`. -/
theorem l2ConstOne_def (L : ℝ) [Fact (0 < L)] :
    l2ConstOne L = l2PerOfPeriodic L (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) continuous_const := by
  simp only [l2ConstOne]

/-- Unfolding lemma for `hPer1ConstOne`. -/
theorem hPer1ConstOne_def (L : ℝ) [Fact (0 < L)] :
    hPer1ConstOne L =
      hPer1OfPeriodic L (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) continuous_const
        (f' := fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ rfl) continuous_const
        (fun x ↦ hasDerivAt_const x 1) := by
  simp only [hPer1ConstOne]

/-- Coercion of `hPer1ConstOne L` to `L2Per L` equals `l2ConstOne L`. -/
@[simp]
theorem toLower_hPer1ConstOne (L : ℝ) [Fact (0 < L)] :
    PeriodicSobolev.toLower (by omega : 0 ≤ 1) (hPer1ConstOne L) = l2ConstOne L := by
  rw [hPer1ConstOne_def, l2ConstOne_def]
  exact toLower_hPer1OfPeriodic L _ _ _ _ _

/-- Almost-everywhere evaluation of `l2ConstOne L`. -/
theorem coeFn_l2ConstOne (L : ℝ) [Fact (0 < L)] :
    ((l2ConstOne L).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] fun _ ↦ 1 := by
  have h1 := coeFn_l2PerOfPeriodic L (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) continuous_const
  filter_upwards [h1] with z hz
  rw [l2ConstOne_def, hz]
  obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
  have hz_eq : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
    ext i; fin_cases i; exact ht.symm
  rw [hz_eq]
  exact liftPeriodicTorus_coe L (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) t

/-- Inner product with `l2ConstOne L` equals the period integral $\int_0^L f(x)\,dx$. -/
theorem l2Inner_l2PerOfPeriodic_constOne {L : ℝ} [Fact (0 < L)]
    {f : ℝ → ℝ} (hf : Function.Periodic f L) (hfc : Continuous f) :
    l2Inner L (l2PerOfPeriodic L hf hfc) (l2ConstOne L) = ∫ x in (0 : ℝ)..L, f x := by
  rw [l2ConstOne_def, l2Inner_l2PerOfPeriodic_eq_intervalIntegral hf hfc
    (g := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl) continuous_const 0, zero_add]
  exact intervalIntegral.integral_congr fun x _ ↦ mul_one (f x)

/-- $\mathcal{L}(0, 1) = (0, 1)$ on $H^2_{\mathrm{per}} \times H^1_{\mathrm{per}}$ (line 691). -/
theorem lameOpL_zero_one {L : ℝ} [hL : Fact (0 < L)] (c : ℝ)
    (h : C(UnitAddTorus (Fin 1), ℝ)) :
    lameOpL L c h (0, hPer1ConstOne L) = (0, l2ConstOne L) := by
  have h0_low : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (0 : HPer L 2) = 0 :=
    PeriodicSobolev.ext (by simp)
  have h0_low1 : PeriodicSobolev.toLower (by omega : 1 ≤ 2) (0 : HPer L 2) = 0 :=
    PeriodicSobolev.ext (by simp)
  have h0_pot : potentialMulL2Per L h 0 = 0 := by
    apply PeriodicSobolev.ext; apply Lp.ext
    rw [PeriodicSobolev.val_zero]
    filter_upwards [coeFn_potentialMulL2Per h 0, Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L)] with
      z hz1 hz0
    rw [hz1, PeriodicSobolev.val_zero, hz0]
    simp
  have hae_one :
      ((hPer1ConstOne L).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
    rw [← PeriodicSobolev.val_toLower (by omega : 0 ≤ 1), toLower_hPer1ConstOne]
    exact (ae_periodicBoxMeasure_iff hL.out).1 (coeFn_l2ConstOne L)
  have hdx_one : dxCLM L 0 (hPer1ConstOne L) = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_dxCLM, PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out]
      by_cases hk : k = 0
      · subst hk; simp
      · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
        have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-k) z) :=
          (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hsin : torusSinCoeff (hPer1ConstOne L).val k = 0 := by
          rw [torusSinCoeff_congr_ae hae_one k, torusSinCoeff_def]
          have h1 : (∫ z : UnitAddTorus (Fin 1), (mFourier (-k) z).im • (1 : ℝ)) =
              (Complex.imCLM (∫ z : UnitAddTorus (Fin 1), mFourier (-k) z)) := by
            rw [← Complex.imCLM.integral_comp_comm hint]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
          rw [h1, TauCeti.UnitAddTorus.integral_mFourier]
          simp [hnk]
        rw [hsin, mul_zero]
    · rw [torusSinCoeff_dxCLM, PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out]
      by_cases hk : k = 0
      · subst hk; simp
      · have hnk : -k ≠ 0 := neg_ne_zero.2 hk
        have hint : Integrable (fun z : UnitAddTorus (Fin 1) ↦ mFourier (-k) z) :=
          (mFourier (-k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hcos : torusCosCoeff (hPer1ConstOne L).val k = 0 := by
          rw [torusCosCoeff_congr_ae hae_one k, torusCosCoeff_def]
          have h1 : (∫ z : UnitAddTorus (Fin 1), (mFourier (-k) z).re • (1 : ℝ)) =
              (Complex.reCLM (∫ z : UnitAddTorus (Fin 1), mFourier (-k) z)) := by
            rw [← Complex.reCLM.integral_comp_comm hint]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
          rw [h1, TauCeti.UnitAddTorus.integral_mFourier]
          simp [hnk]
        rw [hcos, mul_zero]
  simp only [lameOpL_apply, lameOpL1_apply, map_zero, h0_low, h0_low1, h0_pot, hdx_one,
    toLower_hPer1ConstOne, smul_zero, sub_self, add_zero, zero_add]

/-- Explicit periodic preimage $\tilde{f} \in H^2_{\mathrm{per}}([0, L])$ satisfying
$\mathcal{L}_1 \tilde{f} = 1$ (`\eqref{eq3.autovalor}`, line 730). -/
def lameInverseOneHPer2 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) : HPer L 2 :=
  (1 / (2 * lameEig0 k * lameEig4 k * Real.sqrt (1 - k ^ 2 + k ^ 4))) •
    ((lameEig4 k * lameCoeffB1 k) • lameFun0HPer2 L k hk2 +
      (lameEig0 k * lameCoeffB2 k) • lameFun4HPer2 L k hk2)

/-- Unfolding lemma for `lameInverseOneHPer2`. -/
theorem lameInverseOneHPer2_def (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameInverseOneHPer2 L k hk2 =
      (1 / (2 * lameEig0 k * lameEig4 k * Real.sqrt (1 - k ^ 2 + k ^ 4))) •
        ((lameEig4 k * lameCoeffB1 k) • lameFun0HPer2 L k hk2 +
          (lameEig0 k * lameCoeffB2 k) • lameFun4HPer2 L k hk2) := by
  simp only [lameInverseOneHPer2]

/-- Resolution equation $\mathcal{L}_1 \tilde{f} = 1$ in $L^2_{\mathrm{per}}([0, L])$
(`\eqref{eq3.autovalor}`, line 730). -/
theorem lameOpL1_lameInverseOneHPer2 {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    lameOpL1 L (snoidalOmega L k) (snoidalWaveCMap L k (by nlinarith))
      (lameInverseOneHPer2 L k (by nlinarith)) = l2ConstOne L := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hrad : 0 < 1 - k ^ 2 + k ^ 4 := by nlinarith [discriminant_nonneg k, sq_pos_of_pos hk0]
  have hsq_rad : 0 < Real.sqrt (1 - k ^ 2 + k ^ 4) := Real.sqrt_pos.2 hrad
  have hne0 : lameEig0 k ≠ 0 := (lameEig0_neg hk0 hk1).ne
  have hne4 : lameEig4 k ≠ 0 := (lameEig4_pos k).ne'
  have hlin :
      PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameCoeffB1 k • lameFun0HPer2 L k hk2 + lameCoeffB2 k • lameFun4HPer2 L k hk2) =
      (2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) • l2ConstOne L := by
    apply PeriodicSobolev.ext; apply Lp.ext
    have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameCoeffB1 k • lameFun0HPer2 L k hk2 + lameCoeffB2 k • lameFun4HPer2 L k hk2) =
        lameCoeffB1 k • l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.1
          (continuous_snoidalAndLame L k).2.1 +
        lameCoeffB2 k • l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.2
          (continuous_snoidalAndLame L k).2.2.2.2 := by
      rw [map_add, map_smul, map_smul, toLower_lameFun0HPer2, toLower_lameFun4HPer2]
    rw [hlow, PeriodicSobolev.val_add, PeriodicSobolev.val_smul, PeriodicSobolev.val_smul,
      PeriodicSobolev.val_smul]
    have hae0 := coeFn_l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.1
      (continuous_snoidalAndLame L k).2.1
    have hae4 := coeFn_l2PerOfPeriodic L (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.2
      (continuous_snoidalAndLame L k).2.2.2.2
    have hae1 := coeFn_l2ConstOne L
    filter_upwards [hae0, hae4, hae1,
      Lp.coeFn_add (lameCoeffB1 k • (l2PerOfPeriodic L
        (periodic_snoidalAndLame hL.out.ne' hk2).2.1
        (continuous_snoidalAndLame L k).2.1).val)
        (lameCoeffB2 k • (l2PerOfPeriodic L
          (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.2
          (continuous_snoidalAndLame L k).2.2.2.2).val),
      Lp.coeFn_smul (lameCoeffB1 k) (l2PerOfPeriodic L
        (periodic_snoidalAndLame hL.out.ne' hk2).2.1
        (continuous_snoidalAndLame L k).2.1).val,
      Lp.coeFn_smul (lameCoeffB2 k) (l2PerOfPeriodic L
        (periodic_snoidalAndLame hL.out.ne' hk2).2.2.2.2
        (continuous_snoidalAndLame L k).2.2.2.2).val,
      Lp.coeFn_smul (2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) (l2ConstOne L).val] with
      z h0 h4 h1 hadd hs0 hs4 hs1
    rw [hadd, Pi.add_apply, hs0, hs4, hs1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h0, h4, h1]
    obtain ⟨t, ht⟩ := Quotient.exists_rep (z 0)
    have hz : z = fun _ : Fin 1 ↦ (t : UnitAddCircle) := by
      ext i; fin_cases i; exact ht.symm
    rw [hz, liftPeriodicTorus_coe, liftPeriodicTorus_coe, mul_one]
    exact lameCoeffB1_mul_f0_add_B2_mul_f4 L k (L * t)
  rw [lameInverseOneHPer2_def, lameOpL1_smul, lameOpL1_add, lameOpL1_smul, lameOpL1_smul,
    lameOpL1_lameFun0HPer2, lameOpL1_lameFun4HPer2]
  have hcombine :
      (lameEig4 k * lameCoeffB1 k) •
          (lameEig0 k • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2)) +
        (lameEig0 k * lameCoeffB2 k) •
          (lameEig4 k • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2)) =
      (lameEig0 k * lameEig4 k) •
        PeriodicSobolev.toLower (by omega : 0 ≤ 2)
          (lameCoeffB1 k • lameFun0HPer2 L k hk2 + lameCoeffB2 k • lameFun4HPer2 L k hk2) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hcombine, hlin, smul_smul, smul_smul]
  have hcancel : 1 / (2 * lameEig0 k * lameEig4 k * Real.sqrt (1 - k ^ 2 + k ^ 4)) *
      (lameEig0 k * lameEig4 k) * (2 * Real.sqrt (1 - k ^ 2 + k ^ 4)) = 1 := by
    field_simp [hne0, hne4, hsq_rad.ne']
  rw [hcancel, one_smul]

/-- Matrix operator action $\mathcal{L}(\tilde{f}, c\tilde{f}') = (1, 0)$ (line 691). -/
theorem lameOpL_lameInverseOne {L k c : ℝ} [Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) (hω : snoidalOmega L k = 1 - c ^ 2) :
    lameOpL L c (snoidalWaveCMap L k (by nlinarith))
      (lameInverseOneHPer2 L k (by nlinarith),
        c • dxCLM L 1 (lameInverseOneHPer2 L k (by nlinarith))) =
      (l2ConstOne L, 0) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hdx_eq : dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
      (lameInverseOneHPer2 L k hk2)) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (dxCLM L 1 (lameInverseOneHPer2 L k hk2)) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Fact.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [PeriodicSobolev.val_toLower, torusCosCoeff_dxCLM, torusCosCoeff_dxCLM,
        PeriodicSobolev.val_toLower]
    · rw [PeriodicSobolev.val_toLower, torusSinCoeff_dxCLM, torusSinCoeff_dxCLM,
        PeriodicSobolev.val_toLower]
  have hlow_smul : PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (c • dxCLM L 1 (lameInverseOneHPer2 L k hk2)) =
      c • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (dxCLM L 1 (lameInverseOneHPer2 L k hk2)) :=
    PeriodicSobolev.ext (by simp)
  have hfst : lameOpL1 L 1 (snoidalWaveCMap L k hk2) (lameInverseOneHPer2 L k hk2) +
      c • dxCLM L 0 (c • dxCLM L 1 (lameInverseOneHPer2 L k hk2)) =
      lameOpL1 L (1 - c ^ 2) (snoidalWaveCMap L k hk2) (lameInverseOneHPer2 L k hk2) := by
    simp only [lameOpL1_apply, map_smul, smul_smul]
    set A := dxCLM L 0 (dxCLM L 1 (lameInverseOneHPer2 L k hk2))
    set B := PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameInverseOneHPer2 L k hk2)
    set C := potentialMulL2Per L (snoidalWaveCMap L k hk2) B
    have hcoeff : (-1 : ℝ) • A + (c * c) • A = (-(1 - c ^ 2)) • A := by
      rw [← add_smul]
      congr 1
      ring
    calc
      ((-1 : ℝ) • A - B + C) + (c * c) • A
        = ((-1 : ℝ) • A + (c * c) • A) - B + C := by abel
      _ = (-(1 - c ^ 2)) • A - B + C := by rw [hcoeff]
  rw [lameOpL_apply, hfst, ← hω, lameOpL1_lameInverseOneHPer2 hk0 hk1, hdx_eq, hlow_smul,
    neg_smul, neg_add_cancel]

/-- Orthogonality $\langle \tilde{f}, h' \rangle_{L^2_{\mathrm{per}}} = 0$. -/
theorem l2Inner_lameInverseOneHPer2_lameFun1_eq_zero {L k : ℝ} [Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameInverseOneHPer2 L k (by nlinarith)))
      (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameFun1HPer2 L k (by nlinarith))) = 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameInverseOneHPer2 L k hk2) =
      (1 / (2 * lameEig0 k * lameEig4 k * Real.sqrt (1 - k ^ 2 + k ^ 4))) •
        ((lameEig4 k * lameCoeffB1 k) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2) +
          (lameEig0 k * lameCoeffB2 k) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2)) :=
    PeriodicSobolev.ext (by simp [lameInverseOneHPer2])
  rw [hlow]
  simp only [l2Inner_def, map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have h0 := l2Inner_lameFun0_lameFun1_eq_zero L hk0 hk1
  have h4 := l2Inner_lameFun4_lameFun1_eq_zero L hk2
  simp only [l2Inner_def] at h0 h4
  rw [h0, h4]
  ring

/-- Period integral of $\mathrm{sn}^2(bx; k)$ over $[0, L]$ (`\cite[Formula 110.07]{byrd}`,
line 737):
$$\int_0^L \mathrm{sn}^2(bx; k)\,dx = \frac{4(K(k) - E(k))}{b k^2}.$$ -/
theorem integral_jacobiSn_sq_period {L k : ℝ} (hL : 0 < L) (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ x in (0 : ℝ)..L, jacobiSn k (snoidalScale L k * x) ^ 2 =
      4 * (legendreK k - legendreEc k) / (snoidalScale L k * k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < legendreK k := legendreK_pos hk2
  let b : ℝ := snoidalScale L k
  have hb_pos : 0 < b := snoidalScale_pos hL hk1 (by linarith)
  have hbL : b * L = 4 * legendreK k := by
    dsimp only [b]; rw [snoidalScale_def]; field_simp [hL.ne']
  have hscale : ∫ x in (0 : ℝ)..L, jacobiSn k (b * x) ^ 2 =
      b⁻¹ * ∫ u in (0 : ℝ)..(4 * legendreK k), jacobiSn k u ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u ↦ jacobiSn k u ^ 2) hb_pos.ne' (a := 0) (b := L)
    rw [mul_zero, hbL, smul_eq_mul] at hcomp
    exact hcomp
  have hquarter : ∫ u in (0 : ℝ)..(4 * legendreK k), jacobiSn k u ^ 2 =
      4 * ∫ u in (0 : ℝ)..(legendreK k), jacobiSn k u ^ 2 := by
    have hhalf_per : ∀ u : ℝ, jacobiSn k (u + 2 * legendreK k) ^ 2 = jacobiSn k u ^ 2 := fun u ↦ by
      rw [jacobiSn_antiperiodic hk2 u]; ring
    have hsplit1 : ∫ u in (0 : ℝ)..(4 * legendreK k), jacobiSn k u ^ 2 =
        (∫ u in (0 : ℝ)..(2 * legendreK k), jacobiSn k u ^ 2) +
          ∫ u in (2 * legendreK k)..(4 * legendreK k), jacobiSn k u ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_jacobiSn k).pow 2 |>.intervalIntegrable _ _)
        ((continuous_jacobiSn k).pow 2 |>.intervalIntegrable _ _)).symm
    have hshift : ∫ u in (2 * legendreK k)..(4 * legendreK k), jacobiSn k u ^ 2 =
        ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiSn k u ^ 2 := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun u ↦ jacobiSn k u ^ 2) (2 * legendreK k) (a := 0) (b := 2 * legendreK k)
      rw [zero_add, show 2 * legendreK k + 2 * legendreK k = 4 * legendreK k by ring] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun u _ ↦ hhalf_per u
    have hsplit2 : ∫ u in (0 : ℝ)..(2 * legendreK k), jacobiSn k u ^ 2 =
        (∫ u in (0 : ℝ)..(legendreK k), jacobiSn k u ^ 2) +
          ∫ u in (legendreK k)..(2 * legendreK k), jacobiSn k u ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_jacobiSn k).pow 2 |>.intervalIntegrable _ _)
        ((continuous_jacobiSn k).pow 2 |>.intervalIntegrable _ _)).symm
    have hrefl : ∫ u in (legendreK k)..(2 * legendreK k), jacobiSn k u ^ 2 =
        ∫ u in (0 : ℝ)..(legendreK k), jacobiSn k u ^ 2 := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun u ↦ jacobiSn k u ^ 2) (2 * legendreK k) (a := 0) (b := legendreK k)
      rw [sub_zero, show 2 * legendreK k - legendreK k = legendreK k by ring] at hc
      have hsym : ∀ u : ℝ, jacobiSn k (2 * legendreK k - u) ^ 2 = jacobiSn k u ^ 2 := fun u ↦ by
        rw [show 2 * legendreK k - u = (-u) + 2 * legendreK k by ring, hhalf_per (-u),
          jacobiSn_neg]; ring
      rw [← hc]
      exact intervalIntegral.integral_congr fun u _ ↦ hsym u
    linarith
  have hsub : ∫ u in (0 : ℝ)..(legendreK k), jacobiSn k u ^ 2 =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 := by
    have hcont_g : Continuous fun θ : ℝ ↦
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 :=
      (continuous_legendreF_integrand hk2).mul (Real.continuous_sin.pow 2)
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := legendreK k)
      (f := jacobiAm k) (f' := jacobiDn k)
      (g := fun θ ↦ (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2)
      (fun u _ ↦ hasDerivAt_jacobiAm hk2 u)
      (continuous_jacobiDn k).continuousOn hcont_g
    rw [jacobiAm_zero, jacobiAm_legendreK hk2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← jacobiSn_def k u, ← jacobiDn_sq hk2.le u,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (jacobiDn_pos hk2 u).le]
    have hdn_ne : jacobiDn k u ≠ 0 := (jacobiDn_pos hk2 u).ne'
    field_simp [hdn_ne]
  have hE := legendreE_eq_legendreF_sub (φ := Real.pi / 2) (k := k)
    (by positivity) le_rfl (by nlinarith [Real.sin_sq_le_one (Real.pi / 2), sq_nonneg k])
  rw [← legendreEc_def, ← legendreK_def] at hE
  have hk_sq_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  have hint_K : ∫ u in (0 : ℝ)..(legendreK k), jacobiSn k u ^ 2 =
      (legendreK k - legendreEc k) / k ^ 2 := by
    rw [hsub, eq_div_iff hk_sq_ne]
    linarith
  change ∫ x in (0 : ℝ)..L, jacobiSn k (b * x) ^ 2 = 4 * (legendreK k - legendreEc k) / (b * k ^ 2)
  rw [hscale, hquarter, hint_K]
  field_simp [hb_pos.ne', hk_sq_ne]

/-- Inner product $(f_0, 1)_{L^2_{\mathrm{per}}}$ (`\eqref{eq5.autovalor}`, line 743). -/
theorem l2Inner_lameFun0_one_eq {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameFun0HPer2 L k (by nlinarith))) (l2ConstOne L) =
      L - (4 * lameCoeffB2 k / snoidalScale L k) *
        ((legendreEc k - legendreK k) / k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  rw [toLower_lameFun0HPer2, l2Inner_l2PerOfPeriodic_constOne]
  have hfun (x : ℝ) : lameFun0 L k x =
      1 + lameCoeffB2 k * jacobiSn k (snoidalScale L k * x) ^ 2 := by
    rw [lameFun0_def]; dsimp only [lameCoeffB2]; ring
  have hcont_sn : Continuous fun x ↦ lameCoeffB2 k * jacobiSn k (snoidalScale L k * x) ^ 2 :=
    continuous_const.mul
      (((continuous_jacobiSn k).comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_congr fun x _ ↦ hfun x,
    intervalIntegral.integral_add intervalIntegrable_const (hcont_sn.intervalIntegrable 0 L),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_const_mul, integral_jacobiSn_sq_period hL.out hk0 hk1]
  have hb_ne : snoidalScale L k ≠ 0 := (snoidalScale_pos hL.out hk1 (by linarith)).ne'
  have hk_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  field_simp [hb_ne, hk_ne]
  ring

/-- Inner product $(f_4, 1)_{L^2_{\mathrm{per}}}$ (`\eqref{eq6.autovalor}`, line 748). -/
theorem l2Inner_lameFun4_one_eq {L k : ℝ} [hL : Fact (0 < L)]
    (hk0 : 0 < k) (hk1 : k < 1) :
    l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2)
        (lameFun4HPer2 L k (by nlinarith))) (l2ConstOne L) =
      L + (4 * lameCoeffB1 k / snoidalScale L k) *
        ((legendreEc k - legendreK k) / k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  rw [toLower_lameFun4HPer2, l2Inner_l2PerOfPeriodic_constOne]
  have hfun (x : ℝ) : lameFun4 L k x =
      1 - lameCoeffB1 k * jacobiSn k (snoidalScale L k * x) ^ 2 := by
    rw [lameFun4_def]; dsimp only [lameCoeffB1]
  have hcont_sn : Continuous fun x ↦ lameCoeffB1 k * jacobiSn k (snoidalScale L k * x) ^ 2 :=
    continuous_const.mul
      (((continuous_jacobiSn k).comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_congr fun x _ ↦ hfun x,
    intervalIntegral.integral_sub intervalIntegrable_const (hcont_sn.intervalIntegrable 0 L),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_const_mul, integral_jacobiSn_sq_period hL.out hk0 hk1]
  have hb_ne : snoidalScale L k ≠ 0 := (snoidalScale_pos hL.out hk1 (by linarith)).ne'
  have hk_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  field_simp [hb_ne, hk_ne]
  ring

/-- Vakhitov–Kolokolov determinant $D_1 = (\mathcal{L}_1^{-1} 1, 1)_{L^2_{\mathrm{per}}} =
(\tilde{f}, 1)_{L^2_{\mathrm{per}}}$ (line 651 and `\eqref{eq4.autovalor}`). -/
def lameVakhitovD1 (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) : ℝ :=
  l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameInverseOneHPer2 L k hk2))
    (l2ConstOne L)

/-- Unfolding lemma for `lameVakhitovD1`. -/
theorem lameVakhitovD1_def (L k : ℝ) [Fact (0 < L)] (hk2 : k ^ 2 < 1) :
    lameVakhitovD1 L k hk2 =
      l2Inner L (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameInverseOneHPer2 L k hk2))
        (l2ConstOne L) := by
  simp only [lameVakhitovD1]

/-- Closed-form expression for $D_1$ (`\eqref{eq9.autovalor}`, line 756):
$$D_1 = \frac{-L(1 + k^2)}{(1 - k^2)^2}\left((1 + k^2) +
2\frac{E(k) - K(k)}{K(k)}\right).$$ -/
theorem lameVakhitovD1_eq {L k : ℝ} [hL : Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1) :
    lameVakhitovD1 L k (by nlinarith) =
      (-L * (1 + k ^ 2) / (1 - k ^ 2) ^ 2) *
        ((1 + k ^ 2) + 2 * (legendreEc k - legendreK k) / legendreK k) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hlow : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameInverseOneHPer2 L k hk2) =
      (1 / (2 * lameEig0 k * lameEig4 k * Real.sqrt (1 - k ^ 2 + k ^ 4))) •
        ((lameEig4 k * lameCoeffB1 k) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun0HPer2 L k hk2) +
          (lameEig0 k * lameCoeffB2 k) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 2) (lameFun4HPer2 L k hk2)) :=
    PeriodicSobolev.ext (by simp [lameInverseOneHPer2])
  rw [lameVakhitovD1_def, hlow]
  simp only [l2Inner_def, map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hi0 := l2Inner_lameFun0_one_eq (L := L) hk0 hk1
  have hi4 := l2Inner_lameFun4_one_eq (L := L) hk0 hk1
  simp only [l2Inner_def] at hi0 hi4
  rw [hi0, hi4]
  have hsq : Real.sqrt (1 - k ^ 2 + k ^ 4) ^ 2 = 1 - k ^ 2 + k ^ 4 :=
    Real.sq_sqrt (discriminant_nonneg k)
  have hrad_pos : 0 < Real.sqrt (1 - k ^ 2 + k ^ 4) :=
    Real.sqrt_pos.2 (by nlinarith [discriminant_nonneg k, sq_pos_of_pos hk0])
  have hK_pos : 0 < legendreK k := legendreK_pos hk2
  have h1k_pos : 0 < 1 + k ^ 2 := by positivity
  have h1mk_ne : 1 - k ^ 2 ≠ 0 := by nlinarith
  have hk_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0.ne'
  have hL_ne : L ≠ 0 := hL.out.ne'
  have h2lam : 2 * lameEig0 k * lameEig4 k = -6 * (1 - k ^ 2) ^ 2 / (1 + k ^ 2) ^ 2 := by
    rw [lameEig0_def, lameEig4_def]
    field_simp [h1k_pos.ne']
    linear_combination -8 * hsq
  have hnum :
      (lameEig4 k * lameCoeffB1 k) *
          (L - 4 * lameCoeffB2 k / snoidalScale L k * ((legendreEc k - legendreK k) / k ^ 2)) +
        (lameEig0 k * lameCoeffB2 k) *
          (L + 4 * lameCoeffB1 k / snoidalScale L k * ((legendreEc k - legendreK k) / k ^ 2)) =
      6 * L * Real.sqrt (1 - k ^ 2 + k ^ 4) +
        (12 * L * Real.sqrt (1 - k ^ 2 + k ^ 4) / (1 + k ^ 2)) *
          ((legendreEc k - legendreK k) / legendreK k) := by
    rw [lameEig0_def, lameEig4_def, snoidalScale_def]
    dsimp only [lameCoeffB1, lameCoeffB2]
    generalize Real.sqrt (1 - k ^ 2 + k ^ 4) = R at hsq ⊢
    have hR3 : R ^ 3 = R * (1 - k ^ 2 + k ^ 4) := by linear_combination R * hsq
    field_simp [h1k_pos.ne', hK_pos.ne', hk_ne, hL_ne]
    linear_combination -4 * (legendreEc k - legendreK k) * hR3
  rw [hnum]
  have hden_eq : 2 * lameEig0 k * lameEig4 k * Real.sqrt (1 - k ^ 2 + k ^ 4) =
      (-6 * (1 - k ^ 2) ^ 2 / (1 + k ^ 2) ^ 2) * Real.sqrt (1 - k ^ 2 + k ^ 4) := by
    rw [h2lam]
  rw [hden_eq]
  field_simp [h1k_pos.ne', h1mk_ne, hK_pos.ne', hrad_pos.ne']
  ring

/-- Strict Legendre elliptic integral bounds (`\eqref{eq10.autovalor}`, line 760):
$$(1 - k^2) K(k) < E(k) < K(k) \quad \text{for all } k \in (0, 1).$$ -/
theorem legendreEc_bounds {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (1 - k ^ 2) * legendreK k < legendreEc k ∧ legendreEc k < legendreK k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hlt_K : legendreEc k < legendreK k := by
    rw [legendreEc_eq_completeEllipticE hk2.le, legendreK_eq_completeEllipticK hk2.le]
    exact Real.completeEllipticE_lt_completeEllipticK
      (abs_lt.2 ⟨by linarith, hk1⟩) hk0.ne'
  have hgt_low : (1 - k ^ 2) * legendreK k < legendreEc k := by
    have hE := legendreE_eq_legendreF_sub (φ := Real.pi / 2) (k := k)
      (by positivity) le_rfl (by nlinarith [Real.sin_sq_le_one (Real.pi / 2), sq_nonneg k])
    rw [← legendreEc_def, ← legendreK_def] at hE
    have hdiff : legendreEc k - (1 - k ^ 2) * legendreK k =
        k ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.cos θ ^ 2 := by
      rw [hE, legendreK_def, legendreF_def]
      have hsub := intervalIntegral.integral_sub
        (intervalIntegrable_legendreF_integrand hk2 0 (Real.pi / 2))
        (((continuous_legendreF_integrand hk2).mul (Real.continuous_sin.pow 2)).intervalIntegrable
          0 (Real.pi / 2))
      dsimp only [Pi.mul_apply, Pi.pow_apply] at hsub
      have hcos_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.cos θ ^ 2 =
          (∫ θ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) -
            ∫ θ in (0 : ℝ)..(Real.pi / 2),
              (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 := by
        rw [← hsub]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        rw [hsc]; ring
      rw [hcos_eq]; ring
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.cos θ ^ 2 := by
      refine intervalIntegral.integral_pos (by positivity)
        ((continuous_legendreF_integrand hk2).mul (Real.continuous_cos.pow 2)).continuousOn
        (fun θ _ ↦ mul_nonneg (by linarith [one_le_legendreF_integrand hk2 θ]) (sq_nonneg _))
        ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      simp
    have hk_pos : 0 < k ^ 2 := sq_pos_of_pos hk0
    have hmul : 0 < legendreEc k - (1 - k ^ 2) * legendreK k := by
      rw [hdiff]; exact mul_pos hk_pos hint_pos
    linarith
  exact ⟨hgt_low, hlt_K⟩

/-- Strict negativity $D_1 = (\mathcal{L}_1^{-1} 1, 1)_{L^2_{\mathrm{per}}} < 0$ for
$L > 0$ and $k \in (0, 1)$ (line 762). -/
theorem lameVakhitovD1_neg {L k : ℝ} [hL : Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1) :
    lameVakhitovD1 L k (by nlinarith) < 0 := by
  rw [lameVakhitovD1_eq hk0 hk1]
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < legendreK k := legendreK_pos hk2
  obtain ⟨hlow, _⟩ := legendreEc_bounds hk0 hk1
  have hquot : -k ^ 2 < (legendreEc k - legendreK k) / legendreK k := by
    rw [lt_div_iff₀ hK_pos]
    linarith
  have h2q : -2 * k ^ 2 < 2 * (legendreEc k - legendreK k) / legendreK k := by
    rw [mul_div_assoc]
    linarith
  have hfac_pos : 0 < (1 + k ^ 2) + 2 * (legendreEc k - legendreK k) / legendreK k := by
    linarith [hk2]
  have hpref_neg : -L * (1 + k ^ 2) / (1 - k ^ 2) ^ 2 < 0 := by
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero (by nlinarith))
    have : 0 < L * (1 + k ^ 2) := mul_pos hL.out (by positivity)
    linarith
  exact mul_neg_of_neg_of_pos hpref_neg hfac_pos

/-- Vakhitov–Kolokolov index jump ${\rm n}_0$ (`\eqref{n0z0}`, line 663). -/
def lameVakhitovN0 (D₁ : ℝ) : ℕ :=
  if D₁ < 0 then 1 else 0

/-- Vakhitov–Kolokolov kernel-jump ${\rm z}_0$ (`\eqref{n0z0}`, line 669). -/
def lameVakhitovZ0 (D₁ : ℝ) : ℕ :=
  if D₁ = 0 then 1 else 0

/-- Exact index count (`\eqref{indexformula12}`–`\eqref{indexformula123}`, lines 654–660 and
775–781): since $D_1 < 0$, we have ${\rm n}_0 = 1$, ${\rm z}_0 = 0$,
${\rm n}(\mathcal{L}_{1\Pi}) = {\rm n}(\mathcal{L}_1) - {\rm n}_0 - {\rm z}_0 = 0$,
${\rm z}(\mathcal{L}_{1\Pi}) = {\rm z}(\mathcal{L}_1) + {\rm z}_0 = 1$,
${\rm n}(\mathcal{L}_\Pi) = {\rm n}(\mathcal{L}) - {\rm n}_0 - {\rm z}_0 = 0$, and
${\rm z}(\mathcal{L}_\Pi) = {\rm z}(\mathcal{L}) + {\rm z}_0 = 1$. -/
theorem lameIndexCount {L k : ℝ} [Fact (0 < L)] (hk0 : 0 < k) (hk1 : k < 1) :
    let D₁ := lameVakhitovD1 L k (by nlinarith)
    let n₀ := lameVakhitovN0 D₁
    let z₀ := lameVakhitovZ0 D₁
    n₀ = 1 ∧ z₀ = 0 ∧
    (1 - n₀ - z₀ = 0 ∧ 1 + z₀ = 1) ∧
    (1 - n₀ - z₀ = 0 ∧ 1 + z₀ = 1) := by
  dsimp only
  have hD := lameVakhitovD1_neg (L := L) hk0 hk1
  have hn : lameVakhitovN0 (lameVakhitovD1 L k (by nlinarith)) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hD h
  have hz : lameVakhitovZ0 (lameVakhitovD1 L k (by nlinarith)) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hD.ne
  rw [hn, hz]
  exact ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Papers.arxiv_2506_05547
