module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.LaplaceBridgePDE
public import Papers.arxiv_2504_05850.PropagatorConvolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Darboux Kernel, Pole Regularity, and Subtraction Uniqueness

Formalizes Section 8.2 of `arXiv:2504.05850v2` (`gft2.tex:1123--1336`):

* Log-Laurent expansion terms (`\label{01expansion}`, `\label{inftyexpansion}`, `\label{term}`),
  the regularity threshold `m + m̄ + j > -D`, and Example `\label{expole}` (`\label{eqfgen}`,
  `\label{eqf1}`, `\label{eqf2}`) with local integrability via
  `TauCeti.integrableOn_norm_rpow_ball`.
* The Darboux conjugation `\Box_\lambda = (z - \bar z)^{-\lambda} \Delta_{\lambda-1}
  (z - \bar z)^\lambda`, explicit annihilation of `darbouxOp` $d_\lambda g(z)$ and
  `conjDarbouxOp` $\overline{d_\lambda} h(\bar z)$ (`gft2.tex:1191--1206`), kernel membership
  `((z - s)(\bar z - s))^{-\lambda} \in \ker \Box_\lambda` (`1213`), pole order lower bound
  `\ge 2\lambda` (`invPair_laurent_ker_pole_ge`, `spin_sector_pole_order_ge`), and subtraction
  uniqueness (`invPair_laurent_ker_subtraction_zero`, `1225--1233`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 8.2
(lines 1123--1336).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set Complex Filter Asymptotics
open scoped Topology ContDiff BigOperators RealInnerProductSpace

/-! ### 1. Log-Laurent expansions, pole regularity, and Example `\label{expole}` -/

/-- Elementary single-valued log-Laurent factor at $s \in \mathbb{R}$ (`\label{01expansion}`,
`\label{inftyexpansion}`, `\label{term}`, `gft2.tex:1132--1144`):
$[\log((z - s)(\bar z - s))]^\ell (z - s)^m (\bar z - s)^{\bar m}$. -/
def logLaurentTerm (s : ℝ) (l : ℕ) (m mbar : ℤ) (z : ℂ) : ℂ :=
  (Complex.ofReal (Real.log (Complex.normSq (z - s)))) ^ l *
    (z - s) ^ m * (starRingEnd ℂ z - s) ^ mbar

theorem logLaurentTerm_def (s : ℝ) (l : ℕ) (m mbar : ℤ) (z : ℂ) :
    logLaurentTerm s l m mbar z =
      (Complex.ofReal (Real.log (Complex.normSq (z - s)))) ^ l *
        (z - s) ^ m * (starRingEnd ℂ z - s) ^ mbar := (rfl)

/-- Spin-relaxed pole regularity condition $m + \bar m + j > -D$ at $z = s$
(`gft2.tex:1151`). -/
def HasRegularPoleOrder (D : ℕ) (m mbar : ℤ) (j : ℕ) : Prop :=
  -(D : ℤ) < m + mbar + (j : ℤ)

theorem hasRegularPoleOrder_def (D : ℕ) (m mbar : ℤ) (j : ℕ) :
    HasRegularPoleOrder D m mbar j ↔ -(D : ℤ) < m + mbar + (j : ℤ) := Iff.rfl

/-- Euclidean spin-$k$ singular quotient at $z = 1$ from Example `\label{expole}`
(`\label{eqfgen}`, `gft2.tex:1167`):
$\frac{(\hat z_2^{\alpha_1} - \hat z_1^{\alpha_1})\cdots(\hat z_2^{\alpha_k} - \hat z_1^{\alpha_k})}
{((z - 1)(\bar z - 1))^n}$. -/
def poleSpinQuotient (D : ℕ) (hD : 2 ≤ D) (n k : ℕ) (z : ℂ) (α : Fin k → Fin D) : ℝ :=
  (∏ i : Fin k, (frameZ2 D hD z (α i) - frameZ1 D hD (α i))) /
    (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ n

theorem poleSpinQuotient_def (D : ℕ) (hD : 2 ≤ D) (n k : ℕ) (z : ℂ) (α : Fin k → Fin D) :
    poleSpinQuotient D hD n k z α =
      (∏ i : Fin k, (frameZ2 D hD z (α i) - frameZ1 D hD (α i))) /
        (((z - 1) * (starRingEnd ℂ z - 1)).re) ^ n := (rfl)

/-- Norm bound `|poleSpinQuotient D hD n k z α| ≤ ‖frameZ2 D hD z - frameZ1 D hD‖^(k - 2*n)`
for `z ≠ 1`. -/
theorem abs_poleSpinQuotient_le {D : ℕ} (hD : 2 ≤ D) (n k : ℕ) {z : ℂ} (hz : z ≠ 1)
    (α : Fin k → Fin D) :
    |poleSpinQuotient D hD n k z α| ≤
      ‖frameZ2 D hD z - frameZ1 D hD‖ ^ ((k : ℤ) - 2 * (n : ℤ)) := by
  have hsq : ((z - 1) * (starRingEnd ℂ z - 1)).re = ‖frameZ2 D hD z - frameZ1 D hD‖ ^ 2 := by
    have h := norm_sq_frameZ2_sub_frameZ1 D hD z
    rw [norm_frameZ1, one_pow, div_one] at h
    exact h.symm
  have hne : frameZ2 D hD z - frameZ1 D hD ≠ 0 := by
    intro h0
    have hsq0 : ‖frameZ2 D hD z - frameZ1 D hD‖ ^ 2 = 0 := by simp [h0]
    rw [← hsq] at hsq0
    have hre : (z.re - 1) ^ 2 + z.im ^ 2 = 0 := by
      have hc : ((z - 1) * (starRingEnd ℂ z - 1)).re = (z.re - 1) ^ 2 + z.im ^ 2 := by
        simp; ring
      linarith
    have hzr : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    have hzi : z.im = 0 := by nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    exact hz (Complex.ext hzr hzi)
  have hnr : 0 < ‖frameZ2 D hD z - frameZ1 D hD‖ := norm_pos_iff.mpr hne
  have hnum : |∏ i : Fin k, (frameZ2 D hD z (α i) - frameZ1 D hD (α i))| ≤
      ‖frameZ2 D hD z - frameZ1 D hD‖ ^ k := by
    rw [Finset.abs_prod]
    calc (∏ i : Fin k, |frameZ2 D hD z (α i) - frameZ1 D hD (α i)|)
        ≤ ∏ _i : Fin k, ‖frameZ2 D hD z - frameZ1 D hD‖ := by
          gcongr with i
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (frameZ2 D hD z - frameZ1 D hD) (α i)
      _ = ‖frameZ2 D hD z - frameZ1 D hD‖ ^ k := by rw [Finset.prod_const, Finset.card_fin]
  have hden : |((‖frameZ2 D hD z - frameZ1 D hD‖ ^ 2) ^ n)| =
      (‖frameZ2 D hD z - frameZ1 D hD‖ ^ 2) ^ n := abs_of_nonneg (pow_nonneg (sq_nonneg _) n)
  rw [poleSpinQuotient_def, abs_div, hsq, hden]
  have hdiv : ‖frameZ2 D hD z - frameZ1 D hD‖ ^ k / (‖frameZ2 D hD z - frameZ1 D hD‖ ^ 2) ^ n =
      ‖frameZ2 D hD z - frameZ1 D hD‖ ^ ((k : ℤ) - 2 * (n : ℤ)) := by
    rw [← pow_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hnr.ne', show (k : ℤ) + -((2 * n : ℕ) : ℤ) = (k : ℤ) - 2 * (n : ℤ) by
        push_cast; ring]
  rw [← hdiv]
  exact div_le_div_of_nonneg_right hnum (pow_nonneg (sq_nonneg _) n)

/-- Example `\label{expole}` (`gft2.tex:1164--1179`): in $\mathbb{R}^D$, the Euclidean
spin-$k$ kernel `w ↦ (∏ i, (w (α i) - frameZ1 (α i))) / ‖w - frameZ1‖^(2n)` is locally
integrable on any ball around $\hat z_1$ whenever $2n - k < D$
(`HasRegularPoleOrder D (-n) (-n) k`). Specializes to $D = 4, n = 2, k = 1$ (`\label{eqf1}`) and
$D = 6, n = 4, k = 3$ (`\label{eqf2}`). -/
theorem integrableOn_poleSpinQuotient_ball {D : ℕ} (hD : 2 ≤ D) (n k : ℕ)
    (hreg : HasRegularPoleOrder D (-n) (-n) k) (α : Fin k → Fin D) {R : ℝ} :
    IntegrableOn (fun w : EuclideanSpace ℝ (Fin D) ↦
        (∏ i : Fin k, (w (α i) - frameZ1 D hD (α i))) / ‖w - frameZ1 D hD‖ ^ (2 * n))
      (ball (frameZ1 D hD) R) := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) < (k : ℝ) - 2 * (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    have hi : -(D : ℤ) < (-n : ℤ) + (-n : ℤ) + (k : ℤ) := hreg
    have hr : -(D : ℝ) < ((-n : ℤ) + (-n : ℤ) + (k : ℤ) : ℤ) := by exact_mod_cast hi
    push_cast at hr; linarith
  have hrpow : IntegrableOn (fun w : EuclideanSpace ℝ (Fin D) ↦
      ‖w - frameZ1 D hD‖ ^ ((k : ℝ) - 2 * (n : ℝ))) (ball (frameZ1 D hD) R) := by
    have h0 := (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin D))
      (mu := volume) hs (R := R))
    have hcomp := ((measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin D)))
      (frameZ1 D hD)).integrableOn_comp_preimage (f := fun w ↦ ‖w‖ ^ ((k : ℝ) - 2 * (n : ℝ)))
      (s := ball 0 R) (Homeomorph.subRight (frameZ1 D hD)).measurableEmbedding).mpr h0
    have hpre : (fun w : EuclideanSpace ℝ (Fin D) ↦ w - frameZ1 D hD) ⁻¹' ball 0 R =
        ball (frameZ1 D hD) R := by
      ext w; simp [mem_ball, dist_eq_norm]
    rwa [hpre] at hcomp
  have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin D) ↦
      (∏ i : Fin k, (w (α i) - frameZ1 D hD (α i))) / ‖w - frameZ1 D hD‖ ^ (2 * n))
      (volume.restrict (ball (frameZ1 D hD) R)) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.div (Finset.measurable_prod Finset.univ fun i _ ↦ ?_) ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (α i)).continuous.sub continuous_const).measurable
    · exact ((continuous_id.sub continuous_const).norm.pow _).measurable
  refine hrpow.mono' hmeas (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hw : w = frameZ1 D hD
  · subst hw
    by_cases hk : k = 0
    · subst hk
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hkpos⟩ : Fin k)) (by simp)]
      simp [Real.rpow_nonneg (le_refl 0) _]
  · have hpos : 0 < ‖w - frameZ1 D hD‖ := norm_sub_pos_iff.mpr hw
    have hnum : |∏ i : Fin k, (w (α i) - frameZ1 D hD (α i))| ≤ ‖w - frameZ1 D hD‖ ^ k := by
      rw [Finset.abs_prod]
      calc (∏ i : Fin k, |w (α i) - frameZ1 D hD (α i)|)
          ≤ ∏ _i : Fin k, ‖w - frameZ1 D hD‖ := by
            gcongr with i; simpa [PiLp.sub_apply] using PiLp.norm_apply_le (w - frameZ1 D hD) (α i)
        _ = ‖w - frameZ1 D hD‖ ^ k := by rw [Finset.prod_const, Finset.card_fin]
    rw [abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    calc |∏ i : Fin k, (w (α i) - frameZ1 D hD (α i))| / ‖w - frameZ1 D hD‖ ^ (2 * n)
        ≤ ‖w - frameZ1 D hD‖ ^ k / ‖w - frameZ1 D hD‖ ^ (2 * n) :=
          div_le_div_of_nonneg_right hnum (pow_nonneg (norm_nonneg _) _)
      _ = ‖w - frameZ1 D hD‖ ^ ((k : ℝ) - 2 * (n : ℝ)) := by
          rw [← Real.rpow_natCast ‖w - frameZ1 D hD‖ k,
            ← Real.rpow_natCast ‖w - frameZ1 D hD‖ (2 * n), ← Real.rpow_sub hpos]
          push_cast; ring_nf

theorem hasRegularPoleOrder_eqf1 : HasRegularPoleOrder 4 (-2) (-2) 1 := by
  simp [HasRegularPoleOrder]

theorem hasRegularPoleOrder_eqf2 : HasRegularPoleOrder 6 (-4) (-4) 3 := by
  simp [HasRegularPoleOrder]

/-! ### 2. Darboux kernel `Δ_{λ-1}`, `d_λ`, kernel of `Box_λ`, and subtraction (`1188--1234`) -/

private lemma nonreal_open_dk : IsOpen {w : ℂ | w.im ≠ 0} :=
  isOpen_ne.preimage Complex.continuous_im

private lemma conj_sub_self_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z - starRingEnd ℂ z ≠ 0 := by
  rw [Complex.sub_conj]; simp [hz, Complex.I_ne_zero]

private lemma dz_z_sub_conj (z : ℂ) : dz (fun w ↦ w - starRingEnd ℂ w) z = 1 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ starRingEnd ℂ w) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
  rw [dz_sub h1 h2, dz_id, dz_conj, sub_zero]

private lemma dzBar_z_sub_conj (z : ℂ) : dzBar (fun w ↦ w - starRingEnd ℂ w) z = -1 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ starRingEnd ℂ w) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
  rw [dzBar_sub h1 h2, dzBar_id, dzBar_conj, zero_sub]

private lemma contDiffAt_z_sub_conj (z : ℂ) : ContDiffAt ℝ ⊤ (fun w ↦ w - starRingEnd ℂ w) z :=
  contDiffAt_id.sub conjCLE.contDiff.contDiffAt

private lemma contDiffAt_z_sub_conj_zpow (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    ContDiffAt ℝ ⊤ (fun w ↦ (w - starRingEnd ℂ w) ^ n) z := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (contDiffAt_z_sub_conj z).pow k
  | negSucc k =>
    simpa only [zpow_negSucc] using
      ((contDiffAt_z_sub_conj z).pow (k + 1)).fun_inv
        (pow_ne_zero _ (conj_sub_self_ne_zero hz))

private lemma dz_z_sub_conj_zpow (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    dz (fun w ↦ (w - starRingEnd ℂ w) ^ n) z =
      (n : ℂ) * (z - starRingEnd ℂ z) ^ (n - 1) := by
  have hd : HasDerivAt (fun u : ℂ ↦ u ^ n) ((n : ℂ) * (z - starRingEnd ℂ z) ^ (n - 1))
      (z - starRingEnd ℂ z) :=
    hasDerivAt_zpow n (z - starRingEnd ℂ z) (Or.inl (conj_sub_self_ne_zero hz))
  have hsub : HasFDerivAt (fun w : ℂ ↦ w - starRingEnd ℂ w)
      (ContinuousLinearMap.id ℝ ℂ - (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hasFDerivAt_id z).fun_sub (conjCLE.hasFDerivAt (x := z))
  have hpow0 := (hd.hasFDerivAt.restrictScalars ℝ).comp z hsub
  have hpow : HasFDerivAt (fun w : ℂ ↦ (w - starRingEnd ℂ w) ^ n) _ z := hpow0
  have hc1 : (conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
  have hcI : (conjCLE : ℂ →L[ℝ] ℂ) I = -I := Complex.conj_I
  rw [dz_eq_fderiv, hpow.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    hc1, hcI, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma dzBar_z_sub_conj_zpow (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    dzBar (fun w ↦ (w - starRingEnd ℂ w) ^ n) z =
      -(n : ℂ) * (z - starRingEnd ℂ z) ^ (n - 1) := by
  have hd : HasDerivAt (fun u : ℂ ↦ u ^ n) ((n : ℂ) * (z - starRingEnd ℂ z) ^ (n - 1))
      (z - starRingEnd ℂ z) :=
    hasDerivAt_zpow n (z - starRingEnd ℂ z) (Or.inl (conj_sub_self_ne_zero hz))
  have hsub : HasFDerivAt (fun w : ℂ ↦ w - starRingEnd ℂ w)
      (ContinuousLinearMap.id ℝ ℂ - (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hasFDerivAt_id z).fun_sub (conjCLE.hasFDerivAt (x := z))
  have hpow0 := (hd.hasFDerivAt.restrictScalars ℝ).comp z hsub
  have hpow : HasFDerivAt (fun w : ℂ ↦ (w - starRingEnd ℂ w) ^ n) _ z := hpow0
  have hc1 : (conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
  have hcI : (conjCLE : ℂ →L[ℝ] ℂ) I = -I := Complex.conj_I
  rw [dzBar_eq_fderiv, hpow.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    hc1, hcI, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Darboux operator $\Delta_{\lambda-1} f(z) = \partial_z \partial_{\bar z} f(z) +
\frac{\lambda(\lambda - 1)}{(z - \bar z)^2} f(z)$ (`gft2.tex:1191`). -/
def deltaLambdaOp (lam : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dz (dzBar f) z + lam * (lam - 1) * (z - starRingEnd ℂ z) ^ (-2 : ℤ) * f z

theorem deltaLambdaOp_def (lam : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    deltaLambdaOp lam f z =
      dz (dzBar f) z + lam * (lam - 1) * (z - starRingEnd ℂ z) ^ (-2 : ℤ) * f z := (rfl)

theorem deltaLambdaOp_add {lam : ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    deltaLambdaOp lam (fun w ↦ f w + g w) z = deltaLambdaOp lam f z + deltaLambdaOp lam g z := by
  have hbar : dzBar (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ dzBar f w + dzBar g w := by
    filter_upwards [(hf.eventually (by decide)).and (hg.eventually (by decide))] with w hw
    exact dzBar_add (hw.1.differentiableAt (by norm_num)) (hw.2.differentiableAt (by norm_num))
  rw [deltaLambdaOp_def, deltaLambdaOp_def, deltaLambdaOp_def, dz_congr hbar,
    dz_add ((contDiffAt_dzBar hf (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((contDiffAt_dzBar hg (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  ring

theorem deltaLambdaOp_const_mul (lam c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    deltaLambdaOp lam (fun w ↦ c * f w) z = c * deltaLambdaOp lam f z := by
  have hbar : dzBar (fun w ↦ c * f w) = fun w ↦ c * dzBar f w :=
    funext fun w ↦ dzBar_const_mul c f w
  rw [deltaLambdaOp_def, deltaLambdaOp_def, hbar, dz_const_mul]; ring

/-- Darboux conjugation identity (`gft2.tex:1191`): for every integer $\lambda \in \mathbb{Z}$,
$z \notin \mathbb{R}$, and $C^2$ function $f$,
$\Box_\lambda f(z) = (z - \bar z)^{-\lambda} \Delta_{\lambda - 1}((z - \bar z)^\lambda f(z))$. -/
theorem scalarBox_eq_darboux_conj (lam : ℤ) {f : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hf : ContDiffAt ℝ 2 f z) :
    scalarBox (lam : ℂ) f z = (z - starRingEnd ℂ z) ^ (-lam) *
      deltaLambdaOp (lam : ℂ) (fun w ↦ (w - starRingEnd ℂ w) ^ lam * f w) z := by
  have hne : z - starRingEnd ℂ z ≠ 0 := conj_sub_self_ne_zero hz
  have hbar_ev : dzBar (fun w ↦ (w - starRingEnd ℂ w) ^ lam * f w) =ᶠ[𝓝 z]
      fun w ↦ (w - starRingEnd ℂ w) ^ lam * dzBar f w -
        (lam : ℂ) * ((w - starRingEnd ℂ w) ^ (lam - 1) * f w) := by
    have hf_ev := hf.eventually (by decide)
    filter_upwards [nonreal_open_dk.mem_nhds hz, hf_ev] with w hw hfw
    rw [dzBar_mul ((contDiffAt_z_sub_conj_zpow lam hw).differentiableAt (by norm_num))
      (hfw.differentiableAt (by norm_num)), dzBar_z_sub_conj_zpow lam hw]
    ring
  have hf_d : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hbar_d : DifferentiableAt ℝ (dzBar f) z :=
    (contDiffAt_dzBar hf (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hzpow1_d : DifferentiableAt ℝ (fun w ↦ (w - starRingEnd ℂ w) ^ lam) z :=
    (contDiffAt_z_sub_conj_zpow lam hz).differentiableAt (by norm_num)
  have hzpow2_d : DifferentiableAt ℝ (fun w ↦ (w - starRingEnd ℂ w) ^ (lam - 1)) z :=
    (contDiffAt_z_sub_conj_zpow (lam - 1) hz).differentiableAt (by norm_num)
  have hdz_bar : dz (dzBar (fun w ↦ (w - starRingEnd ℂ w) ^ lam * f w)) z =
      (z - starRingEnd ℂ z) ^ lam * dz (dzBar f) z +
        (lam : ℂ) * (z - starRingEnd ℂ z) ^ (lam - 1) * dzBar f z -
        (lam : ℂ) * ((z - starRingEnd ℂ z) ^ (lam - 1) * dz f z +
          ((lam : ℂ) - 1) * (z - starRingEnd ℂ z) ^ (lam - 2) * f z) := by
    have hsub := dz_sub (hzpow1_d.fun_mul hbar_d) ((hzpow2_d.fun_mul hf_d).const_mul (lam : ℂ))
    rw [dz_congr hbar_ev, hsub, dz_mul hzpow1_d hbar_d, dz_z_sub_conj_zpow lam hz, dz_const_mul,
      dz_mul hzpow2_d hf_d, dz_z_sub_conj_zpow (lam - 1) hz, show lam - 1 - 1 = lam - 2 by ring]
    push_cast; ring
  have hrhs : (z - starRingEnd ℂ z) ^ (-lam) *
      deltaLambdaOp (lam : ℂ) (fun w ↦ (w - starRingEnd ℂ w) ^ lam * f w) z =
      dz (dzBar f) z - (lam : ℂ) * (dz f z - dzBar f z) / (z - starRingEnd ℂ z) := by
    rw [deltaLambdaOp_def, hdz_bar]
    have hp0 : (z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ lam = 1 := by
      rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero]
    have hp1 : (z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ (lam - 1) =
        (z - starRingEnd ℂ z)⁻¹ := by
      rw [← zpow_add₀ hne, show -lam + (lam - 1) = -1 by ring, zpow_neg_one]
    have hp2 : (z - starRingEnd ℂ z) ^ (-lam) *
        ((z - starRingEnd ℂ z) ^ (-2 : ℤ) * ((z - starRingEnd ℂ z) ^ lam * f z)) =
        (z - starRingEnd ℂ z) ^ (-2 : ℤ) * f z := by
      calc (z - starRingEnd ℂ z) ^ (-lam) *
            ((z - starRingEnd ℂ z) ^ (-2 : ℤ) * ((z - starRingEnd ℂ z) ^ lam * f z))
          = ((z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ lam) *
              ((z - starRingEnd ℂ z) ^ (-2 : ℤ) * f z) := by ring
        _ = (z - starRingEnd ℂ z) ^ (-2 : ℤ) * f z := by rw [hp0, one_mul]
    have hp3 : (z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ (lam - 2) =
        (z - starRingEnd ℂ z) ^ (-2 : ℤ) := by
      rw [← zpow_add₀ hne]; congr 1; ring
    calc (z - starRingEnd ℂ z) ^ (-lam) *
          ((z - starRingEnd ℂ z) ^ lam * dz (dzBar f) z +
            (lam : ℂ) * (z - starRingEnd ℂ z) ^ (lam - 1) * dzBar f z -
            (lam : ℂ) * ((z - starRingEnd ℂ z) ^ (lam - 1) * dz f z +
              ((lam : ℂ) - 1) * (z - starRingEnd ℂ z) ^ (lam - 2) * f z) +
            (lam : ℂ) * ((lam : ℂ) - 1) * (z - starRingEnd ℂ z) ^ (-2 : ℤ) *
              ((z - starRingEnd ℂ z) ^ lam * f z))
        = ((z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ lam) * dz (dzBar f) z +
          (lam : ℂ) * ((z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ (lam - 1)) *
            dzBar f z -
          (lam : ℂ) * (((z - starRingEnd ℂ z) ^ (-lam) * (z - starRingEnd ℂ z) ^ (lam - 1)) *
            dz f z + ((lam : ℂ) - 1) * ((z - starRingEnd ℂ z) ^ (-lam) *
              (z - starRingEnd ℂ z) ^ (lam - 2)) * f z) +
          (lam : ℂ) * ((lam : ℂ) - 1) * ((z - starRingEnd ℂ z) ^ (-lam) *
            ((z - starRingEnd ℂ z) ^ (-2 : ℤ) * ((z - starRingEnd ℂ z) ^ lam * f z))) := by ring
      _ = dz (dzBar f) z - (lam : ℂ) * (dz f z - dzBar f z) / (z - starRingEnd ℂ z) := by
          rw [hp0, hp1, hp2, hp3, div_eq_mul_inv]; ring
  rw [hrhs, scalarBox_def, deltaOp_def, pow_zero, pow_zero, one_mul, one_mul, div_eq_mul_inv]
  ring

/-- Explicit coefficient $(-1)^k \frac{(\lambda + k - 1)!}{(\lambda - k - 1)! k!}$ in the Darboux
operator $d_\lambda$ (`gft2.tex:1204`). -/
def darbouxCoeff (lam k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * ((Nat.factorial (lam + k - 1) : ℂ) /
    ((Nat.factorial (lam - k - 1) : ℂ) * (Nat.factorial k : ℂ)))

theorem darbouxCoeff_def (lam k : ℕ) :
    darbouxCoeff lam k = (-1 : ℂ) ^ k * ((Nat.factorial (lam + k - 1) : ℂ) /
      ((Nat.factorial (lam - k - 1) : ℂ) * (Nat.factorial k : ℂ))) := (rfl)

private lemma darbouxCoeff_recurrence {lam k : ℕ} (hk : k + 1 < lam) :
    ((lam : ℂ) * ((lam : ℂ) - 1) - (k : ℂ) * ((k : ℂ) + 1)) * darbouxCoeff lam k +
      ((k : ℂ) + 1) * darbouxCoeff lam (k + 1) = 0 := by
  have ha : lam + k - 1 + 1 = lam + k := by omega
  have hb : lam - k - 1 = (lam - (k + 1) - 1) + 1 := by omega
  have hrec_diff : ((lam : ℂ) * ((lam : ℂ) - 1) - (k : ℂ) * ((k : ℂ) + 1)) =
      ((lam : ℂ) - 1 - (k : ℂ)) * ((lam : ℂ) + (k : ℂ)) := by ring
  have hf1 : (Nat.factorial (lam + (k + 1) - 1) : ℂ) =
      ((lam : ℂ) + (k : ℂ)) * (Nat.factorial (lam + k - 1) : ℂ) := by
    have hidx : lam + (k + 1) - 1 = (lam + k - 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ, Nat.cast_mul]
    have hca : ((lam + k - 1 + 1 : ℕ) : ℂ) = (lam : ℂ) + (k : ℂ) := by
      rw [ha, Nat.cast_add]
    rw [hca]
  have hf2 : (Nat.factorial (lam - k - 1) : ℂ) =
      ((lam : ℂ) - 1 - (k : ℂ)) * (Nat.factorial (lam - (k + 1) - 1) : ℂ) := by
    rw [hb, Nat.factorial_succ, Nat.cast_mul]
    have hsub : ((lam - (k + 1) - 1 + 1 : ℕ) : ℂ) = (lam : ℂ) - 1 - (k : ℂ) := by
      have hsubN : lam - (k + 1) - 1 + 1 = lam - (k + 1) := by omega
      rw [hsubN, Nat.cast_sub (by omega : k + 1 ≤ lam)]
      push_cast; ring
    rw [hsub]
  have hf3 : (Nat.factorial (k + 1) : ℂ) = ((k : ℂ) + 1) * (Nat.factorial k : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hnz0 : (Nat.factorial (lam + k - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz1 : (Nat.factorial (lam - (k + 1) - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz2 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz3 : ((lam : ℂ) - 1 - (k : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hf2
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) hf2
  have hnz4 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [darbouxCoeff_def, darbouxCoeff_def, hrec_diff, hf1, hf2, hf3, pow_succ']
  field_simp [hnz0, hnz1, hnz2, hnz3, hnz4]
  ring

/-- Holomorphic Darboux operator $d_\lambda g(z)$ (`gft2.tex:1204--1205`):
$(z - \bar z)^{-(\lambda - 1)} \sum_{k=0}^{\lambda - 1} (-1)^k \frac{(\lambda + k - 1)!}
{(\lambda - k - 1)! k!} (z - \bar z)^{\lambda - k - 1} \partial_z^{\lambda - k - 1} g(z)$. -/
def darbouxOp (lam : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - starRingEnd ℂ z) ^ (-((lam : ℤ) - 1)) *
    ∑ k ∈ Finset.range lam, darbouxCoeff lam k *
      (z - starRingEnd ℂ z) ^ ((lam - k - 1 : ℕ) : ℤ) *
        iteratedDeriv (lam - k - 1) g z

/-- Anti-holomorphic conjugate Darboux operator $\overline{d_\lambda} h(\bar z)$
(`gft2.tex:1199, 1202`), expressed with anti-holomorphic argument $\bar z$. -/
def conjDarbouxOp (lam : ℕ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (starRingEnd ℂ z - z) ^ (-((lam : ℤ) - 1)) *
    ∑ k ∈ Finset.range lam, darbouxCoeff lam k *
      (starRingEnd ℂ z - z) ^ ((lam - k - 1 : ℕ) : ℤ) *
        iteratedDeriv (lam - k - 1) h (starRingEnd ℂ z)

theorem darbouxOp_eq_sum_zpow (lam : ℕ) (g : ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    darbouxOp lam g z = ∑ k ∈ Finset.range lam, darbouxCoeff lam k *
      (z - starRingEnd ℂ z) ^ (-(k : ℤ)) * iteratedDeriv (lam - k - 1) g z := by
  by_cases hlam : lam = 0
  · subst hlam; simp [darbouxOp]
  have hne : z - starRingEnd ℂ z ≠ 0 := conj_sub_self_ne_zero hz
  rw [darbouxOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < lam := Finset.mem_range.mp hk
  have hexp : -((lam : ℤ) - 1) + ((lam - k - 1 : ℕ) : ℤ) = -(k : ℤ) := by
    have : lam - k - 1 ≤ lam - 1 := by omega
    omega
  calc (z - starRingEnd ℂ z) ^ (-((lam : ℤ) - 1)) *
        (darbouxCoeff lam k * (z - starRingEnd ℂ z) ^ ((lam - k - 1 : ℕ) : ℤ) *
          iteratedDeriv (lam - k - 1) g z)
      = darbouxCoeff lam k * ((z - starRingEnd ℂ z) ^ (-((lam : ℤ) - 1)) *
          (z - starRingEnd ℂ z) ^ ((lam - k - 1 : ℕ) : ℤ)) *
          iteratedDeriv (lam - k - 1) g z := by ring
    _ = darbouxCoeff lam k * (z - starRingEnd ℂ z) ^ (-(k : ℤ)) *
          iteratedDeriv (lam - k - 1) g z := by rw [← zpow_add₀ hne, hexp]

theorem conjDarbouxOp_eq_darbouxOp (lam : ℕ) (h : ℂ → ℂ) (z : ℂ) :
    conjDarbouxOp lam h z =
      darbouxOp lam (fun w ↦ h w) (starRingEnd ℂ z) := by
  simp [conjDarbouxOp, darbouxOp]

private lemma dz_of_hol_dk {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    dz g z = deriv g z := by
  rw [dz_eq_fderiv, hg.fderiv_restrictScalars ℝ]
  have h1 : (fderiv ℂ g z).restrictScalars ℝ 1 = deriv g z := fderiv_apply_one_eq_deriv
  have hI : (fderiv ℂ g z).restrictScalars ℝ I = I * deriv g z := by
    change fderiv ℂ g z I = I * deriv g z; rw [fderiv_eq_smul_deriv, smul_eq_mul]
  rw [h1, hI]; linear_combination (2 : ℂ)⁻¹ * deriv g z * (-I_mul_I)

private lemma dzBar_of_hol_dk {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    dzBar g z = 0 := by
  rw [dzBar_def, hg.conjWirtingerDeriv_eq_zero, zero_apply]

private lemma dz_of_conj_hol_dk {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h (starRingEnd ℂ z)) :
    dz (fun w ↦ h (starRingEnd ℂ w)) z = 0 := by
  have hcomp : HasFDerivAt (fun w ↦ h (starRingEnd ℂ w))
      (((fderiv ℂ h (starRingEnd ℂ z)).restrictScalars ℝ).comp (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hh.hasFDerivAt.restrictScalars ℝ).comp z (conjCLE.hasFDerivAt (x := z))
  rw [dz_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have h1 : fderiv ℂ h (starRingEnd ℂ z) ((conjCLE : ℂ →L[ℝ] ℂ) (1 : ℂ)) =
      deriv h (starRingEnd ℂ z) := by
    change fderiv ℂ h (starRingEnd ℂ z) (starRingEnd ℂ 1) = _
    rw [map_one, fderiv_apply_one_eq_deriv]
  have hI : fderiv ℂ h (starRingEnd ℂ z) ((conjCLE : ℂ →L[ℝ] ℂ) I) =
      (-I) * deriv h (starRingEnd ℂ z) := by
    change fderiv ℂ h (starRingEnd ℂ z) (starRingEnd ℂ I) = _
    rw [Complex.conj_I, fderiv_eq_smul_deriv, smul_eq_mul]
  rw [h1, hI]; linear_combination (2 : ℂ)⁻¹ * deriv h (starRingEnd ℂ z) * I_mul_I

private lemma dzBar_of_conj_hol_dk {h : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h (starRingEnd ℂ z)) :
    dzBar (fun w ↦ h (starRingEnd ℂ w)) z = deriv h (starRingEnd ℂ z) := by
  have hcomp : HasFDerivAt (fun w ↦ h (starRingEnd ℂ w))
      (((fderiv ℂ h (starRingEnd ℂ z)).restrictScalars ℝ).comp (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (hh.hasFDerivAt.restrictScalars ℝ).comp z (conjCLE.hasFDerivAt (x := z))
  rw [dzBar_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have h1 : fderiv ℂ h (starRingEnd ℂ z) ((conjCLE : ℂ →L[ℝ] ℂ) (1 : ℂ)) =
      deriv h (starRingEnd ℂ z) := by
    change fderiv ℂ h (starRingEnd ℂ z) (starRingEnd ℂ 1) = _
    rw [map_one, fderiv_apply_one_eq_deriv]
  have hI : fderiv ℂ h (starRingEnd ℂ z) ((conjCLE : ℂ →L[ℝ] ℂ) I) =
      (-I) * deriv h (starRingEnd ℂ z) := by
    change fderiv ℂ h (starRingEnd ℂ z) (starRingEnd ℂ I) = _
    rw [Complex.conj_I, fderiv_eq_smul_deriv, smul_eq_mul]
  rw [h1, hI]; linear_combination (2 : ℂ)⁻¹ * deriv h (starRingEnd ℂ z) * (-I_mul_I)

private lemma deriv_iteratedDeriv_hol {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (m : ℕ) :
    ContDiffOn ℂ ⊤ (iteratedDeriv m g) U := by
  induction m with
  | zero =>
    simpa [iteratedDeriv_zero] using (hg.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn
  | succ m ih =>
    have hcd : ContDiffOn ℂ ⊤ (fun z ↦ deriv (iteratedDeriv m g) z) U := by
      intro z hz
      have hzcd : ContDiffAt ℂ ⊤ (iteratedDeriv m g) z := ih.contDiffAt (hU.mem_nhds hz)
      have hfd : ContDiffAt ℂ ⊤ (fun w ↦ fderiv ℂ (iteratedDeriv m g) w 1) z :=
        (hzcd.fderiv_right (by simp)).clm_apply contDiffAt_const
      exact (hfd.congr_of_eventuallyEq
        (.of_forall fun w ↦ fderiv_apply_one_eq_deriv.symm)).contDiffWithinAt
    simpa [iteratedDeriv_succ] using hcd

private lemma dz_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dz (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, dz (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    have hsum : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ t, f i w) z := by
      have ht := DifferentiableAt.fun_sum (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      exact ht
    rw [heq, dz_add (hf a (Finset.mem_insert_self a t)) hsum,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma dzBar_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dzBar (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, dzBar (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    have hsum : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ t, f i w) z := by
      have ht := DifferentiableAt.fun_sum (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      exact ht
    rw [heq, dzBar_add (hf a (Finset.mem_insert_self a t)) hsum,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- $\Delta_{\lambda-1}$ annihilates the holomorphic Darboux image $d_\lambda g(z)$
(`gft2.tex:1196--1206`). -/
theorem deltaLambdaOp_darbouxOp {lam : ℕ} (hlam : 1 ≤ lam) {U : Set ℂ} (hU : IsOpen U)
    (hU_im : U ⊆ {w : ℂ | w.im ≠ 0}) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    {z : ℂ} (hz : z ∈ U) :
    deltaLambdaOp (lam : ℂ) (darbouxOp lam g) z = 0 := by
  have hz_im : z.im ≠ 0 := hU_im hz
  have hd_hol : ∀ (m : ℕ) {w : ℂ}, w ∈ U → DifferentiableAt ℂ (iteratedDeriv m g) w :=
    fun m _ hw ↦ ((deriv_iteratedDeriv_hol hU hg m).contDiffAt (hU.mem_nhds hw)).differentiableAt
      (by simp)
  have hbar_ev : dzBar (darbouxOp lam g) =ᶠ[𝓝 z] fun w ↦
      ∑ k ∈ Finset.range lam, darbouxCoeff lam k * (k : ℂ) *
        (w - starRingEnd ℂ w) ^ (-(k : ℤ) - 1) * iteratedDeriv (lam - k - 1) g w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hw_im : w.im ≠ 0 := hU_im hw
    have hev_w : darbouxOp lam g =ᶠ[𝓝 w] fun u ↦ ∑ k ∈ Finset.range lam,
        darbouxCoeff lam k * (u - starRingEnd ℂ u) ^ (-(k : ℤ)) *
          iteratedDeriv (lam - k - 1) g u := by
      filter_upwards [hU.mem_nhds hw] with u hu
      exact darbouxOp_eq_sum_zpow lam g (hU_im hu)
    have hsum_bar := dzBar_finset_sum (Finset.range lam)
      (f := fun k u ↦ darbouxCoeff lam k * (u - starRingEnd ℂ u) ^ (-(k : ℤ)) *
        iteratedDeriv (lam - k - 1) g u) (z := w) (fun k _ ↦
        (((contDiffAt_z_sub_conj_zpow (-(k : ℤ)) hw_im).differentiableAt (by norm_num)).const_mul
          _).mul ((hd_hol _ hw).restrictScalars ℝ))
    rw [dzBar_congr hev_w, hsum_bar]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul_k : (fun u ↦ darbouxCoeff lam k * (u - starRingEnd ℂ u) ^ (-(k : ℤ)) *
          iteratedDeriv (lam - k - 1) g u) =
        fun u ↦ darbouxCoeff lam k * ((u - starRingEnd ℂ u) ^ (-(k : ℤ)) *
          iteratedDeriv (lam - k - 1) g u) := by
      ext u; ring
    rw [hmul_k, dzBar_const_mul, dzBar_mul ((contDiffAt_z_sub_conj_zpow (-(k : ℤ))
        hw_im).differentiableAt (by norm_num)) ((hd_hol _ hw).restrictScalars ℝ),
      dzBar_of_hol_dk (hd_hol _ hw), dzBar_z_sub_conj_zpow (-(k : ℤ)) hw_im]
    simp; ring
  have hdz_bar : dz (dzBar (darbouxOp lam g)) z =
      ∑ k ∈ Finset.range lam, darbouxCoeff lam k * (-(k : ℂ) * ((k : ℂ) + 1) *
        (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) * iteratedDeriv (lam - k - 1) g z +
        (k : ℂ) * (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 1) *
          iteratedDeriv (lam - k - 1 + 1) g z) := by
    have hsum_z := dz_finset_sum (Finset.range lam)
      (f := fun k w ↦ darbouxCoeff lam k * (k : ℂ) *
        (w - starRingEnd ℂ w) ^ (-(k : ℤ) - 1) * iteratedDeriv (lam - k - 1) g w) (z := z)
      (fun k _ ↦ (((contDiffAt_z_sub_conj_zpow (-(k : ℤ) - 1) hz_im).differentiableAt
          (by norm_num)).const_mul _).mul ((hd_hol _ hz).restrictScalars ℝ))
    rw [dz_congr hbar_ev, hsum_z]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul_assoc : (fun w ↦ darbouxCoeff lam k * (k : ℂ) *
          (w - starRingEnd ℂ w) ^ (-(k : ℤ) - 1) * iteratedDeriv (lam - k - 1) g w) =
        fun w ↦ (darbouxCoeff lam k * (k : ℂ)) *
          ((w - starRingEnd ℂ w) ^ (-(k : ℤ) - 1) * iteratedDeriv (lam - k - 1) g w) := by
      ext w; ring
    rw [hmul_assoc, dz_const_mul, dz_mul
        ((contDiffAt_z_sub_conj_zpow (-(k : ℤ) - 1) hz_im).differentiableAt (by norm_num))
        ((hd_hol _ hz).restrictScalars ℝ),
      dz_of_hol_dk (hd_hol _ hz), dz_z_sub_conj_zpow (-(k : ℤ) - 1) hz_im, iteratedDeriv_succ,
      show (-(k : ℤ) - 1 - 1) = (-(k : ℤ) - 2) by ring]
    push_cast; ring
  have hne : z - starRingEnd ℂ z ≠ 0 := conj_sub_self_ne_zero hz_im
  have hterm_pot : (lam : ℂ) * ((lam : ℂ) - 1) * (z - starRingEnd ℂ z) ^ (-2 : ℤ) *
      darbouxOp lam g z =
      ∑ k ∈ Finset.range lam, darbouxCoeff lam k * (lam : ℂ) * ((lam : ℂ) - 1) *
        (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) * iteratedDeriv (lam - k - 1) g z := by
    rw [darbouxOp_eq_sum_zpow lam g hz_im, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : (z - starRingEnd ℂ z) ^ (-2 : ℤ) * (z - starRingEnd ℂ z) ^ (-(k : ℤ)) =
        (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) := by
      rw [← zpow_add₀ hne]; congr 1; ring
    calc (lam : ℂ) * ((lam : ℂ) - 1) * (z - starRingEnd ℂ z) ^ (-2 : ℤ) *
          (darbouxCoeff lam k * (z - starRingEnd ℂ z) ^ (-(k : ℤ)) *
            iteratedDeriv (lam - k - 1) g z)
        = darbouxCoeff lam k * (lam : ℂ) * ((lam : ℂ) - 1) *
            ((z - starRingEnd ℂ z) ^ (-2 : ℤ) * (z - starRingEnd ℂ z) ^ (-(k : ℤ))) *
            iteratedDeriv (lam - k - 1) g z := by ring
      _ = _ := by rw [hexp]
  rw [deltaLambdaOp_def, hdz_bar, hterm_pot]
  let A : ℕ → ℂ := fun k ↦
    ((lam : ℂ) * ((lam : ℂ) - 1) - (k : ℂ) * ((k : ℂ) + 1)) * darbouxCoeff lam k *
      (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) * iteratedDeriv (lam - k - 1) g z
  let B : ℕ → ℂ := fun k ↦
    darbouxCoeff lam k * (k : ℂ) * (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 1) *
      iteratedDeriv (lam - k) g z
  have hsum_eq :
      (∑ k ∈ Finset.range lam, darbouxCoeff lam k * (-(k : ℂ) * ((k : ℂ) + 1) *
        (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) * iteratedDeriv (lam - k - 1) g z +
        (k : ℂ) * (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 1) *
          iteratedDeriv (lam - k - 1 + 1) g z)) +
      (∑ k ∈ Finset.range lam, darbouxCoeff lam k * (lam : ℂ) * ((lam : ℂ) - 1) *
        (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) * iteratedDeriv (lam - k - 1) g z) =
      (∑ k ∈ Finset.range lam, A k) + (∑ k ∈ Finset.range lam, B k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < lam := Finset.mem_range.mp hk
    have hsub : lam - k - 1 + 1 = lam - k := by omega
    simp only [A, B, hsub]; ring
  rw [hsum_eq]
  have hB0 : B 0 = 0 := by simp [B]
  have hAlast : A (lam - 1) = 0 := by
    have hl : ((lam - 1 : ℕ) : ℂ) = (lam : ℂ) - 1 := by
      rw [Nat.cast_sub hlam, Nat.cast_one]
    simp only [A, hl]; ring
  have hshift : ∑ k ∈ Finset.range lam, B k = ∑ k ∈ Finset.range (lam - 1), B (k + 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : lam ≠ 0) with ⟨m, rfl⟩
    rw [Finset.sum_range_succ', hB0, add_zero]; rfl
  have hAshift : ∑ k ∈ Finset.range lam, A k = ∑ k ∈ Finset.range (lam - 1), A k := by
    have hs : lam = (lam - 1) + 1 := by omega
    conv_lhs => rw [hs, Finset.sum_range_succ]
    rw [hAlast, add_zero]
  rw [hAshift, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k + 1 < lam := by have := Finset.mem_range.mp hk; omega
  have hsub : lam - (k + 1) = lam - k - 1 := by omega
  have hexp : -(k + 1 : ℤ) - 1 = -(k : ℤ) - 2 := by ring
  have hc := darbouxCoeff_recurrence hk'
  simp only [A, B, hsub, Nat.cast_add, Nat.cast_one, hexp]
  linear_combination (z - starRingEnd ℂ z) ^ (-(k : ℤ) - 2) * iteratedDeriv (lam - k - 1) g z * hc

private lemma isOpen_conj_image {U : Set ℂ} (hU : IsOpen U) : IsOpen (starRingEnd ℂ '' U) := by
  have himg : starRingEnd ℂ '' U = starRingEnd ℂ ⁻¹' U := by
    ext w
    exact ⟨fun ⟨u, hu, h⟩ ↦ by subst h; simpa using hu,
      fun hw ↦ ⟨starRingEnd ℂ w, hw, by simp⟩⟩
  rw [himg]; exact hU.preimage Complex.continuous_conj

private lemma contDiffAt_darbouxOp (lam : ℕ) {V : Set ℂ} (hV : IsOpen V)
    (hV_im : V ⊆ {w : ℂ | w.im ≠ 0}) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    {w : ℂ} (hw : w ∈ V) : ContDiffAt ℝ 2 (darbouxOp lam f) w := by
  have hev_w : darbouxOp lam f =ᶠ[𝓝 w] fun u ↦ ∑ k ∈ Finset.range lam,
      darbouxCoeff lam k * (u - starRingEnd ℂ u) ^ (-(k : ℤ)) *
        iteratedDeriv (lam - k - 1) f u := by
    filter_upwards [hV.mem_nhds hw] with u hu
    exact darbouxOp_eq_sum_zpow lam f (hV_im hu)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_w
  refine ContDiffAt.sum fun k _ ↦ ?_
  have hp : ContDiffAt ℝ 2 (fun u ↦ (u - starRingEnd ℂ u) ^ (-(k : ℤ))) w :=
    (contDiffAt_z_sub_conj_zpow (-(k : ℤ)) (hV_im hw)).of_le (m := 2) (n := ⊤) (by simp)
  have hf' : ContDiffAt ℝ 2 (iteratedDeriv (lam - k - 1) f) w :=
    ((deriv_iteratedDeriv_hol hV hf _).contDiffAt (hV.mem_nhds hw) |>.restrict_scalars ℝ).of_le
      (m := 2) (n := ⊤) (by simp)
  exact (contDiffAt_const.mul hp).mul hf'

/-- $\Delta_{\lambda-1}$ also annihilates the anti-holomorphic Darboux image
$\overline{d_\lambda} h(\bar z)$ (`gft2.tex:1196--1206`). -/
theorem deltaLambdaOp_conjDarbouxOp {lam : ℕ} (hlam : 1 ≤ lam) {U : Set ℂ} (hU : IsOpen U)
    (hU_im : U ⊆ {w : ℂ | w.im ≠ 0}) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (starRingEnd ℂ '' U)) {z : ℂ} (hz : z ∈ U) :
    deltaLambdaOp (lam : ℂ) (conjDarbouxOp lam h) z = 0 := by
  have hUbar : IsOpen (starRingEnd ℂ '' U) := isOpen_conj_image hU
  have hUbar_im : starRingEnd ℂ '' U ⊆ {w : ℂ | w.im ≠ 0} := by
    rintro w ⟨u, hu, rfl⟩
    simp only [Set.mem_ofPred_eq, Complex.conj_im, neg_ne_zero]
    exact hU_im hu
  have hzero := deltaLambdaOp_darbouxOp hlam hUbar hUbar_im hh (Set.mem_image_of_mem _ hz)
  have hcd : ContDiffAt ℝ 2 (darbouxOp lam h) (starRingEnd ℂ z) :=
    contDiffAt_darbouxOp lam hUbar hUbar_im hh (Set.mem_image_of_mem _ hz)
  have hc1 : (conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
  have hcI : (conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := Complex.conj_I
  have hcongr_dz : dz (dzBar (conjDarbouxOp lam h)) z =
      dzBar (dz (darbouxOp lam h)) (starRingEnd ℂ z) := by
    have hev : conjDarbouxOp lam h = fun w ↦ darbouxOp lam h (starRingEnd ℂ w) :=
      funext (conjDarbouxOp_eq_darbouxOp lam h)
    have hdzb : dzBar (conjDarbouxOp lam h) =ᶠ[𝓝 z]
        fun w ↦ dz (darbouxOp lam h) (starRingEnd ℂ w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hcd_w := contDiffAt_darbouxOp lam hUbar hUbar_im hh (Set.mem_image_of_mem _ hw)
      have hdw : DifferentiableAt ℝ (darbouxOp lam h) (starRingEnd ℂ w) :=
        hcd_w.differentiableAt (by norm_num)
      rw [hev]
      have hfd : fderiv ℝ (fun u ↦ darbouxOp lam h (starRingEnd ℂ u)) w =
          (fderiv ℝ (darbouxOp lam h) (starRingEnd ℂ w)).comp (conjCLE : ℂ →L[ℝ] ℂ) :=
        (hdw.hasFDerivAt.comp w (conjCLE.hasFDerivAt (x := w))).fderiv
      rw [dzBar_eq_fderiv, dz_eq_fderiv, hfd]
      simp only [ContinuousLinearMap.comp_apply, hc1, hcI, map_neg]
      ring
    rw [dz_congr hdzb]
    have hdz_d : DifferentiableAt ℝ (dz (darbouxOp lam h)) (starRingEnd ℂ z) :=
      (contDiffAt_dz hcd (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd : fderiv ℝ (fun w ↦ dz (darbouxOp lam h) (starRingEnd ℂ w)) z =
        (fderiv ℝ (dz (darbouxOp lam h)) (starRingEnd ℂ z)).comp (conjCLE : ℂ →L[ℝ] ℂ) :=
      (hdz_d.hasFDerivAt.comp z (conjCLE.hasFDerivAt (x := z))).fderiv
    rw [dz_eq_fderiv, dzBar_eq_fderiv, hfd]
    simp only [ContinuousLinearMap.comp_apply, hc1, hcI, map_neg]
    ring
  have hcomm : dzBar (dz (darbouxOp lam h)) (starRingEnd ℂ z) =
      dz (dzBar (darbouxOp lam h)) (starRingEnd ℂ z) :=
    (dz_dzBar_comm hcd).symm
  rw [deltaLambdaOp_def, hcongr_dz, hcomm]
  rw [deltaLambdaOp_def] at hzero
  have hsq : (z - starRingEnd ℂ z) ^ (-2 : ℤ) = (starRingEnd ℂ z - z) ^ (-2 : ℤ) := by
    have hsub : z - starRingEnd ℂ z = (-1 : ℂ) * (starRingEnd ℂ z - z) := by ring
    rw [hsub, mul_zpow]
    have hm1 : (-1 : ℂ) ^ (-2 : ℤ) = 1 := by norm_num
    rw [hm1, one_mul]
  have hcon : starRingEnd ℂ z - starRingEnd ℂ (starRingEnd ℂ z) = starRingEnd ℂ z - z := by
    simp
  rw [hcon] at hzero
  rw [conjDarbouxOp_eq_darbouxOp, hsq]
  exact hzero

/-- General kernel theorem for $\Box_\lambda$ in integer dimensions $\lambda \ge 1$
(`gft2.tex:1199`): $(z - \bar z)^{-\lambda} (d_\lambda g(z) + \overline{d_\lambda} h(\bar z))
\in \ker \Box_\lambda$. -/
theorem scalarBox_ker_darboux {lam : ℕ} (hlam : 1 ≤ lam) {U : Set ℂ} (hU : IsOpen U)
    (hU_im : U ⊆ {w : ℂ | w.im ≠ 0}) {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hh : DifferentiableOn ℂ h (starRingEnd ℂ '' U)) {z : ℂ} (hz : z ∈ U) :
    scalarBox (lam : ℂ) (fun w ↦ (w - starRingEnd ℂ w) ^ (-(lam : ℤ)) *
        (darbouxOp lam g w + conjDarbouxOp lam h w)) z = 0 := by
  have hz_im : z.im ≠ 0 := hU_im hz
  have hUbar : IsOpen (starRingEnd ℂ '' U) := isOpen_conj_image hU
  have hUbar_im : starRingEnd ℂ '' U ⊆ {w : ℂ | w.im ≠ 0} := by
    rintro w ⟨u, hu, rfl⟩
    simp only [Set.mem_ofPred_eq, Complex.conj_im, neg_ne_zero]
    exact hU_im hu
  have hcd_g : ContDiffAt ℝ 2 (darbouxOp lam g) z := contDiffAt_darbouxOp lam hU hU_im hg hz
  have hcd_h : ContDiffAt ℝ 2 (conjDarbouxOp lam h) z := by
    have hev : conjDarbouxOp lam h = fun w ↦ darbouxOp lam h (starRingEnd ℂ w) :=
      funext (conjDarbouxOp_eq_darbouxOp lam h)
    rw [hev]
    exact (contDiffAt_darbouxOp lam hUbar hUbar_im hh (Set.mem_image_of_mem _ hz)).comp z
      (conjCLE.contDiff (n := 2)).contDiffAt
  have hcd_sum : ContDiffAt ℝ 2 (fun w ↦ (w - starRingEnd ℂ w) ^ (-(lam : ℤ)) *
      (darbouxOp lam g w + conjDarbouxOp lam h w)) z :=
    ((contDiffAt_z_sub_conj_zpow (-(lam : ℤ)) hz_im).of_le (m := 2) (n := ⊤) (by simp)).mul
      (hcd_g.add hcd_h)
  have hbox_conj := scalarBox_eq_darboux_conj (lam : ℤ) hz_im hcd_sum
  have hcast : ((lam : ℤ) : ℂ) = (lam : ℂ) := by norm_cast
  rw [hcast] at hbox_conj
  rw [hbox_conj]
  have hev_prod : (fun w ↦ (w - starRingEnd ℂ w) ^ (lam : ℤ) *
        ((w - starRingEnd ℂ w) ^ (-(lam : ℤ)) *
          (darbouxOp lam g w + conjDarbouxOp lam h w))) =ᶠ[𝓝 z]
      fun w ↦ darbouxOp lam g w + conjDarbouxOp lam h w := by
    filter_upwards [nonreal_open_dk.mem_nhds hz_im] with w hw
    have hne : w - starRingEnd ℂ w ≠ 0 := conj_sub_self_ne_zero hw
    rw [← mul_assoc, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]
  have hdz_eq : deltaLambdaOp (lam : ℂ) (fun w ↦ (w - starRingEnd ℂ w) ^ (lam : ℤ) *
        ((w - starRingEnd ℂ w) ^ (-(lam : ℤ)) *
          (darbouxOp lam g w + conjDarbouxOp lam h w))) z =
      deltaLambdaOp (lam : ℂ) (fun w ↦ darbouxOp lam g w + conjDarbouxOp lam h w) z := by
    have hbar_ev : dzBar (fun w ↦ (w - starRingEnd ℂ w) ^ (lam : ℤ) *
          ((w - starRingEnd ℂ w) ^ (-(lam : ℤ)) *
            (darbouxOp lam g w + conjDarbouxOp lam h w))) =ᶠ[𝓝 z]
        dzBar (fun w ↦ darbouxOp lam g w + conjDarbouxOp lam h w) := by
      filter_upwards [hev_prod.eventually_nhds] with w hw using dzBar_congr hw
    rw [deltaLambdaOp_def, deltaLambdaOp_def, dz_congr hbar_ev, hev_prod.eq_of_nhds]
  rw [hdz_eq, deltaLambdaOp_add hcd_g hcd_h,
    deltaLambdaOp_darbouxOp hlam hU hU_im hg hz,
    deltaLambdaOp_conjDarbouxOp hlam hU hU_im hh hz, add_zero, mul_zero]

/-- Smallest rational kernel member (`gft2.tex:1213`): for all $s \in \mathbb{R}$,
$((z - s)(\bar z - s))^{-\lambda} \in \ker \Box_\lambda$. -/
theorem invPair_neg_lambda_mem_ker (lam : ℤ) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    scalarBox (lam : ℂ) (fun w ↦ ((w - s) * (starRingEnd ℂ w - s)) ^ (-lam)) z = 0 := by
  have h := scalarBox_invPair_zpow (lam : ℂ) (s := s) (-lam) hz
  simp only [Int.cast_neg, neg_add_cancel, mul_zero, zero_mul] at h
  exact h

private lemma laurent_invPair_eq_zero_of_all_nonreal (s : ℝ) (N : ℕ) (r : ℕ → ℂ)
    (h : ∀ z : ℂ, z.im ≠ 0 →
      ∑ n ∈ Finset.Icc 1 N, r n * ((z - s) * (starRingEnd ℂ z - s)) ^ (-(n : ℤ) - 1) = 0) :
    ∀ n ∈ Finset.Icc 1 N, r n = 0 := by
  let P : Polynomial ℂ :=
    ∑ n ∈ Finset.Icc 1 N, Polynomial.C (r n) * Polynomial.X ^ (N - n)
  have hroot : ∀ k : ℕ, 1 ≤ k → P.IsRoot ((k : ℕ) : ℂ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let t : ℝ := Real.sqrt (k : ℝ)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hk_pos
    let z : ℂ := (s : ℂ) + Complex.I * (t : ℂ)
    have hz_im : z.im ≠ 0 := by simp [z, ht_pos.ne']
    have hprod : (z - (s : ℂ)) * (starRingEnd ℂ z - (s : ℂ)) = ((k : ℕ) : ℂ) := by
      have h1 : z - (s : ℂ) = Complex.I * (t : ℂ) := by simp [z]
      have h2 : starRingEnd ℂ z - (s : ℂ) = -Complex.I * (t : ℂ) := by simp [z]
      rw [h1, h2]
      calc Complex.I * (t : ℂ) * (-Complex.I * (t : ℂ))
          = (-(Complex.I * Complex.I)) * ((t * t : ℝ) : ℂ) := by push_cast; ring
        _ = ((k : ℕ) : ℂ) := by
            rw [Complex.I_mul_I, Real.mul_self_sqrt hk_pos.le]; simp
    have hk_ne : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz_sum := h z hz_im
    rw [hprod] at hz_sum
    have hmul := congrArg (fun w : ℂ ↦ ((k : ℕ) : ℂ) ^ (N + 1) * w) hz_sum
    simp only [mul_zero, Finset.mul_sum] at hmul
    rw [Polynomial.IsRoot.def]
    change Polynomial.evalRingHom ((k : ℕ) : ℂ)
        (∑ n ∈ Finset.Icc 1 N, Polynomial.C (r n) * Polynomial.X ^ (N - n)) = 0
    rw [map_sum, ← hmul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hexp : ((k : ℕ) : ℂ) ^ (N + 1) * (((k : ℕ) : ℂ) ^ (-(n : ℤ) - 1)) =
        ((k : ℕ) : ℂ) ^ (N - n) := by
      rw [← zpow_natCast ((k : ℕ) : ℂ) (N + 1), ← zpow_natCast ((k : ℕ) : ℂ) (N - n),
        ← zpow_add₀ hk_ne]
      congr 1; omega
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    calc r n * ((k : ℕ) : ℂ) ^ (N - n)
        = r n * (((k : ℕ) : ℂ) ^ (N + 1) * (((k : ℕ) : ℂ) ^ (-(n : ℤ) - 1))) := by rw [hexp]
      _ = ((k : ℕ) : ℂ) ^ (N + 1) * (r n * ((k : ℕ) : ℂ) ^ (-(n : ℤ) - 1)) := by ring
  have hP0 : P = 0 := by
    by_contra hne
    have hcard : {x : ℂ | P.IsRoot x}.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ)) ?_ ?_
      · intro a b hab; have := Nat.cast_injective hab; omega
      · intro m; exact hroot (m + 1) (by omega)
    exact hcard (Polynomial.finite_setOfPred_isRoot hne)
  intro n hn
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Polynomial.lcoeff ℂ (N - n) Q) hP0
  rw [map_zero] at hcoeff
  change Polynomial.lcoeff ℂ (N - n)
      (∑ m ∈ Finset.Icc 1 N, Polynomial.C (r m) * Polynomial.X ^ (N - m)) = 0 at hcoeff
  rw [map_sum] at hcoeff
  rw [Finset.sum_eq_single n] at hcoeff
  · simpa using hcoeff
  · intro m hm hmn
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hne_exp : N - m ≠ N - n := by omega
    simp [hne_exp.symm]
  · intro hnot; exact False.elim (hnot hn)

/-- Pole order lower bound and subtraction uniqueness for invariant Laurent polynomials
(`gft2.tex:1211--1233`): on any finite Laurent combination $K(z) = \sum_{n=1}^{N} c_n
((z - s)(\bar z - s))^{-n}$ with $K \in \ker \Box_\lambda$ for integer $\lambda \ge 1$,
the only possible nonzero coefficient is at $n = \lambda$ (pole order $2\lambda$); in particular,
if every term of pole order $\ge 2\lambda$ is subtracted ($n \ge \lambda$ omitted), then
$K \equiv 0$. -/
theorem invPair_laurent_ker_pole_ge (lam : ℕ) (s : ℝ) (N : ℕ)
    (c : ℕ → ℂ)
    (hker : ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam : ℂ) (fun w ↦ ∑ n ∈ Finset.Icc 1 N,
        c n * ((w - s) * (starRingEnd ℂ w - s)) ^ (-(n : ℤ))) z = 0) :
    ∀ n ∈ Finset.Icc 1 N, n ≠ lam → c n = 0 := by
  have hsum_box : ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam : ℂ) (fun w ↦ ∑ n ∈ Finset.Icc 1 N,
        c n * ((w - s) * (starRingEnd ℂ w - s)) ^ (-(n : ℤ))) z =
      ∑ n ∈ Finset.Icc 1 N, (c n * (-(n : ℂ)) * (-(n : ℂ) + (lam : ℂ))) *
        ((z - s) * (starRingEnd ℂ z - s)) ^ (-(n : ℤ) - 1) := by
    intro z hz
    have hcd : ∀ n : ℕ, ContDiffOn ℝ 2
        (fun w ↦ c n * ((w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ))) ^ (-(n : ℤ)))
        {w : ℂ | w.im ≠ 0} := fun n w hw ↦ by
      have hza : w - (s : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
        exact hw this
      have hzb : starRingEnd ℂ w - (s : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.conj_im, Complex.ofReal_im, sub_zero, Complex.zero_im,
          neg_eq_zero] at this
        exact hw this
      have hp1 : ContDiffAt ℝ 2 (fun u : ℂ ↦ u - (s : ℂ)) w :=
        (contDiffAt_id (n := 2)).sub (contDiffAt_const (n := 2))
      have hp2 : ContDiffAt ℝ 2 (fun u : ℂ ↦ starRingEnd ℂ u - (s : ℂ)) w :=
        (conjCLE.contDiff (n := 2)).contDiffAt.sub (contDiffAt_const (n := 2))
      have hmul : (w - (s : ℂ)) * (starRingEnd ℂ w - (s : ℂ)) ≠ 0 := mul_ne_zero hza hzb
      have hmul_cd : ContDiffAt ℝ 2
          (fun u : ℂ ↦ (u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) w := hp1.mul hp2
      have hzpow : ContDiffAt ℝ 2
          (fun u ↦ ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(n : ℤ))) w := by
        simpa only [zpow_neg, zpow_natCast] using
          (hmul_cd.pow n).fun_inv (pow_ne_zero n hmul)
      exact (contDiffAt_const.mul hzpow).contDiffWithinAt
    have hlin : ∀ (S : Finset ℕ) (w : ℂ), w.im ≠ 0 →
        scalarBox (lam : ℂ) (fun u ↦ ∑ n ∈ S,
          c n * ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(n : ℤ))) w =
        ∑ n ∈ S, c n * scalarBox (lam : ℂ)
          (fun u ↦ ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(n : ℤ))) w := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro w _; simp
      | insert a T ha ih =>
        intro w hw
        have heq : (fun u ↦ ∑ n ∈ insert a T,
              c n * ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(n : ℤ))) =
            fun u ↦ c a * ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(a : ℤ)) +
              ∑ n ∈ T, c n * ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(n : ℤ)) :=
          funext fun u ↦ Finset.sum_insert ha
        have hcd_sum : ContDiffOn ℝ 2 (fun u ↦ ∑ n ∈ T,
            c n * ((u - (s : ℂ)) * (starRingEnd ℂ u - (s : ℂ))) ^ (-(n : ℤ)))
            {u : ℂ | u.im ≠ 0} :=
          ContDiffOn.sum fun n _ ↦ hcd n
        rw [heq, scalarBox_add_of_contDiffOn_nonreal _ (hcd a) hcd_sum hw,
          scalarBox_const_mul, ih w hw, Finset.sum_insert ha]
    rw [hlin (Finset.Icc 1 N) z hz]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [scalarBox_invPair_zpow (lam : ℂ) (s := s) (-(n : ℤ)) hz]
    push_cast; ring
  have hcoef := laurent_invPair_eq_zero_of_all_nonreal s N
    (fun n ↦ c n * (-(n : ℂ)) * (-(n : ℂ) + (lam : ℂ))) (fun z hz ↦ by
      rw [← hsum_box z hz, hker z hz])
  intro n hn hne
  have h0 := hcoef n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnc : -(n : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Nat.cast_ne_zero]; omega
  have hnl : -(n : ℂ) + (lam : ℂ) ≠ 0 := by
    intro h
    have heq : (lam : ℂ) = (n : ℂ) := by linear_combination h
    exact hne (Nat.cast_injective heq).symm
  rw [mul_assoc] at h0
  rcases mul_eq_zero.mp h0 with hc | hprod
  · exact hc
  · exact False.elim (mul_ne_zero hnc hnl hprod)

/-- Subtraction uniqueness for invariant Laurent sums with pole order strictly less than $2\lambda$
(`gft2.tex:1231--1233`): any Laurent kernel element supported on $1 \le n \le N < \lambda$ vanishes
identically. -/
theorem invPair_laurent_ker_subtraction_zero {lam N : ℕ} (hN : N < lam) (s : ℝ) (c : ℕ → ℂ)
    (hker : ∀ z : ℂ, z.im ≠ 0 →
      scalarBox (lam : ℂ) (fun w ↦ ∑ n ∈ Finset.Icc 1 N,
        c n * ((w - s) * (starRingEnd ℂ w - s)) ^ (-(n : ℤ))) z = 0) :
    ∀ n ∈ Finset.Icc 1 N, c n = 0 := by
  intro n hn
  have hne : n ≠ lam := by
    have hn2 : n ≤ N := (Finset.mem_Icc.mp hn).2
    omega
  exact invPair_laurent_ker_pole_ge lam s N c hker n hn hne

/-- Spin-$j$ pole-order bound (`gft2.tex:1225--1229`): if a term of spin $j$ is annihilated in the
$\hat z_2$-degree-$j$ sector by $\Box_{\lambda + j}$ so its scalar invariant pole order satisfies
$-m - \bar m \ge 2(\lambda + j)$, then its total pole order $-m - \bar m - j$ is at least
$2\lambda + j \ge 2\lambda$. -/
theorem spin_sector_pole_order_ge {lam j : ℕ} {m mbar : ℤ}
    (hker : -(m + mbar) ≥ 2 * ((lam : ℤ) + (j : ℤ))) :
    -(m + mbar) - (j : ℤ) ≥ 2 * (lam : ℤ) + (j : ℤ) ∧
      -(m + mbar) - (j : ℤ) ≥ 2 * (lam : ℤ) := by
  omega

end Papers.arxiv_2504_05850
end
