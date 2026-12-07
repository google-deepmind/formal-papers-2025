module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.HarmonicReplacement

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2508_14736.HarmonicDecay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Harmonic Replacement Error and Campanato Gradient Oscillation for Hölder Potentials

This module formalizes the harmonic replacement approximation and Campanato gradient mean
oscillation decay in the proof of Section 3, Proposition 3.3 (`\label{holder sigma}`) of
*Borderline regularity in singular free boundary problems* (`arXiv:2508.14736v1`,
`ASTU4-FINAL.tex`, lines 483–510), under standard Lean axioms.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `integrableOn_holder_potential_of_ae_abs_le`: integrability of $\sigma \circ v$ on
  finite-measure open sets when $\sigma$ is $\gamma$-Hölder and $|v| \le M$ almost everywhere
  (without requiring $\sigma$ to be globally bounded on $\mathbb{R}$).
* `harmonicReplacement_gradient_sub_sq_le_of_holder_potential`: $L^2$ gradient approximation bound
  $\int_{B_R(x_0)} \|\nabla u - \nabla h\|^2 \le C K_\sigma^{2/(2-\gamma)} R^{n+1+2\alpha}$
  for the harmonic replacement $h$ of $u|_{B_R(x_0)}$ on any ball $B_R(x_0) \subseteq B_1(0)$.
* `setIntegral_norm_gradient_sq_ball_three_quarters_le_of_holder_potential`: interior $L^2$
  gradient bound
  $\int_{B_{3/4}(0)} \|\nabla u\|^2 \le C \bigl(M_u + K_\sigma^{1/(2-\gamma)}\bigr)^2$ obtained
  from harmonic replacement on $B_1(0)$ and interior harmonic gradient estimates.
* `setIntegral_norm_gradient_sub_setAverage_sq_le_of_holder_potential`: Campanato $L^2$ gradient
  mean oscillation decay on balls $B_\rho(x_0)$ for $x_0 \in B_{1/2}(0)$ and $0 < \rho \le 1/4$.

## Source correspondence

Coverage of `arXiv:2508.14736v1` (`ASTU4-FINAL.tex`), Section 3
(`lines 483–510`):
* Equations `\eqref{fermi}`, `\eqref{trieste}`, and `\eqref{Cariri7}` (`lines 483–500`):
  `harmonicReplacement_gradient_sub_sq_le_of_holder_potential`.
* Coarse interior $L^2$ gradient control and Campanato oscillation decay (`lines 501–510`):
  `setIntegral_norm_gradient_sq_ball_three_quarters_le_of_holder_potential`,
  `setIntegral_norm_gradient_sub_setAverage_sq_le_of_holder_potential`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 3, `\eqref{trieste}`, lines 491–495), the
  proof invokes the Sobolev conjugate exponent $2^\ast = 2d / (d - 2)$, which requires dimension
  $d \ge 3$. Here `\eqref{Cariri7}` is proved via weighted AM-GM
  (`Real.geom_mean_le_arith_mean2_weighted`) combined with the $L^2$ ball Poincaré inequality on
  $W^{1,2}_0(B_R(x_0))$ (`setIntegral_value_sub_sq_le_of_sub_mem_w1p0`), valid in all dimensions
  $d = n + 1 \ge 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open TauCeti
open scoped ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Potential integrability and harmonic replacement gradient error -/

section HarmonicReplacementError

variable {n : ℕ}

/-- Pointwise Young-type bound for $\gamma$-Hölder differences via weighted AM-GM:
for $0 < \gamma < 1$, $R > 0$, $K_\sigma \ge 0$, and $y \ge 0$,
$2 K_\sigma y^\gamma \le \frac{1}{2} \frac{y^2}{(2R)^2} +
(2 \cdot 2^\gamma)^{2/(2-\gamma)} (K_\sigma^{1/(2-\gamma)})^2 R^{2\gamma/(2-\gamma)}$. -/
private lemma two_mul_holder_rpow_le_sq_div_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R : ℝ} (hR : 0 < R) (Kσ : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    2 * (Kσ : ℝ) * y ^ γ ≤
      (1 / 2 : ℝ) * (y ^ 2 / (2 * R) ^ 2) +
        (2 * (2 : ℝ) ^ γ) ^ (2 / (2 - γ)) *
          ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ (2 * (γ / (2 - γ))) := by
  have h2γ_pos : 0 < 2 - γ := by linarith
  have h2R_pos : 0 < 2 * R := by positivity
  have h2Rγ_pos : 0 < (2 * R) ^ γ := Real.rpow_pos_of_pos h2R_pos γ
  let w₁ : ℝ := γ / 2
  let w₂ : ℝ := (2 - γ) / 2
  let p₁ : ℝ := (y / (2 * R)) ^ 2
  let base : ℝ := 2 * (Kσ : ℝ) * (2 * R) ^ γ
  let p₂ : ℝ := base ^ (2 / (2 - γ))
  have hw₁ : 0 ≤ w₁ := div_nonneg hγ0.le zero_le_two
  have hw₂ : 0 ≤ w₂ := div_nonneg h2γ_pos.le zero_le_two
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  have hp₁ : 0 ≤ p₁ := sq_nonneg _
  have hbase : 0 ≤ base := by positivity
  have hp₂ : 0 ≤ p₂ := Real.rpow_nonneg hbase _
  have hp₁_rpow : p₁ ^ w₁ = y ^ γ / (2 * R) ^ γ := by
    dsimp only [p₁, w₁]
    have hquot : 0 ≤ y / (2 * R) := div_nonneg hy h2R_pos.le
    rw [← Real.rpow_natCast (y / (2 * R)) 2, ← Real.rpow_mul hquot,
      show ((2 : ℕ) : ℝ) * (γ / 2) = γ by push_cast; ring, Real.div_rpow hy h2R_pos.le]
  have hp₂_rpow : p₂ ^ w₂ = base := by
    dsimp only [p₂, w₂]
    rw [← Real.rpow_mul hbase, show (2 / (2 - γ)) * ((2 - γ) / 2) = 1 by field_simp, Real.rpow_one]
  have hlhs : 2 * (Kσ : ℝ) * y ^ γ = p₁ ^ w₁ * p₂ ^ w₂ := by
    rw [hp₁_rpow, hp₂_rpow]; dsimp only [base]; field_simp [h2Rγ_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw_sum
  rw [← hlhs] at hamgm
  have hw₁_le : w₁ ≤ 1 / 2 := by dsimp only [w₁]; linarith
  have hw₂_le : w₂ ≤ 1 := by dsimp only [w₂]; linarith
  have hp₁_eq : p₁ = y ^ 2 / (2 * R) ^ 2 := div_pow y (2 * R) 2
  have hp₂_eq : p₂ = (2 * (2 : ℝ) ^ γ) ^ (2 / (2 - γ)) *
      ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ (2 * (γ / (2 - γ))) := by
    dsimp only [p₂, base]
    have hsplit : 2 * (Kσ : ℝ) * (2 * R) ^ γ = (2 * (2 : ℝ) ^ γ) * (Kσ : ℝ) * R ^ γ := by
      rw [Real.mul_rpow zero_le_two hR.le]; ring
    rw [hsplit, Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _),
      Real.mul_rpow (by positivity) (NNReal.coe_nonneg Kσ),
      ← Real.rpow_natCast ((Kσ : ℝ) ^ (1 / (2 - γ))) 2,
      ← Real.rpow_mul (NNReal.coe_nonneg Kσ), ← Real.rpow_mul hR.le,
      show (1 / (2 - γ)) * (2 : ℕ) = 2 / (2 - γ) by push_cast; ring,
      show γ * (2 / (2 - γ)) = 2 * (γ / (2 - γ)) by ring]
  calc 2 * (Kσ : ℝ) * y ^ γ
      ≤ w₁ * p₁ + w₂ * p₂ := hamgm
    _ ≤ (1 / 2 : ℝ) * p₁ + 1 * p₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hw₁_le hp₁) (mul_le_mul_of_nonneg_right hw₂_le hp₂)
    _ = (1 / 2 : ℝ) * (y ^ 2 / (2 * R) ^ 2) +
          (2 * (2 : ℝ) ^ γ) ^ (2 / (2 - γ)) *
            ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ (2 * (γ / (2 - γ))) := by
        rw [one_mul, hp₁_eq, hp₂_eq]

/-- A $\gamma$-Hölder potential ($\gamma > 0$) composed with an almost-everywhere bounded Sobolev
function is integrable on any open set of finite Lebesgue measure. -/
theorem integrableOn_holder_potential_of_ae_abs_le
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {σ : ℝ → ℝ} {Kσ : ℝ≥0} {γ M : ℝ} (hγ0 : 0 < γ) (hσ : HolderWith Kσ ⟨γ, hγ0.le⟩ σ)
    (hΩ : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤)
    {v : W1p volume Omega 2}
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      |W1p.value v x| ≤ M) :
    IntegrableOn (fun x ↦ σ (W1p.value v x))
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hγNN : (0 : ℝ≥0) < ⟨γ, hγ0.le⟩ := Subtype.mk_lt_mk.mpr hγ0
  have hσ_meas : Measurable σ := (hσ.continuous hγNN).measurable
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ σ (W1p.value v x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hσ_meas.comp_aemeasurable (Lp.aestronglyMeasurable (W1p.value v)).aemeasurable
      ).aestronglyMeasurable
  refine (integrable_const (|σ 0| + (Kσ : ℝ) * M ^ γ)).mono' hcomp_meas ?_
  filter_upwards [hv] with x hx
  rw [Real.norm_eq_abs]
  have hdist : |σ (W1p.value v x) - σ 0| ≤ (Kσ : ℝ) * |W1p.value v x| ^ γ := by
    have hd := hσ.dist_le (W1p.value v x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    exact hd
  have hrpow : |W1p.value v x| ^ γ ≤ M ^ γ := Real.rpow_le_rpow (abs_nonneg _) hx hγ0.le
  calc |σ (W1p.value v x)|
      = |σ 0 + (σ (W1p.value v x) - σ 0)| := by ring_nf
    _ ≤ |σ 0| + |σ (W1p.value v x) - σ 0| := abs_add_le _ _
    _ ≤ |σ 0| + (Kσ : ℝ) * |W1p.value v x| ^ γ := by gcongr
    _ ≤ |σ 0| + (Kσ : ℝ) * M ^ γ := by gcongr

/-- Harmonic replacement $L^2$ gradient error bound on balls $B_R(x_0) \subseteq B_1(0)$ for a
bounded local energy minimizer under a $\gamma$-Hölder potential ($0 < \gamma < 1$). -/
theorem harmonicReplacement_gradient_sub_sq_le_of_holder_potential
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {Kσ : ℝ≥0} {M_u : ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hsub : ballOpen x₀ R ≤ ballOpen 0 1)
        {h : W1p volume (ballOpen x₀ R) 2},
        HolderWith Kσ ⟨γ, hγ0.le⟩ σ → 0 ≤ M_u →
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ M_u) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u → 0 < R →
        IsHarmonicReplacement (W1p.restrictL hsub u) h →
        ∫ x in Metric.ball x₀ R,
            ‖W1p.gradient (W1p.restrictL hsub u) x - W1p.gradient h x‖ ^ 2 ≤
          C * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 *
            R ^ ((n + 1 : ℝ) + 2 * (γ / (2 - γ))) := by
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  let C_amgm : ℝ := (2 * (2 : ℝ) ^ γ) ^ (2 / (2 - γ))
  have hC_amgm : 0 < C_amgm := by positivity
  refine ⟨2 * ω * C_amgm, by positivity,
    fun {σ Kσ M_u u x₀ R} hsub {h} hσ hMu hu_bdd hu_min hR hh ↦ ?_⟩
  let uR : W1p volume (ballOpen x₀ R) 2 := W1p.restrictL hsub u
  have huR_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), |W1p.value uR x| ≤ M_u := by
    filter_upwards [W1p.value_restrictL_ae hsub u,
      ae_restrict_of_ae_restrict_of_subset hsub hu_bdd] with x hx1 hx2
    rwa [hx1]
  have hh_bdd : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), |W1p.value h x| ≤ M_u :=
    hh.ae_abs_value_le_const_of_subset_ball subset_rfl hMu huR_bdd
  have hint_uR : IntegrableOn (fun x ↦ σ (W1p.value uR x)) (Metric.ball x₀ R) volume :=
    integrableOn_holder_potential_of_ae_abs_le hγ0 hσ (volume_ballOpen_ne_top x₀ R) huR_bdd
  have hint_h : IntegrableOn (fun x ↦ σ (W1p.value h x)) (Metric.ball x₀ R) volume :=
    integrableOn_holder_potential_of_ae_abs_le hγ0 hσ (volume_ballOpen_ne_top x₀ R) hh_bdd
  have hh_sub : h - uR ∈ w1p0Submodule volume (ballOpen x₀ R) 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume (ballOpen x₀ R) 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.sub_mem_w1p0Submodule))
    rwa [neg_sub] at hneg
  have hmin_energy : dirichletPotentialEnergy (fun _ ↦ σ) uR ≤
      dirichletPotentialEnergy (fun _ ↦ σ) h :=
    ((isEnergyMinimizer_iff _ _).1
      (((isLocalEnergyMinimizer_iff _ _).1 hu_min) (ballOpen x₀ R) hsub)) h hh_sub
  have hmin :
      (1 / 2 : ℝ) * (∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x‖ ^ 2) +
          (∫ x in Metric.ball x₀ R, σ (W1p.value uR x)) ≤
        (1 / 2 : ℝ) * (∫ x in Metric.ball x₀ R, ‖W1p.gradient h x‖ ^ 2) +
          ∫ x in Metric.ball x₀ R, σ (W1p.value h x) :=
    (dirichletPotentialEnergy_le_iff_integral hint_uR hint_h).mp hmin_energy
  have hpyth : ∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2 =
      (∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x‖ ^ 2) -
        ∫ x in Metric.ball x₀ R, ‖W1p.gradient h x‖ ^ 2 :=
    hh.setIntegral_norm_gradient_sub_sq_eq
  have hfermi : ∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2 ≤
      ∫ x in Metric.ball x₀ R, 2 * (σ (W1p.value h x) - σ (W1p.value uR x)) := by
    rw [integral_const_mul, integral_sub hint_h hint_uR, hpyth]; linarith
  have hint_diff_sq : IntegrableOn (fun x ↦ (W1p.value uR x - W1p.value h x) ^ 2)
      (Metric.ball x₀ R) volume := by
    have hmem : MemLp (fun x ↦ W1p.value uR x - W1p.value h x) 2
        (volume.restrict (Metric.ball x₀ R)) :=
      (Lp.memLp (W1p.value uR)).sub (Lp.memLp (W1p.value h))
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      hmem.integrable_norm_pow two_ne_zero
  let α : ℝ := γ / (2 - γ)
  let K_term : ℝ := C_amgm * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ (2 * α)
  have hint_rhs : IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) / (2 * R) ^ 2) * (W1p.value uR x - W1p.value h x) ^ 2 + K_term)
      (Metric.ball x₀ R) volume :=
    (hint_diff_sq.const_mul _).add (integrableOn_const measure_ball_lt_top.ne)
  have hint_lhs : IntegrableOn
      (fun x ↦ 2 * (σ (W1p.value h x) - σ (W1p.value uR x))) (Metric.ball x₀ R) volume :=
    (hint_h.sub hint_uR).const_mul 2
  have hpt : ∀ x ∈ Metric.ball x₀ R,
      2 * (σ (W1p.value h x) - σ (W1p.value uR x)) ≤
        ((1 / 2 : ℝ) / (2 * R) ^ 2) * (W1p.value uR x - W1p.value h x) ^ 2 + K_term := by
    intro x _
    have h1 : σ (W1p.value h x) - σ (W1p.value uR x) ≤
        (Kσ : ℝ) * |W1p.value uR x - W1p.value h x| ^ γ := by
      have hd : |σ (W1p.value uR x) - σ (W1p.value h x)| ≤
          (Kσ : ℝ) * |W1p.value uR x - W1p.value h x| ^ γ := by
        have hd0 := hσ.dist_le (W1p.value uR x) (W1p.value h x)
        rw [Real.dist_eq, Real.dist_eq] at hd0
        exact hd0
      exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans hd)
    have h2 : 2 * (σ (W1p.value h x) - σ (W1p.value uR x)) ≤
        2 * (Kσ : ℝ) * |W1p.value uR x - W1p.value h x| ^ γ := by linarith
    have h3 := two_mul_holder_rpow_le_sq_div_add hγ0 hγ1 hR Kσ
      (abs_nonneg (W1p.value uR x - W1p.value h x))
    rw [sq_abs] at h3
    refine h2.trans (h3.trans_eq ?_)
    dsimp only [K_term, C_amgm, α]; ring
  have hint_le : ∫ x in Metric.ball x₀ R, 2 * (σ (W1p.value h x) - σ (W1p.value uR x)) ≤
      ((1 / 2 : ℝ) / (2 * R) ^ 2) *
          (∫ x in Metric.ball x₀ R, (W1p.value uR x - W1p.value h x) ^ 2) +
        volume.real (Metric.ball x₀ R) * K_term := by
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball hpt).trans_eq ?_
    rw [integral_add (hint_diff_sq.const_mul _) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul]
  have hpoin := setIntegral_value_sub_sq_le_of_sub_mem_w1p0 hh.sub_mem_w1p0Submodule
  have h2R_sq_pos : 0 < (2 * R) ^ 2 := by positivity
  have hpoin_scaled : ((1 / 2 : ℝ) / (2 * R) ^ 2) *
      (∫ x in Metric.ball x₀ R, (W1p.value uR x - W1p.value h x) ^ 2) ≤
      (1 / 2 : ℝ) * ∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2 := by
    calc ((1 / 2 : ℝ) / (2 * R) ^ 2) *
            (∫ x in Metric.ball x₀ R, (W1p.value uR x - W1p.value h x) ^ 2)
        ≤ ((1 / 2 : ℝ) / (2 * R) ^ 2) *
            ((2 * R) ^ 2 * ∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpoin (by positivity)
      _ = (1 / 2 : ℝ) * ∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2 := by
          field_simp [h2R_sq_pos.ne']
  have hvol_K : volume.real (Metric.ball x₀ R) * K_term =
      ω * C_amgm * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ ((n + 1 : ℝ) + 2 * α) := by
    rw [(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).addHaar_real_ball_of_pos x₀ hR,
      finrank_euclideanSpace, Fintype.card_fin]
    dsimp only [K_term, ω]
    have hrpow_add : (R ^ (n + 1) : ℝ) * R ^ (2 * α) = R ^ ((n + 1 : ℝ) + 2 * α) := by
      rw [← Real.rpow_natCast R (n + 1), ← Real.rpow_add hR]; push_cast; rfl
    calc R ^ (n + 1) * ω * (C_amgm * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ (2 * α))
        = ω * C_amgm * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * ((R ^ (n + 1) : ℝ) * R ^ (2 * α)) := by
            ring
      _ = ω * C_amgm * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ ((n + 1 : ℝ) + 2 * α) := by
            rw [hrpow_add]
  have hcomb : ∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2 ≤
      (1 / 2 : ℝ) * (∫ x in Metric.ball x₀ R, ‖W1p.gradient uR x - W1p.gradient h x‖ ^ 2) +
        ω * C_amgm * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * R ^ ((n + 1 : ℝ) + 2 * α) := by
    linarith [hfermi, hint_le, hpoin_scaled, hvol_K]
  linarith

end HarmonicReplacementError

/-! ### 2. Interior $L^2$ gradient bound on $B_{3/4}(0)$ -/

section InteriorL2GradientBound

variable {n : ℕ}

/-- Almost-everywhere identification of the Sobolev gradient `W1p.gradient h` with the classical
gradient `∇ hRep` of a smooth harmonic representative `hRep` on `Ω`. -/
private lemma gradient_ae_eq_of_harmonicOnNhd
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {h : W1p volume Omega 2} {hRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhRep : HarmonicOnNhd hRep Omega)
    (hae : (W1p.value h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Omega] hRep) :
    (W1p.gradient h :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict Omega]
      ∇ hRep := by
  have hw1 : HasWeakFDerivOn volume Omega hRep (fun x ↦ innerSL ℝ (W1p.gradient h x)) :=
    (W1p.hasWeakFDerivOn h).congr_ae hae
  have hw2 : HasWeakFDerivOn volume Omega hRep (fun x ↦ innerSL ℝ (∇ hRep x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn (hhRep.contDiffOn.of_le (by norm_num))
  filter_upwards [hw1.ae_eq hw2] with x hx
  exact innerSL_inj.mp hx

/-- Interior $L^2$ gradient bound on $B_{3/4}(0)$ for a bounded local energy minimizer under a
$\gamma$-Hölder potential ($0 < \gamma < 1$), obtained without cutoff functions by comparing $u$
with its harmonic replacement on $B_1(0)$. -/
theorem setIntegral_norm_gradient_sq_ball_three_quarters_le_of_holder_potential
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {Kσ : ℝ≥0} {M_u : ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        HolderWith Kσ ⟨γ, hγ0.le⟩ σ → 0 ≤ M_u →
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ M_u) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        ∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient u x‖ ^ 2 ≤
          C * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 := by
  obtain ⟨C_err, hC_err, herr⟩ :=
    harmonicReplacement_gradient_sub_sq_le_of_holder_potential (n := n) hγ0 hγ1
  let K_harm : ℝ := 2 ^ (n + 4) * (n + 1 : ℝ)
  have hK_harm : 0 < K_harm := by positivity
  let ω₃₄ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4))
  have hω₃₄ : 0 < ω₃₄ := Metric.measureReal_ball_pos volume 0 (by norm_num)
  let C_tot : ℝ := 2 * (ω₃₄ * K_harm ^ 2 + C_err)
  refine ⟨C_tot, by positivity, fun {σ Kσ M_u u} hσ hMu hu_bdd hu_min ↦ ?_⟩
  obtain ⟨h₁, hh₁⟩ := exists_isHarmonicReplacement_of_subset_ball
    (z := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (R := 1) subset_rfl u
  have hh₁_res : IsHarmonicReplacement (W1p.restrictL le_rfl u) h₁ := by rwa [W1p.restrictL_self]
  have herr₁ := herr le_rfl hσ hMu hu_bdd hu_min one_pos hh₁_res
  rw [W1p.restrictL_self, Real.one_rpow, mul_one] at herr₁
  have hsub₃₄ : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hint_diff₁ : IntegrableOn (fun x ↦ ‖W1p.gradient u x - W1p.gradient h₁ x‖ ^ 2)
      (Metric.ball 0 1) volume := by
    have hint_sub : IntegrableOn (fun x ↦ ‖W1p.gradient (u - h₁) x‖ ^ 2)
        (Metric.ball 0 1) volume := integrable_norm_gradient_sq (u - h₁)
    refine hint_sub.congr_fun_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient h₁)] with x hx
    rw [W1p.gradient_sub, hx, Pi.sub_apply]
  have herr₃₄ : ∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient u x - W1p.gradient h₁ x‖ ^ 2 ≤
      C_err * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 :=
    (setIntegral_mono_set hint_diff₁ (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsub₃₄.eventuallySubset).trans herr₁
  obtain ⟨hRep, hhRep, hae_val⟩ := hh₁.exists_harmonicOnNhd_ae_eq
  have hRep_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, |hRep x| ≤ M_u :=
    hh₁.abs_le_const_of_harmonicOnNhd subset_rfl hMu hu_bdd hhRep hae_val
  have hgrad_Rep : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4),
      ‖∇ hRep y‖ ≤ K_harm * M_u := by
    intro y hy
    have hsub_y : Metric.ball y (2 * (1 / 8 : ℝ)) ⊆ Metric.ball 0 1 := fun z hz ↦ by
      rw [Metric.mem_ball] at hy hz ⊢; linarith [dist_triangle z y 0]
    have hhRep_y : HarmonicOnNhd hRep (Metric.ball y (2 * (1 / 8 : ℝ))) := hhRep.mono hsub_y
    have hfd := hhRep_y.norm_fderiv_le_of_norm_le
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hRep_bdd z (hsub_y hz))
      (by norm_num : (0 : ℝ) < 1 / 8)
    rw [norm_gradient_eq_norm_fderiv]
    rw [finrank_euclideanSpace, Fintype.card_fin] at hfd
    refine hfd.trans_eq ?_
    simp only [K_harm, Nat.cast_add, Nat.cast_one]; ring
  have hae_grad₃₄ :
      (W1p.gradient h₁ :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict (Metric.ball 0 (3 / 4))] ∇ hRep :=
    ae_restrict_of_ae_restrict_of_subset hsub₃₄ (gradient_ae_eq_of_harmonicOnNhd hhRep hae_val)
  have hint_h₁ : IntegrableOn (fun x ↦ ‖W1p.gradient h₁ x‖ ^ 2) (Metric.ball 0 (3 / 4)) volume :=
    IntegrableOn.mono_set (integrable_norm_gradient_sq h₁) hsub₃₄
  have hharm₃₄ : ∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient h₁ x‖ ^ 2 ≤
      ω₃₄ * K_harm ^ 2 * M_u ^ 2 := by
    have hae_le : ∀ᵐ x ∂volume.restrict (Metric.ball 0 (3 / 4)),
        ‖W1p.gradient h₁ x‖ ^ 2 ≤ (K_harm * M_u) ^ 2 := by
      filter_upwards [hae_grad₃₄, ae_restrict_mem measurableSet_ball] with x hx hx_mem
      rw [hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_Rep x hx_mem) 2
    refine (integral_mono_ae hint_h₁ (integrableOn_const measure_ball_lt_top.ne) hae_le).trans_eq
      ?_
    rw [setIntegral_const, smul_eq_mul]; dsimp only [ω₃₄]; ring
  have hint_u₃₄ : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (Metric.ball 0 (3 / 4)) volume :=
    IntegrableOn.mono_set (integrable_norm_gradient_sq u) hsub₃₄
  have hint_diff₃₄ : IntegrableOn (fun x ↦ ‖W1p.gradient u x - W1p.gradient h₁ x‖ ^ 2)
      (Metric.ball 0 (3 / 4)) volume := hint_diff₁.mono_set hsub₃₄
  have htri : ∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient u x‖ ^ 2 ≤
      2 * (∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient h₁ x‖ ^ 2) +
        2 * ∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient u x - W1p.gradient h₁ x‖ ^ 2 := by
    have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4),
        ‖W1p.gradient u x‖ ^ 2 ≤
          2 * ‖W1p.gradient h₁ x‖ ^ 2 + 2 * ‖W1p.gradient u x - W1p.gradient h₁ x‖ ^ 2 := by
      intro x _
      have hnorm : ‖W1p.gradient u x‖ ≤
          ‖W1p.gradient h₁ x‖ + ‖W1p.gradient u x - W1p.gradient h₁ x‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (W1p.gradient h₁ x) (W1p.gradient u x - W1p.gradient h₁ x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg (‖W1p.gradient h₁ x‖ - ‖W1p.gradient u x - W1p.gradient h₁ x‖)]
    refine (setIntegral_mono_on hint_u₃₄
      ((hint_h₁.const_mul 2).add (hint_diff₃₄.const_mul 2)) measurableSet_ball hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hint_h₁.const_mul 2) (hint_diff₃₄.const_mul 2),
      integral_const_mul, integral_const_mul]
  have hK_nonneg : 0 ≤ (Kσ : ℝ) ^ (1 / (2 - γ)) := Real.rpow_nonneg (NNReal.coe_nonneg Kσ) _
  have hM_sq : M_u ^ 2 ≤ (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 := by
    nlinarith [mul_nonneg hMu hK_nonneg, sq_nonneg ((Kσ : ℝ) ^ (1 / (2 - γ)))]
  have hK_sq : ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 ≤ (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 := by
    nlinarith [mul_nonneg hMu hK_nonneg, sq_nonneg M_u]
  calc ∫ x in Metric.ball 0 (3 / 4), ‖W1p.gradient u x‖ ^ 2
      ≤ 2 * (ω₃₄ * K_harm ^ 2 * M_u ^ 2) + 2 * (C_err * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2) := by
          linarith [htri, hharm₃₄, herr₃₄]
    _ ≤ 2 * (ω₃₄ * K_harm ^ 2 * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2) +
          2 * (C_err * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2) := by gcongr
    _ = C_tot * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 := by dsimp only [C_tot]; ring

end InteriorL2GradientBound

/-! ### 3. Campanato gradient oscillation decay via iteration -/

section CampanatoOscillationDecay

variable {n : ℕ}

/-- Restriction of `W1p.gradient u` to any measurable subset `s ⊆ ball 0 1` belongs to
`L²(volume.restrict s)`. -/
private lemma memLp_gradient_of_subset_ball_one
    (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : MeasurableSet s)
    (hsub : s ⊆ Metric.ball 0 1) :
    MemLp (W1p.gradient u :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      (volume.restrict s) := by
  have hmem : MemLp (W1p.gradient u :
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) 2
      ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).restrict s) :=
    (Lp.memLp (W1p.gradient u)).restrict s
  rwa [Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left hsub] at hmem

/-- Restricting a Sobolev function to `ballOpen x₀ R` does not change the $L^2$ gradient
mean oscillation on any concentric subball `ball x₀ r` (`r ≤ R`). -/
private lemma setIntegral_norm_gradient_restrictL_sub_setAverage_sq_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ}
    (hsub : ballOpen x₀ R ≤ Omega) (hrR : r ≤ R) (u : W1p volume Omega 2) :
    ∫ x in Metric.ball x₀ r,
        ‖W1p.gradient (W1p.restrictL hsub u) x -
          ⨍ y in Metric.ball x₀ r, W1p.gradient (W1p.restrictL hsub u) y‖ ^ 2 =
      ∫ x in Metric.ball x₀ r,
        ‖W1p.gradient u x - ⨍ y in Metric.ball x₀ r, W1p.gradient u y‖ ^ 2 := by
  have hae_r :
      (W1p.gradient (W1p.restrictL hsub u) :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[
          volume.restrict (Metric.ball x₀ r)] W1p.gradient u :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hrR)
      (W1p.gradient_restrictL_ae hsub u)
  have havg : (⨍ y in Metric.ball x₀ r, W1p.gradient (W1p.restrictL hsub u) y) =
      ⨍ y in Metric.ball x₀ r, W1p.gradient u y := average_congr hae_r
  refine integral_congr_ae ?_
  filter_upwards [hae_r] with x hx
  rw [hx, havg]

/-- Monotonicity of `r ↦ ∫_{B_r(x₀)} ‖∇u - (∇u)_{x₀,r}‖²` for `0 < ρ ≤ r ≤ 1 / 4` around any
center `x₀ ∈ B_{1/2}(0)`. -/
private lemma monotoneOn_gradient_oscillation_sq
    (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ Metric.ball 0 (1 / 2)) :
    MonotoneOn
      (fun r ↦ ∫ x in Metric.ball x₀ r,
        ‖W1p.gradient u x - ⨍ y in Metric.ball x₀ r, W1p.gradient u y‖ ^ 2)
      (Ioc 0 (1 / 4)) := by
  intro ρ hρ r hr hρr
  have hr_sub : Metric.ball x₀ r ⊆ Metric.ball 0 1 := fun z hz ↦ by
    rw [Metric.mem_ball] at hx₀ hz ⊢; linarith [hr.2, dist_triangle z x₀ 0]
  have hρ_sub : Metric.ball x₀ ρ ⊆ Metric.ball 0 1 := (Metric.ball_subset_ball hρr).trans hr_sub
  have hmem_r := memLp_gradient_of_subset_ball_one u measurableSet_ball hr_sub
  have hmem_ρ := memLp_gradient_of_subset_ball_one u measurableSet_ball hρ_sub
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let c_r : EuclideanSpace ℝ (Fin (n + 1)) := ⨍ y in Metric.ball x₀ r, W1p.gradient u y
  have hint_cr_r : IntegrableOn (fun x ↦ ‖W1p.gradient u x - c_r‖ ^ 2)
      (Metric.ball x₀ r) volume :=
    (hmem_r.sub (memLp_const c_r)).integrable_norm_pow two_ne_zero
  have hmin := TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
    measure_ball_lt_top.ne (hmem_ρ.integrable one_le_two)
    (hint_cr_r.mono_set (Metric.ball_subset_ball hρr))
  exact hmin.trans (setIntegral_mono_set hint_cr_r (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Metric.ball_subset_ball hρr).eventuallySubset)

/-- Campanato $L^2$ gradient oscillation decay on balls $B_\rho(x_0)$ ($x_0 \in B_{1/2}(0)$,
$0 < \rho \le 1 / 4$) for bounded local energy minimizers under a $\gamma$-Hölder potential. -/
theorem setIntegral_norm_gradient_sub_setAverage_sq_le_of_holder_potential
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {Kσ : ℝ≥0} {M_u : ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        HolderWith Kσ ⟨γ, hγ0.le⟩ σ → 0 ≤ M_u →
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 1), |W1p.value u x| ≤ M_u) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ},
          x₀ ∈ Metric.ball 0 (1 / 2) → 0 < ρ → ρ ≤ 1 / 4 →
          ∫ x in Metric.ball x₀ ρ,
              ‖W1p.gradient u x - ⨍ y in Metric.ball x₀ ρ, W1p.gradient u y‖ ^ 2 ≤
            C * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 *
              ρ ^ ((n + 1 : ℝ) + 2 * (γ / (2 - γ))) := by
  obtain ⟨C_dec, hC_dec, hdec⟩ := harmonicReplacement_gradient_oscillation_decay_sq (n := n)
  obtain ⟨C_err, hC_err, herr⟩ :=
    harmonicReplacement_gradient_sub_sq_le_of_holder_potential (n := n) hγ0 hγ1
  obtain ⟨C_grad, hC_grad, hgrad⟩ :=
    setIntegral_norm_gradient_sq_ball_three_quarters_le_of_holder_potential (n := n) hγ0 hγ1
  let α : ℝ := γ / (2 - γ)
  have hα_lt_one : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let α_exp : ℝ := ((n + 1 + 2 : ℕ) : ℝ)
  let β_exp : ℝ := (n + 1 : ℝ) + 2 * α
  have hβ_lt_α : β_exp < α_exp := by dsimp only [α_exp, β_exp]; push_cast; linarith
  obtain ⟨ε₀, C_iter, hε₀, hC_iter, hiter⟩ :=
    TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hC_dec.le hβ_lt_α hβ_lt_α
  let C_final : ℝ := C_iter * ((4 : ℝ) ^ β_exp * C_grad + C_dec * C_err)
  have hC_final : 0 < C_final := by positivity
  refine ⟨C_final, hC_final, fun {σ Kσ M_u u} hσ hMu hu_bdd hu_min {x₀ ρ} hx₀ hρ hρ_le ↦ ?_⟩
  let φ : ℝ → ℝ := fun r ↦ ∫ x in Metric.ball x₀ r,
    ‖W1p.gradient u x - ⨍ y in Metric.ball x₀ r, W1p.gradient u y‖ ^ 2
  let B_rhs : ℝ := C_dec * C_err * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2
  have hB_rhs : 0 ≤ B_rhs := by positivity
  have hφ_nonneg : ∀ r ∈ Ioc (0 : ℝ) (1 / 4), 0 ≤ φ r := fun r _ ↦
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hstep : ∀ s r, 0 < s → s ≤ r → r ≤ 1 / 4 →
      φ s ≤ C_dec * ((s / r) ^ α_exp + 0) * φ r + B_rhs * r ^ β_exp := by
    intro s r hs hsr hr
    have hsub_r : ballOpen x₀ r ≤ ballOpen 0 1 := fun z hz ↦ by
      rw [mem_ballOpen, Metric.mem_ball] at hz ⊢
      rw [Metric.mem_ball] at hx₀
      linarith [dist_triangle z x₀ 0]
    obtain ⟨h, hh⟩ := exists_isHarmonicReplacement_of_subset_ball
      (z := x₀) (R := r) subset_rfl (W1p.restrictL hsub_r u)
    have h1 :
        ∫ x in Metric.ball x₀ s,
            ‖W1p.gradient (W1p.restrictL hsub_r u) x -
              ⨍ y in Metric.ball x₀ s, W1p.gradient (W1p.restrictL hsub_r u) y‖ ^ 2 ≤
          C_dec * (s / r) ^ (n + 1 + 2) *
              (∫ x in Metric.ball x₀ r,
                ‖W1p.gradient (W1p.restrictL hsub_r u) x -
                  ⨍ y in Metric.ball x₀ r, W1p.gradient (W1p.restrictL hsub_r u) y‖ ^ 2) +
            C_dec * ∫ x in Metric.ball x₀ r,
              ‖W1p.gradient (W1p.restrictL hsub_r u) x - W1p.gradient h x‖ ^ 2 :=
      hdec hh hs hsr
    rw [setIntegral_norm_gradient_restrictL_sub_setAverage_sq_eq hsub_r hsr u,
      setIntegral_norm_gradient_restrictL_sub_setAverage_sq_eq hsub_r le_rfl u,
      ← Real.rpow_natCast (s / r) (n + 1 + 2)] at h1
    have h2 := herr hsub_r hσ hMu hu_bdd hu_min (hs.trans_le hsr) hh
    dsimp only [φ, α_exp, β_exp, B_rhs, α]
    rw [add_zero]
    calc φ s
        ≤ C_dec * (s / r) ^ α_exp * φ r +
            C_dec * ∫ x in Metric.ball x₀ r,
              ‖W1p.gradient (W1p.restrictL hsub_r u) x - W1p.gradient h x‖ ^ 2 := h1
      _ ≤ C_dec * (s / r) ^ α_exp * φ r +
            C_dec * (C_err * ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * r ^ β_exp) :=
          add_le_add_right (mul_le_mul_of_nonneg_left h2 hC_dec.le) _
      _ = C_dec * (s / r) ^ α_exp * φ r + B_rhs * r ^ β_exp := by dsimp only [B_rhs]; ring
  have hiter_ρ := hiter hB_rhs hε₀.le (monotoneOn_gradient_oscillation_sq u hx₀) hφ_nonneg hstep
    ρ (1 / 4) hρ hρ_le le_rfl
  have hsub_quarter34 : Metric.ball x₀ (1 / 4) ⊆ Metric.ball 0 (3 / 4) := fun z hz ↦ by
    rw [Metric.mem_ball] at hx₀ hz ⊢; linarith [dist_triangle z x₀ 0]
  have hsub_quarter1 : Metric.ball x₀ (1 / 4) ⊆ Metric.ball 0 1 :=
    hsub_quarter34.trans (Metric.ball_subset_ball (by norm_num))
  have hint_grad_u : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (Metric.ball 0 1) volume :=
    integrable_norm_gradient_sq u
  have hφ_quarter : φ (1 / 4) ≤ C_grad * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 := by
    have hmem_q := memLp_gradient_of_subset_ball_one u measurableSet_ball hsub_quarter1
    have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ (1 / 4))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h0 := TauCeti.setIntegral_norm_sub_setAverage_sq_le_setIntegral_norm_sub_sq
      measure_ball_lt_top.ne (hmem_q.integrable one_le_two)
      (c := (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (by simpa only [sub_zero] using hint_grad_u.mono_set hsub_quarter1)
    simp only [sub_zero] at h0
    have hmono := setIntegral_mono_set
      (hint_grad_u.mono_set (Metric.ball_subset_ball (by norm_num)))
      (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_quarter34.eventuallySubset
    exact (h0.trans hmono).trans (hgrad hσ hMu hu_bdd hu_min)
  have hdiv_rpow : (ρ / (1 / 4 : ℝ)) ^ β_exp = (4 : ℝ) ^ β_exp * ρ ^ β_exp := by
    rw [show ρ / (1 / 4 : ℝ) = 4 * ρ by ring, Real.mul_rpow (by norm_num) hρ.le]
  have hK_sq : ((Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 ≤ (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 := by
    have hK_nonneg : 0 ≤ (Kσ : ℝ) ^ (1 / (2 - γ)) := Real.rpow_nonneg (NNReal.coe_nonneg Kσ) _
    nlinarith [mul_nonneg hMu hK_nonneg, sq_nonneg M_u]
  have hB_le : B_rhs ≤ C_dec * C_err * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 :=
    mul_le_mul_of_nonneg_left hK_sq (by positivity)
  calc φ ρ
      ≤ C_iter * ((ρ / (1 / 4 : ℝ)) ^ β_exp * φ (1 / 4) + B_rhs * ρ ^ β_exp) := hiter_ρ
    _ = C_iter * ((4 : ℝ) ^ β_exp * ρ ^ β_exp * φ (1 / 4) + B_rhs * ρ ^ β_exp) := by rw [hdiv_rpow]
    _ ≤ C_iter *
          ((4 : ℝ) ^ β_exp * ρ ^ β_exp * (C_grad * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2) +
            (C_dec * C_err * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2) * ρ ^ β_exp) := by gcongr
    _ = C_final * (M_u + (Kσ : ℝ) ^ (1 / (2 - γ))) ^ 2 * ρ ^ β_exp := by dsimp only [C_final]; ring

end CampanatoOscillationDecay

end Papers.arxiv_2508_14736

end
