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

public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.AffineScaling
public import Papers.arxiv_2508_14736.EnergySetup

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import Papers.arxiv_2508_14736.HarmonicDecay
import Papers.arxiv_2508_14736.HarmonicReplacement
import Papers.arxiv_2508_14736.LogLipschitzCompactness
import Papers.arxiv_2508_14736.ModulusOfContinuity
import Papers.arxiv_2508_14736.OnePhaseTruncation
import Papers.arxiv_2508_14736.TwoPhaseHolder
import Papers.arxiv_2508_14736.TwoPhaseHolderStep

/-!
# Flatness and Lipschitz Regularity at the Free Boundary

This module formalizes Section 4 (`\label{LIP-sct}`, lines 512–577) of *Borderline regularity in
singular free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean
axioms.

We establish:
1. Pointwise affine rescaling of the precise representative of a local energy minimizer
   (`preciseRepresentative_rescaleW1p_eq`).
2. Universal flatness of normalized nonnegative local energy minimizers vanishing at the origin
   under small bounded potentials, proved via Arzelà–Ascoli compactness, harmonic replacement
   comparison, Poincaré's inequality, Weyl's lemma, and the strong maximum principle
   (`exists_delta_flatness_of_nonneg_minimizer`, `exists_delta_flatness_autonomous`).
3. Optimal Lipschitz growth at interior zero points and one-phase free-boundary points via dyadic
   iteration of the flatness lemma (`exists_lipschitz_at_zero_point`,
   `exists_lipschitz_at_freeBoundary`).
4. Self-contained non-vacuity witnesses on `W^{1,2}(B_1(0))`.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».preciseRepresentative_rescaleW1p_eq`: pointwise rescaling identity
  for the precise representative of a local energy minimizer.
* `Papers.«arxiv-2508.14736».exists_delta_flatness_of_nonneg_minimizer`,
  `Papers.«arxiv-2508.14736».exists_delta_flatness_autonomous`: universal flatness of normalized
  nonnegative local minimizers vanishing at `0` when the potential bound `δ` is small.
* `Papers.«arxiv-2508.14736».exists_lipschitz_at_zero_point`,
  `Papers.«arxiv-2508.14736».exists_lipschitz_at_freeBoundary`: linear growth at interior zero
  points and at one-phase free-boundary points `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)` on `B_{1/4}(x₀)`.
* `Papers.«arxiv-2508.14736».exists_flatness_witness_zero`,
  `Papers.«arxiv-2508.14736».exists_lipschitz_at_zero_point_witness_zero`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_zero_satisfies_lipschitz_at_freeBoundary`:
  non-vacuity witnesses on `W^{1,2}(B_1(0))`.

## Source correspondence

Corresponds to Section 4 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* Lemma 4.1 (`\label{flat lemma}`, lines 516–541): `exists_delta_flatness_of_nonneg_minimizer`,
  `exists_delta_flatness_autonomous`.
* Theorem 4.1 (`\label{Lip at FB}`, lines 545–577): `exists_lipschitz_at_zero_point`,
  `exists_lipschitz_at_freeBoundary`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 4, proof of Theorem 4.1, line 556), the
  rescaling `v(x) = u(x₀ + 2⁻¹ x) / K` uses radius `2⁻¹`, which can leave `B_{3/4}(0)` when
  `‖x₀‖ ∈ (1/4, 1/2)`. Rescaling instead with radius `1/4` keeps `B_{1/4}(x₀) ⊆ B_{3/4}(0)` for
  every `x₀ ∈ B_{1/2}(0)` and proves the exact stated Lipschitz estimate on `B_{1/4}(x₀)` with a
  universal constant `C > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped Distributions ENNReal Topology

/-! ### 1. Pointwise Rescaling of the Precise Representative -/

section RescalePreciseRepresentative

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private theorem eqOn_open_of_continuousOn_of_ae_eq {U : Set Euc} (hU : IsOpen U)
    {f g : Euc → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : f =ᵐ[volume.restrict U] g) :
    ∀ x ∈ U, f x = g x := by
  let V : Set Euc := U ∩ (fun y ↦ f y - g y) ⁻¹' ({(0 : ℝ)}ᶜ)
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.inter_mem (hU.mem_nhds hx.1)
      (((hf.sub hg).continuousAt (hU.mem_nhds hx.1)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hx.2))
  have hV_null : volume V = 0 := by
    have hres : volume.restrict U V = volume V := by
      rw [Measure.restrict_apply hV_open.measurableSet,
        Set.inter_eq_self_of_subset_left Set.inter_subset_left]
    rw [← hres]
    exact measure_mono_null (fun _ hy ↦ sub_ne_zero.1 hy.2) (ae_iff.1 heq)
  have hV_empty : V = ∅ := (hV_open.measure_eq_zero_iff volume).1 hV_null
  intro x hx
  by_contra hne
  have hxV : x ∈ V := ⟨hx, sub_ne_zero.2 hne⟩
  rw [hV_empty] at hxV
  exact hxV

private theorem measurable_rescaledPotential {σ : Euc → ℝ → ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (x₀ : Euc) (a b : ℝ) :
    Measurable (Function.uncurry fun y t ↦ (a / b) ^ 2 * σ (x₀ + a • y) (b * t)) := by
  have hmap : Continuous (fun p : Euc × ℝ ↦ (x₀ + a • p.1, b * p.2)) := by fun_prop
  exact measurable_const.mul (hσ_meas.comp hmap.measurable)

/-- Pointwise affine rescaling of the precise representative of a local energy minimizer of a
jointly measurable bounded potential: for `ballOpen x₀ a ≤ Ω` with `a > 0` and `b > 0`, the
precise representative of `v = rescaleW1p x₀ ha hb (W1p.restrictL hball u)` equals
`x ↦ uRep (x₀ + a • x) / b` everywhere on `B_1(0)`. -/
theorem preciseRepresentative_rescaleW1p_eq {Omega : Opens Euc}
    {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u)
    (x₀ : Euc) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hball : ballOpen x₀ a ≤ Omega)
    {x : Euc} (hx : x ∈ Metric.ball (0 : Euc) 1) :
    preciseRepresentative volume
        (W1p.value (rescaleW1p x₀ ha hb (W1p.restrictL hball u))) x =
      preciseRepresentative volume (W1p.value u) (x₀ + a • x) / b := by
  let v := rescaleW1p x₀ ha hb (W1p.restrictL hball u)
  let σ' : Euc → ℝ → ℝ := fun y t ↦ (a / b) ^ 2 * σ (x₀ + a • y) (b * t)
  have hσ'_meas : Measurable (Function.uncurry σ') :=
    measurable_rescaledPotential hσ_meas x₀ a b
  have hσ'_bdd : ∀ y t, |σ' y t| ≤ (a / b) ^ 2 * M := fun y t ↦ by
    dsimp [σ']
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hσ_bdd _ _) (sq_nonneg _)
  have hv_cont : ContinuousOn (preciseRepresentative volume (W1p.value v))
      (Metric.ball (0 : Euc) 1) :=
    continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ'_meas hσ'_bdd
      (isLocalEnergyMinimizer_rescaleW1p_restrictL x₀ ha hb hball hu)
  have hu_cont : ContinuousOn (preciseRepresentative volume (W1p.value u)) (Omega : Set Euc) :=
    continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu
  have haff_cont : ContinuousOn (fun y : Euc ↦ x₀ + a • y) (Metric.ball (0 : Euc) 1) := by
    fun_prop
  have hg_cont : ContinuousOn
      (fun y : Euc ↦ preciseRepresentative volume (W1p.value u) (x₀ + a • y) / b)
      (Metric.ball (0 : Euc) 1) :=
    (hu_cont.comp haff_cont (fun _ hy ↦ hball (mapsTo_affineMap_ball x₀ ha hy))).div_const b
  have hval_res :
      W1p.value (W1p.restrictL hball u) =ᵐ[volume.restrict (Metric.ball x₀ a)]
        preciseRepresentative volume (W1p.value u) :=
    (W1p.value_restrictL_ae hball u).trans
      (ae_restrict_of_ae_restrict_of_subset hball (W1p.ae_eq_preciseRepresentative u))
  have hpull :
      (fun y : Euc ↦ W1p.value (W1p.restrictL hball u) (x₀ + a • y)) =ᵐ[
          volume.restrict (Metric.ball (0 : Euc) 1)]
        fun y : Euc ↦ preciseRepresentative volume (W1p.value u) (x₀ + a • y) :=
    ae_affineMap_open x₀ ha (U := ballOpen (0 : Euc) 1) (V := ballOpen x₀ a)
      (mapsTo_affineMap_ball x₀ ha) hval_res
  have hae :
      preciseRepresentative volume (W1p.value v) =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)]
        fun y : Euc ↦ preciseRepresentative volume (W1p.value u) (x₀ + a • y) / b := by
    filter_upwards [W1p.ae_eq_preciseRepresentative v,
      value_rescaleW1p_ae x₀ ha hb (W1p.restrictL hball u), hpull] with y h1 h2 h3
    rw [← h1, h2, h3]
  exact eqOn_open_of_continuousOn_of_ae_eq Metric.isOpen_ball hv_cont hg_cont hae x hx

end RescalePreciseRepresentative

/-! ### 2. Universal Flatness under Small Bounded Potentials -/

section FlatnessHelpers

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma abs_le_add_sq_div {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |t| ≤ r + t ^ 2 / (4 * r) := by
  have h4r : 0 < 4 * r := by linarith
  rw [← sub_nonneg]
  have hrew : r + t ^ 2 / (4 * r) - |t| = (|t| - 2 * r) ^ 2 / (4 * r) := by
    field_simp [h4r.ne']
    rw [← sq_abs t]
    ring
  rw [hrew]
  exact div_nonneg (sq_nonneg _) h4r.le

private lemma setIntegral_norm_gradient_sub_sq_le_of_isEnergyMinimizer
    {x₀ : Euc} {R δ : ℝ}
    {σ : Euc → ℝ → ℝ} (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ δ)
    {u h : W1p volume (ballOpen x₀ R) 2}
    (hu : IsEnergyMinimizer σ u) (hh : IsHarmonicReplacement u h) :
    ∫ x in Metric.ball x₀ R, ‖W1p.gradient u x - W1p.gradient h x‖ ^ 2 ≤
      4 * δ * volume.real (Metric.ball x₀ R) := by
  have hfin : volume (ballOpen x₀ R : Set Euc) ≠ ⊤ := volume_ballOpen_ne_top x₀ R
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) := isFiniteMeasure_restrict.2 hfin
  have hsub_mem : h - u ∈ w1p0Submodule volume (ballOpen x₀ R) 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume (ballOpen x₀ R) 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.sub_mem_w1p0Submodule))
    simpa [neg_sub] using hneg
  have hmin := (isEnergyMinimizer_iff σ u).1 hu h hsub_mem
  have hint_u : IntegrableOn (fun x ↦ σ x (W1p.value u x)) (Metric.ball x₀ R) volume :=
    integrableOn_potential_of_bound hσ_meas hσ_bdd hfin u
  have hint_h : IntegrableOn (fun x ↦ σ x (W1p.value h x)) (Metric.ball x₀ R) volume :=
    integrableOn_potential_of_bound hσ_meas hσ_bdd hfin h
  have hsplit := (dirichletPotentialEnergy_le_iff_integral hint_u hint_h).1 hmin
  have hpyth := hh.setIntegral_norm_gradient_sub_sq_eq
  have hσ_u_le : -(δ * volume.real (Metric.ball x₀ R)) ≤
      ∫ x in Metric.ball x₀ R, σ x (W1p.value u x) := by
    have h1 : ∫ x in Metric.ball x₀ R, (-δ : ℝ) ≤
        ∫ x in Metric.ball x₀ R, σ x (W1p.value u x) :=
      integral_mono (integrable_const _) hint_u fun x ↦ (abs_le.1 (hσ_bdd x _)).1
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hσ_h_le : ∫ x in Metric.ball x₀ R, σ x (W1p.value h x) ≤
      δ * volume.real (Metric.ball x₀ R) := by
    have h1 : ∫ x in Metric.ball x₀ R, σ x (W1p.value h x) ≤
        ∫ x in Metric.ball x₀ R, (δ : ℝ) :=
      integral_mono hint_h (integrable_const _) fun x ↦ (abs_le.1 (hσ_bdd x _)).2
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  simp only [coe_ballOpen] at hsplit hpyth
  linarith

private lemma setIntegral_laplacian_smul_eq_integral {B : Opens Euc} (φ : 𝓓(B, ℝ)) (g : Euc → ℝ) :
    ∫ x, Δ (φ : Euc → ℝ) x • g x =
      ∫ x in (B : Set Euc), (LineDeriv.laplacianCLM ℝ Euc 𝓓(B, ℝ) φ : Euc → ℝ) x * g x := by
  let ψ : 𝓓(B, ℝ) := LineDeriv.laplacianCLM ℝ Euc 𝓓(B, ℝ) φ
  have hlap : ∀ x, Δ (φ : Euc → ℝ) x • g x = ψ x * g x := fun x ↦ by
    rw [smul_eq_mul, ← TestFunction.laplacianCLM_apply]
  simp_rw [hlap]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h), zero_mul]

private lemma exists_abs_bound_testFunction {B : Opens Euc} (ψ : 𝓓(B, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc, |ψ x| ≤ C := by
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (ψ : Euc → ℝ)
  · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

private lemma weaklyHarmonicOn_of_tendstoUniformlyOn_closedBall
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    {σ : ℕ → Euc → ℝ → ℝ}
    {u : ℕ → W1p volume (ballOpen (0 : Euc) 1) 2}
    (hσ_meas : ∀ k, Measurable (Function.uncurry (σ k)))
    (hσ_bdd : ∀ k x t, |σ k x t| ≤ 1 / ((k : ℝ) + 1))
    (hu_min : ∀ k, IsLocalEnergyMinimizer (σ k) (u k))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {u₀ : Euc → ℝ} (hu₀_cont : ContinuousOn u₀ (Metric.closedBall (0 : Euc) R))
    (hunif : TendstoUniformlyOn
      (fun k ↦ preciseRepresentative volume (W1p.value (u (ψ k))))
      u₀ atTop (Metric.closedBall (0 : Euc) R)) :
    WeaklyHarmonicOn volume (ballOpen (0 : Euc) R) u₀ := by
  let B : Opens Euc := ballOpen (0 : Euc) R
  have hfin : volume (B : Set Euc) ≠ ⊤ := volume_ballOpen_ne_top 0 R
  have : IsFiniteMeasure (volume.restrict (B : Set Euc)) := isFiniteMeasure_restrict.2 hfin
  have hB_le : B ≤ ballOpen (0 : Euc) 1 := ballOpen_mono hR1.le
  rw [TauCeti.weaklyHarmonicOn_iff]
  refine ⟨(hu₀_cont.mono Metric.ball_subset_closedBall).locallyIntegrableOn measurableSet_ball,
    fun φ ↦ ?_⟩
  let fφ : 𝓓(B, ℝ) := LineDeriv.laplacianCLM ℝ Euc 𝓓(B, ℝ) φ
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_bound_testFunction fφ
  rw [setIntegral_laplacian_smul_eq_integral φ u₀]
  let u' : ℕ → W1p volume B 2 := fun k ↦ W1p.restrictL hB_le (u (ψ k))
  let I : ℕ → ℝ := fun k ↦ ∫ x in (B : Set Euc), fφ x * W1p.value (u' k) x
  let V : ℝ := volume.real (Metric.ball (0 : Euc) R)
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hI_to_zero : Tendsto I atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let r : ℝ := η / (2 * (Cφ + 1) * (V + 1))
    have hr : 0 < r := by positivity
    let A : ℝ := (Cφ + 1) * (2 * R) ^ 2 * 4 * V / (4 * r) + 1
    have hA_pos : 0 < A := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (A * (2 / η))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    obtain ⟨hk_harm, hhk⟩ :=
      exists_isHarmonicReplacement_of_subset_ball (by rfl : (B : Set Euc) ⊆ Metric.ball 0 R) (u' k)
    have hgrad_le :
        ∫ x in Metric.ball (0 : Euc) R,
          ‖W1p.gradient (u' k) x - W1p.gradient hk_harm x‖ ^ 2 ≤
          4 * (1 / ((ψ k : ℝ) + 1)) * V :=
      setIntegral_norm_gradient_sub_sq_le_of_isEnergyMinimizer
        (hσ_meas (ψ k)) (hσ_bdd (ψ k))
        ((isLocalEnergyMinimizer_iff _ _).1 (hu_min (ψ k)) B hB_le) hhk
    have hpoin :
        ∫ x in Metric.ball (0 : Euc) R,
          (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2 ≤
          (2 * R) ^ 2 * (4 * (1 / ((ψ k : ℝ) + 1)) * V) :=
      (setIntegral_value_sub_sq_le_of_sub_mem_w1p0 hhk.sub_mem_w1p0Submodule).trans
        (mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg _))
    have hharm_zero : ∫ x in (B : Set Euc), fφ x * W1p.value hk_harm x = 0 := by
      obtain ⟨hRep, hRep_harm, hRep_ae⟩ := hhk.exists_harmonicOnNhd_ae_eq
      have h0 := (hRep_harm.weaklyHarmonicOn.congr_ae hRep_ae.symm).integral_laplacian_smul_eq_zero
        φ
      rwa [setIntegral_laplacian_smul_eq_integral φ (W1p.value hk_harm)] at h0
    have hint_fφ : ∀ w : W1p volume B 2,
        Integrable (fun x ↦ fφ x * W1p.value w x) (volume.restrict (B : Set Euc)) := fun w ↦
      ((Lp.memLp (W1p.value w)).integrable one_le_two).bdd_mul fφ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hCφ x)
    have hdiff_eq : I k =
        ∫ x in (B : Set Euc), fφ x * (W1p.value (u' k) x - W1p.value hk_harm x) := by
      dsimp [I]
      rw [← sub_zero (∫ x in (B : Set Euc), fφ x * W1p.value (u' k) x), ← hharm_zero,
        ← integral_sub (hint_fφ (u' k)) (hint_fφ hk_harm)]
      congr 1; ext x; ring
    have hint_sub_sq : Integrable (fun x ↦ (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2)
        (volume.restrict (B : Set Euc)) :=
      ((Lp.memLp (W1p.value (u' k))).sub (Lp.memLp (W1p.value hk_harm))).integrable_sq
    have hI_le : |I k| ≤
        Cφ * (r * V + (∫ x in (B : Set Euc),
          (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2) / (4 * r)) := by
      rw [hdiff_eq]
      calc |∫ x in (B : Set Euc), fφ x * (W1p.value (u' k) x - W1p.value hk_harm x)|
          ≤ ∫ x in (B : Set Euc), |fφ x * (W1p.value (u' k) x - W1p.value hk_harm x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in (B : Set Euc), Cφ * (r + (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2 /
              (4 * r)) := by
            refine integral_mono (((hint_fφ (u' k)).sub (hint_fφ hk_harm)).norm.congr
              (Filter.Eventually.of_forall fun x ↦ by simp [mul_sub]))
              (((integrable_const r).add (hint_sub_sq.div_const (4 * r))).const_mul Cφ) fun x ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hCφ x) (abs_le_add_sq_div hr _) (abs_nonneg _) hCφ0
        _ = Cφ * (∫ x in (B : Set Euc),
              (r + (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2 / (4 * r))) :=
            integral_const_mul _ _
        _ = Cφ * (r * V + (∫ x in (B : Set Euc),
              (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2) / (4 * r)) := by
            rw [integral_add (integrable_const r) (hint_sub_sq.div_const (4 * r)),
              setIntegral_const, smul_eq_mul, integral_div (4 * r)]
            have hV_eq : volume.real (B : Set Euc) = V := rfl
            rw [hV_eq]; ring
    have hinv_le : 1 / ((ψ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right (hk.trans (hψ.id_le k)) 1
    have hterm1 : Cφ * (r * V) < η / 2 := by
      have hC_lt : Cφ * V < (Cφ + 1) * (V + 1) := by nlinarith
      have hpos : 0 < 2 * (Cφ + 1) * (V + 1) := by positivity
      calc Cφ * (r * V) = (Cφ * V) * (η / (2 * (Cφ + 1) * (V + 1))) := by dsimp [r]; ring
        _ < ((Cφ + 1) * (V + 1)) * (η / (2 * (Cφ + 1) * (V + 1))) :=
            mul_lt_mul_of_pos_right hC_lt (div_pos hη hpos)
        _ = η / 2 := by field_simp [hpos.ne']
    have hterm2 : Cφ * ((∫ x in (B : Set Euc),
        (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2) / (4 * r)) < η / 2 := by
      have hsq_le : ∫ x in (B : Set Euc), (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2 ≤
          (2 * R) ^ 2 * (4 * (1 / ((N : ℝ) + 1)) * V) :=
        hpoin.trans (by gcongr)
      have hstep : Cφ * ((∫ x in (B : Set Euc),
          (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2) / (4 * r)) ≤
          A * (1 / ((N : ℝ) + 1)) := by
        calc Cφ * ((∫ x in (B : Set Euc),
                (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2) / (4 * r))
            ≤ Cφ * (((2 * R) ^ 2 * (4 * (1 / ((N : ℝ) + 1)) * V)) / (4 * r)) := by gcongr
          _ = (Cφ * (2 * R) ^ 2 * 4 * V / (4 * r)) * (1 / ((N : ℝ) + 1)) := by ring
          _ ≤ A * (1 / ((N : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : Cφ * (2 * R) ^ 2 * 4 * V / (4 * r) ≤
                  (Cφ + 1) * (2 * R) ^ 2 * 4 * V / (4 * r) := by gcongr; linarith
              dsimp [A]; linarith
      have hN_lt : A * (1 / ((N : ℝ) + 1)) < η / 2 := by
        rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        have h1 : A * (2 / η) < (N : ℝ) + 1 := hN.trans (by linarith)
        have h2 := mul_lt_mul_of_pos_right h1 (half_pos hη)
        have hcancel : A * (2 / η) * (η / 2) = A := by field_simp [hη.ne']
        linarith
      exact hstep.trans_lt hN_lt
    calc |I k| ≤ Cφ * (r * V) + Cφ * ((∫ x in (B : Set Euc),
            (W1p.value (u' k) x - W1p.value hk_harm x) ^ 2) / (4 * r)) := by linarith
      _ < η / 2 + η / 2 := add_lt_add hterm1 hterm2
      _ = η := by ring
  have hI_to_u₀ : Tendsto I atTop (nhds (∫ x in (B : Set Euc), fφ x * u₀ x)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let δ' : ℝ := η / ((Cφ + 1) * (V + 1))
    have hδ' : 0 < δ' := by positivity
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif δ' hδ')
    refine ⟨N, fun k hk ↦ ?_⟩
    have hIk_rep : I k =
        ∫ x in (B : Set Euc), fφ x * preciseRepresentative volume (W1p.value (u (ψ k))) x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_restrictL_ae hB_le (u (ψ k)),
        ae_restrict_of_ae_restrict_of_subset hB_le
          (W1p.ae_eq_preciseRepresentative (u (ψ k)))] with x h1 h2
      rw [h1, h2]
    have hcont_k : ContinuousOn (preciseRepresentative volume (W1p.value (u (ψ k))))
        (Metric.closedBall (0 : Euc) R) :=
      (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer
        (hσ_meas (ψ k)) (hσ_bdd (ψ k)) (hu_min (ψ k))).mono (Metric.closedBall_subset_ball hR1)
    have hint_k : Integrable (fun x ↦ fφ x * preciseRepresentative volume (W1p.value (u (ψ k))) x)
        (volume.restrict (B : Set Euc)) :=
      ((fφ.continuous.continuousOn.mul hcont_k).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    have hint_u₀ : Integrable (fun x ↦ fφ x * u₀ x) (volume.restrict (B : Set Euc)) :=
      ((fφ.continuous.continuousOn.mul hu₀_cont).integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    rw [Real.dist_eq, hIk_rep, ← integral_sub hint_k hint_u₀]
    have hsub_le :
        |∫ x in (B : Set Euc), (fφ x * preciseRepresentative volume (W1p.value (u (ψ k))) x -
          fφ x * u₀ x)| ≤ Cφ * δ' * V := by
      calc |∫ x in (B : Set Euc), (fφ x * preciseRepresentative volume (W1p.value (u (ψ k))) x -
              fφ x * u₀ x)|
          ≤ ∫ x in (B : Set Euc), |fφ x * preciseRepresentative volume (W1p.value (u (ψ k))) x -
              fφ x * u₀ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in (B : Set Euc), (Cφ * δ' : ℝ) := by
            refine integral_mono_ae (hint_k.sub hint_u₀).abs (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            have hxk : |preciseRepresentative volume (W1p.value (u (ψ k))) x - u₀ x| ≤ δ' := by
              have hdist := hN k hk x (Metric.ball_subset_closedBall hx)
              rw [Real.dist_eq, abs_sub_comm] at hdist
              exact hdist.le
            rw [← mul_sub, abs_mul]
            exact mul_le_mul (hCφ x) hxk (abs_nonneg _) hCφ0
        _ = Cφ * δ' * V := by
            rw [setIntegral_const, smul_eq_mul]
            dsimp [B, V]; rw [coe_ballOpen]; ring
    refine hsub_le.trans_lt ?_
    have hC_lt : Cφ * V < (Cφ + 1) * (V + 1) := by nlinarith
    have hpos : 0 < (Cφ + 1) * (V + 1) := by positivity
    calc Cφ * δ' * V = (Cφ * V) * (η / ((Cφ + 1) * (V + 1))) := by dsimp [δ']; ring
      _ < ((Cφ + 1) * (V + 1)) * (η / ((Cφ + 1) * (V + 1))) :=
          mul_lt_mul_of_pos_right hC_lt (div_pos hη hpos)
      _ = η := by field_simp [hpos.ne']
  exact tendsto_nhds_unique hI_to_u₀ hI_to_zero

end FlatnessHelpers

section Flatness

variable (n : ℕ)
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Universal flatness of normalized nonnegative local energy minimizers.**
Given `ε > 0`, there exists `δ > 0` depending only on `n` and `ε` such that every local energy
minimizer `u ∈ W^{1,2}(B_1(0))` of a jointly measurable potential `σ` bounded by `δ`, satisfying
`0 ≤ u ≤ 1` a.e. on `B_1(0)` and `uRep(0) = 0`, obeys `uRep(x) ≤ ε` on `closedBall 0 (1 / 2)`. -/
theorem exists_delta_flatness_of_nonneg_minimizer {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ},
        Measurable (Function.uncurry σ) →
        (∀ x t, |σ x t| ≤ δ) →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
            0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
          preciseRepresentative volume (W1p.value u) 0 = 0 →
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
            preciseRepresentative volume (W1p.value u) x ≤ ε := by
  by_contra hnot
  have hbad : ∀ k : ℕ,
      ∃ (σ : Euc → ℝ → ℝ) (u : W1p volume (ballOpen (0 : Euc) 1) 2) (x : Euc),
        Measurable (Function.uncurry σ) ∧
        (∀ y t, |σ y t| ≤ 1 / ((k : ℝ) + 1)) ∧
        IsLocalEnergyMinimizer σ u ∧
        (∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
          0 ≤ W1p.value u y ∧ W1p.value u y ≤ 1) ∧
        preciseRepresentative volume (W1p.value u) 0 = 0 ∧
        x ∈ Metric.closedBall (0 : Euc) (1 / 2) ∧
        ε < preciseRepresentative volume (W1p.value u) x := by
    intro k
    have hδk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    push Not at hnot
    obtain ⟨σ, hσ_m, hσ_b, u, hu_m, hu_r, hu_0, x, hx_m, hx_gt⟩ := hnot (1 / ((k : ℝ) + 1)) hδk
    exact ⟨σ, u, x, hσ_m, hσ_b, hu_m, hu_r, hu_0, hx_m, hx_gt⟩
  choose σ u x hσ_meas hσ_bdd hu_min hu_range hu_zero hx_mem hx_gt using hbad
  have hσ_one : ∀ k y t, |σ k y t| ≤ 1 := fun k y t ↦
    (hσ_bdd k y t).trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  let L : ℝ := √(volume.real (Metric.ball (0 : Euc) 1))
  have hul2 : ∀ k, ∫ y in Metric.ball (0 : Euc) 1, W1p.value (u k) y ^ 2 ≤ L ^ 2 := by
    intro k
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc) 1)) :=
      isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
    have hsq_le : ∫ y in Metric.ball (0 : Euc) 1, W1p.value (u k) y ^ 2 ≤
        ∫ y in Metric.ball (0 : Euc) 1, (1 : ℝ) := by
      refine integral_mono_ae (Lp.memLp (W1p.value (u k))).integrable_sq (integrable_const 1) ?_
      filter_upwards [hu_range k] with y ⟨h0, h1⟩
      nlinarith
    exact hsq_le.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.sq_sqrt measureReal_nonneg])
  obtain ⟨_, -, ψ, hψ, u₀, hu₀_cont, hunif, -, -⟩ :=
    exists_subseq_tendstoUniformlyOn_closedBall_of_isLocalEnergyMinimizer
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      (Real.sqrt_nonneg _) zero_le_one hσ_meas hσ_one hu_min hul2
  have hu₀_zero : u₀ 0 = 0 := by
    have hlim := hunif.tendsto_at (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 3 / 4))
    have hconst : (fun k ↦ preciseRepresentative volume (W1p.value (u (ψ k))) 0) = fun _ ↦ 0 := by
      ext k; exact hu_zero (ψ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hu₀_nonneg : ∀ y ∈ Metric.closedBall (0 : Euc) (3 / 4), 0 ≤ u₀ y := fun y hy ↦
    ge_of_tendsto (hunif.tendsto_at hy) (Filter.Eventually.of_forall fun k ↦
      preciseRepresentative_nonneg_of_ae_nonneg (hσ_meas (ψ k)) (hσ_one (ψ k))
        (hu_min (ψ k)) ((hu_range (ψ k)).mono fun _ h ↦ h.1) y
        (Metric.closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1) hy))
  have hu₀_harm : HarmonicOnNhd u₀ (Metric.ball (0 : Euc) (3 / 4)) :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume)
      (Ω := ballOpen (0 : Euc) (3 / 4))
      (hu₀_cont.mono Metric.ball_subset_closedBall)).2
      (weaklyHarmonicOn_of_tendstoUniformlyOn_closedBall
        (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
        hσ_meas hσ_bdd hu_min hψ hu₀_cont hunif)
  have hu₀_eq_zero : EqOn u₀ 0 (Metric.ball (0 : Euc) (3 / 4)) :=
    TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen
      Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
      (convex_ball (0 : Euc) (3 / 4)).isPreconnected hu₀_harm
      (fun z hz ↦ hu₀_nonneg z (Metric.ball_subset_closedBall hz)) hu₀_zero
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε))
  let y₀ : Euc := x (ψ N)
  have hy₀_ball : y₀ ∈ Metric.ball (0 : Euc) (3 / 4) :=
    Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4) (hx_mem (ψ N))
  have hdist : dist (u₀ y₀) (preciseRepresentative volume (W1p.value (u (ψ N))) y₀) < ε / 2 :=
    hN N le_rfl y₀ (Metric.ball_subset_closedBall hy₀_ball)
  rw [hu₀_eq_zero hy₀_ball, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hdist
  have hpos : ε < preciseRepresentative volume (W1p.value (u (ψ N))) y₀ := hx_gt (ψ N)
  rw [abs_of_pos (hε.trans hpos)] at hdist
  linarith

/-- Autonomous specialization of universal flatness for measurable potentials `σ : ℝ → ℝ`. -/
theorem exists_delta_flatness_autonomous {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {σ : ℝ → ℝ},
        Measurable σ →
        (∀ t, |σ t| ≤ δ) →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer (fun _ ↦ σ) u →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
            0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
          preciseRepresentative volume (W1p.value u) 0 = 0 →
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
            preciseRepresentative volume (W1p.value u) x ≤ ε := by
  obtain ⟨δ, hδ, hflat⟩ := exists_delta_flatness_of_nonneg_minimizer n hε
  exact ⟨δ, hδ, fun {σ} hσ_meas hσ_bdd {u} hu hu_range hu_zero ↦
    hflat (σ := fun _ ↦ σ) (hσ_meas.comp measurable_snd) (fun _ t ↦ hσ_bdd t) hu hu_range hu_zero⟩

end Flatness

/-! ### 3. Lipschitz Growth at Zero Points and the Free Boundary -/

section LipschitzHelpers

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma ballOpen_quarter_le_ballOpen_three_quarters {x₀ : Euc}
    (hx₀ : x₀ ∈ Metric.ball (0 : Euc) (1 / 2)) :
    ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) := by
  intro y hy
  simp only [Metric.mem_ball] at hx₀ hy ⊢
  calc dist y 0 ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
    _ < 1 / 4 + 1 / 2 := add_lt_add hy hx₀
    _ = 3 / 4 := by norm_num

private lemma dyadic_bound_of_normalized_flat {δ : ℝ}
    (hflat : ∀ {σ : Euc → ℝ → ℝ},
      Measurable (Function.uncurry σ) →
      (∀ x t, |σ x t| ≤ δ) →
      ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
        IsLocalEnergyMinimizer σ u →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
          0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
        preciseRepresentative volume (W1p.value u) 0 = 0 →
        ∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
          preciseRepresentative volume (W1p.value u) x ≤ 1 / 2)
    {σ : Euc → ℝ → ℝ} (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ δ)
    {v : W1p volume (ballOpen (0 : Euc) 1) 2} (hv_min : IsLocalEnergyMinimizer σ v)
    (hv_range : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
      0 ≤ W1p.value v x ∧ W1p.value v x ≤ 1)
    (hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0) :
    ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : Euc) ((2⁻¹ : ℝ) ^ k),
      preciseRepresentative volume (W1p.value v) y ≤ (2⁻¹ : ℝ) ^ k := by
  have hv_nn : ∀ y ∈ Metric.ball (0 : Euc) 1,
      0 ≤ preciseRepresentative volume (W1p.value v) y :=
    preciseRepresentative_nonneg_of_ae_nonneg hσ_meas hσ_bdd hv_min
      (hv_range.mono fun _ h ↦ h.1)
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [pow_zero] at hy ⊢
    exact preciseRepresentative_le_of_ae_le hσ_meas hσ_bdd hv_min
      (hv_range.mono fun _ h ↦ h.2) y hy
  | succ k ih =>
    let r : ℝ := (2⁻¹ : ℝ) ^ k
    have hr_pos : 0 < r := pow_pos (by norm_num) k
    have hball_r : ballOpen (0 : Euc) r ≤ ballOpen (0 : Euc) 1 :=
      ballOpen_mono (pow_le_one₀ (by norm_num) (by norm_num))
    let vk := rescaleW1p (0 : Euc) hr_pos hr_pos (W1p.restrictL hball_r v)
    let σk : Euc → ℝ → ℝ := fun y t ↦ (r / r) ^ 2 * σ ((0 : Euc) + r • y) (r * t)
    have hσk_meas : Measurable (Function.uncurry σk) :=
      measurable_rescaledPotential hσ_meas 0 r r
    have hσk_bdd : ∀ y t, |σk y t| ≤ δ := fun y t ↦ by
      dsimp [σk]; rw [div_self hr_pos.ne', one_pow, one_mul]; exact hσ_bdd _ _
    have hvk_min : IsLocalEnergyMinimizer σk vk :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL 0 hr_pos hr_pos hball_r hv_min
    have hvk_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value vk y ∧ W1p.value vk y ≤ 1 := by
      have hres_ae : W1p.value (W1p.restrictL hball_r v) =ᵐ[volume.restrict (Metric.ball 0 r)]
          preciseRepresentative volume (W1p.value v) :=
        (W1p.value_restrictL_ae hball_r v).trans
          (ae_restrict_of_ae_restrict_of_subset hball_r (W1p.ae_eq_preciseRepresentative v))
      have hpull := ae_affineMap_open (0 : Euc) hr_pos (U := ballOpen (0 : Euc) 1)
        (V := ballOpen (0 : Euc) r) (mapsTo_affineMap_ball (0 : Euc) hr_pos) hres_ae
      filter_upwards [value_rescaleW1p_ae (0 : Euc) hr_pos hr_pos (W1p.restrictL hball_r v),
        hpull, ae_restrict_mem measurableSet_ball] with y h1 h2 hy
      rw [h1, h2]
      have hmap : (0 : Euc) + r • y ∈ Metric.ball (0 : Euc) r :=
        mapsTo_affineMap_ball (0 : Euc) hr_pos hy
      exact ⟨div_nonneg (hv_nn _ (hball_r hmap)) hr_pos.le,
        (div_le_one hr_pos).2 (ih _ hmap)⟩
    have hvk_zero : preciseRepresentative volume (W1p.value vk) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ_meas hσ_bdd hv_min (0 : Euc) hr_pos hr_pos hball_r
        (Metric.mem_ball_self one_pos), smul_zero, add_zero, hv_zero, zero_div]
    have hvk_half := hflat hσk_meas hσk_bdd hvk_min hvk_range hvk_zero
    intro y hy
    let z : Euc := r⁻¹ • y
    have hz_norm : ‖z‖ < 1 / 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      calc r⁻¹ * ‖y‖ < r⁻¹ * ((2⁻¹ : ℝ) ^ (k + 1)) :=
            mul_lt_mul_of_pos_left hy (inv_pos.2 hr_pos)
        _ = 1 / 2 := by
            dsimp [r]
            rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (by norm_num)), one_mul]
            norm_num
    have hz_closed : z ∈ Metric.closedBall (0 : Euc) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm.le
    have hz_ball1 : z ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hscale_z : (0 : Euc) + r • z = y := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hrep_z :
        preciseRepresentative volume (W1p.value vk) z =
          preciseRepresentative volume (W1p.value v) y / r :=
      (preciseRepresentative_rescaleW1p_eq hσ_meas hσ_bdd hv_min
        (0 : Euc) hr_pos hr_pos hball_r hz_ball1).trans (by rw [hscale_z])
    have hle_half : preciseRepresentative volume (W1p.value v) y / r ≤ 1 / 2 := by
      rw [← hrep_z]; exact hvk_half z hz_closed
    calc preciseRepresentative volume (W1p.value v) y
        ≤ (1 / 2 : ℝ) * r := (div_le_iff₀ hr_pos).1 hle_half
      _ = (2⁻¹ : ℝ) ^ (k + 1) := by dsimp [r]; rw [pow_succ]; ring

end LipschitzHelpers

section LipschitzAtFreeBoundary

variable (n : ℕ)
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Lipschitz growth at an interior zero point** of a nonnegative local energy minimizer of a
jointly measurable bounded potential: for every `x₀ ∈ B_{1/2}(0)` with `uRep(x₀) = 0` and every
`x ∈ B_{1/4}(x₀)`, `|uRep(x)| ≤ C (M_u + √M) ‖x - x₀‖`, where `C > 0` depends only on `n`. -/
theorem exists_lipschitz_at_zero_point :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {M M_u : ℝ},
        Measurable (Function.uncurry σ) →
        (∀ x t, |σ x t| ≤ M) →
        0 ≤ M →
        0 ≤ M_u →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer σ u →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
            0 ≤ W1p.value u x) →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)),
            W1p.value u x ≤ M_u) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))},
            x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) →
            preciseRepresentative volume (W1p.value u) x₀ = 0 →
            ∀ x ∈ Metric.ball x₀ (1 / 4),
              |preciseRepresentative volume (W1p.value u) x| ≤ C * (M_u + √M) * ‖x - x₀‖ := by
  obtain ⟨δ, hδ, hflat⟩ :=
    exists_delta_flatness_of_nonneg_minimizer n (by norm_num : (0 : ℝ) < 1 / 2)
  let C : ℝ := 8 * max 1 (√(δ⁻¹))
  have hC : 0 < C := by
    have h1 : (1 : ℝ) ≤ max 1 (√(δ⁻¹)) := le_max_left _ _
    dsimp [C]; linarith
  refine ⟨C, hC, fun {σ M M_u} hσ_meas hσ_bdd hM hMu {u} hu hu_nn hu_le {x₀} hx₀ hu_zero x hx ↦
    ?_⟩
  have hball34 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) :=
    ballOpen_quarter_le_ballOpen_three_quarters hx₀
  have hball1 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) 1 :=
    hball34.trans (ballOpen_mono (by norm_num))
  let K : ℝ := M_u + √(δ⁻¹ * M)
  have hK0 : 0 ≤ K := add_nonneg hMu (Real.sqrt_nonneg _)
  have hK_le : K ≤ max 1 (√(δ⁻¹)) * (M_u + √M) := by
    dsimp [K]
    rw [Real.sqrt_mul (inv_nonneg.2 hδ.le) M, mul_add]
    exact add_le_add (le_mul_of_one_le_left hMu (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg M))
  rcases hK0.eq_or_lt with hK_eq | hK_pos
  · have hMu0 : M_u = 0 := by linarith [Real.sqrt_nonneg (δ⁻¹ * M)]
    have hu_cont : ContinuousOn (preciseRepresentative volume (W1p.value u))
        (Metric.ball (0 : Euc) (3 / 4)) :=
      (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu).mono
        (Metric.ball_subset_ball (by norm_num))
    have hae_zero : preciseRepresentative volume (W1p.value u) =ᵐ[
        volume.restrict (Metric.ball (0 : Euc) (3 / 4))] (0 : Euc → ℝ) := by
      have h34_sub : Metric.ball (0 : Euc) (3 / 4) ⊆ Metric.ball (0 : Euc) 1 :=
        Metric.ball_subset_ball (by norm_num)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset h34_sub
          (W1p.ae_eq_preciseRepresentative u),
        ae_restrict_of_ae_restrict_of_subset h34_sub hu_nn, hu_le] with y h1 h2 h3
      rw [← h1, Pi.zero_apply]
      linarith
    have hux0 : preciseRepresentative volume (W1p.value u) x = 0 :=
      eqOn_open_of_continuousOn_of_ae_eq Metric.isOpen_ball hu_cont continuousOn_const
        hae_zero x (hball34 hx)
    rw [hux0, abs_zero]
    positivity
  · have hq : (0 : ℝ) < 1 / 4 := by norm_num
    let v := rescaleW1p x₀ hq hK_pos (W1p.restrictL hball1 u)
    let σ' : Euc → ℝ → ℝ := fun y t ↦ ((1 / 4 : ℝ) / K) ^ 2 * σ (x₀ + (1 / 4 : ℝ) • y) (K * t)
    have hσ'_meas : Measurable (Function.uncurry σ') :=
      measurable_rescaledPotential hσ_meas x₀ (1 / 4) K
    have hσ'_bdd : ∀ y t, |σ' y t| ≤ δ := by
      intro y t
      dsimp [σ']
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hM_le : M ≤ δ * K ^ 2 := by
        have hsqrt_le : √(δ⁻¹ * M) ≤ K := by dsimp [K]; linarith
        have hsq : δ⁻¹ * M ≤ K ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
          rwa [Real.sq_sqrt (mul_nonneg (inv_nonneg.2 hδ.le) hM)] at h1
        have h2 := mul_le_mul_of_nonneg_left hsq hδ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at h2
      have hdiv_le : M / K ^ 2 ≤ δ := (div_le_iff₀ (sq_pos_of_pos hK_pos)).2 hM_le
      calc ((1 / 4 : ℝ) / K) ^ 2 * |σ (x₀ + (1 / 4 : ℝ) • y) (K * t)|
          ≤ ((1 / 4 : ℝ) / K) ^ 2 * M :=
            mul_le_mul_of_nonneg_left (hσ_bdd _ _) (sq_nonneg _)
        _ = (1 / 16 : ℝ) * (M / K ^ 2) := by ring
        _ ≤ 1 * δ := mul_le_mul (by norm_num) hdiv_le (div_nonneg hM (sq_nonneg _)) zero_le_one
        _ = δ := one_mul δ
    have hv_min : IsLocalEnergyMinimizer σ' v :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL x₀ hq hK_pos hball1 hu
    have hv_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value v y ∧ W1p.value v y ≤ 1 := by
      have hu_on_q : ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (1 / 4)),
          0 ≤ W1p.value (W1p.restrictL hball1 u) z ∧
            W1p.value (W1p.restrictL hball1 u) z ≤ M_u := by
        filter_upwards [W1p.value_restrictL_ae hball1 u,
          ae_restrict_of_ae_restrict_of_subset hball1 hu_nn,
          ae_restrict_of_ae_restrict_of_subset hball34 hu_le] with z h1 h2 h3
        rw [h1]
        exact ⟨h2, h3⟩
      have hpull := ae_affineMap_open x₀ hq (U := ballOpen (0 : Euc) 1)
        (V := ballOpen x₀ (1 / 4)) (mapsTo_affineMap_ball x₀ hq) hu_on_q
      filter_upwards [value_rescaleW1p_ae x₀ hq hK_pos (W1p.restrictL hball1 u),
        hpull] with y h1 ⟨h2, h3⟩
      rw [h1]
      have hMu_le_K : M_u ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg (δ⁻¹ * M)]
      exact ⟨div_nonneg h2 hK_pos.le, (div_le_one hK_pos).2 (h3.trans hMu_le_K)⟩
    have hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ_meas hσ_bdd hu x₀ hq hK_pos hball1
        (Metric.mem_ball_self one_pos), smul_zero, add_zero, hu_zero, zero_div]
    have hdyadic := dyadic_bound_of_normalized_flat hflat hσ'_meas hσ'_bdd hv_min hv_range hv_zero
    have hv_lin : ∀ y ∈ Metric.ball (0 : Euc) 1,
        preciseRepresentative volume (W1p.value v) y ≤ 2 * ‖y‖ := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [hy0, hv_zero]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
        have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        obtain ⟨k, hk_le, hk_lt⟩ := exists_dyadic_le_lt (by norm_num : (2⁻¹ : ℝ) < 1) hy_pos hy_lt
        have hy_k : y ∈ Metric.ball (0 : Euc) ((2⁻¹ : ℝ) ^ k) := by
          simpa [Metric.mem_ball, dist_zero_right] using hk_lt
        calc preciseRepresentative volume (W1p.value v) y
            ≤ (2⁻¹ : ℝ) ^ k := hdyadic k y hy_k
          _ = 2 * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ 2 * ‖y‖ := by linarith
    let y : Euc := (4 : ℝ) • (x - x₀)
    have hy_norm : ‖y‖ = 4 * ‖x - x₀‖ := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hy_ball : y ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hy_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    have hscale_y : x₀ + (1 / 4 : ℝ) • y = x := by
      dsimp [y]; rw [smul_smul]; norm_num
    have hrep_y :
        preciseRepresentative volume (W1p.value v) y =
          preciseRepresentative volume (W1p.value u) x / K :=
      (preciseRepresentative_rescaleW1p_eq hσ_meas hσ_bdd hu x₀ hq hK_pos hball1 hy_ball).trans
        (by rw [hscale_y])
    have hu_x_le : preciseRepresentative volume (W1p.value u) x ≤ 8 * K * ‖x - x₀‖ := by
      have h1 : preciseRepresentative volume (W1p.value u) x / K ≤ 2 * ‖y‖ := by
        rw [← hrep_y]; exact hv_lin y hy_ball
      have h2 := (div_le_iff₀ hK_pos).1 h1
      rw [hy_norm] at h2
      linarith
    have hu_x_nn : 0 ≤ preciseRepresentative volume (W1p.value u) x :=
      preciseRepresentative_nonneg_of_ae_nonneg hσ_meas hσ_bdd hu hu_nn x (hball1 hx)
    rw [abs_of_nonneg hu_x_nn]
    calc preciseRepresentative volume (W1p.value u) x
        ≤ 8 * K * ‖x - x₀‖ := hu_x_le
      _ ≤ 8 * (max 1 (√(δ⁻¹)) * (M_u + √M)) * ‖x - x₀‖ := by gcongr
      _ = C * (M_u + √M) * ‖x - x₀‖ := by dsimp [C]; ring

/-- **Optimal Lipschitz regularity at one-phase free-boundary points.**
For any nonnegative local energy minimizer `u ∈ W^{1,2}(B_1(0))` of a measurable bounded
autonomous potential `σ : ℝ → ℝ` with `|σ| ≤ M` and `u ≤ M_u` a.e. on `B_{3/4}(0)`, and any
free-boundary point `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)`, there holds
`|uRep(x)| ≤ C (M_u + √M) ‖x - x₀‖` for all `x ∈ B_{1/4}(x₀)`, where `C > 0` depends only
on `n`. -/
theorem exists_lipschitz_at_freeBoundary :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M M_u : ℝ},
        Measurable σ →
        (∀ t, |σ t| ≤ M) →
        0 ≤ M →
        0 ≤ M_u →
        ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
          IsLocalEnergyMinimizer (fun _ ↦ σ) u →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
            0 ≤ W1p.value u x) →
          (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)),
            W1p.value u x ≤ M_u) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))},
            x₀ ∈ frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
              Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) →
            ∀ x ∈ Metric.ball x₀ (1 / 4),
              |preciseRepresentative volume (W1p.value u) x| ≤ C * (M_u + √M) * ‖x - x₀‖ := by
  obtain ⟨C, hC, hlip⟩ := exists_lipschitz_at_zero_point n
  refine ⟨C, hC, fun {σ M M_u} hσ_meas hσ_bdd hM hMu {u} hu hu_nn hu_le {x₀} hx₀ x hx ↦ ?_⟩
  have hσ'_meas : Measurable (Function.uncurry fun _ : Euc ↦ σ) :=
    hσ_meas.comp measurable_snd
  have hx₀_ball1 : x₀ ∈ (ballOpen (0 : Euc) 1 : Set Euc) :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx₀.2
  have hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0 :=
    preciseRepresentative_eq_zero_of_mem_frontier_pos
      hσ'_meas (fun _ t ↦ hσ_bdd t) hu hu_nn hx₀_ball1 hx₀.1
  exact hlip hσ'_meas (fun _ t ↦ hσ_bdd t) hM hMu hu hu_nn hu_le hx₀.2 hu_zero x hx

end LipschitzAtFreeBoundary

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

variable (n : ℕ)
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma ae_value_zero_eq_zero :
    (W1p.value (0 : W1p volume (ballOpen (0 : Euc) 1) 2) : Euc → ℝ) =ᵐ[
      volume.restrict (Metric.ball (0 : Euc) 1)] 0 := by
  have h0 : W1p.value (0 : W1p volume (ballOpen (0 : Euc) 1) 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  rw [h0]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : Euc) 1))

private lemma preciseRepresentative_zero_eq_zero {x : Euc} (hx : x ∈ Metric.ball (0 : Euc) 1) :
    preciseRepresentative volume
      (W1p.value (0 : W1p volume (ballOpen (0 : Euc) 1) 2)) x = 0 :=
  abs_nonpos_iff.1 <| preciseRepresentative_abs_le_of_ae_abs_le (Omega := ballOpen (0 : Euc) 1)
    (σ := fun _ _ ↦ (0 : ℝ)) (M := 0) measurable_const (fun _ _ ↦ by simp)
    isLocalEnergyMinimizer_zero_zero (B := 0)
    ((ae_value_zero_eq_zero n).mono fun _ hy ↦ by rw [hy]; simp) x hx

/-- Non-vacuity witness for universal flatness: for any `ε > 0`, the zero minimizer `u = 0` with
zero potential satisfies every hypothesis and conclusion of `exists_delta_flatness_autonomous`. -/
theorem exists_flatness_witness_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      let u0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 := 0
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u0 ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u0 x ∧ W1p.value u0 x ≤ 1) ∧
      preciseRepresentative volume (W1p.value u0) 0 = 0 ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
        preciseRepresentative volume (W1p.value u0) x ≤ ε := by
  obtain ⟨δ, hδ, hflat⟩ := exists_delta_flatness_autonomous n hε
  let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
  have hrange : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
      0 ≤ W1p.value u0 x ∧ W1p.value u0 x ≤ 1 :=
    (ae_value_zero_eq_zero n).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hzero : preciseRepresentative volume (W1p.value u0) 0 = 0 :=
    preciseRepresentative_zero_eq_zero n (Metric.mem_ball_self one_pos)
  exact ⟨δ, hδ, isLocalEnergyMinimizer_zero_zero, hrange, hzero,
    hflat measurable_const (fun _ ↦ by simpa using hδ.le)
      isLocalEnergyMinimizer_zero_zero hrange hzero⟩

/-- Non-vacuity witness for interior zero-point Lipschitz growth: the zero minimizer `u = 0` at
`x₀ = 0 ∈ B_{1/2}(0)` inhabits every hypothesis and conclusion of
`exists_lipschitz_at_zero_point`. -/
theorem exists_lipschitz_at_zero_point_witness_zero :
    ∃ C : ℝ, 0 < C ∧
      let u0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 := 0
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u0 ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
      preciseRepresentative volume (W1p.value u0) 0 = 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4),
        |preciseRepresentative volume (W1p.value u0) x| ≤ C * (0 + √(0 : ℝ)) * ‖x - 0‖ := by
  obtain ⟨C, hC, hlip⟩ := exists_lipschitz_at_zero_point n
  let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
  have hnn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u0 x :=
    (ae_value_zero_eq_zero n).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hle : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) (3 / 4)), W1p.value u0 x ≤ 0 :=
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num))
      (ae_value_zero_eq_zero n)).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hzero : preciseRepresentative volume (W1p.value u0) 0 = 0 :=
    preciseRepresentative_zero_eq_zero n (Metric.mem_ball_self one_pos)
  exact ⟨C, hC, isLocalEnergyMinimizer_zero_zero, Metric.mem_ball_self (by norm_num), hzero,
    hlip measurable_const (fun _ _ ↦ by simp) le_rfl le_rfl
      isLocalEnergyMinimizer_zero_zero hnn hle (Metric.mem_ball_self (by norm_num)) hzero⟩

/-- Baseline check that the zero local energy minimizer satisfies the Lipschitz bound of
`exists_lipschitz_at_freeBoundary`. -/
theorem isLocalEnergyMinimizer_zero_satisfies_lipschitz_at_freeBoundary :
    ∃ C : ℝ, 0 < C ∧
      let u0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 := 0
      ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))},
        x₀ ∈ frontier {x | 0 < preciseRepresentative volume (W1p.value u0) x} ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) →
        ∀ x ∈ Metric.ball x₀ (1 / 4),
          |preciseRepresentative volume (W1p.value u0) x| ≤ C * (0 + √(0 : ℝ)) * ‖x - x₀‖ := by
  obtain ⟨C, hC, hlip⟩ := exists_lipschitz_at_freeBoundary n
  let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
  have hnn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u0 x :=
    (ae_value_zero_eq_zero n).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hle : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) (3 / 4)), W1p.value u0 x ≤ 0 :=
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num))
      (ae_value_zero_eq_zero n)).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  exact ⟨C, hC, fun hx₀ x hx ↦
    hlip measurable_const (fun _ ↦ by simp) le_rfl le_rfl
      isLocalEnergyMinimizer_zero_zero hnn hle hx₀ x hx⟩

end NonVacuity

end Papers.arxiv_2508_14736

end
