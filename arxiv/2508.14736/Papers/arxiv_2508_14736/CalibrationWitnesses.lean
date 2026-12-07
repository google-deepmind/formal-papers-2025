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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.ModulusOfContinuity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# One-Dimensional `C¹` Calibration Principle and Free-Boundary Witnesses

This module establishes a one-dimensional `C¹` calibration principle for `W^{1,2}` local energy
minimizers on `B_1(0) ⊂ ℝ^{n + 1}` and constructs explicit nontrivial one-phase free-boundary
local minimizer witnesses for Sections 4 and 5 of *Borderline regularity in singular free boundary
problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean axioms.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_of_oneDim_calibration`: 1D `C¹` calibration
  theorem proving `IsLocalEnergyMinimizer (fun _ ↦ σ) u` on `B_1(0)` when `G' = √(2 σ)` and
  `(1 / 2) ‖∇u‖² + σ(u) = √(2 σ(u)) ⟪∇u, e₀⟫_ℝ` almost everywhere.
* `Papers.«arxiv-2508.14736».exists_w1p_of_oneDim_c1`: builds a `W^{1,2}(B_1(0))` element from any
  globally `C¹` one-dimensional profile `x ↦ ψ (x 0)`, with exact value, weak gradient, and
  precise representative.
* `Papers.«arxiv-2508.14736».quadPotential`,
  `Papers.«arxiv-2508.14736».exists_nonneg_freeBoundary_c1_witness`: explicit quadratic one-phase
  free-boundary local minimizer `(max (x 0) 0)²` with `0 ∈ ∂{u > 0} ∩ B_{1/2}(0)`.
* `Papers.«arxiv-2508.14736».cubicPotential`,
  `Papers.«arxiv-2508.14736».exists_nonneg_freeBoundary_c2_witness`: explicit cubic one-phase
  free-boundary local minimizer `(max (x 0) 0)³` for an `o(t)` potential.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Set Topology TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Part 1: One-Dimensional `C¹` Calibration Principle and 1D `C¹` Builder -/

section Calibration

variable {n : ℕ}

private abbrev eZero (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

private lemma norm_eZero (n : ℕ) : ‖eZero n‖ = 1 := by
  simp [eZero]

private lemma inner_eZero_right (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, eZero n⟫_ℝ = x 0 := by
  simp [eZero, EuclideanSpace.inner_single_right]

private lemma inner_eZero_left (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪eZero n, x⟫_ℝ = x 0 := by
  rw [real_inner_comm, inner_eZero_right]

private lemma two_ne_top_enn : (2 : ℝ≥0∞) ≠ ∞ := by norm_num

private lemma hasDerivAt_piecewise_join {f g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (hg₁ : HasDerivWithinAt g₁ d (Iic a) a) (hg₂ : HasDerivWithinAt g₂ d (Ici a) a)
    (heq₁ : ∀ᶠ x in 𝓝[Iic a] a, f x = g₁ x) (heq₂ : ∀ᶠ x in 𝓝[Ici a] a, f x = g₂ x)
    (hf₁ : f a = g₁ a) (hf₂ : f a = g₂ a) :
    HasDerivAt f d a := by
  have h1 : HasDerivWithinAt f d (Iic a) a := hg₁.congr_of_eventuallyEq heq₁ hf₁
  have h2 : HasDerivWithinAt f d (Ici a) a := hg₂.congr_of_eventuallyEq heq₂ hf₂
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact h1.union h2

private lemma setIntegral_inner_gradient_contDiffComp_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {G : ℝ → ℝ} {L : ℝ≥0} (hG : ContDiff ℝ 1 G) (hL : ∀ t, ‖deriv G t‖₊ ≤ L) (hG0 : G 0 = 0)
    {u v : W1p volume Omega 2} (hvu : v - u ∈ w1p0Submodule volume Omega 2) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 v) x, eZero n⟫_ℝ) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 u) x, eZero n⟫_ℝ := by
  have hΩ_ne : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ_ne
  have hmem_cl : v - u ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
    rw [← coe_w1p0Submodule]
    exact hvu
  obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.1 hmem_cl
  choose φ hφ using hw_mem
  let vk : ℕ → W1p volume Omega 2 := fun k ↦ u + W1p.ofTestFunctionₗ volume Omega 2 (φ k)
  have hvk_lim : Tendsto vk atTop (𝓝 v) := by
    have h1 : Tendsto (fun k ↦ u + w k) atTop (𝓝 (u + (v - u))) :=
      tendsto_const_nhds.add hw_lim
    simpa [vk, hφ, add_sub_cancel] using h1
  have hval_lim : Tendsto (fun k ↦ W1p.value (vk k)) atTop (𝓝 (W1p.value v)) := by
    simpa [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).continuous.tendsto v |>.comp hvk_lim
  have hgrad_lim : Tendsto (fun k ↦ W1p.gradient (vk k)) atTop (𝓝 (W1p.gradient v)) := by
    simpa [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)).continuous.tendsto v |>.comp hvk_lim
  have hconst_int : ∀ k,
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk k)) x, eZero n⟫_ℝ) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 u) x, eZero n⟫_ℝ := by
    intro k
    let Gk := W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk k)
    let Gu := W1p.contDiffComp two_ne_top_enn hG hL hG0 u
    have hdiff_mem : Gk - Gu ∈ w1p0Submodule volume Omega 2 := by
      refine W1p.mem_w1p0Submodule_of_isCompact two_ne_top_enn (φ k).hasCompactSupport
        (φ k).tsupport_subset ?_
      filter_upwards [W1p.value_sub_ae Gk Gu,
        W1p.value_contDiffComp_ae two_ne_top_enn hG hL hG0 (vk k),
        W1p.value_contDiffComp_ae two_ne_top_enn hG hL hG0 u,
        W1p.value_add_ae u (W1p.ofTestFunctionₗ volume Omega 2 (φ k)),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) (φ k)]
        with x hsub hGk hGu hadd hphi hxK
      have hphi0 : (φ k) x = 0 := image_eq_zero_of_notMem_tsupport hxK
      rw [hsub, Pi.sub_apply, hGk, hGu, hadd, Pi.add_apply, hphi, hphi0, add_zero, sub_self]
    have hzero :
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient (Gk - Gu) x, eZero n⟫_ℝ) = 0 :=
      W1p0.setIntegral_inner_gradient_eq_zero hΩ
        ⟨Gk - Gu, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hdiff_mem⟩ (eZero n)
    have hInt_k : IntegrableOn (fun x ↦ ⟪W1p.gradient Gk x, eZero n⟫_ℝ)
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      ((Lp.memLp (W1p.gradient Gk)).inner_const (eZero n)).integrable one_le_two
    have hInt_u : IntegrableOn (fun x ↦ ⟪W1p.gradient Gu x, eZero n⟫_ℝ)
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      ((Lp.memLp (W1p.gradient Gu)).inner_const (eZero n)).integrable one_le_two
    have hsub_int :
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient Gk x, eZero n⟫_ℝ) -
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient Gu x, eZero n⟫_ℝ) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient (Gk - Gu) x, eZero n⟫_ℝ := by
      rw [← integral_sub hInt_k hInt_u]
      refine integral_congr_ae ?_
      rw [W1p.gradient_sub]
      filter_upwards [Lp.coeFn_sub (W1p.gradient Gk) (W1p.gradient Gu)] with x hx
      rw [hx, Pi.sub_apply, inner_sub_left]
    linarith
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  have hgrad_sub : Tendsto (fun j ↦ W1p.gradient (vk (ns j))) atTop (𝓝 (W1p.gradient v)) :=
    hgrad_lim.comp hns_mono.tendsto_atTop
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv le_rfl
  let I_v : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 v) x, eZero n⟫_ℝ
  let I_u : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 u) x, eZero n⟫_ℝ
  have hlim_int : Tendsto (fun j ↦
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))) x, eZero n⟫_ℝ)
      atTop (𝓝 I_v) := by
    have hterm1 : Tendsto (fun j ↦
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          deriv G (W1p.value (vk (ns j)) x) *
            ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ)
        atTop (𝓝 0) := by
      have hnorm_lim : Tendsto (fun j ↦
          (L : ℝ) * ((volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) *
            ‖W1p.gradient (vk (ns j)) - W1p.gradient v‖)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun j ↦ ‖W1p.gradient (vk (ns j)) - W1p.gradient v‖) atTop (𝓝 0) := by
          simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hgrad_sub
        simpa using (h0.const_mul _).const_mul (L : ℝ)
      refine squeeze_zero_norm (fun j ↦ ?_) hnorm_lim
      calc ‖∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              deriv G (W1p.value (vk (ns j)) x) *
                ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ‖
          ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              ‖deriv G (W1p.value (vk (ns j)) x) *
                ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              (L : ℝ) * ‖(W1p.gradient (vk (ns j)) - W1p.gradient v) x‖ := by
            have hIntR : IntegrableOn (fun x ↦
                (L : ℝ) * ‖(W1p.gradient (vk (ns j)) - W1p.gradient v) x‖)
                (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
              ((Lp.memLp (W1p.gradient (vk (ns j)) - W1p.gradient v)).norm.integrable
                one_le_two).const_mul _
            have hbound_ae : ∀ᵐ x ∂volume.restrict
                (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
                ‖deriv G (W1p.value (vk (ns j)) x) *
                  ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ‖ ≤
                (L : ℝ) * ‖(W1p.gradient (vk (ns j)) - W1p.gradient v) x‖ := by
              filter_upwards [Lp.coeFn_sub (W1p.gradient (vk (ns j))) (W1p.gradient v)] with x hx
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              have h1 : |deriv G (W1p.value (vk (ns j)) x)| ≤ (L : ℝ) := by
                simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.2 (hL (W1p.value (vk (ns j)) x))
              have h2 : |⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ| ≤
                  ‖(W1p.gradient (vk (ns j)) - W1p.gradient v) x‖ := by
                rw [hx, Pi.sub_apply]
                simpa [norm_eZero] using
                  abs_real_inner_le_norm (W1p.gradient (vk (ns j)) x - W1p.gradient v x) (eZero n)
              exact mul_le_mul h1 h2 (abs_nonneg _) L.coe_nonneg
            have hIntL : IntegrableOn (fun x ↦
                ‖deriv G (W1p.value (vk (ns j)) x) *
                  ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ‖)
                (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
              have hmeas : AEStronglyMeasurable (fun x ↦
                  ‖deriv G (W1p.value (vk (ns j)) x) *
                    ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ‖)
                  (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
                ((hG'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
                  (((Lp.aestronglyMeasurable _).sub
                    (Lp.aestronglyMeasurable _)).inner aestronglyMeasurable_const)).norm
              refine hIntR.mono' hmeas ?_
              filter_upwards [hbound_ae] with x hx
              rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact integral_mono_ae hIntL hIntR hbound_ae
        _ = (L : ℝ) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
              ‖(W1p.gradient (vk (ns j)) - W1p.gradient v) x‖ := integral_const_mul _ _
        _ ≤ (L : ℝ) *
              ((volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) *
                ‖W1p.gradient (vk (ns j)) - W1p.gradient v‖) := by
            gcongr
            have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
              (Lp.aestronglyMeasurable (W1p.gradient (vk (ns j)) - W1p.gradient v))
            have hcs' := ENNReal.toReal_mono (by
              have hfin : eLpNorm (W1p.gradient (vk (ns j)) - W1p.gradient v) 2
                  (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) ≠ ⊤ :=
                (Lp.memLp _).eLpNorm_ne_top
              have hvol_fin :
                  (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) univ) ^
                    (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
                rw [Measure.restrict_apply_univ]
                exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ_ne
              exact ENNReal.mul_ne_top hfin hvol_fin) hcs
            rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at hcs'
            have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
              norm_num
            rw [hexp] at hcs'
            have hL1 : (eLpNorm (W1p.gradient (vk (ns j)) - W1p.gradient v) 1
                (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal =
                ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
                  ‖(W1p.gradient (vk (ns j)) - W1p.gradient v) x‖ := by
              rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
                integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
            have hL2 : (eLpNorm (W1p.gradient (vk (ns j)) - W1p.gradient v) 2
                (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal =
                ‖W1p.gradient (vk (ns j)) - W1p.gradient v‖ :=
              (Lp.norm_def _).symm
            rw [hL1, hL2, mul_comm] at hcs'
            exact hcs'
    have hterm2 : Tendsto (fun j ↦
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (deriv G (W1p.value (vk (ns j)) x) - deriv G (W1p.value v x)) *
            ⟪W1p.gradient v x, eZero n⟫_ℝ)
        atTop (𝓝 0) := by
      have hdom : IntegrableOn (fun x ↦ (2 * (L : ℝ)) * ‖W1p.gradient v x‖)
          (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
        ((Lp.memLp (W1p.gradient v)).norm.integrable one_le_two).const_mul _
      have h0 : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (0 : ℝ)) = 0 :=
        integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * (L : ℝ)) * ‖W1p.gradient v x‖)
        ?_ hdom ?_ ?_
      · intro j
        exact ((hG'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
          (hG'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).mul
          ((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const)
      · intro j
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |deriv G (W1p.value (vk (ns j)) x) - deriv G (W1p.value v x)| ≤ 2 * (L : ℝ) := by
          have ha : |deriv G (W1p.value (vk (ns j)) x)| ≤ (L : ℝ) := by
            simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.2 (hL (W1p.value (vk (ns j)) x))
          have hb : |deriv G (W1p.value v x)| ≤ (L : ℝ) := by
            simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.2 (hL (W1p.value v x))
          calc |deriv G (W1p.value (vk (ns j)) x) - deriv G (W1p.value v x)|
              ≤ |deriv G (W1p.value (vk (ns j)) x)| + |deriv G (W1p.value v x)| := abs_sub _ _
            _ ≤ (L : ℝ) + (L : ℝ) := add_le_add ha hb
            _ = 2 * (L : ℝ) := by ring
        have h2 : |⟪W1p.gradient v x, eZero n⟫_ℝ| ≤ ‖W1p.gradient v x‖ := by
          simpa [norm_eZero] using abs_real_inner_le_norm (W1p.gradient v x) (eZero n)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      · filter_upwards [hns_ae] with x hx
        have hc := (hG'_cont.tendsto (W1p.value v x)).comp hx
        have hsub : Tendsto (fun j ↦ deriv G (W1p.value (vk (ns j)) x) -
            deriv G (W1p.value v x)) atTop (𝓝 0) := by
          simpa using hc.sub_const (deriv G (W1p.value v x))
        simpa using hsub.mul_const (⟪W1p.gradient v x, eZero n⟫_ℝ)
    have hsplit : ∀ j,
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))) x, eZero n⟫_ℝ) -
          I_v =
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            deriv G (W1p.value (vk (ns j)) x) *
              ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ) +
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            (deriv G (W1p.value (vk (ns j)) x) - deriv G (W1p.value v x)) *
              ⟪W1p.gradient v x, eZero n⟫_ℝ) := by
      intro j
      have hIk : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))) x, eZero n⟫_ℝ) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            deriv G (W1p.value (vk (ns j)) x) * ⟪W1p.gradient (vk (ns j)) x, eZero n⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_contDiffComp_ae two_ne_top_enn hG hL hG0 (vk (ns j))]
          with x hx
        rw [hx, real_inner_smul_left]
      have hIv' : I_v = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            deriv G (W1p.value v x) * ⟪W1p.gradient v x, eZero n⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_contDiffComp_ae two_ne_top_enn hG hL hG0 v] with x hx
        rw [hx, real_inner_smul_left]
      have hInt_k : IntegrableOn (fun x ↦
            deriv G (W1p.value (vk (ns j)) x) * ⟪W1p.gradient (vk (ns j)) x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
        have h : IntegrableOn
            (fun x ↦ ⟪W1p.gradient
              (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))) x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
          ((Lp.memLp (W1p.gradient
            (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))))).inner_const
            (eZero n)).integrable one_le_two
        refine h.congr ?_
        filter_upwards [W1p.gradient_contDiffComp_ae two_ne_top_enn hG hL hG0 (vk (ns j))]
          with x hx
        rw [hx, real_inner_smul_left]
      have hInt_v : IntegrableOn (fun x ↦
            deriv G (W1p.value v x) * ⟪W1p.gradient v x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
        have h : IntegrableOn
            (fun x ↦ ⟪W1p.gradient
              (W1p.contDiffComp two_ne_top_enn hG hL hG0 v) x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
          ((Lp.memLp (W1p.gradient
            (W1p.contDiffComp two_ne_top_enn hG hL hG0 v))).inner_const
            (eZero n)).integrable one_le_two
        refine h.congr ?_
        filter_upwards [W1p.gradient_contDiffComp_ae two_ne_top_enn hG hL hG0 v] with x hx
        rw [hx, real_inner_smul_left]
      have hInt_m : IntegrableOn (fun x ↦
            deriv G (W1p.value (vk (ns j)) x) * ⟪W1p.gradient v x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
        have hdom : IntegrableOn (fun x ↦ (L : ℝ) * ‖W1p.gradient v x‖)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
          ((Lp.memLp (W1p.gradient v)).norm.integrable one_le_two).const_mul _
        refine hdom.mono' ((hG'_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
          ((Lp.aestronglyMeasurable _).inner aestronglyMeasurable_const))
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |deriv G (W1p.value (vk (ns j)) x)| ≤ (L : ℝ) := by
          simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.2 (hL (W1p.value (vk (ns j)) x))
        have h2 : |⟪W1p.gradient v x, eZero n⟫_ℝ| ≤ ‖W1p.gradient v x‖ := by
          simpa [norm_eZero] using abs_real_inner_le_norm (W1p.gradient v x) (eZero n)
        exact mul_le_mul h1 h2 (abs_nonneg _) L.coe_nonneg
      have hInt1 : IntegrableOn (fun x ↦
            deriv G (W1p.value (vk (ns j)) x) *
              ⟪W1p.gradient (vk (ns j)) x - W1p.gradient v x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
        refine (hInt_k.sub hInt_m).congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.sub_apply]
        rw [inner_sub_left, mul_sub]
      have hInt2 : IntegrableOn (fun x ↦
            (deriv G (W1p.value (vk (ns j)) x) - deriv G (W1p.value v x)) *
              ⟪W1p.gradient v x, eZero n⟫_ℝ)
            (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
        refine (hInt_m.sub hInt_v).congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.sub_apply]
        rw [sub_mul]
      rw [hIk, hIv', ← integral_sub hInt_k hInt_v, ← integral_add hInt1 hInt2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_sub_left]
      ring
    have hdiff_lim : Tendsto (fun j ↦
        (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))) x, eZero n⟫_ℝ) -
          I_v)
        atTop (𝓝 0) := by
      simpa only [hsplit, add_zero] using hterm1.add hterm2
    simpa using hdiff_lim.add_const I_v
  have hlim_const : Tendsto (fun j ↦
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hL hG0 (vk (ns j))) x, eZero n⟫_ℝ)
      atTop (𝓝 I_u) := by
    simpa only [hconst_int] using tendsto_const_nhds (x := I_u)
  exact tendsto_nhds_unique hlim_int hlim_const

/-- **One-dimensional `C¹` calibration criterion for local energy minimizers.**
If `σ : ℝ → ℝ` is measurable with `0 ≤ σ ≤ M`, `G : ℝ → ℝ` is a `C¹` antiderivative of
`√(2 σ)` with `G 0 = 0`, and `u ∈ W^{1,2}(B_1(0))` attains the pointwise calibration equality
`(1 / 2) ‖∇u‖² + σ(u) = √(2 σ(u)) ⟪∇u, e₀⟫_ℝ` almost everywhere on `B_1(0)`, then `u` is a local
energy minimizer for the autonomous potential `σ` on `B_1(0)`. -/
theorem isLocalEnergyMinimizer_of_oneDim_calibration
    {σ G : ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ) (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_le : ∀ t, σ t ≤ M)
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hG_deriv : ∀ t, HasDerivAt G (Real.sqrt (2 * σ t)) t)
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hcal : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + σ (W1p.value u x) =
        Real.sqrt (2 * σ (W1p.value u x)) *
          ⟪W1p.gradient u x, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫_ℝ) :
    IsLocalEnergyMinimizer (fun _ ↦ σ) u := by
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * M))
  have hLG : ∀ t, ‖deriv G t‖₊ ≤ L := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hG_deriv t).deriv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [hσ_le t])
  have hσ_abs : ∀ t, |σ t| ≤ M := fun t ↦ by
    rw [abs_of_nonneg (hσ_nn t)]
    exact hσ_le t
  rw [isLocalEnergyMinimizer_iff]
  intro U hU
  rw [isEnergyMinimizer_iff]
  intro v hvu
  have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).subset hU
  have hU_ne : volume (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ := hU_bdd.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hU_ne
  let uU := W1p.restrictL hU u
  have huU_eq : dirichletPotentialEnergy (fun _ ↦ σ) uU =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hLG hG0 uU) x, eZero n⟫_ℝ := by
    rw [dirichletPotentialEnergy_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU hcal,
      W1p.value_restrictL_ae hU u, W1p.gradient_restrictL_ae hU u,
      W1p.gradient_contDiffComp_ae two_ne_top_enn hG hLG hG0 uU] with x hx hv hg hgc
    rw [hv, hg, hx, hgc, real_inner_smul_left, (hG_deriv _).deriv, hv, hg]
  have hcal_eq :
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hLG hG0 uU) x, eZero n⟫_ℝ) =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hLG hG0 v) x, eZero n⟫_ℝ :=
    (setIntegral_inner_gradient_contDiffComp_eq hU_bdd hG hLG hG0 hvu).symm
  have hv_ge :
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hLG hG0 v) x, eZero n⟫_ℝ) ≤
        dirichletPotentialEnergy (fun _ ↦ σ) v := by
    rw [dirichletPotentialEnergy_def]
    have hInt_L : IntegrableOn
        (fun x ↦ ⟪W1p.gradient (W1p.contDiffComp two_ne_top_enn hG hLG hG0 v) x, eZero n⟫_ℝ)
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      ((Lp.memLp _).inner_const (eZero n)).integrable one_le_two
    have hInt_R : IntegrableOn
        (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient v x‖ ^ 2 + σ (W1p.value v x))
        (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      ((integrable_norm_gradient_sq v).const_mul (1 / 2 : ℝ)).add
        (integrableOn_potential_of_bound_const hσ_meas hσ_abs hU_ne v)
    refine integral_mono_ae hInt_L hInt_R ?_
    filter_upwards [W1p.gradient_contDiffComp_ae two_ne_top_enn hG hLG hG0 v] with x hx
    rw [hx, real_inner_smul_left, (hG_deriv _).deriv]
    set a : ℝ := ⟪W1p.gradient v x, eZero n⟫_ℝ
    set b : ℝ := σ (W1p.value v x)
    have hb : 0 ≤ b := hσ_nn (W1p.value v x)
    have ha_sq : a ^ 2 ≤ ‖W1p.gradient v x‖ ^ 2 := by
      have habs : |a| ≤ ‖W1p.gradient v x‖ := by
        simpa [a, norm_eZero] using abs_real_inner_le_norm (W1p.gradient v x) (eZero n)
      calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
        _ ≤ ‖W1p.gradient v x‖ ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg a, norm_nonneg (W1p.gradient v x)]) habs
    have hsq : 0 ≤ (a - Real.sqrt (2 * b)) ^ 2 := sq_nonneg _
    have hsqrt_sq : Real.sqrt (2 * b) ^ 2 = 2 * b := Real.sq_sqrt (by linarith)
    nlinarith
  linarith

/-- Any globally `C¹` one-dimensional profile `x ↦ ψ (x 0)` defines an element of
`W^{1,2}(B_1(0))` whose value is `ψ (x 0)`, whose weak gradient is `ψ' (x 0) • e₀`, and whose
precise representative agrees everywhere on `B_1(0)` with `ψ (x 0)`. -/
theorem exists_w1p_of_oneDim_c1 {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ'_cont : Continuous ψ') :
    ∃ u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2,
      (W1p.value u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
        fun x ↦ ψ (x 0)) ∧
      (W1p.gradient u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
        fun x ↦ ψ' (x 0) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        preciseRepresentative volume (W1p.value u) x = ψ (x 0)) := by
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hψ s).differentiableAt, ?_⟩
    convert hψ'_cont using 1
    ext s
    exact (hψ s).deriv
  have hf_eq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ψ (x 0)) =
      ψ ∘ innerSL ℝ (eZero n) := by
    ext x
    simp [inner_eZero_left]
  have hf_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ψ (x 0)) := by
    rw [hf_eq]
    exact hψ_cd.comp (innerSL ℝ (eZero n)).contDiff
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∇ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ψ (y 0)) x = ψ' (x 0) • eZero n := by
    intro x
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ψ (y 0))
        (ψ' (x 0) • innerSL ℝ (eZero n)) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y 0)
          (innerSL ℝ (eZero n)) x := by
        convert (innerSL ℝ (eZero n)).hasFDerivAt (x := x) using 1
        ext y
        simp [inner_eZero_left]
      exact (hψ (x 0)).comp_hasFDerivAt x h1
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ψ (y 0))
        (ψ' (x 0) • eZero n) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      rw [map_smul]
      rfl
    exact hg.gradient
  obtain ⟨u, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p := 2)
    isOpen_univ hf_cd.contDiffOn (isCompact_closedBall 0 1) Metric.ball_subset_closedBall
    (subset_univ _)
  have : IsFiniteMeasure
      (volume.restrict (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :
        Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  have hint_u : IntegrableOn (W1p.value u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume :=
    (Lp.memLp (W1p.value u)).integrable one_le_two
  have hrep : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      preciseRepresentative volume (W1p.value u) x = ψ (x 0) :=
    eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball
      hint_u.locallyIntegrableOn hv hf_cd.continuous.continuousOn
  refine ⟨u, hv, ?_, hrep⟩
  filter_upwards [hg] with x hx
  rw [hx, hgrad_eq x]

end Calibration

/-! ### Part 2: Shared Clamped-Power Antiderivative and Free-Boundary Helpers -/

section SharedHelpers

private lemma hasDerivAt_clamped_rpow_antideriv {c q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ if s ≤ 0 then 0 else if s ≤ 1 then (c / q) * s ^ q else c / q + c * (s - 1))
      (if t ≤ 0 then 0 else if t ≤ 1 then c * t ^ (q - 1) else c) t := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq
  let f : ℝ → ℝ :=
    fun s ↦ if s ≤ 0 then 0 else if s ≤ 1 then (c / q) * s ^ q else c / q + c * (s - 1)
  change HasDerivAt f _ t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · simp only [ht0.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht0] with s hs
    simp [f, hs.le]
  · simp only [le_refl, ↓reduceIte]
    refine hasDerivAt_piecewise_join
      (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun s ↦ (c / q) * s ^ q)
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt ?_ ?_ ?_ (by simp [f])
      (by simp [f, Real.zero_rpow hq0.ne'])
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hten : Tendsto (fun s : ℝ ↦ (c / q) * s ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun s : ℝ ↦ (c / q) * s ^ (q - 1) :=
          continuous_const.mul (Real.continuous_rpow_const hq1_pos.le)
        simpa [Real.zero_rpow hq1_pos.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : slope (fun s : ℝ ↦ (c / q) * s ^ q) 0 =ᶠ[𝓝[>] 0]
          fun s : ℝ ↦ (c / q) * s ^ (q - 1) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [slope_def_field, sub_zero, Real.zero_rpow hq0.ne', mul_zero]
        have hpow : s ^ q = s ^ (q - 1) * s := by
          calc s ^ q = s ^ ((q - 1) + 1) := by ring_nf
            _ = s ^ (q - 1) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
            _ = s ^ (q - 1) * s := by rw [Real.rpow_one]
        rw [hpow]
        field_simp [hs.ne']
      simpa [Set.Ici_sdiff_left] using hten.congr' hev.symm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [f, hs.out]
    · filter_upwards [Ico_mem_nhdsGE zero_lt_one] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [f, Real.zero_rpow hq0.ne']
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        simp [f, not_le.2 hs_pos, hs.2.le]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · simp only [not_le.2 ht0, ht1.le, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ ↦ (c / q) * s ^ q) (c * t ^ (q - 1)) t := by
        have h1 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne')).const_mul (c / q)
        convert h1 using 1
        field_simp [hq0.ne']
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      simp [f, not_le.2 hs.1, hs.2.le]
    · simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_refl, Real.one_rpow, mul_one, ↓reduceIte]
      have hdL : HasDerivAt (fun s : ℝ ↦ (c / q) * s ^ q) c 1 := by
        have h1 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl one_ne_zero)).const_mul (c / q)
        convert h1 using 1
        rw [Real.one_rpow, mul_one]
        field_simp [hq0.ne']
      have hdR : HasDerivAt (fun s : ℝ ↦ c / q + c * (s - 1)) c 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul c |>.const_add (c / q)
      refine hasDerivAt_piecewise_join hdL.hasDerivWithinAt hdR.hasDerivWithinAt ?_ ?_
        (by simp [f, show ¬ ((1 : ℝ) ≤ 0) by norm_num])
        (by simp [f, show ¬ ((1 : ℝ) ≤ 0) by norm_num])
      · filter_upwards [Ioc_mem_nhdsLE zero_lt_one] with s hs
        simp [f, not_le.2 hs.1, hs.2]
      · filter_upwards [self_mem_nhdsWithin] with s hs
        by_cases hs1 : s = 1
        · subst hs1; simp [f, show ¬ ((1 : ℝ) ≤ 0) by norm_num]
        · have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
          simp [f, not_le.2 (lt_trans zero_lt_one hs_gt), not_le.2 hs_gt]
    · simp only [not_le.2 ht0, not_le.2 ht1, ↓reduceIte]
      have hdR : HasDerivAt (fun s : ℝ ↦ c / q + c * (s - 1)) c t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul c |>.const_add (c / q)
      refine hdR.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht1] with s hs
      simp [f, not_le.2 (lt_trans zero_lt_one hs), not_le.2 hs]

private lemma hasDerivAt_max_pow {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ k) ((k : ℝ) * (max s 0) ^ (k - 1)) s := by
  have hk1 : k - 1 ≠ 0 := by omega
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [max_eq_right hs0.le, zero_pow hk1, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hs0] with x hx
    simp [max_eq_right hx.le, show k ≠ 0 by omega]
  · simp only [max_self, zero_pow hk1, mul_zero]
    have hdR : HasDerivAt (fun x : ℝ ↦ x ^ k) 0 0 := by
      simpa [zero_pow hk1] using hasDerivAt_pow k (0 : ℝ)
    refine hasDerivAt_piecewise_join (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun x : ℝ ↦ x ^ k)
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt hdR.hasDerivWithinAt ?_ ?_
      (by simp [show k ≠ 0 by omega]) (by simp [show k ≠ 0 by omega])
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [max_eq_right hx.out, show k ≠ 0 by omega]
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [max_eq_left hx.out]
  · rw [max_eq_left hs0.le]
    refine (hasDerivAt_pow k s).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs0] with x hx
    simp [max_eq_left hx.le]

private lemma zero_mem_frontier_max_pow {n k : ℕ} (hk : 1 ≤ k)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x = (max (x 0) 0) ^ k) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      frontier {x | 0 < f x} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
    ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4), 0 < f x := by
  refine ⟨⟨⟨?_, ?_⟩, Metric.mem_ball_self (by norm_num)⟩, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨δ • eZero n, ?_, ?_⟩
    · have hB : δ • eZero n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZero, mul_one,
          Real.norm_of_nonneg hδ0.le]
        exact hδ1
      change 0 < f (δ • eZero n)
      rw [hf _ hB]
      have hcoord : (δ • eZero n) 0 = δ := by simp [eZero]
      rw [hcoord, max_eq_left hδ0.le]
      exact pow_pos hδ0 k
    · rw [dist_zero_left, norm_smul, norm_eZero, mul_one, Real.norm_of_nonneg hδ0.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · intro hmem
    have hpos : 0 < f 0 := interior_subset hmem
    rw [hf 0 (Metric.mem_ball_self zero_lt_one)] at hpos
    simp [show k ≠ 0 by omega] at hpos
  · refine ⟨(1 / 8 : ℝ) • eZero n, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZero, mul_one,
        Real.norm_of_nonneg (by norm_num)]
      norm_num
    · have hB : (1 / 8 : ℝ) • eZero n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZero, mul_one,
          Real.norm_of_nonneg (by norm_num)]
        norm_num
      rw [hf _ hB]
      have hcoord : ((1 / 8 : ℝ) • eZero n) 0 = 1 / 8 := by simp [eZero]
      rw [hcoord, max_eq_left (by norm_num)]
      exact pow_pos (by norm_num) k

end SharedHelpers

/-! ### Part 3: Quadratic and Cubic Free-Boundary Local Minimizer Witnesses -/

section QuadraticWitness

variable {n : ℕ}

/-- Clamped linear potential `σ_quad(t) = 2 min(max(t, 0), 1)` for the quadratic free-boundary
witness `u(x) = (max (x 0) 0)²`. -/
def quadPotential (t : ℝ) : ℝ :=
  2 * min (max t 0) 1

/-- Defining formula of `quadPotential`. -/
theorem quadPotential_def :
    quadPotential = fun t ↦ 2 * min (max t 0) 1 := by rfl

@[simp]
theorem quadPotential_apply (t : ℝ) :
    quadPotential t = 2 * min (max t 0) 1 := by rfl

/-- `quadPotential` is continuous on `ℝ`. -/
theorem continuous_quadPotential : Continuous quadPotential := by
  rw [quadPotential_def]
  fun_prop

/-- Nonnegativity of `quadPotential`. -/
theorem quadPotential_nonneg (t : ℝ) : 0 ≤ quadPotential t := by
  simp only [quadPotential_apply]
  have h : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
  linarith

/-- Upper bound `quadPotential t ≤ 2`. -/
theorem quadPotential_le_two (t : ℝ) : quadPotential t ≤ 2 := by
  simp only [quadPotential_apply]
  have h : min (max t 0) 1 ≤ 1 := min_le_right _ _
  linarith

/-- `quadPotential` is a modulus of continuity. -/
theorem isModulusOfContinuity_quadPotential : IsModulusOfContinuity quadPotential := by
  rw [isModulusOfContinuity_iff]
  refine ⟨continuous_quadPotential.continuousOn, ?_, by simp [quadPotential_apply]⟩
  intro x _ y _ hxy
  simp only [quadPotential_apply]
  gcongr

private def quadCalibG (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then (2 / (3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) else
    2 / (3 / 2 : ℝ) + 2 * (t - 1)

private lemma hasDerivAt_quadCalibG (t : ℝ) :
    HasDerivAt quadCalibG (Real.sqrt (2 * quadPotential t)) t := by
  have hsqrt : Real.sqrt (2 * quadPotential t) =
      if t ≤ 0 then 0 else if t ≤ 1 then 2 * t ^ ((3 / 2 : ℝ) - 1) else 2 := by
    simp only [quadPotential_apply]
    split_ifs with h1 h2
    · have : min (max t 0) 1 = 0 := by simp [max_eq_right h1]
      simp [this]
    · push Not at h1
      have : min (max t 0) 1 = t := by rw [max_eq_left h1.le, min_eq_left h2]
      rw [this, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      calc Real.sqrt (2 * (2 * t)) = Real.sqrt (2 ^ 2 * t) := by ring_nf
        _ = 2 * Real.sqrt t := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    · push Not at h1 h2
      have : min (max t 0) 1 = 1 := by rw [max_eq_left h1.le, min_eq_right h2.le]
      rw [this, show (2 : ℝ) * (2 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  exact hasDerivAt_clamped_rpow_antideriv (c := 2) (q := 3 / 2) (by norm_num) t

/-- **Explicit quadratic one-phase free-boundary witness** for Theorem 4.1 and Theorem 5.1:
there exists a nontrivial local energy minimizer `u ∈ W^{1,2}(B_1(0))` for `quadPotential`
representing `(max (x 0) 0)²` with `0 ≤ u ≤ 1` a.e. and `0 ∈ ∂{u > 0} ∩ B_{1/2}(0)`. -/
theorem exists_nonneg_freeBoundary_c1_witness (n : ℕ) :
    ∃ u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2,
      IsModulusOfContinuity quadPotential ∧
      (∀ t, |quadPotential t| ≤ 2) ∧
      IsLocalEnergyMinimizer (fun _ ↦ quadPotential) u ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        preciseRepresentative volume (W1p.value u) x = (max (x 0) 0) ^ 2) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4),
        0 < preciseRepresentative volume (W1p.value u) x := by
  have hψ : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 2) (2 * max s 0) s := fun s ↦ by
    simpa using hasDerivAt_max_pow (k := 2) le_rfl s
  have hψ'_cont : Continuous (fun s : ℝ ↦ 2 * max s 0) :=
    continuous_const.mul (continuous_id.max continuous_const)
  obtain ⟨u, hv, hg, hrep⟩ := exists_w1p_of_oneDim_c1 (n := n) hψ hψ'_cont
  have hG_cd : ContDiff ℝ 1 quadCalibG := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_quadCalibG t).differentiableAt, ?_⟩
    have hc : Continuous (fun t ↦ Real.sqrt (2 * quadPotential t)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_quadPotential)
    convert hc using 1
    ext t
    exact (hasDerivAt_quadCalibG t).deriv
  have hcal : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + quadPotential (W1p.value u x) =
        Real.sqrt (2 * quadPotential (W1p.value u x)) *
          ⟪W1p.gradient u x, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫_ℝ := by
    filter_upwards [hv, hg, self_mem_ae_restrict measurableSet_ball] with x hxv hxg hxB
    rw [hxv, hxg]
    have hx0_le : x 0 ≤ 1 := by
      have h1 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (n + 1))
      have h2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      linarith [(abs_le.1 h1).2]
    set s : ℝ := max (x 0) 0
    have hs0 : 0 ≤ s := le_max_right _ _
    have hs1 : s ≤ 1 := max_le hx0_le zero_le_one
    have hsq1 : s ^ 2 ≤ 1 := by nlinarith
    have hq : quadPotential (s ^ 2) = 2 * s ^ 2 := by
      simp only [quadPotential_apply, max_eq_left (sq_nonneg s), min_eq_left hsq1]
    have hnorm : ‖(2 * s) • eZero n‖ = 2 * s := by
      rw [norm_smul, norm_eZero, mul_one, Real.norm_of_nonneg (by linarith)]
    have hinner : ⟪(2 * s) • eZero n, eZero n⟫_ℝ = 2 * s := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eZero]; ring
    have hrt : Real.sqrt (2 * (2 * s ^ 2)) = 2 * s := by
      calc Real.sqrt (2 * (2 * s ^ 2)) = Real.sqrt ((2 * s) ^ 2) := by ring_nf
        _ = 2 * s := Real.sqrt_sq (by linarith)
    change (1 / 2 : ℝ) * ‖(2 * s) • eZero n‖ ^ 2 + quadPotential (s ^ 2) =
      Real.sqrt (2 * quadPotential (s ^ 2)) * ⟪(2 * s) • eZero n, eZero n⟫_ℝ
    rw [hq, hnorm, hinner, hrt]
    ring
  have hmin : IsLocalEnergyMinimizer (fun _ ↦ quadPotential) u :=
    isLocalEnergyMinimizer_of_oneDim_calibration continuous_quadPotential.measurable
      quadPotential_nonneg quadPotential_le_two hG_cd (by simp [quadCalibG])
      hasDerivAt_quadCalibG hcal
  have hbds : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1 := by
    filter_upwards [hv, self_mem_ae_restrict measurableSet_ball] with x hxv hxB
    rw [hxv]
    have hx0_le : x 0 ≤ 1 := by
      have h1 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (n + 1))
      have h2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      linarith [(abs_le.1 h1).2]
    have hs1 : max (x 0) 0 ≤ 1 := max_le hx0_le zero_le_one
    exact ⟨sq_nonneg _, by nlinarith [le_max_right (x 0) 0]⟩
  obtain ⟨h0_front, hpos_pt⟩ := zero_mem_frontier_max_pow (k := 2) (by norm_num) hrep
  exact ⟨u, isModulusOfContinuity_quadPotential,
    fun t ↦ by rw [abs_of_nonneg (quadPotential_nonneg t)]; exact quadPotential_le_two t,
    hmin, hbds, hrep, h0_front, hpos_pt⟩

end QuadraticWitness

section CubicWitness

variable {n : ℕ}

/-- Clamped superlinear `o(t)` potential `σ_cubic(t) = (9 / 2) min(max(t, 0), 1)^{4/3}` for the
cubic free-boundary witness `u(x) = (max (x 0) 0)³`. -/
def cubicPotential (t : ℝ) : ℝ :=
  (9 / 2 : ℝ) * (min (max t 0) 1) ^ (4 / 3 : ℝ)

/-- Defining formula of `cubicPotential`. -/
theorem cubicPotential_def :
    cubicPotential = fun t ↦ (9 / 2 : ℝ) * (min (max t 0) 1) ^ (4 / 3 : ℝ) := by rfl

@[simp]
theorem cubicPotential_apply (t : ℝ) :
    cubicPotential t = (9 / 2 : ℝ) * (min (max t 0) 1) ^ (4 / 3 : ℝ) := by rfl

/-- `cubicPotential` is continuous on `ℝ`. -/
theorem continuous_cubicPotential : Continuous cubicPotential := by
  rw [cubicPotential_def]
  exact continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
    ((continuous_id.max continuous_const).min continuous_const))

/-- Nonnegativity of `cubicPotential`. -/
theorem cubicPotential_nonneg (t : ℝ) : 0 ≤ cubicPotential t := by
  simp only [cubicPotential_apply]
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (le_min (le_max_right t 0) zero_le_one) _)

/-- Upper bound `cubicPotential t ≤ 9 / 2`. -/
theorem cubicPotential_le (t : ℝ) : cubicPotential t ≤ 9 / 2 := by
  simp only [cubicPotential_apply]
  have h0 : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
  have h1 : min (max t 0) 1 ≤ 1 := min_le_right _ _
  have hpow : (min (max t 0) 1) ^ (4 / 3 : ℝ) ≤ 1 := by
    calc (min (max t 0) 1) ^ (4 / 3 : ℝ) ≤ (1 : ℝ) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow h0 h1 (by norm_num)
      _ = 1 := Real.one_rpow _
  linarith

/-- `cubicPotential` is a modulus of continuity. -/
theorem isModulusOfContinuity_cubicPotential : IsModulusOfContinuity cubicPotential := by
  rw [isModulusOfContinuity_iff]
  refine ⟨continuous_cubicPotential.continuousOn, ?_, ?_⟩
  · intro x _ y _ hxy
    simp only [cubicPotential_apply]
    gcongr
  · simp [cubicPotential_apply, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]

/-- `cubicPotential` satisfies `σ(t) = o(t)` as `t → 0⁺`. -/
theorem tendsto_cubicPotential_div_zero :
    Tendsto (fun t ↦ cubicPotential t / t) (𝓝[>] 0) (𝓝 0) := by
  have hten : Tendsto (fun t : ℝ ↦ (9 / 2 : ℝ) * t ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ (9 / 2 : ℝ) * t ^ (1 / 3 : ℝ) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hten.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simp only [cubicPotential_apply, max_eq_left ht.1.le, min_eq_left ht.2.le]
  have hpow : t ^ (4 / 3 : ℝ) = t ^ (1 / 3 : ℝ) * t := by
    calc t ^ (4 / 3 : ℝ) = t ^ ((1 / 3 : ℝ) + 1) := by ring_nf
      _ = t ^ (1 / 3 : ℝ) * t ^ (1 : ℝ) := Real.rpow_add ht.1 _ _
      _ = t ^ (1 / 3 : ℝ) * t := by rw [Real.rpow_one]
  rw [hpow]
  field_simp [ht.1.ne']

private def cubicCalibG (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then (3 / (5 / 3 : ℝ)) * t ^ (5 / 3 : ℝ) else
    3 / (5 / 3 : ℝ) + 3 * (t - 1)

private lemma hasDerivAt_cubicCalibG (t : ℝ) :
    HasDerivAt cubicCalibG (Real.sqrt (2 * cubicPotential t)) t := by
  have hsqrt : Real.sqrt (2 * cubicPotential t) =
      if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ ((5 / 3 : ℝ) - 1) else 3 := by
    simp only [cubicPotential_apply]
    split_ifs with h1 h2
    · have : min (max t 0) 1 = 0 := by simp [max_eq_right h1]
      simp [this, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    · push Not at h1
      have : min (max t 0) 1 = t := by rw [max_eq_left h1.le, min_eq_left h2]
      rw [this, show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
      have hpow : (3 * t ^ (2 / 3 : ℝ)) ^ 2 = 2 * ((9 / 2 : ℝ) * t ^ (4 / 3 : ℝ)) := by
        have hsq : (t ^ (2 / 3 : ℝ)) ^ 2 = t ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul h1.le]
          norm_num
        calc (3 * t ^ (2 / 3 : ℝ)) ^ 2 = 9 * (t ^ (2 / 3 : ℝ)) ^ 2 := by ring
          _ = 9 * t ^ (4 / 3 : ℝ) := by rw [hsq]
          _ = 2 * ((9 / 2 : ℝ) * t ^ (4 / 3 : ℝ)) := by ring
      rw [← hpow, Real.sqrt_sq (by positivity)]
    · push Not at h1 h2
      have : min (max t 0) 1 = 1 := by rw [max_eq_left h1.le, min_eq_right h2.le]
      rw [this, Real.one_rpow, show (2 : ℝ) * ((9 / 2 : ℝ) * 1) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  exact hasDerivAt_clamped_rpow_antideriv (c := 3) (q := 5 / 3) (by norm_num) t

/-- **Explicit cubic `o(t)` one-phase free-boundary witness** for Proposition 5.1:
there exists a nontrivial local energy minimizer `u ∈ W^{1,2}(B_1(0))` for `cubicPotential`
representing `(max (x 0) 0)³` with `0 ≤ u ≤ 1` a.e. and `0 ∈ ∂{u > 0} ∩ B_{1/2}(0)`. -/
theorem exists_nonneg_freeBoundary_c2_witness (n : ℕ) :
    ∃ u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2,
      IsModulusOfContinuity cubicPotential ∧
      Tendsto (fun t ↦ cubicPotential t / t) (𝓝[>] 0) (𝓝 0) ∧
      (∀ t, |cubicPotential t| ≤ 9 / 2) ∧
      IsLocalEnergyMinimizer (fun _ ↦ cubicPotential) u ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        preciseRepresentative volume (W1p.value u) x = (max (x 0) 0) ^ 3) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4),
        0 < preciseRepresentative volume (W1p.value u) x := by
  have hψ : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 3) (3 * (max s 0) ^ 2) s := fun s ↦ by
    simpa using hasDerivAt_max_pow (k := 3) (by norm_num) s
  have hψ'_cont : Continuous (fun s : ℝ ↦ 3 * (max s 0) ^ 2) :=
    continuous_const.mul ((continuous_id.max continuous_const).pow 2)
  obtain ⟨u, hv, hg, hrep⟩ := exists_w1p_of_oneDim_c1 (n := n) hψ hψ'_cont
  have hG_cd : ContDiff ℝ 1 cubicCalibG := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_cubicCalibG t).differentiableAt, ?_⟩
    have hc : Continuous (fun t ↦ Real.sqrt (2 * cubicPotential t)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_cubicPotential)
    convert hc using 1
    ext t
    exact (hasDerivAt_cubicCalibG t).deriv
  have hcal : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + cubicPotential (W1p.value u x) =
        Real.sqrt (2 * cubicPotential (W1p.value u x)) *
          ⟪W1p.gradient u x, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫_ℝ := by
    filter_upwards [hv, hg, self_mem_ae_restrict measurableSet_ball] with x hxv hxg hxB
    rw [hxv, hxg]
    have hx0_le : x 0 ≤ 1 := by
      have h1 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (n + 1))
      have h2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      linarith [(abs_le.1 h1).2]
    set s : ℝ := max (x 0) 0
    have hs0 : 0 ≤ s := le_max_right _ _
    have hs1 : s ≤ 1 := max_le hx0_le zero_le_one
    have hcu0 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
    have hcu1 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
    have hpot : cubicPotential (s ^ 3) = (9 / 2 : ℝ) * s ^ 4 := by
      simp only [cubicPotential_apply, max_eq_left hcu0, min_eq_left hcu1]
      congr 1
      rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs0]
      norm_num
    have hnorm : ‖(3 * s ^ 2) • eZero n‖ = 3 * s ^ 2 := by
      rw [norm_smul, norm_eZero, mul_one, Real.norm_of_nonneg (by positivity)]
    have hinner : ⟪(3 * s ^ 2) • eZero n, eZero n⟫_ℝ = 3 * s ^ 2 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eZero]; ring
    have hrt : Real.sqrt (2 * ((9 / 2 : ℝ) * s ^ 4)) = 3 * s ^ 2 := by
      calc Real.sqrt (2 * ((9 / 2 : ℝ) * s ^ 4)) = Real.sqrt ((3 * s ^ 2) ^ 2) := by ring_nf
        _ = 3 * s ^ 2 := Real.sqrt_sq (by positivity)
    change (1 / 2 : ℝ) * ‖(3 * s ^ 2) • eZero n‖ ^ 2 + cubicPotential (s ^ 3) =
      Real.sqrt (2 * cubicPotential (s ^ 3)) * ⟪(3 * s ^ 2) • eZero n, eZero n⟫_ℝ
    rw [hpot, hnorm, hinner, hrt]
    ring
  have hmin : IsLocalEnergyMinimizer (fun _ ↦ cubicPotential) u :=
    isLocalEnergyMinimizer_of_oneDim_calibration continuous_cubicPotential.measurable
      cubicPotential_nonneg cubicPotential_le hG_cd (by simp [cubicCalibG])
      hasDerivAt_cubicCalibG hcal
  have hbds : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1 := by
    filter_upwards [hv, self_mem_ae_restrict measurableSet_ball] with x hxv hxB
    rw [hxv]
    have hx0_le : x 0 ≤ 1 := by
      have h1 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (n + 1))
      have h2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      linarith [(abs_le.1 h1).2]
    have hs0 : 0 ≤ max (x 0) 0 := le_max_right _ _
    have hs1 : max (x 0) 0 ≤ 1 := max_le hx0_le zero_le_one
    exact ⟨pow_nonneg hs0 3, pow_le_one₀ hs0 hs1⟩
  obtain ⟨h0_front, hpos_pt⟩ := zero_mem_frontier_max_pow (k := 3) (by norm_num) hrep
  exact ⟨u, isModulusOfContinuity_cubicPotential, tendsto_cubicPotential_div_zero,
    fun t ↦ by rw [abs_of_nonneg (cubicPotential_nonneg t)]; exact cubicPotential_le t,
    hmin, hbds, hrep, h0_front, hpos_pt⟩

end CubicWitness

end Papers.arxiv_2508_14736
