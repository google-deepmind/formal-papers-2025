module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.ColeHopfHJB
public import Papers.arxiv_2506_20308.SpaceTimeIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Cole-Hopf Stochastic Verification and Section 4.3 SOCP (`arXiv:2506.20308v2`)

This module formalizes the continuous-time Cole-Hopf Itô identity Eq. (173) and stochastic
verification theorem Eq. (174) of Appendix C, together with the Section 4.3 stochastic
optimal control problem (Eqs. (76)–(78)), admissibility set
`\mathcal{U}_{\mathrm{ad}}` (`IsSocpAdmissibleControl`), dynamic programming verification bound,
optimal feedback attainment, and zero-control correspondence on `IsDiffusionSDESolution`.

## Main declarations

- `IsC12On.coleHopfExp`, `coleHopfExp_ito_identity`, `coleHopfExp_ito_identity_predictable`,
  `coleHopf_stochastic_verification`: anisotropic `C^{1,2}` Cole-Hopf exponential Itô calculus
  and expectation formula Eq. (174).
- `controlledDrift`, `socpCostFunctional`, `IsSocpAdmissibleControl`, `socpStateProcess`,
  `socpStateProcess_isDiffusionSDESolution`, `socpStateProcess_eq_ae`,
  `socpCostFunctional_congr_sde`: controlled SDE drift, SOCP cost functional, and admissible
  control predicate `\mathcal{U}_{\mathrm{ad}}`.
- `socp_verification_identity_of_sde`, `socp_hjb_verification_le_state`,
  `socp_hjb_verification_le`, `socp_hjb_verification_le_of_sde`, `socp_optimal_feedback_eq`,
  `socp_optimal_feedback_eq_of_sde`, `socp_optimal_feedback_isMinOn`: verification inequality
  `v(0, x) ≤ J(u)` over `IsSocpAdmissibleControl` and attainment at
  `u^*(t, x) = -c \sigma(t, x)^\top \partial_x v(t, x)`.
- `coleHopf_socp_zero_control_init_eq`, `coleHopf_socp_zero_control_eq`,
  `coleHopf_socp_zero_control_eq_of_identDistrib`: identification of `(eq_sdeXtx)` with `(eq_xtu)`
  at zero control `u = 0`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix.Norms.Frobenius ENNReal NNReal Topology

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

section ColeHopfVerification

/-- Exponential Cole-Hopf transform `coleHopfExp c v` preserves anisotropic `IsC12On a b`
regularity. -/
theorem coleHopfExp_isC12On {d : ℕ} {a b : ℝ} (c : ℝ) {v : ℝ → Euc d → ℝ}
    (hv : IsC12On a b v) : IsC12On a b (coleHopfExp c v) := by
  have hval : ContinuousOn (Function.uncurry (coleHopfExp c v)) (Set.Icc a b ×ˢ Set.univ) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := -c ^ 2)).mul hv.continuousOn_val)).congr fun p _ ↦ by
      change coleHopfExp c v p.1 p.2 = Real.exp (-c ^ 2 * v p.1 p.2)
      rw [coleHopfExp_apply]
  have hdx_diff (t : ℝ) (ht : t ∈ Set.Icc a b) : Differentiable ℝ (v t) :=
    ((hv.spatial_contDiff2 t ht).of_le (m := 1) (by norm_num)).differentiable one_ne_zero
  refine ⟨fun t ht x ↦ by
      rw [show (fun s ↦ coleHopfExp c v s x) = fun s ↦ Real.exp (-c ^ 2 * v s x) from
        funext fun s ↦ coleHopfExp_apply c v s x]
      exact ((hv.differentiableAt_t t ht x).const_mul (-c ^ 2)).exp,
    fun t ht ↦ by
      rw [show coleHopfExp c v t = fun y ↦ Real.exp (-c ^ 2 * v t y) from
        funext fun y ↦ coleHopfExp_apply c v t y]
      exact Real.contDiff_exp.comp
        ((contDiff_const (c := -c ^ 2)).mul (hv.spatial_contDiff2 t ht)),
    hval, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hcont : ContinuousOn (fun p : ℝ × Euc d ↦
        -c ^ 2 * coleHopfExp c v p.1 p.2 * partialT v p.1 p.2) (Set.Icc a b ×ˢ Set.univ) :=
      (continuousOn_const.mul hval).mul hv.continuousOn_partialT
    refine hcont.congr fun p hp ↦ ?_
    exact partialT_coleHopfExp c (hv.differentiableAt_t p.1 hp.1 p.2)
  · have hcont : ContinuousOn (fun p : ℝ × Euc d ↦
        -c ^ 2 * coleHopfExp c v p.1 p.2 * partialX i v p.1 p.2) (Set.Icc a b ×ˢ Set.univ) :=
      (continuousOn_const.mul hval).mul (hv.continuousOn_partialX i)
    refine hcont.congr fun p hp ↦ ?_
    change partialX i (coleHopfExp c v) p.1 p.2 =
      -c ^ 2 * coleHopfExp c v p.1 p.2 * partialX i v p.1 p.2
    rw [partialX_apply, ← spatialPartial_apply,
      spatialPartial_coleHopfExp c (hdx_diff p.1 hp.1) i p.2,
      spatialPartial_apply, ← partialX_apply]
  · have hcont : ContinuousOn (fun p : ℝ × Euc d ↦
        -c ^ 2 * coleHopfExp c v p.1 p.2 * hessianX v p.1 p.2 i j +
        c ^ 4 * coleHopfExp c v p.1 p.2 *
          (partialX i v p.1 p.2 * partialX j v p.1 p.2)) (Set.Icc a b ×ˢ Set.univ) :=
      ((continuousOn_const.mul hval).mul (hv.continuousOn_hessianX i j)).add
        ((continuousOn_const.mul hval).mul
          ((hv.continuousOn_partialX i).mul (hv.continuousOn_partialX j)))
    refine hcont.congr fun p hp ↦ ?_
    exact hessianX_coleHopfExp c (hv.spatial_contDiff2 p.1 hp.1) p.2 i j

alias IsC12On.coleHopfExp := coleHopfExp_isC12On

private lemma ae_Ioo_of_nnvolume_Iic (t : ℝ≥0) :
    ∀ᵐ s ∂(nnvolume.restrict (Set.Iic t)), s ∈ Set.Ioo 0 t := by
  rw [ae_iff, show {s : ℝ≥0 | ¬ s ∈ Set.Ioo 0 t} = (Set.Ioo 0 t)ᶜ from rfl,
    Measure.restrict_apply measurableSet_Ioo.compl]
  have hsub : {s : ℝ≥0 | ¬ s ∈ Set.Ioo 0 t} ∩ Set.Iic t ⊆ ({0} : Set ℝ≥0) ∪ {t} := by
    intro s ⟨hs1, hs2⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs_pos
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm hs2 (le_of_not_gt fun hlt ↦ hs1 ⟨hs_pos, hlt⟩))
  exact measure_mono_null hsub (measure_union_null (measure_singleton 0) (measure_singleton t))

private lemma nnvolume_restrict_Iic_eq_Ioc_socp (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma memLp_predictableLeftSample_grad {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {P : Measure Ω} {T₀ : ℝ≥0} {X : ℝ≥0 → Ω → Euc d}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ X r ω)) (r₀ : ℝ) (F : ℝ → Euc d → ℝ)
    (σ : ℝ → Euc d → Mat d q) {k : Fin q}
    (hH_lp : MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω) *
          σ (r₀ + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω) *
          σ (r₀ + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P) := by
  have hae : ∀ᵐ p ∂((timeMeasure T₀).prod P), Continuous (fun r ↦ X r p.2) :=
    Measure.quasiMeasurePreserving_snd.ae hX_cont
  refine hH_lp.ae_eq (hae.mono fun ⟨r, ω⟩ hcX ↦ ?_)
  dsimp only [Function.uncurry_apply_pair]
  simp only [predictableLeftSample_eq_of_continuous hcX r]

private lemma ae_zero_spaceTime_martingale_coleHopf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {r₀ : ℝ} {T₀ : ℝ≥0} {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X)
    {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω) *
          σ (r₀ + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    let H : Fin q → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') *
        σ (r₀ + (r : ℝ)) (X r ω') i k) r
    Integrable (multiLocalItoIntegral hX.isBrownian H T₀) P ∧
      (∫ ω, multiLocalItoIntegral hX.isBrownian H T₀ ω ∂P) = 0 := by
  have := hX.isBrownian.isProbabilityMeasure
  let H : Fin q → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
    ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') *
      σ (r₀ + (r : ℝ)) (X r ω') i k) r
  have hH_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H k) := by
    have heq : H k = fun (r : ℝ≥0) ω' ↦ ∑ i : Fin d, (Set.Iic T₀).indicator (fun _ ↦
        partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') *
          ((Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (r : ℝ)) (X r ω') i k) r)) r := by
      ext r ω'; dsimp only [H]
      by_cases hr : r ≤ T₀ <;> simp [hr]
    rw [heq]
    exact locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_spacetime_grad hF hX.adapted_X hX.ae_continuous_X
        hX.locallyBrownianIntegrable_diff i k
  exact integral_multiLocalItoIntegral_indicator_eq_zero hX.isBrownian hX.ae_continuous_W
    (fun k ↦ (hH_loc k).isStronglyPredictable)
    (fun k r _ hr ↦ Set.indicator_of_notMem (not_le.mpr hr) _)
    (fun k ↦ memLp_predictableLeftSample_grad hX.ae_continuous_X r₀ F σ (hH_lp k))

/-- Cole-Hopf exponential Itô identity Eq. (173) along an `IsDiffusionSDESolution`. -/
theorem coleHopfExp_ito_identity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {r₀ : ℝ} {T₀ : ℝ≥0} {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X)
    {c : ℝ} {v : ℝ → Euc d → ℝ} (hv : IsC12On r₀ (r₀ + (T₀ : ℝ)) v) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      coleHopfExp c v r₀ (X₀ ω) =
        coleHopfExp c v (r₀ + (t : ℝ)) (X t ω) +
        ∫ s in Set.Iic t, c ^ 2 * coleHopfExp c v (r₀ + (s : ℝ)) (X s ω) *
          quadHjbOp b σ c v (r₀ + (s : ℝ)) (X s ω) ∂nnvolume -
        multiLocalItoIntegral hX.isBrownian
          (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
            ∑ i : Fin d, partialX i (coleHopfExp c v) (r₀ + (r : ℝ))
              (predictableLeftSample X r ω') * σ (r₀ + (r : ℝ)) (X r ω') i k) r) t ω := by
  filter_upwards [hX.spacetime_ito (hv.coleHopfExp c)] with ω hω t ht
  have h1 := hω t ht
  have hint_eq : ∫ s in Set.Iic t, (partialT (coleHopfExp c v) (r₀ + (s : ℝ)) (X s ω) +
      inner ℝ (b (r₀ + (s : ℝ)) (X s ω)) (gradX (coleHopfExp c v) (r₀ + (s : ℝ)) (X s ω)) +
      (1 / 2 : ℝ) * Matrix.trace (σ (r₀ + (s : ℝ)) (X s ω) *
        (σ (r₀ + (s : ℝ)) (X s ω)).transpose *
          hessianX (coleHopfExp c v) (r₀ + (s : ℝ)) (X s ω))) ∂nnvolume =
      -∫ s in Set.Iic t, c ^ 2 * coleHopfExp c v (r₀ + (s : ℝ)) (X s ω) *
        quadHjbOp b σ c v (r₀ + (s : ℝ)) (X s ω) ∂nnvolume := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hs_mem : r₀ + (s : ℝ) ∈ Set.Icc r₀ (r₀ + (T₀ : ℝ)) :=
      ⟨le_add_of_nonneg_right s.coe_nonneg,
        add_le_add_right (NNReal.coe_le_coe.mpr (hs.trans ht)) r₀⟩
    rw [coleHopfExp_linearOp_eq b σ c (hv.differentiableAt_t _ hs_mem (X s ω))
      (hv.spatial_contDiff2 _ hs_mem)]
    ring
  rw [hint_eq] at h1
  linarith

/-- Cole-Hopf exponential Itô identity Eq. (173) without `predictableLeftSample` when `X`
is `IsStronglyPredictable ℱ X`. -/
theorem coleHopfExp_ito_identity_predictable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {r₀ : ℝ} {T₀ : ℝ≥0} {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X)
    (hX_pred : IsStronglyPredictable ℱ X)
    {c : ℝ} {v : ℝ → Euc d → ℝ} (hv : IsC12On r₀ (r₀ + (T₀ : ℝ)) v) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      coleHopfExp c v r₀ (X₀ ω) =
        coleHopfExp c v (r₀ + (t : ℝ)) (X t ω) +
        ∫ s in Set.Iic t, c ^ 2 * coleHopfExp c v (r₀ + (s : ℝ)) (X s ω) *
          quadHjbOp b σ c v (r₀ + (s : ℝ)) (X s ω) ∂nnvolume -
        multiLocalItoIntegral hX.isBrownian
          (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
            ∑ i : Fin d, partialX i (coleHopfExp c v) (r₀ + (r : ℝ)) (X r ω') *
              σ (r₀ + (r : ℝ)) (X r ω') i k) r) t ω := by
  filter_upwards [hX.spacetime_ito_predictable hX_pred (hv.coleHopfExp c)] with ω hω t ht
  have h1 := hω t ht
  have hint_eq : ∫ s in Set.Iic t, (partialT (coleHopfExp c v) (r₀ + (s : ℝ)) (X s ω) +
      inner ℝ (b (r₀ + (s : ℝ)) (X s ω)) (gradX (coleHopfExp c v) (r₀ + (s : ℝ)) (X s ω)) +
      (1 / 2 : ℝ) * Matrix.trace (σ (r₀ + (s : ℝ)) (X s ω) *
        (σ (r₀ + (s : ℝ)) (X s ω)).transpose *
          hessianX (coleHopfExp c v) (r₀ + (s : ℝ)) (X s ω))) ∂nnvolume =
      -∫ s in Set.Iic t, c ^ 2 * coleHopfExp c v (r₀ + (s : ℝ)) (X s ω) *
        quadHjbOp b σ c v (r₀ + (s : ℝ)) (X s ω) ∂nnvolume := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hs_mem : r₀ + (s : ℝ) ∈ Set.Icc r₀ (r₀ + (T₀ : ℝ)) :=
      ⟨le_add_of_nonneg_right s.coe_nonneg,
        add_le_add_right (NNReal.coe_le_coe.mpr (hs.trans ht)) r₀⟩
    rw [coleHopfExp_linearOp_eq b σ c (hv.differentiableAt_t _ hs_mem (X s ω))
      (hv.spatial_contDiff2 _ hs_mem)]
    ring
  rw [hint_eq] at h1
  linarith

/-- General Cole-Hopf stochastic verification theorem Eq. (174) along any filtered
Brownian diffusion `IsDiffusionSDESolution` starting at `(s, x)`. Integrability of
`\exp(-c^2 g(X_T))` is derived from the `L²` martingale condition via
`integral_multiLocalItoIntegral_indicator_eq_zero`. -/
theorem coleHopf_stochastic_verification
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {c s T : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc 0 T) (x : Euc d)
    {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ s ⟨T - s, sub_nonneg.mpr hs.2⟩ (fun _ ↦ x) X)
    {v : ℝ → Euc d → ℝ} {g : Euc d → ℝ}
    (hv : IsC12On s T v)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v T y = g y)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic (⟨T - s, sub_nonneg.mpr hs.2⟩ : ℝ≥0)).indicator (fun _ ↦
        ∑ i : Fin d, partialX i (coleHopfExp c v) (s + (r : ℝ)) (X r ω) *
          σ (s + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure ⟨T - s, sub_nonneg.mpr hs.2⟩).prod P)) :
    Integrable (fun ω ↦ Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω))) P ∧
    v s x = -(1 / c ^ 2) * Real.log (∫ ω,
      Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) ∂P) := by
  have := hX.isBrownian.isProbabilityMeasure
  let T₀ : ℝ≥0 := ⟨T - s, sub_nonneg.mpr hs.2⟩
  have hT_eq : s + (T₀ : ℝ) = T := by change s + (T - s) = T; ring
  have hv' : IsC12On s (s + (T₀ : ℝ)) v := by rwa [hT_eq]
  obtain ⟨hM_int, hM_zero⟩ :=
    ae_zero_spaceTime_martingale_coleHopf hX (hv'.coleHopfExp c) hH_lp
  have hae_eq : (fun ω ↦ Real.exp (-c ^ 2 * g (X T₀ ω))) =ᵐ[P] fun ω ↦
      coleHopfExp c v s x + multiLocalItoIntegral hX.isBrownian
        (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i (coleHopfExp c v) (s + (r : ℝ))
            (predictableLeftSample X r ω') * σ (s + (r : ℝ)) (X r ω') i k) r) T₀ ω := by
    filter_upwards [coleHopfExp_ito_identity hX (c := c) hv'] with ω hω
    have h1 := hω T₀ le_rfl
    have hdrift0 : ∫ r in Set.Iic T₀, c ^ 2 * coleHopfExp c v (s + (r : ℝ)) (X r ω) *
        quadHjbOp b σ c v (s + (r : ℝ)) (X r ω) ∂nnvolume = 0 := by
      refine integral_eq_zero_of_ae ((ae_Ioo_of_nnvolume_Iic T₀).mono fun r hr ↦ ?_)
      have hmem : s + (r : ℝ) ∈ Set.Ico 0 T :=
        ⟨le_add_of_le_of_nonneg hs.1 r.coe_nonneg,
          by rw [← hT_eq]; exact add_lt_add_right (NNReal.coe_lt_coe.mpr hr.2) s⟩
      dsimp only
      rw [hpde _ hmem (X r ω), mul_zero]
      rfl
    rw [hdrift0, add_zero, hT_eq] at h1
    rw [show coleHopfExp c v T (X T₀ ω) = Real.exp (-c ^ 2 * g (X T₀ ω)) by
      rw [coleHopfExp_apply, hterm]] at h1
    linarith
  have hInt : Integrable (fun ω ↦ Real.exp (-c ^ 2 * g (X T₀ ω))) P :=
    ((integrable_const (coleHopfExp c v s x)).add hM_int).congr hae_eq.symm
  refine ⟨hInt, ?_⟩
  have hlog : ∫ ω, Real.exp (-c ^ 2 * g (X T₀ ω)) ∂P = Real.exp (-c ^ 2 * v s x) := by
    rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hM_int, integral_const,
      probReal_univ, one_smul, hM_zero, add_zero, coleHopfExp_apply]
  rw [hlog, Real.log_exp]
  field_simp [pow_ne_zero 2 hc]

end ColeHopfVerification

/-! ### Section 4.3: Stochastic Optimal Control Problem (SOCP) and Verification -/

section SOCP

/-- Controlled drift `b(t, x) + c \sigma(t, x) u(t, x)` in Eq. (77). -/
noncomputable def controlledDrift {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (u : ℝ → Euc d → Euc q) (t : ℝ) (x : Euc d) : Euc d :=
  b t x + c • (σ t x).toEuclideanLin (u t x)

theorem controlledDrift_def {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (u : ℝ → Euc d → Euc q) : controlledDrift b σ c u =
      fun t x ↦ b t x + c • (σ t x).toEuclideanLin (u t x) := by rfl

@[simp, grind =]
theorem controlledDrift_apply {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) (u : ℝ → Euc d → Euc q) (t : ℝ) (x : Euc d) :
    controlledDrift b σ c u t x = b t x + c • (σ t x).toEuclideanLin (u t x) := by rfl

@[simp]
theorem controlledDrift_zero {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) : controlledDrift b σ c (0 : ℝ → Euc d → Euc q) = b := by
  ext t x i; simp [controlledDrift_apply]

theorem controlledDrift_zero_fun {d q : ℕ} (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (c : ℝ) : controlledDrift b σ c (fun _ _ ↦ 0) = b := controlledDrift_zero b σ c

/-- SOCP objective functional `J(u)` from Eq. (76). -/
noncomputable def socpCostFunctional {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (P : Measure Ω)
    (g : Euc d → ℝ) (T : ℝ) (u : ℝ → Euc d → Euc q) (X : ℝ → Ω → Euc d) : ℝ :=
  (∫ t in Set.Icc 0 T, (1 / 2 : ℝ) * ∫ ω, ‖u t (X t ω)‖ ^ 2 ∂P) + ∫ ω, g (X T ω) ∂P

theorem socpCostFunctional_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (P : Measure Ω)
    (g : Euc d → ℝ) (T : ℝ) : socpCostFunctional (q := q) P g T = fun u X ↦
      (∫ t in Set.Icc 0 T, (1 / 2 : ℝ) * ∫ ω, ‖u t (X t ω)‖ ^ 2 ∂P) + ∫ ω, g (X T ω) ∂P := by rfl

@[simp, grind =]
theorem socpCostFunctional_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (P : Measure Ω)
    (g : Euc d → ℝ) (T : ℝ) (u : ℝ → Euc d → Euc q) (X : ℝ → Ω → Euc d) :
    socpCostFunctional P g T u X =
      (∫ t in Set.Icc 0 T, (1 / 2 : ℝ) * ∫ ω, ‖u t (X t ω)‖ ^ 2 ∂P) + ∫ ω, g (X T ω) ∂P := by rfl

/-- Admissible control predicate `\mathcal{U}_{\mathrm{ad}}` (`manuscript_r1.tex:1158-1162`):
Borel measurable feedback `u` admitting a pathwise-unique strong solution `X` on `[0, T₀]` to
Eq. (77) with finite running and terminal cost expectations in Eq. (76). -/
structure IsSocpAdmissibleControl {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    (T₀ : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ) (W : Fin q → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q) (c : ℝ) (g : Euc d → ℝ)
    (X₀ : Ω → Euc d) (u : ℝ → Euc d → Euc q) : Prop where
  /-- Borel measurability of `(t, x) ↦ u(t, x)`. -/
  measurable_u : Measurable (Function.uncurry u)
  /-- Existence of a strong solution `X` to Eq. (77) on `[0, T₀]` with finite cost
  expectations. -/
  exists_sde : ∃ X : ℝ≥0 → Ω → Euc d,
    IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ X₀ X ∧
    Integrable (fun p : ℝ × Ω ↦ ‖u p.1 (X p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) ∧
    Integrable (fun ω ↦ g (X T₀ ω)) P
  /-- Pathwise uniqueness on `[0, T₀]` for strong solutions of Eq. (77). -/
  unique_sde : ∀ X X' : ℝ≥0 → Ω → Euc d,
    IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ X₀ X →
    IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ X₀ X' →
    ∀ᵐ ω ∂P, ∀ t ≤ T₀, X' t ω = X t ω

/-- Canonical controlled state process `X^u` associated to an admissible control
`hu : IsSocpAdmissibleControl ... u`. -/
noncomputable def socpStateProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {X₀ : Ω → Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g X₀ u) : ℝ≥0 → Ω → Euc d :=
  Classical.choose hu.exists_sde

/-- `socpStateProcess hu` solves the controlled SDE Eq. (77) on `[0, T₀]`. -/
theorem socpStateProcess_isDiffusionSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {X₀ : Ω → Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g X₀ u) :
    IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ X₀ (socpStateProcess hu) :=
  (Classical.choose_spec hu.exists_sde).1

/-- Any strong solution `X` of Eq. (77) is `P`-a.s. indistinguishable on `[0, T₀]` from
`socpStateProcess hu`. -/
theorem socpStateProcess_eq_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {X₀ : Ω → Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g X₀ u) {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ X₀ X) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀, X t ω = socpStateProcess hu t ω :=
  hu.unique_sde _ _ (socpStateProcess_isDiffusionSDESolution hu) hX

/-- The SOCP objective `socpCostFunctional` is invariant across pathwise-unique solutions `X` of
Eq. (77). -/
theorem socpCostFunctional_congr_sde {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {X₀ : Ω → Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g X₀ u) {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ X₀ X) :
    socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ X t.toNNReal ω) =
      socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ socpStateProcess hu t.toNNReal ω) := by
  have hae := socpStateProcess_eq_ae hu hX
  rw [socpCostFunctional_apply, socpCostFunctional_apply]
  have h1 : ∫ t in Set.Icc 0 (T₀ : ℝ), (1 / 2 : ℝ) * ∫ ω, ‖u t (X t.toNNReal ω)‖ ^ 2 ∂P =
      ∫ t in Set.Icc 0 (T₀ : ℝ), (1 / 2 : ℝ) *
        ∫ ω, ‖u t (socpStateProcess hu t.toNNReal ω)‖ ^ 2 ∂P := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    congr 1
    exact integral_congr_ae (hae.mono fun ω hω ↦
      congrArg (fun y ↦ ‖u t y‖ ^ 2) (hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)))
  have h2 : ∫ ω, g (X T₀ ω) ∂P = ∫ ω, g (socpStateProcess hu T₀ ω) ∂P :=
    integral_congr_ae (hae.mono fun ω hω ↦ congrArg g (hω T₀ le_rfl))
  simp only [Real.toNNReal_coe, h1, h2]

private lemma measurePreserving_coe_Ioc_Icc (T₀ : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ)
      (nnvolume.restrict (Set.Ioc 0 T₀)) (volume.restrict (Set.Icc 0 (T₀ : ℝ))) := by
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T₀ : ℝ) = Set.Ioc 0 T₀ := by
    ext s; simp [NNReal.coe_pos, NNReal.coe_le_coe]
  have hinter : Set.Ioc (0 : ℝ) (T₀ : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (T₀ : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter,
    restrict_Ioc_eq_restrict_Icc]

private lemma spaceTime_drift_inner_trace_eq_socp {d q : ℕ} (F : ℝ → Euc d → ℝ)
    (b_val : Euc d) (σ_val : Mat d q) (t : ℝ) (x : Euc d) :
    (partialT F t x + ∑ i : Fin d, partialX i F t x * b_val i +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        hessianX F t x i j * ∑ k : Fin q, σ_val i k * σ_val j k) =
    partialT F t x + inner ℝ b_val (gradX F t x) +
      (1 / 2 : ℝ) * Matrix.trace (σ_val * σ_val.transpose * hessianX F t x) := by
  have h1 : ∑ i : Fin d, partialX i F t x * b_val i = inner ℝ b_val (gradX F t x) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, gradX_apply,
      partialX_apply]
  have h2 : ∑ i : Fin d, ∑ j : Fin d,
        hessianX F t x i j * ∑ k : Fin q, σ_val i k * σ_val j k =
      Matrix.trace (σ_val * σ_val.transpose * hessianX F t x) := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

/-- Exact dynamic programming discrepancy identity `J(u) - v(0, x) = (1/2) E[∫₀^{T₀} ‖u - u*‖²]`
along any controlled `IsDiffusionSDESolution`, without uniform boundedness assumptions. -/
theorem socp_verification_identity_of_sde
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {u : ℝ → Euc d → Euc q} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ (fun _ ↦ x) X)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hu_int : Integrable (fun p : ℝ × Ω ↦ ‖u p.1 (X p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P))
    (hg_int : Integrable (fun ω ↦ g (X T₀ ω)) P)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ X t.toNNReal ω) - v 0 x =
      ∫ ω, (∫ s in Set.Ioc 0 T₀, (1 / 2 : ℝ) *
        ‖u (s : ℝ) (X s ω) -
          (-c • (σ (s : ℝ) (X s ω)).transpose.toEuclideanLin
            (gradX v (s : ℝ) (X s ω)))‖ ^ 2 ∂nnvolume) ∂P := by
  have := hX.isBrownian.isProbabilityMeasure
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T₀)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 (T₀ : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hv0 : IsC12On 0 (0 + (T₀ : ℝ)) v := by simpa only [zero_add] using hv
  have hemb_prod : MeasurableEmbedding (Prod.map ((↑) : ℝ≥0 → ℝ) (id : Ω → Ω)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).prodMap MeasurableEmbedding.id
  have hmp_prod : MeasurePreserving (Prod.map ((↑) : ℝ≥0 → ℝ) (id : Ω → Ω))
      ((nnvolume.restrict (Set.Ioc 0 T₀)).prod P)
      ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) :=
    (measurePreserving_coe_Ioc_Icc T₀).prod (MeasurePreserving.id P)
  let U_real : ℝ × Ω → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖u p.1 (X p.1.toNNReal p.2)‖ ^ 2
  let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ (1 / 2 : ℝ) * ‖u (s : ℝ) (X s ω)‖ ^ 2
  have hU_real_int : Integrable U_real ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) :=
    hu_int.const_mul (1 / 2 : ℝ)
  have hU_prod_int :
      Integrable (Function.uncurry U) ((nnvolume.restrict (Set.Ioc 0 T₀)).prod P) := by
    have hU_eq : U_real ∘ Prod.map ((↑) : ℝ≥0 → ℝ) (id : Ω → Ω) = Function.uncurry U := by
      ext ⟨s, ω⟩; simp [U_real, U]
    rw [← hU_eq]
    exact (hmp_prod.integrable_comp_emb hemb_prod).mpr hU_real_int
  have hU_int_eq : (∫ t in Set.Icc 0 (T₀ : ℝ), (1 / 2 : ℝ) *
        ∫ ω, ‖u t (X t.toNNReal ω)‖ ^ 2 ∂P) =
      ∫ ω, (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) ∂P := by
    have h1 : (∫ t in Set.Icc 0 (T₀ : ℝ), (1 / 2 : ℝ) *
        ∫ ω, ‖u t (X t.toNNReal ω)‖ ^ 2 ∂P) =
        ∫ p, U_real p ∂((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) := by
      simp_rw [← integral_const_mul]
      exact (integral_prod U_real hU_real_int).symm
    have h2 : ∫ p, U_real p ∂((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) =
        ∫ p, Function.uncurry U p ∂((nnvolume.restrict (Set.Ioc 0 T₀)).prod P) := by
      have h2_eq : (fun x : ℝ≥0 × Ω ↦ U_real (Prod.map ((↑) : ℝ≥0 → ℝ) (id : Ω → Ω) x)) =
          Function.uncurry U := by
        ext ⟨s, ω⟩; simp [U_real, U]
      rw [← hmp_prod.integral_comp hemb_prod, h2_eq]
    rw [h1, h2]
    exact integral_prod_symm (Function.uncurry U) hU_prod_int
  have hU_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ U s ω) (Set.Ioc 0 T₀) nnvolume :=
    hU_prod_int.prod_left_ae
  have hU_outer_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) P :=
    hU_prod_int.integral_prod_right
  have hH_lp0 : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (0 + (r : ℝ)) (X r ω) * σ (0 + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P) := by
    simpa only [zero_add] using hH_lp
  obtain ⟨hM_int0, hM_zero0⟩ := ae_zero_spaceTime_martingale_coleHopf hX hv0 hH_lp0
  let H_pred : Fin q → ℝ≥0 → Ω → ℝ := fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
    ∑ i : Fin d, partialX i v (r : ℝ) (predictableLeftSample X r ω') *
      σ (r : ℝ) (X r ω') i k) r
  have hM_int : Integrable (multiLocalItoIntegral hX.isBrownian H_pred T₀) P := by
    simpa only [zero_add] using hM_int0
  have hM_zero : (∫ ω, multiLocalItoIntegral hX.isBrownian H_pred T₀ ω ∂P) = 0 := by
    simpa only [zero_add] using hM_zero0
  let A (s : ℝ≥0) (ω : Ω) : ℝ := partialT v (s : ℝ) (X s ω) +
    inner ℝ (controlledDrift b σ c u (s : ℝ) (X s ω)) (gradX v (s : ℝ) (X s ω)) +
    (1 / 2 : ℝ) * Matrix.trace (σ (s : ℝ) (X s ω) * (σ (s : ℝ) (X s ω)).transpose *
      hessianX v (s : ℝ) (X s ω))
  let D (s : ℝ≥0) (ω : Ω) : ℝ := (1 / 2 : ℝ) *
    ‖u (s : ℝ) (X s ω) -
      (-c • (σ (s : ℝ) (X s ω)).transpose.toEuclideanLin (gradX v (s : ℝ) (X s ω)))‖ ^ 2
  have hA_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ A s ω) (Set.Ioc 0 T₀) nnvolume := by
    have hdrift_raw := ae_integrableOn_spacetime_ito_drift hv0 hX.ae_continuous_X
      hX.locallyBrownianIntegrable_diff hX.ae_integrableOn_drift
    filter_upwards [hdrift_raw] with ω hω
    dsimp only [IntegrableOn]
    rw [← nnvolume_restrict_Iic_eq_Ioc_socp]
    refine hω.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    have hs_mem : s ∈ Set.Iic T₀ := hs
    simp only [Set.indicator_of_mem hs_mem, zero_add]
    exact spaceTime_drift_inner_trace_eq_socp v (controlledDrift b σ c u (s : ℝ) (X s ω))
      (σ (s : ℝ) (X s ω)) (s : ℝ) (X s ω)
  have hD_split : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T₀, D s ω ∂nnvolume) =
        (∫ s in Set.Ioc 0 T₀, A s ω ∂nnvolume) + (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) := by
    filter_upwards [hA_ae_int, hU_ae_int] with ω hAω hUω
    have hae_D : (fun s : ℝ≥0 ↦ D s ω) =ᵐ[nnvolume.restrict (Set.Ioc 0 T₀)]
        fun s ↦ A s ω + U s ω := by
      have hae_oo : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T₀)), s ∈ Set.Ioo 0 T₀ := by
        rw [← nnvolume_restrict_Iic_eq_Ioc_socp]; exact ae_Ioo_of_nnvolume_Iic T₀
      filter_upwards [hae_oo] with s hs
      have hs_ico : (s : ℝ) ∈ Set.Ico 0 (T₀ : ℝ) := ⟨s.coe_nonneg, NNReal.coe_lt_coe.mpr hs.2⟩
      have hq := hpde (s : ℝ) hs_ico (X s ω)
      rw [quadHjbOp_apply] at hq
      have hcsq := quadHjb_hamiltonian_complete_sq b σ c v (s : ℝ) (X s ω) (u (s : ℝ) (X s ω))
      dsimp only [D, A, U]
      rw [controlledDrift_apply]
      linarith
    rw [integral_congr_ae hae_D, integral_add hAω hUω]
  have hito := hX.spacetime_ito hv0
  have hD_ae_eq : (fun ω ↦ ∫ s in Set.Ioc 0 T₀, D s ω ∂nnvolume) =ᵐ[P]
      fun ω ↦ g (X T₀ ω) - v 0 x + (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) -
        multiLocalItoIntegral hX.isBrownian H_pred T₀ ω := by
    filter_upwards [hD_split, hito] with ω hDω hω
    have h1 := hω T₀ le_rfl
    simp only [zero_add] at h1
    rw [hterm, nnvolume_restrict_Iic_eq_Ioc_socp] at h1
    change g (X T₀ ω) - v 0 x = multiLocalItoIntegral hX.isBrownian H_pred T₀ ω +
      ∫ s in Set.Ioc 0 T₀, A s ω ∂nnvolume at h1
    linarith
  rw [socpCostFunctional_apply]
  simp only [Real.toNNReal_coe]
  rw [add_sub_assoc, hU_int_eq]
  calc (∫ ω, (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) ∂P) +
        ((∫ ω, g (X T₀ ω) ∂P) - v 0 x)
      = (∫ ω, g (X T₀ ω) ∂P) - (∫ _ : Ω, v 0 x ∂P) +
          (∫ ω, (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) ∂P) -
          (∫ ω, multiLocalItoIntegral hX.isBrownian H_pred T₀ ω ∂P) := by
        rw [integral_const, probReal_univ, one_smul, hM_zero, sub_zero]; ring
    _ = ∫ ω, (g (X T₀ ω) - v 0 x + (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) -
          multiLocalItoIntegral hX.isBrownian H_pred T₀ ω) ∂P := by
        have hsub1 : (∫ ω, g (X T₀ ω) ∂P) - (∫ _ : Ω, v 0 x ∂P) =
            ∫ ω, (g (X T₀ ω) - v 0 x) ∂P :=
          (integral_sub hg_int (integrable_const _)).symm
        have hadd2 : (∫ ω, (g (X T₀ ω) - v 0 x) ∂P) +
              (∫ ω, (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) ∂P) =
            ∫ ω, (g (X T₀ ω) - v 0 x + ∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) ∂P :=
          (integral_add (hg_int.sub (integrable_const _)) hU_outer_int).symm
        have hsub3 : (∫ ω, (g (X T₀ ω) - v 0 x + ∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) ∂P) -
              (∫ ω, multiLocalItoIntegral hX.isBrownian H_pred T₀ ω ∂P) =
            ∫ ω, (g (X T₀ ω) - v 0 x + (∫ s in Set.Ioc 0 T₀, U s ω ∂nnvolume) -
              multiLocalItoIntegral hX.isBrownian H_pred T₀ ω) ∂P :=
          (integral_sub ((hg_int.sub (integrable_const _)).add hU_outer_int) hM_int).symm
        rw [hsub1, hadd2, hsub3]
    _ = ∫ ω, (∫ s in Set.Ioc 0 T₀, D s ω ∂nnvolume) ∂P := integral_congr_ae hD_ae_eq.symm

/-- Dynamic programming verification lower bound `v(0, x) ≤ J(u)` along any controlled
`IsDiffusionSDESolution`. -/
theorem socp_hjb_verification_le_state
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {u : ℝ → Euc d → Euc q} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ (fun _ ↦ x) X)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hu_int : Integrable (fun p : ℝ × Ω ↦ ‖u p.1 (X p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P))
    (hg_int : Integrable (fun ω ↦ g (X T₀ ω)) P)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    v 0 x ≤ socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ X t.toNNReal ω) := by
  have hid := socp_verification_identity_of_sde hX hv hpde hterm hu_int hg_int hH_lp
  have hnn : 0 ≤ ∫ ω, (∫ s in Set.Ioc 0 T₀, (1 / 2 : ℝ) *
      ‖u (s : ℝ) (X s ω) -
        (-c • (σ (s : ℝ) (X s ω)).transpose.toEuclideanLin
          (gradX v (s : ℝ) (X s ω)))‖ ^ 2 ∂nnvolume) ∂P :=
    integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
  linarith

/-- Dynamic programming verification lower bound `v(0, x) ≤ J(u)` over admissible controls
`IsSocpAdmissibleControl` (Eq. (76)). -/
theorem socp_hjb_verification_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
          σ (r : ℝ) (socpStateProcess hu r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    v 0 x ≤ socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ socpStateProcess hu t.toNNReal ω) :=
  let hspec := Classical.choose_spec hu.exists_sde
  socp_hjb_verification_le_state hspec.1 hv hpde hterm hspec.2.1 hspec.2.2 hH_lp

/-- Dynamic programming verification lower bound `v(0, x) ≤ J(u)` evaluated along any solution `X`
of Eq. (77) for an admissible control `hu : IsSocpAdmissibleControl ... u`. -/
theorem socp_hjb_verification_le_of_sde
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u)
    {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ (fun _ ↦ x) X)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    v 0 x ≤ socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ X t.toNNReal ω) := by
  have := hX.isBrownian.isProbabilityMeasure
  rw [socpCostFunctional_congr_sde hu hX]
  have hae_state := socpStateProcess_eq_ae hu hX
  have hae_prod : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ≤ T₀ →
      X p.1 p.2 = socpStateProcess hu p.1 p.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hae_state).mono fun p hp hpt ↦ hp p.1 hpt
  refine socp_hjb_verification_le hu hv hpde hterm fun k ↦ (hH_lp k).ae_eq ?_
  filter_upwards [hae_prod] with ⟨r, ω⟩ hp
  change (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r =
    (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
        σ (r : ℝ) (socpStateProcess hu r ω) i k) r
  by_cases hpt : r ≤ T₀
  · simp only [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hpt), hp hpt]
  · simp only [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hpt)]

/-- Optimal feedback value identity `J(u^*) = v(0, x)` for an admissible control `u` agreeing with
`-c \sigma(t, x)^\top \partial_x v(t, x)` on `[0, T₀]` (Eq. (75), Eq. (76)).
-/
theorem socp_optimal_feedback_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hu_opt : ∀ t ∈ Set.Icc 0 (T₀ : ℝ), ∀ y : Euc d,
      u t y = -c • (σ t y).transpose.toEuclideanLin (gradX v t y))
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
          σ (r : ℝ) (socpStateProcess hu r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ socpStateProcess hu t.toNNReal ω) = v 0 x := by
  let hspec := Classical.choose_spec hu.exists_sde
  have hid := socp_verification_identity_of_sde hspec.1 hv hpde hterm hspec.2.1 hspec.2.2 hH_lp
  have hzero : ∀ ω, (∫ s in Set.Ioc 0 T₀, (1 / 2 : ℝ) *
      ‖u (s : ℝ) (socpStateProcess hu s ω) -
        (-c • (σ (s : ℝ) (socpStateProcess hu s ω)).transpose.toEuclideanLin
          (gradX v (s : ℝ) (socpStateProcess hu s ω)))‖ ^ 2 ∂nnvolume) = 0 := fun ω ↦
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [hu_opt (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (socpStateProcess hu s ω),
        sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  change socpCostFunctional P g (T₀ : ℝ) u
      (fun t ω ↦ socpStateProcess hu t.toNNReal ω) - v 0 x = _ at hid
  dsimp only [socpStateProcess] at hzero
  simp_rw [hzero, integral_zero] at hid
  linarith

/-- Optimal feedback value identity `J(u^*) = v(0, x)` evaluated on any solution `X` of
Eq. (77) for an admissible optimal feedback control. -/
theorem socp_optimal_feedback_eq_of_sde
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u)
    {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c u) σ 0 T₀ (fun _ ↦ x) X)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hu_opt : ∀ t ∈ Set.Icc 0 (T₀ : ℝ), ∀ y : Euc d,
      u t y = -c • (σ t y).transpose.toEuclideanLin (gradX v t y))
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ X t.toNNReal ω) = v 0 x := by
  have := hX.isBrownian.isProbabilityMeasure
  rw [socpCostFunctional_congr_sde hu hX]
  have hae_state := socpStateProcess_eq_ae hu hX
  have hae_prod : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ≤ T₀ →
      X p.1 p.2 = socpStateProcess hu p.1 p.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hae_state).mono fun p hp hpt ↦ hp p.1 hpt
  refine socp_optimal_feedback_eq hu hv hpde hterm hu_opt fun k ↦ (hH_lp k).ae_eq ?_
  filter_upwards [hae_prod] with ⟨r, ω⟩ hp
  change (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i v (r : ℝ) (X r ω) * σ (r : ℝ) (X r ω) i k) r =
    (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
        σ (r : ℝ) (socpStateProcess hu r ω) i k) r
  by_cases hpt : r ≤ T₀
  · simp only [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hpt), hp hpt]
  · simp only [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hpt)]

/-- Global SOCP optimality `\min_{u \in \mathcal{U}_{\mathrm{ad}}} J(u)` attained at
`u^*(t, x) = -c \sigma(t, x)^\top \partial_x v(t, x)` (Eq. (76)). -/
theorem socp_optimal_feedback_isMinOn
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} {g : Euc d → ℝ}
    {x : Euc d} {v : ℝ → Euc d → ℝ}
    (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (huStar : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x)
      (fun t y ↦ -c • (σ t y).transpose.toEuclideanLin (gradX v t y)))
    (hH_lp_star : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess huStar r ω) *
          σ (r : ℝ) (socpStateProcess huStar r ω) i k) r)
      2 ((timeMeasure T₀).prod P))
    {u : ℝ → Euc d → Euc q}
    (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u)
    (hH_lp_u : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
          σ (r : ℝ) (socpStateProcess hu r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    socpCostFunctional P g (T₀ : ℝ)
        (fun t y ↦ -c • (σ t y).transpose.toEuclideanLin (gradX v t y))
        (fun t ω ↦ socpStateProcess huStar t.toNNReal ω) ≤
      socpCostFunctional P g (T₀ : ℝ) u (fun t ω ↦ socpStateProcess hu t.toNNReal ω) := by
  rw [socp_optimal_feedback_eq huStar hv hpde hterm (fun _ _ _ ↦ rfl) hH_lp_star]
  exact socp_hjb_verification_le hu hv hpde hterm hH_lp_u

/-- Zero-control SOCP identification at `t = 0`: any uncontrolled SDE solution `X` of
Eq. (171) coincides `P`-a.s. on `[0, T₀]` with `socpStateProcess hu0` (`u = 0`), and
both satisfy Eq. (78) at `v(0, x)`. -/
theorem coleHopf_socp_zero_control_init_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {T₀ : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} {c : ℝ} (hc : c ≠ 0)
    {g : Euc d → ℝ} {x : Euc d}
    (hu0 : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) (0 : ℝ → Euc d → Euc q))
    {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ 0 T₀ (fun _ ↦ x) X)
    {v : ℝ → Euc d → ℝ} (hv : IsC12On 0 (T₀ : ℝ) v)
    (hpde : ∀ t ∈ Set.Ico 0 (T₀ : ℝ), ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v (T₀ : ℝ) y = g y)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i (coleHopfExp c v) (r : ℝ) (X r ω) *
          σ (r : ℝ) (X r ω) i k) r)
      2 ((timeMeasure T₀).prod P)) :
    (∀ᵐ ω ∂P, ∀ t ≤ T₀, X t ω = socpStateProcess hu0 t ω) ∧
    v 0 x = -(1 / c ^ 2) * Real.log (∫ ω, Real.exp (-c ^ 2 * g (X T₀ ω)) ∂P) ∧
    v 0 x = -(1 / c ^ 2) * Real.log
      (∫ ω, Real.exp (-c ^ 2 * v (T₀ : ℝ) (socpStateProcess hu0 T₀ ω)) ∂P) := by
  have hX_ctrl : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c (0 : ℝ → Euc d → Euc q))
      σ 0 T₀ (fun _ ↦ x) X := by simpa only [controlledDrift_zero] using hX
  have hae := socpStateProcess_eq_ae hu0 hX_ctrl
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 (T₀ : ℝ) := ⟨le_rfl, T₀.coe_nonneg⟩
  have hT_sub : (⟨(T₀ : ℝ) - 0, sub_nonneg.mpr hs0.2⟩ : ℝ≥0) = T₀ := by ext; simp
  have hv0 := (coleHopf_stochastic_verification hc hs0 x
    (by simpa only [hT_sub] using hX) hv hpde hterm (fun k ↦ by
      have hk := hH_lp k
      simp only [hT_sub, zero_add] at hk ⊢
      exact hk)).2
  have hlog_eq : ∫ ω, Real.exp (-c ^ 2 * g (X T₀ ω)) ∂P =
      ∫ ω, Real.exp (-c ^ 2 * v (T₀ : ℝ) (socpStateProcess hu0 T₀ ω)) ∂P :=
    integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω T₀ le_rfl, hterm])
  exact ⟨hae, by simpa only [hT_sub] using hv0, by simpa only [hT_sub, hlog_eq] using hv0⟩

/-- Identically-distributed Cole-Hopf / zero-control identification (`manuscript_r1.tex:2178-2182`)
when `X` solves Eq. (171) on `[s, T]` and `X_zero` shares the conditional terminal law of
`X_T^0` given `X_s^0 = x`. -/
theorem coleHopf_socp_zero_control_eq_of_identDistrib
    {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {c s T : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc 0 T) (x : Euc d)
    {X : ℝ≥0 → Ω → Euc d} {X_zero : ℝ≥0 → Ω' → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ s ⟨T - s, sub_nonneg.mpr hs.2⟩ (fun _ ↦ x) X)
    (hId : IdentDistrib (X ⟨T - s, sub_nonneg.mpr hs.2⟩)
      (X_zero ⟨T - s, sub_nonneg.mpr hs.2⟩) P P')
    {v : ℝ → Euc d → ℝ} {g : Euc d → ℝ} (hv : IsC12On s T v)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v T y = g y)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic (⟨T - s, sub_nonneg.mpr hs.2⟩ : ℝ≥0)).indicator (fun _ ↦
        ∑ i : Fin d, partialX i (coleHopfExp c v) (s + (r : ℝ)) (X r ω) *
          σ (s + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure ⟨T - s, sub_nonneg.mpr hs.2⟩).prod P)) :
    v s x = -(1 / c ^ 2) * Real.log
        (∫ ω, Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) ∂P) ∧
    v s x = -(1 / c ^ 2) * Real.log
        (∫ ω', Real.exp (-c ^ 2 * v T (X_zero ⟨T - s, sub_nonneg.mpr hs.2⟩ ω')) ∂P') := by
  have hv_ver := (coleHopf_stochastic_verification hc hs x hX hv hpde hterm hH_lp).2
  have hcont : Continuous (fun y : Euc d ↦ Real.exp (-c ^ 2 * v T y)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (hv.spatial_contDiff2 T ⟨hs.2, le_rfl⟩).continuous)
  have hterm_comp : IdentDistrib
      (fun ω ↦ Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)))
      (fun ω' ↦ Real.exp (-c ^ 2 * v T (X_zero ⟨T - s, sub_nonneg.mpr hs.2⟩ ω'))) P P' := by
    have hfun : (fun ω ↦ Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω))) =
        fun ω ↦ Real.exp (-c ^ 2 * v T (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) :=
      funext fun ω ↦ by rw [hterm]
    rw [hfun]
    exact hId.comp hcont.measurable
  exact ⟨hv_ver, by rw [← hterm_comp.integral_eq]; exact hv_ver⟩

/-- Same-space Cole-Hopf / zero-control identification (`manuscript_r1.tex:2178-2182`) when `X`
solves Eq. (171) on `[s, T]` with pathwise uniqueness and `X_zero` solves Eq. (77)
at `u = 0` starting from `(s, x)`. -/
theorem coleHopf_socp_zero_control_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {c s T : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc 0 T) (x : Euc d)
    {X X_zero : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ s ⟨T - s, sub_nonneg.mpr hs.2⟩ (fun _ ↦ x) X)
    (hX_zero : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c (0 : ℝ → Euc d → Euc q))
      σ s ⟨T - s, sub_nonneg.mpr hs.2⟩ (fun _ ↦ x) X_zero)
    (huniq : ∀ X' : ℝ≥0 → Ω → Euc d,
      IsDiffusionSDESolution ℱ W P b σ s ⟨T - s, sub_nonneg.mpr hs.2⟩ (fun _ ↦ x) X' →
      ∀ᵐ ω ∂P, ∀ t ≤ ⟨T - s, sub_nonneg.mpr hs.2⟩, X' t ω = X t ω)
    {v : ℝ → Euc d → ℝ} {g : Euc d → ℝ} (hv : IsC12On s T v)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ y : Euc d, quadHjbOp b σ c v t y = 0)
    (hterm : ∀ y : Euc d, v T y = g y)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic (⟨T - s, sub_nonneg.mpr hs.2⟩ : ℝ≥0)).indicator (fun _ ↦
        ∑ i : Fin d, partialX i (coleHopfExp c v) (s + (r : ℝ)) (X r ω) *
          σ (s + (r : ℝ)) (X r ω) i k) r)
      2 ((timeMeasure ⟨T - s, sub_nonneg.mpr hs.2⟩).prod P)) :
    (∀ᵐ ω ∂P, ∀ t ≤ ⟨T - s, sub_nonneg.mpr hs.2⟩, X_zero t ω = X t ω) ∧
    v s x = -(1 / c ^ 2) * Real.log
        (∫ ω, Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) ∂P) ∧
    v s x = -(1 / c ^ 2) * Real.log
        (∫ ω, Real.exp (-c ^ 2 * v T (X_zero ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) ∂P) := by
  have hX0' : IsDiffusionSDESolution ℱ W P b σ s ⟨T - s, sub_nonneg.mpr hs.2⟩ (fun _ ↦ x) X_zero :=
    by simpa only [controlledDrift_zero] using hX_zero
  have hae := huniq X_zero hX0'
  have hv_ver := (coleHopf_stochastic_verification hc hs x hX hv hpde hterm hH_lp).2
  have hlog_eq : ∫ ω, Real.exp (-c ^ 2 * g (X ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) ∂P =
      ∫ ω, Real.exp (-c ^ 2 * v T (X_zero ⟨T - s, sub_nonneg.mpr hs.2⟩ ω)) ∂P :=
    integral_congr_ae (hae.mono fun ω hω ↦ by
      dsimp only
      rw [← hω ⟨T - s, sub_nonneg.mpr hs.2⟩ le_rfl, hterm])
  exact ⟨hae, hv_ver, by rw [← hlog_eq]; exact hv_ver⟩

end SOCP

end Papers.arxiv_2506_20308
