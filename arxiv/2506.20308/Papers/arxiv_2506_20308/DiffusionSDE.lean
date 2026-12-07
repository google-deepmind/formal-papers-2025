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

import Papers.arxiv_2506_20308.Defs
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Filtered-Brownian Diffusion SDEs and Horizon-Cut Martingales (`arXiv:2506.20308v2`)

This module introduces the filtered-Brownian diffusion SDE solution predicate
`IsDiffusionSDESolution` driven by `IsFilteredIndepPreBrownian` / `multiLocalItoIntegral` on
canonical spaces (including `MultiWienerSpace κ` via `isFilteredIndepPreBrownian_multiWiener`),
proves `L²` martingale and zero-expectation properties for horizon-cut multidimensional local Itô
integrals, embeds `IsLinearItoSDESolution` (`LinearItoSDE` / `Picard`) into
`IsDiffusionSDESolution`, and establishes pathwise uniqueness for bounded-slope additive-noise
diffusions.

## Main declarations

- `isFilteredIndepPreBrownian_multiWiener`: canonical `IsFilteredIndepPreBrownian` instance on
  `MultiWienerSpace κ`.
- `IsDiffusionSDESolution`, `IsDiffusionSDESolution.zero_ae_eq`: coordinatewise filtered-Brownian
  diffusion SDE solutions on `[r₀, r₀ + T₀]`.
- `brownianIntegrable_of_indicator_Iic_memLp`,
  `multiLocalItoIntegral_indicator_martingale`,
  `integral_multiLocalItoIntegral_indicator_eq_zero`: `L²` martingale and zero-expectation
  properties for horizon-cut multidimensional local Itô integrals.
- `isDiffusionSDESolution_of_isLinearItoSDESolution`,
  `isDiffusionSDESolution_indist_of_affine`: linear-SDE embedding and pathwise uniqueness for
  state-independent-diffusion Lipschitz-drift SDEs.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix.Norms.Frobenius ENNReal NNReal Topology

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

section DiffusionSDE

/-- Canonical `MultiWienerSpace κ` carries an independent filtered pre-Brownian motion under
`multiWienerFiltration κ` and `multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWiener (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ)
      (multiWienerCoord (κ := κ)) (multiWienerMeasure κ) := by
  refine ⟨isProbabilityMeasure_multiWienerMeasure κ,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  let : MeasurableSpace (MultiWienerSpace κ) :=
    ⨆ k : κ, MeasurableSpace.comap (multiWienerCoord k t - multiWienerCoord k s) inferInstance
  exact (measurable_pi_iff.mpr fun k ↦
    measurable_iff_comap_le.mpr (le_iSup (fun j : κ ↦ MeasurableSpace.comap
      (multiWienerCoord j t - multiWienerCoord j s) inferInstance) k)).comap_le

/-- Filtered-Brownian diffusion SDE solution on `[r₀, r₀ + T₀]` driven by `q` independent
filtered pre-Brownian coordinates `W : Fin q → ℝ≥0 → Ω → ℝ`:
`X_t = X_0 + ∫₀^t b(r₀ + r, X_r) dr + ∫₀^t σ(r₀ + r, X_r) dW_r` (Eq. (171),
Eq. (77)). -/
structure IsDiffusionSDESolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin q → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (b : ℝ → Euc d → Euc d) (σ : ℝ → Euc d → Mat d q)
    (r₀ : ℝ) (T₀ : ℝ≥0) (X₀ : Ω → Euc d) (X : ℝ≥0 → Ω → Euc d) : Prop where
  /-- `W` is an independent filtered pre-Brownian motion under `(ℱ, P)`. -/
  isBrownian : IsFilteredIndepPreBrownian ℱ W P
  /-- Sample-path continuity of each driving Brownian coordinate. -/
  ae_continuous_W : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun r ↦ W k r ω)
  /-- Adaptedness of `X` with respect to `ℱ`. -/
  adapted_X : Adapted ℱ X
  /-- Almost-sure sample-path continuity of `X`. -/
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun r ↦ X r ω)
  /-- Initial-time measurability of `X₀`. -/
  stronglyMeasurable_init : StronglyMeasurable[ℱ 0] X₀
  /-- Pathwise Lebesgue integrability of the drift on `[0, T₀]`. -/
  ae_integrableOn_drift : ∀ i : Fin d, ∀ᵐ ω ∂P,
    IntegrableOn (fun r : ℝ≥0 ↦ b (r₀ + (r : ℝ)) (X r ω) i) (Set.Iic T₀) nnvolume
  /-- Local Brownian integrability of the horizon-cut diffusion matrix entries. -/
  locallyBrownianIntegrable_diff : ∀ i : Fin d, ∀ k : Fin q,
    LocallyBrownianIntegrable ℱ P
      (fun r ω ↦ (Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (r : ℝ)) (X r ω) i k) r)
  /-- Coordinatewise integral SDE identity holding simultaneously for all `t ≤ T₀`, `P`-a.s. -/
  sde_ae_eq : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T₀,
    X t ω i = X₀ ω i +
      multiLocalItoIntegral isBrownian
        (fun k r ω' ↦ (Set.Iic T₀).indicator
          (fun _ ↦ σ (r₀ + (r : ℝ)) (X r ω') i k) r) t ω +
      ∫ r in Set.Iic t, b (r₀ + (r : ℝ)) (X r ω) i ∂nnvolume

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Set.Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma timeMeasure_eq_nnvolume_Ioc (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [TauCeti.Probability.timeMeasure_def, TauCeti.nnvolume_def]

private lemma measurableSet_predictable_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T₀ : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Set.Iic T₀ : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Set.Iic T₀ : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T₀ ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T₀ MeasurableSet.univ)

/-- Every `IsDiffusionSDESolution` satisfies `X 0 =ᵐ[P] X₀`. -/
theorem IsDiffusionSDESolution.zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {r₀ : ℝ} {T₀ : ℝ≥0} {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X) : X 0 =ᵐ[P] X₀ := by
  have hcoord (i : Fin d) : ∀ᵐ ω ∂P, X 0 ω i = X₀ ω i := by
    filter_upwards [hX.sde_ae_eq i,
      hX.isBrownian.multiLocalItoIntegral_zero_time_ae_eq hX.ae_continuous_W
        (fun k ↦ hX.locallyBrownianIntegrable_diff i k)] with ω h1 h2
    have h0 := h1 0 zero_le
    rw [h2, Pi.zero_apply, integral_Iic_eq_Ioc, Set.Ioc_self, setIntegral_empty, add_zero,
      add_zero] at h0
    exact h0
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

/-- A strongly predictable process vanishing beyond `T₀` and belonging to
`L²((timeMeasure T₀).prod P)` is `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_of_indicator_Iic_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T₀ : ℝ≥0} {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hzero : ∀ r ω, T₀ < r → H r ω = 0)
    (hmem : MemLp (Function.uncurry H) 2 ((timeMeasure T₀).prod P)) :
    BrownianIntegrable ℱ P H := by
  rw [timeMeasure_eq_nnvolume_Ioc] at hmem
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← TauCeti.nnvolume_def]
  rcases le_total S T₀ with hle | hgt
  · have hμ : (nnvolume.restrict (Set.Ioc 0 S)).prod P ≤
        (nnvolume.restrict (Set.Ioc 0 T₀)).prod P :=
      Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hle) le_rfl) le_rfl
    exact hmem.mono_measure hμ
  · have hm_eq : (nnvolume.restrict (Set.Ioc 0 S)).prod P =
        (nnvolume.restrict (Set.Ioc 0 T₀)).prod P + (nnvolume.restrict (Set.Ioc T₀ S)).prod P := by
      have hunion : Set.Ioc 0 S = Set.Ioc 0 T₀ ∪ Set.Ioc T₀ S := by
        ext r; simp only [Set.mem_Ioc, Set.mem_union]; constructor
        · intro ⟨h1, h2⟩; rcases le_or_gt r T₀ with hr | hr
          · exact Or.inl ⟨h1, hr⟩
          · exact Or.inr ⟨hr, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hgt⟩
          · exact ⟨zero_le.trans_lt h1, h2⟩
      have hdisj : Disjoint (Set.Ioc 0 T₀) (Set.Ioc T₀ S) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc, Measure.add_prod]
    rw [hm_eq]
    refine hmem.add_measure ?_
    have hmem_ioc : ∀ᵐ p ∂((nnvolume.restrict (Set.Ioc T₀ S)).prod P), p.1 ∈ Set.Ioc T₀ S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact (MemLp.zero : MemLp (0 : ℝ≥0 × Ω → ℝ) 2 _).ae_eq
      (hmem_ioc.mono fun p hp ↦ (hzero p.1 p.2 hp.1).symm)

/-- Horizon-cut multidimensional local Itô integrals coincide with genuine `L²`-martingales
`indepMultiIto`, have zero expectation, and satisfy the martingale conditional-expectation
identity. -/
theorem multiLocalItoIntegral_indicator_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun r ↦ W k r ω))
    {T₀ : ℝ≥0} {H : Fin q → ℝ≥0 → Ω → ℝ}
    (hH_pred : ∀ k : Fin q, IsStronglyPredictable ℱ (H k))
    (hH_zero : ∀ k : Fin q, ∀ r ω, T₀ < r → H k r ω = 0)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry (H k)) 2 ((timeMeasure T₀).prod P)) :
    (∀ t : ℝ≥0, Integrable (multiLocalItoIntegral hW H t) P) ∧
    (∀ t : ℝ≥0, (∫ ω, multiLocalItoIntegral hW H t ω ∂P) = 0) ∧
    (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      P[multiLocalItoIntegral hW H t | ℱ s] =ᵐ[P] multiLocalItoIntegral hW H s) := by
  have := hW.isProbabilityMeasure
  have hbi (k : Fin q) : BrownianIntegrable ℱ P (H k) :=
    brownianIntegrable_of_indicator_Iic_memLp (hH_pred k) (hH_zero k) (hH_lp k)
  have hcongr := hW.multiLocalItoIntegral_eq_indepMultiIto_indist hcW hbi
  have hmart := hW.martingale_indepMultiIto hcW hbi
  refine ⟨fun t ↦ (hW.memLp_indepMultiIto hcW hbi t |>.integrable one_le_two).congr
      (hcongr.ae_eq_eval t).symm,
    fun t ↦ (integral_congr_ae (hcongr.ae_eq_eval t)).trans
      (hW.integral_indepMultiIto_eq_zero hcW hbi t),
    fun s t hst ↦ ?_⟩
  exact (condExp_congr_ae (hcongr.ae_eq_eval t)).trans
    ((hmart.condExp_ae_eq hst).trans (hcongr.ae_eq_eval s).symm)

/-- Specialization of `multiLocalItoIntegral_indicator_martingale` for a horizon-cut `H k`
giving `Integrable` and vanishing expectation at `T₀`. -/
theorem integral_multiLocalItoIntegral_indicator_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun r ↦ W k r ω))
    {T₀ : ℝ≥0} {H : Fin q → ℝ≥0 → Ω → ℝ}
    (hH_pred : ∀ k : Fin q, IsStronglyPredictable ℱ (H k))
    (hH_zero : ∀ k : Fin q, ∀ r ω, T₀ < r → H k r ω = 0)
    (hH_lp : ∀ k : Fin q, MemLp (Function.uncurry (H k)) 2 ((timeMeasure T₀).prod P)) :
    Integrable (multiLocalItoIntegral hW H T₀) P ∧
      (∫ ω, multiLocalItoIntegral hW H T₀ ω ∂P) = 0 :=
  let hm := multiLocalItoIntegral_indicator_martingale hW hcW hH_pred hH_zero hH_lp
  ⟨hm.1 T₀, hm.2.1 T₀⟩

/-- Any `IsLinearItoSDESolution` matching `(b, σ)` on `[0, T₀]` is an `IsDiffusionSDESolution`. -/
theorem isDiffusionSDESolution_of_isLinearItoSDESolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun r ↦ W k r ω))
    {A : ℝ≥0 → Mat d d} {b_lin : ℝ≥0 → Ω → Euc d}
    {C : Fin q → ℝ≥0 → Mat d d} {σ_lin : Fin q → ℝ≥0 → Ω → Euc d}
    {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsLinearItoSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal A b_lin C σ_lin X₀ X)
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q} (r₀ : ℝ) (T₀ : ℝ≥0)
    (hb_eq : ∀ᵐ ω ∂P, ∀ r ≤ T₀, ∀ i : Fin d,
      b (r₀ + (r : ℝ)) (X r ω) i = Matrix.mulVec (A r) (X r ω).ofLp i + (b_lin r ω).ofLp i)
    (hσ_eq : ∀ r ≤ T₀, ∀ ω : Ω, ∀ i : Fin d, ∀ k : Fin q,
      σ (r₀ + (r : ℝ)) (X r ω) i k = Matrix.mulVec (C k r) (X r ω).ofLp i + (σ_lin k r ω).ofLp i) :
    IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X := by
  have := hW.isProbabilityMeasure
  let a_lin (i : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ :=
    Matrix.mulVec (A r) (X r ω).ofLp i + (b_lin r ω).ofLp i
  let d_lin (i : Fin d) (k : Fin q) (r : ℝ≥0) (ω : Ω) : ℝ :=
    Matrix.mulVec (C k r) (X r ω).ofLp i + (σ_lin k r ω).ofLp i
  let H (i : Fin d) (k : Fin q) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (r : ℝ)) (X r ω) i k) r
  have ha_bi (i : Fin d) := (hX.coord i).brownianIntegrable_drift
  have hd_bi (i : Fin d) (k : Fin q) := (hX.coord i).brownianIntegrable_diff k
  have hH_eq (i : Fin d) (k : Fin q) :
      H i k = fun r ω ↦ (Set.Iic T₀).indicator (fun _ ↦ d_lin i k r ω) r := by
    ext r ω; dsimp only [H, d_lin]
    by_cases hr : r ∈ Set.Iic T₀
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hσ_eq r hr ω i k]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]
  have hH_pred (i : Fin d) (k : Fin q) : IsStronglyPredictable ℱ (H i k) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [hH_eq i k]
    have hun : Function.uncurry (fun r ω ↦ (Set.Iic T₀).indicator (fun _ ↦ d_lin i k r ω) r) =
        ((Set.Iic T₀ : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator
          (Function.uncurry (d_lin i k)) := by
      ext ⟨r, ω⟩; by_cases hr : r ≤ T₀ <;> simp [hr]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
    rw [hun]
    exact (hd_bi i k).isStronglyPredictable.indicator (measurableSet_predictable_Iic ℱ T₀)
  have hH_loc (i : Fin d) (k : Fin q) : LocallyBrownianIntegrable ℱ P (H i k) := by
    refine ⟨hH_pred i k, ?_⟩
    filter_upwards [(hd_bi i k).locallyBrownianIntegrable.ae_memLp] with ω hω S
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hω' : MemLp (fun r ↦ d_lin i k r ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω S
    refine hω'.mono (((hH_pred i k).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hH_eq i k]
    dsimp only
    by_cases hr : r ∈ Set.Iic T₀
    · rw [Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem hr, abs_zero]; exact abs_nonneg _
  have ha_ioc_int (i' : Fin d) :
      ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ a_lin i' r ω) (Set.Ioc 0 T₀) nnvolume := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T₀)) :=
      ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hmem := (ha_bi i').memLp T₀
    rw [NNReal.comap_volume_restrict_Ioc, ← TauCeti.nnvolume_def] at hmem
    filter_upwards [(hmem.integrable one_le_two).prod_left_ae] with ω hω
    simpa only [IntegrableOn, a_lin, Function.uncurry_apply_pair] using hω
  have hb_int (i : Fin d) :
      ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ≥0 ↦ b (r₀ + (r : ℝ)) (X r ω) i) (Set.Iic T₀) nnvolume := by
    filter_upwards [hb_eq, ha_ioc_int i] with ω hbeq haint
    rw [integrableOn_Iic_iff_Ioc]
    exact haint.congr_fun (fun r hr ↦ (hbeq r hr.2 i).symm) measurableSet_Ioc
  refine ⟨hW, hcW, fun t ↦ ((hX.isStronglyPredictable.stronglyAdapted t).measurable),
    hX.ae_continuous, hX.stronglyMeasurable_init, hb_int, hH_loc, fun i ↦ ?_⟩
  have hfix (t : ℝ≥0) (ht : t ≤ T₀) :
      (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ X₀ ω i + multiLocalItoIntegral hW (H i) t ω +
        ∫ r in Set.Iic t, b (r₀ + (r : ℝ)) (X r ω) i ∂nnvolume := by
    have hloc_ito (k : Fin q) :
        ∀ᵐ ω ∂P, (hW.coord_isFilteredPreBrownianReal k).localItoIntegral (H i k) t ω =
          (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d_lin i k) t ω := by
      filter_upwards
          [(hW.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_itoIntegral_on_event_ae
            (hcW k) (hH_loc i k) (hd_bi i k) t] with ω hev
      refine hev fun r hr ↦ ?_
      dsimp only [H]; rw [Set.indicator_of_mem (hr.2.trans ht), hσ_eq r (hr.2.trans ht) ω i k]
    filter_upwards [(hX.coord i).ae_eq t, hb_eq, ha_ioc_int i, ae_all_iff.mpr hloc_ito]
      with ω hXt hbeq haint hito
    have hdrift : ∫ r in Set.Ioc 0 t, a_lin i r ω ∂nnvolume =
        ∫ r in Set.Iic t, b (r₀ + (r : ℝ)) (X r ω) i ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ (hbeq r (hr.2.trans ht) i).symm
    have hdiff : ∑ k : Fin q, (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d_lin i k) t ω =
        multiLocalItoIntegral hW (H i) t ω := by
      rw [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (hito k).symm
    rw [hXt, hdrift, hdiff]; ring
  have hLc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω i) (Set.Icc 0 T₀) := by
    filter_upwards [hX.ae_continuous] with ω hcω
    exact (((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)).comp
      hcω).continuousOn
  have hRc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X₀ ω i + multiLocalItoIntegral hW (H i) t ω +
      ∫ r in Set.Iic t, b (r₀ + (r : ℝ)) (X r ω) i ∂nnvolume) (Set.Icc 0 T₀) := by
    filter_upwards [hW.ae_continuous_multiLocalItoIntegral hcW (hH_loc i), hb_int i]
      with ω hcM hbω
    have hAbv := (continuousOn_and_boundedVariationOn_integral_Ioc
      ((integrableOn_Iic_iff_Ioc T₀).mp hbω)).1
    exact (continuousOn_const.add hcM.continuousOn).add (hAbv.congr fun t ht ↦ by
      dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])
  exact ae_forall_Iic_of_rat_and_T hLc hRc (hfix T₀ le_rfl) (hfix 0 zero_le)
    fun r hr ↦ hfix ⟨r, hr.1⟩ (NNReal.coe_le_coe.mp hr.2)

private lemma integral_Ioc_nnvolume_exp {C : ℝ} (hC : 0 < C) (s : ℝ≥0) :
    ∫ r in Set.Ioc 0 s, Real.exp (C * (r : ℝ)) ∂nnvolume = (Real.exp (C * (s : ℝ)) - 1) / C := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (s : ℝ) = Set.Ioc 0 s := by
    ext r; simp [NNReal.coe_pos, NNReal.coe_le_coe]
  have hinter : Set.Ioc (0 : ℝ) (s : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (s : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  rw [← hpre, ← setIntegral_map measurableSet_Ioc
    (f := fun x : ℝ ↦ Real.exp (C * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    NNReal.continuous_coe.measurable.aemeasurable, TauCeti.map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc, hinter,
    ← intervalIntegral.integral_of_le s.coe_nonneg]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun t ↦ Real.exp (C * t) / C) (Real.exp (C * x)) x := fun x _ ↦ by
    simpa [mul_comm C _, mul_div_cancel_right₀ _ hC.ne'] using
      (((hasDerivAt_id x).const_mul C).exp).div_const C
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (s : ℝ))
  rw [hftc, mul_zero, Real.exp_zero, sub_div]

/-- Pathwise uniqueness on `[0, T₀]` for `IsDiffusionSDESolution` when the diffusion matrix `σ`
is state-independent and the drift has bounded Lipschitz slope in `x`. -/
theorem isDiffusionSDESolution_indist_of_affine
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Mat d q} {r₀ : ℝ} {T₀ : ℝ≥0}
    {X₀ : Ω → Euc d} {X Y : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b (fun t _ ↦ σ t) r₀ T₀ X₀ X)
    (hY : IsDiffusionSDESolution ℱ W P b (fun t _ ↦ σ t) r₀ T₀ X₀ Y)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ r ≤ T₀, ∀ x y : Euc d, ‖b (r₀ + (r : ℝ)) x - b (r₀ + (r : ℝ)) y‖ ≤ L * ‖x - y‖) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀, Y t ω = X t ω := by
  have hdiff_eq : ∀ᵐ ω ∂P, ∀ t ≤ T₀, ∀ i : Fin d,
      Y t ω i - X t ω i = ∫ r in Set.Ioc 0 t,
        (b (r₀ + (r : ℝ)) (Y r ω) i - b (r₀ + (r : ℝ)) (X r ω) i) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr hX.sde_ae_eq, ae_all_iff.mpr hY.sde_ae_eq,
      ae_all_iff.mpr hX.ae_integrableOn_drift, ae_all_iff.mpr hY.ae_integrableOn_drift]
      with ω hXω hYω hbXω hbYω t ht i
    have h1 := hXω i t ht
    have h2 := hYω i t ht
    have hm1 : IntegrableOn (fun r : ℝ≥0 ↦ b (r₀ + (r : ℝ)) (X r ω) i) (Set.Ioc 0 t) nnvolume :=
      ((integrableOn_Iic_iff_Ioc T₀).mp (hbXω i)).mono_set (Set.Ioc_subset_Ioc_right ht)
    have hm2 : IntegrableOn (fun r : ℝ≥0 ↦ b (r₀ + (r : ℝ)) (Y r ω) i) (Set.Ioc 0 t) nnvolume :=
      ((integrableOn_Iic_iff_Ioc T₀).mp (hbYω i)).mono_set (Set.Ioc_subset_Ioc_right ht)
    have hito_eq :
        multiLocalItoIntegral hY.isBrownian
          (fun k r _ ↦ (Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (r : ℝ)) i k) r) t ω =
        multiLocalItoIntegral hX.isBrownian
          (fun k r _ ↦ (Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (r : ℝ)) i k) r) t ω := rfl
    have hsub : Y t ω i - X t ω i =
        (∫ r in Set.Iic t, b (r₀ + (r : ℝ)) (Y r ω) i ∂nnvolume) -
          (∫ r in Set.Iic t, b (r₀ + (r : ℝ)) (X r ω) i ∂nnvolume) := by
      rw [h2, h1, hito_eq]; ring
    rw [hsub, integral_Iic_eq_Ioc, integral_Iic_eq_Ioc, ← integral_sub hm2 hm1]
  filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X, hdiff_eq] with ω hcX hcY hdeq
  let C : ℝ := L * (d : ℝ) + 1
  have hC : 0 < C := by positivity
  let f : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * ‖Y s.toNNReal ω - X s.toNNReal ω‖
  have hf_cont : ContinuousOn f (Set.Icc 0 (T₀ : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hcY.sub hcX).comp continuous_real_toNNReal).norm).continuousOn
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, T₀.coe_nonneg⟩ hf_cont
  set M : ℝ := f s₀
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hs₀_nn : s₀.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hs₀.2
  have hs₀_coe : (s₀.toNNReal : ℝ) = s₀ := Real.coe_toNNReal s₀ hs₀.1
  have hexp_int : IntegrableOn (fun r : ℝ≥0 ↦ L * (M * Real.exp (C * (r : ℝ))))
      (Set.Ioc 0 s₀.toNNReal) nnvolume := by
    have hcont : Continuous (fun r : ℝ≥0 ↦ L * (M * Real.exp (C * (r : ℝ)))) :=
      continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)))
    have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 s₀.toNNReal)) :=
      ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hcomp_le (i : Fin d) : |Y s₀.toNNReal ω i - X s₀.toNNReal ω i| ≤
      L * M * ((Real.exp (C * s₀) - 1) / C) := by
    rw [hdeq s₀.toNNReal hs₀_nn i, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) hexp_int ?_).trans_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_mem : (r : ℝ) ∈ Set.Icc (0 : ℝ) (T₀ : ℝ) :=
        ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr (hr.2.trans hs₀_nn)⟩
      have hf_le : f (r : ℝ) ≤ M := hmax hr_mem
      have hnorm_le : ‖Y r ω - X r ω‖ ≤ M * Real.exp (C * (r : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hf_le (Real.exp_pos (C * (r : ℝ))).le
        dsimp only [f] at hm
        rw [Real.toNNReal_coe, ← mul_assoc, ← Real.exp_add,
          show C * (r : ℝ) + -C * (r : ℝ) = 0 by ring, Real.exp_zero, one_mul] at hm
        simpa only [mul_comm (Real.exp (C * (r : ℝ))) M] using hm
      have hlip_r := hLip r (hr.2.trans hs₀_nn) (Y r ω) (X r ω)
      exact (PiLp.norm_apply_le (b (r₀ + (r : ℝ)) (Y r ω) - b (r₀ + (r : ℝ)) (X r ω)) i).trans
        (hlip_r.trans (mul_le_mul_of_nonneg_left hnorm_le hL))
    · simp_rw [← mul_assoc (L : ℝ) M _, integral_const_mul,
        integral_Ioc_nnvolume_exp hC s₀.toNNReal, hs₀_coe]
  have hB : 0 ≤ (L / C) * M * Real.exp (C * s₀) := by positivity
  have hcomp_B (i : Fin d) : |Y s₀.toNNReal ω i - X s₀.toNNReal ω i| ≤
      (L / C) * M * Real.exp (C * s₀) := by
    refine (hcomp_le i).trans ?_
    have hexp_sub : (Real.exp (C * s₀) - 1) / C ≤ Real.exp (C * s₀) / C :=
      div_le_div_of_nonneg_right (by linarith) hC.le
    calc L * M * ((Real.exp (C * s₀) - 1) / C)
        ≤ L * M * (Real.exp (C * s₀) / C) := mul_le_mul_of_nonneg_left hexp_sub (by positivity)
      _ = (L / C) * M * Real.exp (C * s₀) := by ring
  have hnorm_s₀ : ‖Y s₀.toNNReal ω - X s₀.toNNReal ω‖ ≤
      (L * (d : ℝ) / C) * M * Real.exp (C * s₀) := by
    set B : ℝ := (L / C) * M * Real.exp (C * s₀)
    have hsq : ‖Y s₀.toNNReal ω - X s₀.toNNReal ω‖ ^ 2 ≤ ((d : ℝ) * B) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖(Y s₀.toNNReal ω - X s₀.toNNReal ω) i‖ ^ 2
          ≤ ∑ _ : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hcomp_B i)
        _ = (d : ℝ) * B ^ 2 := by simp
        _ ≤ ((d : ℝ) * B) ^ 2 := by
            rw [mul_pow (d : ℝ) B]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rcases d with _ | k <;> simp; nlinarith
    have hle := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ‖Y s₀.toNNReal ω - X s₀.toNNReal ω‖ ≤ (d : ℝ) * B := hle
      _ = (L * (d : ℝ) / C) * M * Real.exp (C * s₀) := by dsimp [B]; ring
  have hM_le : M ≤ (L * (d : ℝ) / C) * M := by
    calc M = Real.exp (-C * s₀) * ‖Y s₀.toNNReal ω - X s₀.toNNReal ω‖ := rfl
      _ ≤ Real.exp (-C * s₀) * ((L * (d : ℝ) / C) * M * Real.exp (C * s₀)) :=
          mul_le_mul_of_nonneg_left hnorm_s₀ (Real.exp_pos _).le
      _ = (L * (d : ℝ) / C) * M := by
          rw [← mul_assoc, mul_comm (Real.exp (-C * s₀)), mul_assoc, ← Real.exp_add,
            show -C * s₀ + C * s₀ = 0 by ring, Real.exp_zero, mul_one]
  have hM0 : M = 0 := by
    have hlt : L * (d : ℝ) / C < 1 := (div_lt_one hC).mpr (by dsimp [C]; linarith)
    nlinarith
  intro t ht
  have hft : f (t : ℝ) ≤ 0 := hM0 ▸ hmax ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hnorm0 : ‖Y t ω - X t ω‖ ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_left hft (Real.exp_pos (C * (t : ℝ))).le
    dsimp only [f] at hm
    rwa [mul_zero, Real.toNNReal_coe, ← mul_assoc, ← Real.exp_add,
      show C * (t : ℝ) + -C * (t : ℝ) = 0 by ring, Real.exp_zero, one_mul] at hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

end DiffusionSDE

end Papers.arxiv_2506_20308
