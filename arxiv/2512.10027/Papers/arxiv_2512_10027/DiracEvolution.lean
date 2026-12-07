module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10027.WellPosednessEngine
public import Papers.arxiv_2512_10027.TransitionRates

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dirac-Delta Kinetic Gain Operators, Global Evolution, and Moment Differentiation

This module constructs genuine $L^1(D_i)$ pushforward bilinear gain operators for routed
Dirac-delta transition kernels $T_{hk}^i(x, y, u) = \delta_{\phi_{hk}(x, y) - u}$ on measurable
subdomains $D_i \subseteq \mathbb{R}$ under nonsingular (`QuasiMeasurePreserving`)
transition maps, connects them to the abstract global $C^1$ kinetic engine in
`Papers.«arxiv-2512.10027».WellPosednessEngine`, and establishes exact test-function weak
identities and moment ODE differentiation along global solutions under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.10027».quasiMeasurePreserving_of_null_preimage`: sufficient Lebesgue-null
  pullback criterion establishing `QuasiMeasurePreserving` for a binary transition map
  $\phi : D_h \times D_k \to D_i$.
- `Papers.«arxiv-2512.10027».diracGain`, `Papers.«arxiv-2512.10027».diracGainCLM`, and
  `Papers.«arxiv-2512.10027».diracKineticRHS`: the bilinear $L^1$ pushforward inflow operator
  characterized by the weak identity
  $\int_{D_i} \psi(u) G(f, g)_i(u)\,du = \sum_{(h,k) \to i} \int_{D_h} \int_{D_k} \eta_{hk}(x, y)
  \psi(\phi_{hk}(x, y)) f_h(x) g_k(y)\,dy\,dx$ for every bounded measurable test function $\psi$,
  proved via the Radon–Nikodym derivative of the pushforward measure $\phi_*(\mu_{f,g})$ with
  respect to `volume.restrict (D i)`.
- `Papers.«arxiv-2512.10027».existsUnique_dirac_kinetic_solution_Ici` and
  `Papers.«arxiv-2512.10027».existsUnique_dirac_kinetic_solution_Icc`: global $[0, \infty)$ and
  finite-horizon $[0, T]$ $C^1$ existence, uniqueness, positivity preservation, and unit-mass
  conservation for general routed Dirac-delta kinetic systems.
- `Papers.«arxiv-2512.10027».hasDerivWithinAt_testPair_dirac` and
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_singleSub_test_dirac`: exact time differentiation
  of bounded measurable observables $\int_{D_i} \psi(u) f_i(t, u)\,du$ along $C^1$ Dirac
  kinetic solutions.

## Source correspondence

- `main.tex`, Sections 2.2–2.3 (Equation (1), Theorem 1), Section 3, and Appendix B.
- For singular Dirac transition kernels $T_{hk}^i(x, y, u) = \delta_{\phi_{hk}(x, y) - u}$,
  well-posedness in the Banach state space $\mathbf{X} = \bigoplus_{i=1}^n L^1(D_i)$ requires that
  each active transition map $\phi_{hk}$ be nonsingular (`QuasiMeasurePreserving`) from
  $(D_h \times D_k, \mathrm{Leb})$ to $(D_{\mathrm{target}(h,k)}, \mathrm{Leb})$; a constant map
  $\phi(x, y) = c$ satisfies unit mass $\int_{D_i} \delta_{c - u}\,du = 1$ yet pushes $L^1$
  densities to a singular point mass $\delta_c \notin L^1(D_i)$ (proved in `SocialPushforward`,
  where all four parametric transition families of Table 1 are also shown to satisfy
  `QuasiMeasurePreserving` unconditionally for all $\gamma \in [0, 1]$).
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2512_10027

/-! ### Nonsingular (`QuasiMeasurePreserving`) criterion for binary transition maps -/

/-- Sufficient Lebesgue-null preimage criterion for `QuasiMeasurePreserving`: if a
jointly measurable transition map $\phi$ sends $D_h \times D_k$ into $D_i$ and pulls every
Lebesgue-null measurable subset $E \subseteq D_i$ back to a $(\mu_h \otimes \mu_k)$-null set in
$D_h \times D_k$, then `Function.uncurry φ` is quasi-measure-preserving from
`(volume.restrict Dh).prod (volume.restrict Dk)` to `volume.restrict Di`. -/
theorem quasiMeasurePreserving_of_null_preimage {Dh Dk Di : Set ℝ} {φ : ℝ → ℝ → ℝ}
    (hDh : MeasurableSet Dh) (hDk : MeasurableSet Dk) (hDi : MeasurableSet Di)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_maps : ∀ x ∈ Dh, ∀ y ∈ Dk, φ x y ∈ Di)
    (hφ_null : ∀ {E : Set ℝ}, MeasurableSet E → E ⊆ Di → volume E = 0 →
      ((Measure.restrict volume Dh).prod (Measure.restrict volume Dk))
        (Function.uncurry φ ⁻¹' E) = 0) :
    QuasiMeasurePreserving (Function.uncurry φ)
      ((Measure.restrict volume Dh).prod (Measure.restrict volume Dk))
      (Measure.restrict volume Di) := by
  let μprod : Measure (ℝ × ℝ) := (Measure.restrict volume Dh).prod (Measure.restrict volume Dk)
  refine ⟨hφ_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hs]
  have hsD : s ∩ Di ⊆ Di := Set.inter_subset_right
  have hzero' : volume (s ∩ Di) = 0 := by
    simpa [Measure.restrict_apply hs] using hzero
  have hpre_sub : Function.uncurry φ ⁻¹' s ∩ (Dh ×ˢ Dk) ⊆
      Function.uncurry φ ⁻¹' (s ∩ Di) :=
    fun q hq ↦ ⟨hq.1, hφ_maps q.1 hq.2.1 q.2 hq.2.2⟩
  have hmem_prod : ∀ᵐ q ∂μprod, q ∈ Dh ×ˢ Dk := by
    have h1 : ∀ᵐ q ∂μprod, q.1 ∈ Dh :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem hDh)
    have h2 : ∀ᵐ q ∂μprod, q.2 ∈ Dk :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem hDk)
    filter_upwards [h1, h2] with q hqh hqk using ⟨hqh, hqk⟩
  have hnull_on : μprod (Function.uncurry φ ⁻¹' s ∩ (Dh ×ˢ Dk)) = 0 :=
    measure_mono_null hpre_sub (hφ_null (hs.inter hDi) hsD hzero')
  have hnull_compl : μprod (Function.uncurry φ ⁻¹' s ∩ (Dh ×ˢ Dk)ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right (ae_iff.mp hmem_prod)
  have hsplit : Function.uncurry φ ⁻¹' s =
      (Function.uncurry φ ⁻¹' s ∩ (Dh ×ˢ Dk)) ∪
        (Function.uncurry φ ⁻¹' s ∩ (Dh ×ˢ Dk)ᶜ) := by
    ext q; simp
  rw [hsplit]
  exact measure_union_null hnull_on hnull_compl


/-! ### Signed pushforward Radon–Nikodym density and `diracGain` bilinear operator -/

private noncomputable def interactionProdWeight {n : ℕ} {D : Fin n → Set ℝ}
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) {h k : Fin n} (u : SubsystemL1 D h)
    (v : SubsystemL1 D k) (s : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s * (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2))

private lemma measurable_prod_interaction {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    {h k : Fin n} (u : SubsystemL1 D h) (v : SubsystemL1 D k) :
    AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
  have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ η h k q.1 q.2)
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) :=
    (hη_meas h k).aestronglyMeasurable
  exact (h1.mul (L1.integrable_coeFn u).aestronglyMeasurable.comp_fst).mul
    (L1.integrable_coeFn v).aestronglyMeasurable.comp_snd

private lemma integrable_prod_interaction {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    {h k : Fin n} (u : SubsystemL1 D h) (v : SubsystemL1 D k) :
    Integrable (fun q : ℝ × ℝ ↦ η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
  let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
  have huv : Integrable (fun q : ℝ × ℝ ↦ (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) μprod :=
    (L1.integrable_coeFn u).mul_prod (L1.integrable_coeFn v)
  refine Integrable.mono' (huv.norm.const_mul Cη) (measurable_prod_interaction hη_meas u v) ?_
  have h1 : ∀ᵐ q : ℝ × ℝ ∂μprod, q.1 ∈ D h :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem (hD h))
  have h2 : ∀ᵐ q : ℝ × ℝ ∂μprod, q.2 ∈ D k :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem (hD k))
  filter_upwards [h1, h2] with q hqh hqk
  rw [mul_assoc (η h k q.1 q.2), norm_mul,
    Real.norm_of_nonneg (hη_nonneg h k q.1 hqh q.2 hqk)]
  exact mul_le_mul_of_nonneg_right (hη_bdd h k q.1 hqh q.2 hqk) (norm_nonneg _)

private lemma diracTerm_ac {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    {h k : Fin n} (u : SubsystemL1 D h) (v : SubsystemL1 D k) (s : ℝ) :
    (Measure.map (Function.uncurry (φ h k))
      (((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))).withDensity
        (interactionProdWeight η u v s))) ≪
      Measure.restrict volume (D (target h k)) := by
  let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
  let hac := withDensity_absolutelyContinuous μprod (interactionProdWeight η u v s)
  refine Measure.AbsolutelyContinuous.mk fun t ht hνt ↦ ?_
  rw [Measure.map_apply_of_aemeasurable ((hφ_qmp h k).aemeasurable.mono_ac hac) ht]
  apply hac
  rw [← Measure.map_apply_of_aemeasurable (hφ_qmp h k).aemeasurable ht]
  exact (hφ_qmp h k).absolutelyContinuous hνt

private lemma diracTerm_finite {n : ℕ} {D : Fin n → Set ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    {h k : Fin n} (u : SubsystemL1 D h) (v : SubsystemL1 D k) (s : ℝ) :
    IsFiniteMeasure
      (((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))).withDensity
        (interactionProdWeight η u v s)) := by
  refine isFiniteMeasure_withDensity ?_
  have hint := (integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd u v).const_mul s
  refine ne_of_lt ((lintegral_mono fun q ↦ ?_).trans_lt hint.hasFiniteIntegral)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private noncomputable def diracSignedDensityRaw {n : ℕ} {D : Fin n → Set ℝ}
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) {h k : Fin n}
    (u : SubsystemL1 D h) (v : SubsystemL1 D k) (x : ℝ) : ℝ :=
  let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
  let ν := Measure.restrict volume (D (target h k))
  let μpos := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v 1))
  let μneg := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v (-1)))
  (μpos.rnDeriv ν x).toReal - (μneg.rnDeriv ν x).toReal

private lemma integrable_diracSignedDensityRaw {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    {h k : Fin n} (u : SubsystemL1 D h) (v : SubsystemL1 D k) :
    Integrable (diracSignedDensityRaw target φ η u v)
      (Measure.restrict volume (D (target h k))) := by
  let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
  let ν := Measure.restrict volume (D (target h k))
  let μpos := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v 1))
  let μneg := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v (-1)))
  have hfin1 : IsFiniteMeasure (μprod.withDensity (interactionProdWeight η u v 1)) :=
    diracTerm_finite hD hη_meas hη_nonneg hη_bdd u v 1
  have hfin2 : IsFiniteMeasure (μprod.withDensity (interactionProdWeight η u v (-1))) :=
    diracTerm_finite hD hη_meas hη_nonneg hη_bdd u v (-1)
  have hμpos_fin : IsFiniteMeasure μpos :=
    Measure.isFiniteMeasure_map _ (Function.uncurry (φ h k))
  have hμneg_fin : IsFiniteMeasure μneg :=
    Measure.isFiniteMeasure_map _ (Function.uncurry (φ h k))
  have hpos_int : Integrable (fun x ↦ (μpos.rnDeriv ν x).toReal) ν := by
    refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hlt := Measure.lintegral_rnDeriv_lt_top μpos ν
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hneg_int : Integrable (fun x ↦ (μneg.rnDeriv ν x).toReal) ν := by
    refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hlt := Measure.lintegral_rnDeriv_lt_top μneg ν
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  exact hpos_int.sub hneg_int

private lemma diracSignedDensityRaw_nonneg_ae {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    {h k : Fin n} {u : SubsystemL1 D h} {v : SubsystemL1 D k}
    (hu : 0 ≤ᵐ[Measure.restrict volume (D h)] (u : ℝ → ℝ))
    (hv : 0 ≤ᵐ[Measure.restrict volume (D k)] (v : ℝ → ℝ)) :
    0 ≤ᵐ[Measure.restrict volume (D (target h k))] diracSignedDensityRaw target φ η u v := by
  let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
  let ν := Measure.restrict volume (D (target h k))
  let μneg := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v (-1)))
  have h1 : ∀ᵐ q : ℝ × ℝ ∂μprod, q.1 ∈ D h :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem (hD h))
  have h2 : ∀ᵐ q : ℝ × ℝ ∂μprod, q.2 ∈ D k :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem (hD k))
  have hu_prod : ∀ᵐ q : ℝ × ℝ ∂μprod, 0 ≤ (u : ℝ → ℝ) q.1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hu
  have hv_prod : ∀ᵐ q : ℝ × ℝ ∂μprod, 0 ≤ (v : ℝ → ℝ) q.2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae hv
  have hzero_ae : interactionProdWeight η u v (-1) =ᵐ[μprod] 0 := by
    filter_upwards [h1, h2, hu_prod, hv_prod] with q hqh hqk hqu hqv
    have hpos : 0 ≤ η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2 :=
      mul_nonneg (mul_nonneg (hη_nonneg h k q.1 hqh q.2 hqk) hqu) hqv
    exact ENNReal.ofReal_of_nonpos (by linarith)
  have hneg_zero : μprod.withDensity (interactionProdWeight η u v (-1)) = 0 := by
    rw [withDensity_congr_ae hzero_ae, withDensity_zero]
  have hμneg_zero : μneg = 0 := by simp [μneg, hneg_zero]
  have hμneg_rn : μneg.rnDeriv ν =ᵐ[ν] 0 := by
    rw [hμneg_zero]
    exact Measure.rnDeriv_zero ν
  filter_upwards [hμneg_rn] with x hx
  simp only [diracSignedDensityRaw]
  change 0 ≤ _ - (μneg.rnDeriv ν x).toReal
  rw [hx, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
  exact ENNReal.toReal_nonneg

private lemma integral_diracSignedDensityRaw_eq {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    {h k : Fin n} (u : SubsystemL1 D h) (v : SubsystemL1 D k)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M) :
    (∫ x in D (target h k), ψ x * diracSignedDensityRaw target φ η u v x) =
      ∫ q : ℝ × ℝ, η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2
        ∂((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
  let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
  let ν := Measure.restrict volume (D (target h k))
  let μpos := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v 1))
  let μneg := Measure.map (Function.uncurry (φ h k))
    (μprod.withDensity (interactionProdWeight η u v (-1)))
  have hφ_aemeas : AEMeasurable (Function.uncurry (φ h k)) μprod := (hφ_qmp h k).aemeasurable
  have hpos_ac : μpos ≪ ν := diracTerm_ac hφ_qmp u v 1
  have hneg_ac : μneg ≪ ν := diracTerm_ac hφ_qmp u v (-1)
  have hpos_fin : IsFiniteMeasure (μprod.withDensity (interactionProdWeight η u v 1)) :=
    diracTerm_finite hD hη_meas hη_nonneg hη_bdd u v 1
  have hneg_fin : IsFiniteMeasure (μprod.withDensity (interactionProdWeight η u v (-1))) :=
    diracTerm_finite hD hη_meas hη_nonneg hη_bdd u v (-1)
  have hμpos_fin : IsFiniteMeasure μpos :=
    Measure.isFiniteMeasure_map _ (Function.uncurry (φ h k))
  have hμneg_fin : IsFiniteMeasure μneg :=
    Measure.isFiniteMeasure_map _ (Function.uncurry (φ h k))
  obtain ⟨M, hM⟩ := hψ_bdd
  have hψ_norm : ∀ x, ‖ψ x‖ ≤ M := fun x ↦ by simpa [Real.norm_eq_abs] using hM x
  have hψ_int_pos : Integrable ψ μpos :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable M (Eventually.of_forall hψ_norm)
  have hψ_int_neg : Integrable ψ μneg :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable M (Eventually.of_forall hψ_norm)
  have hψ_rn_pos : Integrable (fun x ↦ (μpos.rnDeriv ν x).toReal * ψ x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hpos_ac).mpr hψ_int_pos
  have hψ_rn_neg : Integrable (fun x ↦ (μneg.rnDeriv ν x).toReal * ψ x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hneg_ac).mpr hψ_int_neg
  have hsplit_lhs :
      (∫ x in D (target h k), ψ x * diracSignedDensityRaw target φ η u v x) =
        (∫ x, (μpos.rnDeriv ν x).toReal * ψ x ∂ν) -
          (∫ x, (μneg.rnDeriv ν x).toReal * ψ x ∂ν) := by
    have heq : (fun x ↦ ψ x * diracSignedDensityRaw target φ η u v x) =
        fun x ↦ (μpos.rnDeriv ν x).toReal * ψ x - (μneg.rnDeriv ν x).toReal * ψ x := by
      ext x; simp only [diracSignedDensityRaw]; ring
    rw [heq, integral_sub hψ_rn_pos hψ_rn_neg]
  have hpos_map : (∫ x, (μpos.rnDeriv ν x).toReal * ψ x ∂ν) = ∫ x, ψ x ∂μpos :=
    integral_toReal_rnDeriv_mul hpos_ac
  have hneg_map : (∫ x, (μneg.rnDeriv ν x).toReal * ψ x ∂ν) = ∫ x, ψ x ∂μneg :=
    integral_toReal_rnDeriv_mul hneg_ac
  have hpos_pull : ∫ x, ψ x ∂μpos =
      ∫ q : ℝ × ℝ, max (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) 0 *
        ψ (φ h k q.1 q.2) ∂μprod := by
    rw [MeasureTheory.integral_map
      (hφ_aemeas.mono_ac (withDensity_absolutelyContinuous _ _))
      hψ_meas.aestronglyMeasurable]
    have hw_meas : AEMeasurable (interactionProdWeight η u v 1) μprod :=
      ((measurable_prod_interaction hη_meas u v).aemeasurable.const_mul 1).ennreal_ofReal
    have hlt_top : ∀ᵐ q ∂μprod, interactionProdWeight η u v 1 q < (∞ : ℝ≥0∞) :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hlt_top]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp [interactionProdWeight, ENNReal.toReal_ofReal', smul_eq_mul, Function.uncurry]
  have hneg_pull : ∫ x, ψ x ∂μneg =
      ∫ q : ℝ × ℝ, max (-(η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)) 0 *
        ψ (φ h k q.1 q.2) ∂μprod := by
    rw [MeasureTheory.integral_map
      (hφ_aemeas.mono_ac (withDensity_absolutelyContinuous _ _))
      hψ_meas.aestronglyMeasurable]
    have hw_meas : AEMeasurable (interactionProdWeight η u v (-1)) μprod :=
      ((measurable_prod_interaction hη_meas u v).aemeasurable.const_mul (-1)).ennreal_ofReal
    have hlt_top : ∀ᵐ q ∂μprod, interactionProdWeight η u v (-1) q < (∞ : ℝ≥0∞) :=
      Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hlt_top]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp [interactionProdWeight, ENNReal.toReal_ofReal', smul_eq_mul, Function.uncurry]
  have hint_pos_prod : Integrable (fun q : ℝ × ℝ ↦
      max (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) 0 * ψ (φ h k q.1 q.2)) μprod := by
    have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd u v
    refine Integrable.mono' (hbase.norm.const_mul M)
      ((hbase.aestronglyMeasurable.sup aestronglyMeasurable_const).mul
        (hψ_meas.comp_aemeasurable hφ_aemeas).aestronglyMeasurable) ?_
    filter_upwards with q
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    have h1 : max (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) 0 ≤
        ‖η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2‖ := by
      rw [Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    calc
      max (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) 0 * ‖ψ (φ h k q.1 q.2)‖
        ≤ ‖η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2‖ * M :=
          mul_le_mul h1 (hψ_norm _) (norm_nonneg _) (norm_nonneg _)
      _ = M * ‖η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2‖ := mul_comm _ _
  have hint_neg_prod : Integrable (fun q : ℝ × ℝ ↦
      max (-(η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)) 0 * ψ (φ h k q.1 q.2)) μprod := by
    have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd u v
    refine Integrable.mono' (hbase.norm.const_mul M)
      ((hbase.neg.aestronglyMeasurable.sup aestronglyMeasurable_const).mul
        (hψ_meas.comp_aemeasurable hφ_aemeas).aestronglyMeasurable) ?_
    filter_upwards with q
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    have h1 : max (-(η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)) 0 ≤
        ‖η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2‖ := by
      rw [Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    calc
      max (-(η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)) 0 * ‖ψ (φ h k q.1 q.2)‖
        ≤ ‖η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2‖ * M :=
          mul_le_mul h1 (hψ_norm _) (norm_nonneg _) (norm_nonneg _)
      _ = M * ‖η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2‖ := mul_comm _ _
  rw [hsplit_lhs, hpos_map, hneg_map, hpos_pull, hneg_pull,
    ← integral_sub hint_pos_prod hint_neg_prod]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  have hsplit_max : ∀ a : ℝ, max a 0 - max (-a) 0 = a := fun a ↦ by
    rcases le_total a 0 with ha | ha <;> simp [ha]
  calc
    max (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) 0 * ψ (φ h k q.1 q.2) -
        max (-(η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)) 0 * ψ (φ h k q.1 q.2)
      = (max (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) 0 -
          max (-(η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)) 0) *
            ψ (φ h k q.1 q.2) := by
          ring
    _ = (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) * ψ (φ h k q.1 q.2) := by
          rw [hsplit_max]
    _ = η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (u : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2 := by ring

/-- Raw $L^1(D_i)$ pushforward gain density for a routed Dirac-delta transition system. -/
noncomputable def diracGainRaw {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f g : KineticSpace n D) (i : Fin n) (x : ℝ) : ℝ :=
  ∑ h : Fin n, ∑ k : Fin n,
    if target h k = i then diracSignedDensityRaw target φ η (f h) (g k) x else 0

/-- Bilinear $L^1$ pushforward gain operator $G_{\delta}(f, g)$ on `KineticSpace n D`
for routed Dirac-delta transition kernels $T_{hk}^i(x, y, u) = \delta_{\phi_{hk}(x, y) - u}$
(when `target h k = i`, and $0$ otherwise). -/
noncomputable def diracGain {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f g : KineticSpace n D) : KineticSpace n D := by
  classical
  exact WithLp.toLp 1 fun i ↦
    if hmem : MemLp (diracGainRaw D target φ η f g i) 1 (Measure.restrict volume (D i)) then
      hmem.toLp (diracGainRaw D target φ η f g i)
    else 0

/-- Unfolding lemma for `diracGain`. -/
theorem diracGain_def {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f g : KineticSpace n D) :
    diracGain D target φ η f g = by
      classical
      exact WithLp.toLp 1 fun i ↦
        if hmem : MemLp (diracGainRaw D target φ η f g i) 1 (Measure.restrict volume (D i)) then
          hmem.toLp (diracGainRaw D target φ η f g i)
        else 0 := by rfl

/-- Kinetic right-hand side `diracGain - kineticLoss` for a routed Dirac-delta system. -/
noncomputable def diracKineticRHS {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f : KineticSpace n D) : KineticSpace n D :=
  diracGain D target φ η f f - kineticLoss D η f f

/-- Unfolding lemma for `diracKineticRHS`. -/
theorem diracKineticRHS_def {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (f : KineticSpace n D) :
    diracKineticRHS D target φ η f = diracGain D target φ η f f - kineticLoss D η f f := by
  rfl

private lemma integrable_diracGainRaw {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) (i : Fin n) :
    MemLp (diracGainRaw D target φ η f g i) 1 (Measure.restrict volume (D i)) := by
  rw [memLp_one_iff_integrable]
  refine integrable_finsetSum Finset.univ fun h _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ ?_
  by_cases htg : target h k = i
  · subst htg
    simpa [ite_eq_left] using
      integrable_diracSignedDensityRaw (target := target) (φ := φ) hD hη_meas hη_nonneg hη_bdd
        (f h) (g k)
  · simp [htg]

/-- Almost-everywhere coordinate characterization of `diracGain`. -/
theorem diracGain_coeFn_ae {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (f g : KineticSpace n D) (i : Fin n) :
    (diracGain D target φ η f g i : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      diracGainRaw D target φ η f g i := by
  have hmem := integrable_diracGainRaw (target := target) (φ := φ) hD hη_meas hη_nonneg hη_bdd f g i
  have hi : diracGain D target φ η f g i = hmem.toLp (diracGainRaw D target φ η f g i) := by
    classical
    change (if hmem' : MemLp (diracGainRaw D target φ η f g i) 1 (Measure.restrict volume (D i))
      then hmem'.toLp (diracGainRaw D target φ η f g i) else 0) = _
    split_ifs; rfl
  rw [hi]; exact hmem.coeFn_toLp

/-- Weak test-function integral identity characterizing `diracGain` against every bounded
measurable test function $\psi : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_test_mul_diracGain {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (f g : KineticSpace n D) (i : Fin n) {ψ : ℝ → ℝ}
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M) :
    (∫ u in D i, ψ u * (diracGain D target φ η f g i : ℝ → ℝ) u) =
      ∑ h : Fin n, ∑ k : Fin n, if target h k = i then
        ∫ x in D h, ∫ y in D k, η h k x y * ψ (φ h k x y) * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y
      else 0 := by
  obtain ⟨M, hM⟩ := hψ_bdd
  have hcae : (fun u ↦ ψ u * (diracGain D target φ η f g i : ℝ → ℝ) u)
      =ᵐ[Measure.restrict volume (D i)] fun u ↦ ψ u * diracGainRaw D target φ η f g i u := by
    filter_upwards [diracGain_coeFn_ae (target := target) (φ := φ) hD hη_meas hη_nonneg hη_bdd
      f g i] with u hu
    rw [hu]
  rw [integral_congr_ae hcae]
  have hterm_int : ∀ h k : Fin n, Integrable (fun u ↦
      ψ u * (if target h k = i then diracSignedDensityRaw target φ η (f h) (g k) u else 0))
      (Measure.restrict volume (D i)) := by
    intro h k
    by_cases htg : target h k = i
    · subst htg
      simp only [↓reduceIte]
      have hint :=
        integrable_diracSignedDensityRaw (target := target) (φ := φ) hD hη_meas hη_nonneg hη_bdd
          (f h) (g k)
      refine Integrable.mono' (hint.norm.const_mul M)
        (hψ_meas.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
      filter_upwards with u
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM u)
        (norm_nonneg (diracSignedDensityRaw target φ η (f h) (g k) u))
    · simp [htg]
  have hsum_eq : (fun u ↦ ψ u * diracGainRaw D target φ η f g i u) =
      fun u ↦ ∑ h : Fin n, ∑ k : Fin n,
        ψ u * (if target h k = i then diracSignedDensityRaw target φ η (f h) (g k) u else 0) := by
    ext u; simp only [diracGainRaw, Finset.mul_sum]
  rw [hsum_eq, integral_finsetSum Finset.univ fun h _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hterm_int h k]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int h k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases htg : target h k = i
  · subst htg
    simp only [↓reduceIte]
    rw [integral_diracSignedDensityRaw_eq hD hη_meas hη_nonneg hη_bdd hφ_qmp
      (f h) (g k) hψ_meas ⟨M, hM⟩]
    have hprod_int : Integrable (fun q : ℝ × ℝ ↦
        η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
        ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
      have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd (f h) (g k)
      refine Integrable.mono' (hbase.norm.const_mul M)
        (((hη_meas h k).aemeasurable.mul
          (hψ_meas.comp_aemeasurable (hφ_qmp h k).aemeasurable)).aestronglyMeasurable.mul
          (L1.integrable_coeFn (f h)).aestronglyMeasurable.comp_fst |>.mul
          (L1.integrable_coeFn (g k)).aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      have h1 : η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2 =
          ψ (φ h k q.1 q.2) * (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) := by ring
      rw [h1, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _)
        (norm_nonneg (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2))
    exact integral_prod _ hprod_int
  · simp [htg]

/-- Positivity of `diracGain` on non-negative states. -/
theorem isNonnegState_diracGain {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    {f g : KineticSpace n D} (hf : IsNonnegState f) (hg : IsNonnegState g) :
    IsNonnegState (diracGain D target φ η f g) := by
  rw [isNonnegState_iff]
  intro i
  have hcae := diracGain_coeFn_ae (target := target) (φ := φ) hD hη_meas hη_nonneg hη_bdd f g i
  have hterm : ∀ h k : Fin n, 0 ≤ᵐ[Measure.restrict volume (D i)]
      fun x ↦ if target h k = i then diracSignedDensityRaw target φ η (f h) (g k) x else 0 := by
    intro h k
    by_cases htg : target h k = i
    · subst htg
      filter_upwards [diracSignedDensityRaw_nonneg_ae (target := target) (φ := φ) hD hη_nonneg
        (isNonnegState_iff.mp hf h) (isNonnegState_iff.mp hg k)] with x hx
      simpa using hx
    · exact Eventually.of_forall fun x ↦ by simp [htg]
  have hall : 0 ≤ᵐ[Measure.restrict volume (D i)] diracGainRaw D target φ η f g i := by
    have hall_hk : ∀ᵐ x ∂(Measure.restrict volume (D i)), ∀ h k : Fin n,
        0 ≤ if target h k = i then diracSignedDensityRaw target φ η (f h) (g k) x else 0 := by
      rw [eventually_all]; intro h; rw [eventually_all]; intro k; exact hterm h k
    filter_upwards [hall_hk] with x hx
    exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun k _ ↦ hx h k
  filter_upwards [hcae, hall] with x hx1 hx2
  rw [Pi.zero_apply, hx1]; exact hx2

/-- Exact mass balance `totalMass (diracGain ...) = totalMass (kineticLoss ...)`. -/
theorem totalMass_diracGain {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (f g : KineticSpace n D) :
    totalMass (diracGain D target φ η f g) = totalMass (kineticLoss D η f g) := by
  rw [totalMass_def, totalMass_kineticLoss hD hη_meas hη_nonneg hη_bdd]
  have hcomp : ∀ i : Fin n, subsystemMass (diracGain D target φ η f g) i =
      ∑ h : Fin n, ∑ k : Fin n, if target h k = i then
        ∫ x in D h, ∫ y in D k, η h k x y * (f h : ℝ → ℝ) x * (g k : ℝ → ℝ) y
      else 0 := by
    intro i
    rw [subsystemMass_def]
    have h1 := integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f g i
      (ψ := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩
    simpa only [one_mul, mul_one] using h1
  simp_rw [hcomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma ae_eq_diracGain_of_ae_eq {n : ℕ} {D : Fin n → Set ℝ}
    {f₁ f₂ : KineticSpace n D}
    (htest : ∀ i : Fin n, ∀ s : Set ℝ, MeasurableSet s →
      (∫ u in D i, s.indicator (fun _ ↦ (1 : ℝ)) u * (f₁ i : ℝ → ℝ) u) =
        ∫ u in D i, s.indicator (fun _ ↦ (1 : ℝ)) u * (f₂ i : ℝ → ℝ) u) :
    f₁ = f₂ := by
  ext i : 1
  apply Lp.ext
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (L1.integrable_coeFn (f₁ i)).integrableOn)
    (fun _ _ _ ↦ (L1.integrable_coeFn (f₂ i)).integrableOn) fun s hs _ ↦ ?_
  have h1 := htest i s hs
  have hind : ∀ (w : SubsystemL1 D i),
      (∫ u in D i, s.indicator (fun _ ↦ (1 : ℝ)) u * (w : ℝ → ℝ) u) =
        ∫ u in s, (w : ℝ → ℝ) u ∂(Measure.restrict volume (D i)) := by
    intro w
    have heq : (fun u ↦ s.indicator (fun _ ↦ (1 : ℝ)) u * (w : ℝ → ℝ) u) =
        s.indicator (fun u ↦ (w : ℝ → ℝ) u) := by
      ext u; by_cases hu : u ∈ s <;> simp [hu]
    rw [heq, integral_indicator hs]
  rw [hind (f₁ i), hind (f₂ i)] at h1
  exact h1

/-- Additivity of `diracGain` in its first argument. -/
theorem diracGain_add_left {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (f₁ f₂ g : KineticSpace n D) :
    diracGain D target φ η (f₁ + f₂) g =
      diracGain D target φ η f₁ g + diracGain D target φ η f₂ g := by
  refine ae_eq_diracGain_of_ae_eq fun i s hs ↦ ?_
  let ψ : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M := ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [ψ, hx]⟩
  have hadd_ae : (((diracGain D target φ η f₁ g + diracGain D target φ η f₂ g) i :
      SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      (diracGain D target φ η f₁ g i : ℝ → ℝ) + (diracGain D target φ η f₂ g i : ℝ → ℝ) :=
    Lp.coeFn_add _ _
  have hmul_add : (fun u ↦ ψ u * ((diracGain D target φ η f₁ g +
      diracGain D target φ η f₂ g) i : ℝ → ℝ) u) =ᵐ[Measure.restrict volume (D i)]
      fun u ↦ ψ u * (diracGain D target φ η f₁ g i : ℝ → ℝ) u +
        ψ u * (diracGain D target φ η f₂ g i : ℝ → ℝ) u := by
    filter_upwards [hadd_ae] with u hu; rw [hu, Pi.add_apply]; ring
  have hint_mul : ∀ (w : KineticSpace n D), Integrable
      (fun u ↦ ψ u * (w i : ℝ → ℝ) u) (Measure.restrict volume (D i)) := by
    intro w
    refine Integrable.mono' (L1.integrable_coeFn (w i)).norm
      (hψ_meas.aestronglyMeasurable.mul (L1.integrable_coeFn (w i)).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul, Real.norm_eq_abs]
    have h1 : |ψ u| ≤ 1 := by by_cases hx : u ∈ s <;> simp [ψ, hx]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg ((w i : ℝ → ℝ) u))).trans_eq (one_mul _)
  rw [integral_congr_ae hmul_add,
    integral_add (hint_mul (diracGain D target φ η f₁ g)) (hint_mul (diracGain D target φ η f₂ g)),
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp (f₁ + f₂) g i hψ_meas hψ_bdd,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f₁ g i hψ_meas hψ_bdd,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f₂ g i hψ_meas hψ_bdd,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases htg : target h k = i
  · simp only [htg, ↓reduceIte]
    have hprod : ∀ (u : SubsystemL1 D h), Integrable (fun q : ℝ × ℝ ↦
        η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
        ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
      intro u
      have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd u (g k)
      refine Integrable.mono' hbase.norm
        (((hη_meas h k).aemeasurable.mul
          (hψ_meas.comp_aemeasurable (hφ_qmp h k).aemeasurable)).aestronglyMeasurable.mul
          (L1.integrable_coeFn u).aestronglyMeasurable.comp_fst |>.mul
          (L1.integrable_coeFn (g k)).aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      have heq : η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2 =
          ψ (φ h k q.1 q.2) * (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) := by ring
      rw [heq, norm_mul, Real.norm_eq_abs]
      have h1 : |ψ (φ h k q.1 q.2)| ≤ 1 := by by_cases hx : φ h k q.1 q.2 ∈ s <;> simp [ψ, hx]
      exact (mul_le_mul_of_nonneg_right h1
        (norm_nonneg (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2))).trans_eq (one_mul _)
    rw [← integral_prod _ (hprod ((f₁ + f₂) h)), ← integral_prod _ (hprod (f₁ h)),
      ← integral_prod _ (hprod (f₂ h)), ← integral_add (hprod (f₁ h)) (hprod (f₂ h))]
    refine integral_congr_ae ?_
    have hq_fst := QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))) (Lp.coeFn_add (f₁ h) (f₂ h))
    filter_upwards [hq_fst] with q hfq
    have hfq' : (((f₁ + f₂) h : SubsystemL1 D h) : ℝ → ℝ) q.1 =
        (f₁ h : ℝ → ℝ) q.1 + (f₂ h : ℝ → ℝ) q.1 := hfq
    rw [hfq']; ring
  · simp [htg]

/-- Scalar homogeneity of `diracGain` in its first argument. -/
theorem diracGain_smul_left {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (c : ℝ) (f g : KineticSpace n D) :
    diracGain D target φ η (c • f) g = c • diracGain D target φ η f g := by
  refine ae_eq_diracGain_of_ae_eq fun i s hs ↦ ?_
  let ψ : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M := ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [ψ, hx]⟩
  have hsmul_ae : (((c • diracGain D target φ η f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)] c • (diracGain D target φ η f g i : ℝ → ℝ) :=
    Lp.coeFn_smul c _
  have hmul_smul : (fun u ↦ ψ u * ((c • diracGain D target φ η f g) i : ℝ → ℝ) u)
      =ᵐ[Measure.restrict volume (D i)]
      fun u ↦ c * (ψ u * (diracGain D target φ η f g i : ℝ → ℝ) u) := by
    filter_upwards [hsmul_ae] with u hu; rw [hu, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hmul_smul, integral_const_mul,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp (c • f) g i hψ_meas hψ_bdd,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f g i hψ_meas hψ_bdd,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases htg : target h k = i
  · simp only [htg, ↓reduceIte]
    have hprod : ∀ (u : SubsystemL1 D h), Integrable (fun q : ℝ × ℝ ↦
        η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2)
        ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
      intro u
      have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd u (g k)
      refine Integrable.mono' hbase.norm
        (((hη_meas h k).aemeasurable.mul
          (hψ_meas.comp_aemeasurable (hφ_qmp h k).aemeasurable)).aestronglyMeasurable.mul
          (L1.integrable_coeFn u).aestronglyMeasurable.comp_fst |>.mul
          (L1.integrable_coeFn (g k)).aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      have heq : η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2 =
          ψ (φ h k q.1 q.2) * (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2) := by ring
      rw [heq, norm_mul, Real.norm_eq_abs]
      have h1 : |ψ (φ h k q.1 q.2)| ≤ 1 := by by_cases hx : φ h k q.1 q.2 ∈ s <;> simp [ψ, hx]
      exact (mul_le_mul_of_nonneg_right h1
        (norm_nonneg (η h k q.1 q.2 * (u : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2))).trans_eq (one_mul _)
    rw [← integral_prod _ (hprod ((c • f) h)), ← integral_prod _ (hprod (f h)),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    have hq_fst := QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))) (Lp.coeFn_smul c (f h))
    filter_upwards [hq_fst] with q hfq
    have hfq' : (((c • f) h : SubsystemL1 D h) : ℝ → ℝ) q.1 = c * (f h : ℝ → ℝ) q.1 := hfq
    rw [hfq']; ring
  · simp [htg]

/-- Additivity of `diracGain` in its second argument. -/
theorem diracGain_add_right {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (f g₁ g₂ : KineticSpace n D) :
    diracGain D target φ η f (g₁ + g₂) =
      diracGain D target φ η f g₁ + diracGain D target φ η f g₂ := by
  refine ae_eq_diracGain_of_ae_eq fun i s hs ↦ ?_
  let ψ : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M := ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [ψ, hx]⟩
  have hadd_ae : (((diracGain D target φ η f g₁ + diracGain D target φ η f g₂) i :
      SubsystemL1 D i) : ℝ → ℝ) =ᵐ[Measure.restrict volume (D i)]
      (diracGain D target φ η f g₁ i : ℝ → ℝ) + (diracGain D target φ η f g₂ i : ℝ → ℝ) :=
    Lp.coeFn_add _ _
  have hmul_add : (fun u ↦ ψ u * ((diracGain D target φ η f g₁ +
      diracGain D target φ η f g₂) i : ℝ → ℝ) u) =ᵐ[Measure.restrict volume (D i)]
      fun u ↦ ψ u * (diracGain D target φ η f g₁ i : ℝ → ℝ) u +
        ψ u * (diracGain D target φ η f g₂ i : ℝ → ℝ) u := by
    filter_upwards [hadd_ae] with u hu; rw [hu, Pi.add_apply]; ring
  have hint_mul : ∀ (w : KineticSpace n D), Integrable
      (fun u ↦ ψ u * (w i : ℝ → ℝ) u) (Measure.restrict volume (D i)) := by
    intro w
    refine Integrable.mono' (L1.integrable_coeFn (w i)).norm
      (hψ_meas.aestronglyMeasurable.mul (L1.integrable_coeFn (w i)).aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul, Real.norm_eq_abs]
    have h1 : |ψ u| ≤ 1 := by by_cases hx : u ∈ s <;> simp [ψ, hx]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg ((w i : ℝ → ℝ) u))).trans_eq (one_mul _)
  rw [integral_congr_ae hmul_add,
    integral_add (hint_mul (diracGain D target φ η f g₁)) (hint_mul (diracGain D target φ η f g₂)),
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f (g₁ + g₂) i hψ_meas hψ_bdd,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f g₁ i hψ_meas hψ_bdd,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f g₂ i hψ_meas hψ_bdd,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases htg : target h k = i
  · simp only [htg, ↓reduceIte]
    have hprod : ∀ (v : SubsystemL1 D k), Integrable (fun q : ℝ × ℝ ↦
        η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)
        ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
      intro v
      have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd (f h) v
      refine Integrable.mono' hbase.norm
        (((hη_meas h k).aemeasurable.mul
          (hψ_meas.comp_aemeasurable (hφ_qmp h k).aemeasurable)).aestronglyMeasurable.mul
          (L1.integrable_coeFn (f h)).aestronglyMeasurable.comp_fst |>.mul
          (L1.integrable_coeFn v).aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      have heq : η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2 =
          ψ (φ h k q.1 q.2) * (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) := by ring
      rw [heq, norm_mul, Real.norm_eq_abs]
      have h1 : |ψ (φ h k q.1 q.2)| ≤ 1 := by by_cases hx : φ h k q.1 q.2 ∈ s <;> simp [ψ, hx]
      exact (mul_le_mul_of_nonneg_right h1
        (norm_nonneg (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2))).trans_eq (one_mul _)
    rw [← integral_prod _ (hprod ((g₁ + g₂) k)), ← integral_prod _ (hprod (g₁ k)),
      ← integral_prod _ (hprod (g₂ k)), ← integral_add (hprod (g₁ k)) (hprod (g₂ k))]
    refine integral_congr_ae ?_
    have hq_snd := QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))) (Lp.coeFn_add (g₁ k) (g₂ k))
    filter_upwards [hq_snd] with q hgq
    have hgq' : (((g₁ + g₂) k : SubsystemL1 D k) : ℝ → ℝ) q.2 =
        (g₁ k : ℝ → ℝ) q.2 + (g₂ k : ℝ → ℝ) q.2 := hgq
    rw [hgq']; ring
  · simp [htg]

/-- Scalar homogeneity of `diracGain` in its second argument. -/
theorem diracGain_smul_right {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (c : ℝ) (f g : KineticSpace n D) :
    diracGain D target φ η f (c • g) = c • diracGain D target φ η f g := by
  refine ae_eq_diracGain_of_ae_eq fun i s hs ↦ ?_
  let ψ : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M := ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [ψ, hx]⟩
  have hsmul_ae : (((c • diracGain D target φ η f g) i : SubsystemL1 D i) : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (D i)] c • (diracGain D target φ η f g i : ℝ → ℝ) :=
    Lp.coeFn_smul c _
  have hmul_smul : (fun u ↦ ψ u * ((c • diracGain D target φ η f g) i : ℝ → ℝ) u)
      =ᵐ[Measure.restrict volume (D i)]
      fun u ↦ c * (ψ u * (diracGain D target φ η f g i : ℝ → ℝ) u) := by
    filter_upwards [hsmul_ae] with u hu; rw [hu, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hmul_smul, integral_const_mul,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f (c • g) i hψ_meas hψ_bdd,
    integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f g i hψ_meas hψ_bdd,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases htg : target h k = i
  · simp only [htg, ↓reduceIte]
    have hprod : ∀ (v : SubsystemL1 D k), Integrable (fun q : ℝ × ℝ ↦
        η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2)
        ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
      intro v
      have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd (f h) v
      refine Integrable.mono' hbase.norm
        (((hη_meas h k).aemeasurable.mul
          (hψ_meas.comp_aemeasurable (hφ_qmp h k).aemeasurable)).aestronglyMeasurable.mul
          (L1.integrable_coeFn (f h)).aestronglyMeasurable.comp_fst |>.mul
          (L1.integrable_coeFn v).aestronglyMeasurable.comp_snd) ?_
      filter_upwards with q
      have heq : η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2 =
          ψ (φ h k q.1 q.2) * (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2) := by ring
      rw [heq, norm_mul, Real.norm_eq_abs]
      have h1 : |ψ (φ h k q.1 q.2)| ≤ 1 := by by_cases hx : φ h k q.1 q.2 ∈ s <;> simp [ψ, hx]
      exact (mul_le_mul_of_nonneg_right h1
        (norm_nonneg (η h k q.1 q.2 * (f h : ℝ → ℝ) q.1 * (v : ℝ → ℝ) q.2))).trans_eq (one_mul _)
    rw [← integral_prod _ (hprod ((c • g) k)), ← integral_prod _ (hprod (g k)),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    have hq_snd := QuasiMeasurePreserving.ae_eq_comp
      (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
        (ν := Measure.restrict volume (D k))) (Lp.coeFn_smul c (g k))
    filter_upwards [hq_snd] with q hgq
    have hgq' : (((c • g) k : SubsystemL1 D k) : ℝ → ℝ) q.2 = c * (g k : ℝ → ℝ) q.2 := hgq
    rw [hgq']; ring
  · simp [htg]

/-- Norm bound $\|G_{\delta}(f, g)\| \le C_\eta \|f\| \|g\|$ on the Dirac pushforward gain
operator. -/
theorem norm_diracGain_le {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (f g : KineticSpace n D) :
    ‖diracGain D target φ η f g‖ ≤ Cη * ‖f‖ * ‖g‖ := by
  let absState : KineticSpace n D → KineticSpace n D := fun w ↦ WithLp.toLp 1 fun j ↦ |w j|
  have habs_nn : ∀ w, IsNonnegState (absState w) := by
    intro w; rw [isNonnegState_iff]; intro j
    filter_upwards [Lp.coeFn_abs (w j)] with u hu; rw [Pi.zero_apply, hu]; exact abs_nonneg _
  have habs_norm : ∀ w, ‖absState w‖ = ‖w‖ := by
    intro w; simp only [kineticSpace_norm_eq, absState]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs (w j)] with u hu; simp [hu]
  have hdom : ∀ i : Fin n, ‖diracGain D target φ η f g i‖ ≤
      ‖diracGain D target φ η (absState f) (absState g) i‖ := by
    intro i
    rw [L1.norm_eq_integral_norm,
      ← subsystemMass_eq_norm_of_isNonnegState
        (isNonnegState_diracGain hD hη_meas hη_nonneg hη_bdd (habs_nn f) (habs_nn g)) i,
      subsystemMass_def]
    let posSet : Set ℝ := {u | 0 ≤ (diracGain D target φ η f g i : ℝ → ℝ) u}
    have hpos_meas : MeasurableSet posSet :=
      measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable
    let ψ : ℝ → ℝ := fun u ↦ if u ∈ posSet then 1 else -1
    have hψ_meas : Measurable ψ := Measurable.ite hpos_meas measurable_const measurable_const
    have hψ1 : ∀ x, |ψ x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ posSet <;> simp [ψ, hx]
    have hnorm_ae : (fun u ↦ ‖(diracGain D target φ η f g i : ℝ → ℝ) u‖)
        =ᵐ[Measure.restrict volume (D i)]
        fun u ↦ ψ u * (diracGain D target φ η f g i : ℝ → ℝ) u := by
      filter_upwards with u
      rw [Real.norm_eq_abs]
      by_cases hu : u ∈ posSet
      · have h0 : 0 ≤ (diracGain D target φ η f g i : ℝ → ℝ) u := hu
        simp [ψ, hu, abs_of_nonneg h0]
      · have h0 : (diracGain D target φ η f g i : ℝ → ℝ) u < 0 := lt_of_not_ge hu
        simp [ψ, hu, abs_of_neg h0]
    rw [integral_congr_ae hnorm_ae,
      integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp f g i hψ_meas ⟨1, hψ1⟩]
    have h1 : (∫ u in D i, (diracGain D target φ η (absState f) (absState g) i : ℝ → ℝ) u) =
        ∫ u in D i, 1 * (diracGain D target φ η (absState f) (absState g) i : ℝ → ℝ) u := by
      simp only [one_mul]
    rw [h1, integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp
      (absState f) (absState g) i measurable_const ⟨1, fun _ ↦ by norm_num⟩]
    refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    by_cases htg : target h k = i
    · simp only [htg, ↓reduceIte]
      have hprod_int : ∀ (u1 : SubsystemL1 D h) (v1 : SubsystemL1 D k) (χ : ℝ → ℝ),
          Measurable χ → (∀ x, |χ x| ≤ 1) →
          Integrable (fun q : ℝ × ℝ ↦
            η h k q.1 q.2 * χ (φ h k q.1 q.2) * (u1 : ℝ → ℝ) q.1 * (v1 : ℝ → ℝ) q.2)
            ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))) := by
        intro u1 v1 χ hχ hχ1
        have hbase := integrable_prod_interaction hD hη_meas hη_nonneg hη_bdd u1 v1
        refine Integrable.mono' hbase.norm
          (((hη_meas h k).aemeasurable.mul
            (hχ.comp_aemeasurable (hφ_qmp h k).aemeasurable)).aestronglyMeasurable.mul
            (L1.integrable_coeFn u1).aestronglyMeasurable.comp_fst |>.mul
            (L1.integrable_coeFn v1).aestronglyMeasurable.comp_snd) ?_
        filter_upwards with q
        have heq : η h k q.1 q.2 * χ (φ h k q.1 q.2) * (u1 : ℝ → ℝ) q.1 * (v1 : ℝ → ℝ) q.2 =
            χ (φ h k q.1 q.2) * (η h k q.1 q.2 * (u1 : ℝ → ℝ) q.1 * (v1 : ℝ → ℝ) q.2) := by ring
        rw [heq, norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hχ1 _)
          (norm_nonneg (η h k q.1 q.2 * (u1 : ℝ → ℝ) q.1 * (v1 : ℝ → ℝ) q.2))).trans_eq
          (one_mul _)
      have hintL := hprod_int (f h) (g k) ψ hψ_meas hψ1
      have hintR := hprod_int (absState f h) (absState g k) (fun _ ↦ 1) measurable_const
        (fun _ ↦ by norm_num)
      rw [← integral_prod _ hintL, ← integral_prod _ hintR]
      refine integral_mono_ae hintL hintR ?_
      let μprod := (Measure.restrict volume (D h)).prod (Measure.restrict volume (D k))
      have hmem1 : ∀ᵐ q : ℝ × ℝ ∂μprod, q.1 ∈ D h :=
        Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem (hD h))
      have hmem2 : ∀ᵐ q : ℝ × ℝ ∂μprod, q.2 ∈ D k :=
        Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem (hD k))
      have hq_fst := QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst (μ := Measure.restrict volume (D h))
          (ν := Measure.restrict volume (D k))) (Lp.coeFn_abs (f h))
      have hq_snd := QuasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_snd (μ := Measure.restrict volume (D h))
          (ν := Measure.restrict volume (D k))) (Lp.coeFn_abs (g k))
      filter_upwards [hmem1, hmem2, hq_fst, hq_snd] with q hqh hqk hfx hgy
      dsimp only [absState]
      have hfx' : (((|f h| : SubsystemL1 D h) : ℝ → ℝ)) q.1 = |(f h : ℝ → ℝ) q.1| := hfx
      have hgy' : (((|g k| : SubsystemL1 D k) : ℝ → ℝ)) q.2 = |(g k : ℝ → ℝ) q.2| := hgy
      rw [hfx', hgy', mul_one]
      have hle_abs : η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2 ≤
          |η h k q.1 q.2 * ψ (φ h k q.1 q.2) * (f h : ℝ → ℝ) q.1 * (g k : ℝ → ℝ) q.2| :=
        le_abs_self _
      refine hle_abs.trans_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hη_nonneg h k q.1 hqh q.2 hqk)]
      have hψ_eq : |ψ (φ h k q.1 q.2)| = 1 := by
        by_cases hmem : φ h k q.1 q.2 ∈ posSet <;> simp [ψ, hmem]
      rw [hψ_eq, mul_one]
    · simp [htg]
  calc
    ‖diracGain D target φ η f g‖ = ∑ i : Fin n, ‖diracGain D target φ η f g i‖ :=
        kineticSpace_norm_eq _
    _ ≤ ∑ i : Fin n, ‖diracGain D target φ η (absState f) (absState g) i‖ :=
        Finset.sum_le_sum fun i _ ↦ hdom i
    _ = ‖diracGain D target φ η (absState f) (absState g)‖ := (kineticSpace_norm_eq _).symm
    _ = totalMass (diracGain D target φ η (absState f) (absState g)) :=
        (totalMass_eq_norm_of_isNonnegState (isNonnegState_diracGain hD hη_meas hη_nonneg hη_bdd
          (habs_nn f) (habs_nn g))).symm
    _ = totalMass (kineticLoss D η (absState f) (absState g)) :=
        totalMass_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp _ _
    _ = ‖kineticLoss D η (absState f) (absState g)‖ :=
        totalMass_eq_norm_of_isNonnegState
          (isNonnegState_kineticLoss hD hη_meas hη_nonneg hη_bdd (habs_nn f) (habs_nn g))
    _ ≤ Cη * ‖absState f‖ * ‖absState g‖ :=
        norm_kineticLoss_le hD hη_meas hη_nonneg hη_bdd _ _
    _ = Cη * ‖f‖ * ‖g‖ := by rw [habs_norm, habs_norm]

/-- Continuous bilinear map packaging `diracGain` on `KineticSpace n D`. -/
noncomputable def diracGainCLM {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (Cη : ℝ)
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k)))) :
    KineticSpace n D →L[ℝ] KineticSpace n D →L[ℝ] KineticSpace n D :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (diracGain D target φ η)
      (diracGain_add_left hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      (diracGain_smul_left hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      (diracGain_add_right hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      (diracGain_smul_right hD hη_meas hη_nonneg hη_bdd hφ_qmp))
    Cη (norm_diracGain_le hD hη_meas hη_nonneg hη_bdd hφ_qmp)

/-- Evaluation of `diracGainCLM` agrees with `diracGain`. -/
@[simp, grind =]
theorem diracGainCLM_apply {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (f g : KineticSpace n D) :
    diracGainCLM D target φ η Cη hD hη_meas hη_nonneg hη_bdd hφ_qmp f g =
      diracGain D target φ η f g := by rfl

/-! ### Global well-posedness and weak test-function / moment differentiation -/

/-- Finite-horizon $C^1$ existence, uniqueness, positivity, and unit-mass conservation on $[0, T]$
($T > 0$) for routed Dirac-delta kinetic systems with nonsingular transition maps. -/
theorem existsUnique_dirac_kinetic_solution_Icc {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη T : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    (hT : 0 < T) {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀)
    (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Icc 0 T) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt f (diracKineticRHS D target φ η (f t)) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Icc 0 T, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace n D,
        ContinuousOn g (Set.Icc 0 T) → g 0 = f₀ →
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt g (diracKineticRHS D target φ η (g t)) (Set.Icc 0 T) t) →
        EqOn g f (Set.Icc 0 T) := by
  simpa only [bilinearKineticField_def, diracGainCLM_apply, diracKineticRHS_def] using
    existsUnique_bilinear_kinetic_solution_Icc
      (diracGainCLM D target φ η Cη hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      hD hη_meas hη_nonneg hCη hη_bdd
      (fun _ _ hf hg ↦ isNonnegState_diracGain hD hη_meas hη_nonneg hη_bdd hf hg)
      (norm_diracGain_le hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      (totalMass_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      hT hf₀_nonneg hf₀_mass

/-- Global-in-time ($t \in [0, \infty)$) $C^1$ existence, uniqueness, positivity, and unit-mass
conservation for routed Dirac-delta kinetic systems with nonsingular transition maps. -/
theorem existsUnique_dirac_kinetic_solution_Ici {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hCη : 0 < Cη) (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    {f₀ : KineticSpace n D} (hf₀_nonneg : IsNonnegState f₀) (hf₀_mass : totalMass f₀ = 1) :
    ∃ f : ℝ → KineticSpace n D,
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = f₀ ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt f (diracKineticRHS D target φ η (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      ∀ g : ℝ → KineticSpace n D,
        ContinuousOn g (Set.Ici 0) → g 0 = f₀ →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt g (diracKineticRHS D target φ η (g t)) (Set.Ici 0) t) →
        EqOn g f (Set.Ici 0) := by
  simpa only [bilinearKineticField_def, diracGainCLM_apply, diracKineticRHS_def] using
    existsUnique_bilinear_kinetic_solution_Ici
      (diracGainCLM D target φ η Cη hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      hD hη_meas hη_nonneg hCη hη_bdd
      (fun _ _ hf hg ↦ isNonnegState_diracGain hD hη_meas hη_nonneg hη_bdd hf hg)
      (norm_diracGain_le hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      (totalMass_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp)
      hf₀_nonneg hf₀_mass

private lemma integrable_bounded_mul_component {n : ℕ} {D : Fin n → Set ℝ} (i : Fin n)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (w : KineticSpace n D) :
    Integrable (fun u ↦ ψ u * (w i : ℝ → ℝ) u) (Measure.restrict volume (D i)) := by
  refine Integrable.mono' ((L1.integrable_coeFn (w i)).norm.const_mul M)
    (hψ_meas.aestronglyMeasurable.mul (L1.integrable_coeFn (w i)).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM u) (norm_nonneg ((w i : ℝ → ℝ) u))

private noncomputable def testPairingCLM {n : ℕ} (D : Fin n → Set ℝ) (i : Fin n)
    (ψ : ℝ → ℝ) (hψ_meas : Measurable ψ) (M : ℝ) (hM : ∀ x, |ψ x| ≤ M) :
    KineticSpace n D →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ u in D i, ψ u * (f i : ℝ → ℝ) u
      map_add' := fun f g ↦ by
        have hadd : (fun u ↦ ψ u * ((f i + g i : SubsystemL1 D i) : ℝ → ℝ) u)
            =ᵐ[Measure.restrict volume (D i)]
            fun u ↦ ψ u * (f i : ℝ → ℝ) u + ψ u * (g i : ℝ → ℝ) u := by
          filter_upwards [Lp.coeFn_add (f i) (g i)] with u hu
          rw [hu, Pi.add_apply]; ring
        change (∫ u in D i, ψ u * ((f i + g i : SubsystemL1 D i) : ℝ → ℝ) u) =
          (∫ u in D i, ψ u * (f i : ℝ → ℝ) u) + ∫ u in D i, ψ u * (g i : ℝ → ℝ) u
        rw [integral_congr_ae hadd, integral_add
          (integrable_bounded_mul_component i hψ_meas hM f)
          (integrable_bounded_mul_component i hψ_meas hM g)]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsmul : (fun u ↦ ψ u * ((c • f i : SubsystemL1 D i) : ℝ → ℝ) u)
            =ᵐ[Measure.restrict volume (D i)] fun u ↦ c * (ψ u * (f i : ℝ → ℝ) u) := by
          filter_upwards [Lp.coeFn_smul c (f i)] with u hu
          rw [hu, Pi.smul_apply, smul_eq_mul]; ring
        change (∫ u in D i, ψ u * ((c • f i : SubsystemL1 D i) : ℝ → ℝ) u) =
          c * ∫ u in D i, ψ u * (f i : ℝ → ℝ) u
        rw [integral_congr_ae hsmul, integral_const_mul] }
    M
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
      calc
        |∫ u in D i, ψ u * (f i : ℝ → ℝ) u|
          ≤ ∫ u in D i, ‖ψ u * (f i : ℝ → ℝ) u‖ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u ↦ ψ u * (f i : ℝ → ℝ) u)
        _ ≤ ∫ u in D i, M * ‖(f i : ℝ → ℝ) u‖ := by
            refine integral_mono_ae
              (integrable_bounded_mul_component i hψ_meas hM f).norm
              ((L1.integrable_coeFn (f i)).norm.const_mul M) ?_
            filter_upwards with u
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM u) (norm_nonneg ((f i : ℝ → ℝ) u))
        _ = M * ‖f i‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]
        _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_left (by
              rw [kineticSpace_norm_eq]
              exact Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)) hM0)

/-- Exact time derivative of the bounded measurable observable $\int_{D_i} \psi(u) f_i(t, u)\,du$
along any $C^1$ solution of the routed Dirac-delta kinetic equation. -/
theorem hasDerivWithinAt_testPair_dirac {n : ℕ} {D : Fin n → Set ℝ}
    {target : Fin n → Fin n → Fin n} {φ : Fin n → Fin n → ℝ → ℝ → ℝ}
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {Cη : ℝ}
    (hD : ∀ i, MeasurableSet (D i))
    (hη_meas : ∀ h k, Measurable (Function.uncurry (η h k)))
    (hη_nonneg : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, 0 ≤ η h k x y)
    (hη_bdd : ∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, η h k x y ≤ Cη)
    (hφ_qmp : ∀ h k, QuasiMeasurePreserving (Function.uncurry (φ h k))
      ((Measure.restrict volume (D h)).prod (Measure.restrict volume (D k)))
      (Measure.restrict volume (D (target h k))))
    {s : Set ℝ} {f : ℝ → KineticSpace n D} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS D target φ η (f t)) s t)
    (i : Fin n) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (M : ℝ) (hM : ∀ x, |ψ x| ≤ M) :
    HasDerivWithinAt (fun τ ↦ ∫ u in D i, ψ u * (f τ i : ℝ → ℝ) u)
      ((∑ h : Fin n, ∑ k : Fin n, if target h k = i then
        ∫ x in D h, ∫ y in D k,
          η h k x y * ψ (φ h k x y) * (f t h : ℝ → ℝ) x * (f t k : ℝ → ℝ) y
        else 0) -
        ∑ k : Fin n, ∫ u in D i, ∫ x in D k,
          η i k u x * ψ u * (f t i : ℝ → ℝ) u * (f t k : ℝ → ℝ) x) s t := by
  let L := testPairingCLM D i ψ hψ_meas M hM
  have hd : HasDerivWithinAt (fun τ ↦ L (f τ)) (L (diracKineticRHS D target φ η (f t))) s t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t ht
  have hL_eval : L (diracKineticRHS D target φ η (f t)) =
      (∑ h : Fin n, ∑ k : Fin n, if target h k = i then
        ∫ x in D h, ∫ y in D k,
          η h k x y * ψ (φ h k x y) * (f t h : ℝ → ℝ) x * (f t k : ℝ → ℝ) y
        else 0) -
        ∑ k : Fin n, ∫ u in D i, ∫ x in D k,
          η i k u x * ψ u * (f t i : ℝ → ℝ) u * (f t k : ℝ → ℝ) x := by
    change ∫ u in D i, ψ u * (((diracGain D target φ η (f t) (f t) -
      kineticLoss D η (f t) (f t)) i : SubsystemL1 D i) : ℝ → ℝ) u = _
    have hsub_ae : (fun u ↦ ψ u * (((diracGain D target φ η (f t) (f t) -
        kineticLoss D η (f t) (f t)) i : SubsystemL1 D i) : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (D i)]
        fun u ↦ ψ u * (diracGain D target φ η (f t) (f t) i : ℝ → ℝ) u -
          ψ u * (kineticLoss D η (f t) (f t) i : ℝ → ℝ) u := by
      filter_upwards [Lp.coeFn_sub (diracGain D target φ η (f t) (f t) i)
        (kineticLoss D η (f t) (f t) i)] with u hu
      change ψ u * (((diracGain D target φ η (f t) (f t)) i -
        (kineticLoss D η (f t) (f t)) i : SubsystemL1 D i) : ℝ → ℝ) u = _
      rw [hu, Pi.sub_apply]; ring
    rw [integral_congr_ae hsub_ae,
      integral_sub (integrable_bounded_mul_component i hψ_meas hM
          (diracGain D target φ η (f t) (f t)))
        (integrable_bounded_mul_component i hψ_meas hM (kineticLoss D η (f t) (f t))),
      integral_test_mul_diracGain hD hη_meas hη_nonneg hη_bdd hφ_qmp
        (f t) (f t) i hψ_meas ⟨M, hM⟩]
    congr 1
    have hloss_ae : (fun u ↦ ψ u * (kineticLoss D η (f t) (f t) i : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (D i)]
        fun u ↦ ∑ k : Fin n, ψ u * ((f t i : ℝ → ℝ) u *
          ∫ x in D k, η i k u x * (f t k : ℝ → ℝ) x) := by
      filter_upwards [kineticLoss_coeFn_ae hD hη_meas hη_nonneg hη_bdd (f t) (f t) i] with u hu
      rw [hu, kineticLossRaw_def, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm_int : ∀ k : Fin n, Integrable (fun u ↦ ψ u * ((f t i : ℝ → ℝ) u *
        ∫ x in D k, η i k u x * (f t k : ℝ → ℝ) x)) (Measure.restrict volume (D i)) := by
      intro k
      have hbase := integrable_loss_term hD hη_meas hη_nonneg hη_bdd (f t) (f t) i k
      refine Integrable.mono' (hbase.norm.const_mul M)
        (hψ_meas.aestronglyMeasurable.mul hbase.aestronglyMeasurable) ?_
      filter_upwards with u
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM u)
        (norm_nonneg ((f t i : ℝ → ℝ) u * ∫ x in D k, η i k u x * (f t k : ℝ → ℝ) x))
    rw [integral_congr_ae hloss_ae, integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
    filter_upwards with u
    have hpull : ψ u * ((f t i : ℝ → ℝ) u * ∫ x in D k, η i k u x * (f t k : ℝ → ℝ) x) =
        ∫ x in D k, η i k u x * ψ u * (f t i : ℝ → ℝ) u * (f t k : ℝ → ℝ) x := by
      rw [← mul_assoc, ← integral_const_mul]
      exact setIntegral_congr_fun (hD k) fun x _ ↦ by ring
    exact hpull
  rw [← hL_eval]
  exact hd

/-- Single-subsystem ($n = 1$) weak time-derivative formula with $\eta \equiv 1$ on $D_0$:
matches $\frac{d}{dt} \int_{D_0} \psi(u) f(t, u)\,du = \int_{D_0}\int_{D_0}
(\psi(\phi(x, y)) - \psi(x)) f(t, x) f(t, y)\,dy\,dx$. -/
theorem hasDerivWithinAt_singleSub_test_dirac {D₀ : Set ℝ} {φ₀ : ℝ → ℝ → ℝ}
    (hD₀ : MeasurableSet D₀)
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume D₀).prod (Measure.restrict volume D₀))
      (Measure.restrict volume D₀))
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ : Fin 1 ↦ D₀)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ D₀) (fun _ _ ↦ 0)
      (fun _ _ ↦ φ₀) (fun _ _ _ _ ↦ 1) (f t)) s t)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (M : ℝ) (hM : ∀ x, |ψ x| ≤ M) :
    HasDerivWithinAt (fun τ ↦ ∫ u in D₀, ψ u * (f τ 0 : ℝ → ℝ) u)
      ((∫ x in D₀, ∫ y in D₀, ψ (φ₀ x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) -
        ∫ x in D₀, ∫ y in D₀, ψ x * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) s t := by
  have hd := hasDerivWithinAt_testPair_dirac (fun _ ↦ hD₀) (fun _ _ ↦ measurable_const)
    (fun _ _ _ _ _ _ ↦ zero_le_one) (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ hφ₀_qmp)
    ht 0 hψ_meas M hM
  simpa only [Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_mul] using hd

end Papers.arxiv_2512_10027
