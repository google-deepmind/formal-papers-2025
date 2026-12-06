module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v1), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25584.ProximalAndCosine

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# Optimal and Empirical Functional Redundancy Bounds

Formalization of the Hilbert-space minimum mean-squared-error projection property of conditional
expectation and the geometric-to-functional redundancy theorems (both optimal and finite-sample
empirical) from Hartman, Jayaraman, Choraria, Bhimaraju, and Varshney,
"Skip-It? Theoretical Conditions for Layer Skipping in Vision-Language Models"
(`arXiv:2509.25584v1`).

## Main declarations

- `Papers.arxiv_2509_25584.functionalRedundant_le_of_geometricRedundant`,
  `Papers.arxiv_2509_25584.functionalRedundant_of_geometricRedundant`: geometric redundancy
  implies functional redundancy under Lipschitz joint conditional expectations.
- `Papers.arxiv_2509_25584.empiricalFunctionalRedundant_le_of_geometricRedundant`,
  `Papers.arxiv_2509_25584.empiricalFunctionalRedundant_lt_of_geometricRedundant`: finite-sample
  empirical functional redundancy bounds in terms of estimator mean-squared errors and cosine
  redundancy.

## Source correspondence

- Theorem 1 (`example_paper.tex:190–196`, Appendix A.2 `687–722`):
  `functionalRedundant_le_of_geometricRedundant`, `functionalRedundant_of_geometricRedundant`
- Theorem 2 (`example_paper.tex:202–208`, Appendix A.2 `724–742`):
  `empiricalFunctionalRedundant_le_of_geometricRedundant`,
  `empiricalFunctionalRedundant_lt_of_geometricRedundant`

## Formalization notes

- In Theorems 1 and 2 (`example_paper.tex:190–208`, `arXiv:2509.25584v1`), the strict
  inequality `<` requires at least one nonzero Lipschitz constant or nonzero estimator MSE
  (`0 < α ^ 2 + β ^ 2` for `functionalRedundant_of_geometricRedundant`, and
  `0 < η_curr + η_prev + α ^ 2 + β ^ 2` for
  `empiricalFunctionalRedundant_lt_of_geometricRedundant`); when all vanish, both sides equal `0`
  and the non-strict `≤` bounds hold (matching the `≤` conclusion at the end of the appendix
  proofs at `example_paper.tex:721,740`, and witnessed by the counterexamples in
  `Papers.arxiv_2509_25584.ProximalAndCosine`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2509_25584

/-! ### Geometric redundancy implies functional and empirical functional redundancy -/

section FunctionalRedundancyBounds

/-- Hilbert-space minimum mean-squared-error optimality of conditional expectation: among all
`m`-measurable $L^2(P; E)$ functions `g`, `P[f | m]` minimizes `E[‖f - g‖²]`. -/
private lemma integral_norm_sub_condExp_sq_le
    {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hgm : AEStronglyMeasurable[m] g P) :
    ∫ ω, ‖f ω - P[f | m] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P := by
  have hcond_ae : (condExpL2 E ℝ hm (hf.toLp f) : Ω → E) =ᵐ[P] P[f | m] :=
    hf.condExpL2_ae_eq_condExp hm
  have hcond : MemLp (P[f | m]) 2 P :=
    (Lp.memLp (condExpL2 E ℝ hm (hf.toLp f) : Lp E 2 P)).ae_eq hcond_ae
  have hu : MemLp (fun ω ↦ f ω - P[f | m] ω) 2 P := hf.sub hcond
  have hv : MemLp (fun ω ↦ P[f | m] ω - g ω) 2 P := hcond.sub hg
  have hu_int : Integrable (fun ω ↦ ‖f ω - P[f | m] ω‖ ^ 2) P :=
    hu.integrable_norm_pow two_ne_zero
  have hv_int : Integrable (fun ω ↦ ‖P[f | m] ω - g ω‖ ^ 2) P :=
    hv.integrable_norm_pow two_ne_zero
  have hv_meas : AEStronglyMeasurable[m] (hv.toLp (fun ω ↦ P[f | m] ω - g ω)) P :=
    (stronglyMeasurable_condExp.aestronglyMeasurable.sub hgm).congr hv.coeFn_toLp.symm
  have hu_ae : (hu.toLp (fun ω ↦ f ω - P[f | m] ω) : Ω → E) =ᵐ[P]
      ((hf.toLp f - (condExpL2 E ℝ hm (hf.toLp f) : Lp E 2 P) : Lp E 2 P) : Ω → E) := by
    refine hu.coeFn_toLp.trans ?_
    refine (Filter.EventuallyEq.sub hf.coeFn_toLp.symm hcond_ae.symm).trans ?_
    exact (Lp.coeFn_sub (hf.toLp f) (condExpL2 E ℝ hm (hf.toLp f) : Lp E 2 P)).symm
  have hu_lp_eq : hu.toLp (fun ω ↦ f ω - P[f | m] ω) =
      hf.toLp f - (condExpL2 E ℝ hm (hf.toLp f) : Lp E 2 P) :=
    Lp.ext_iff.2 hu_ae
  have huv_int : Integrable (fun ω ↦ ⟪f ω - P[f | m] ω, P[f | m] ω - g ω⟫_ℝ) P := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp (fun ω ↦ f ω - P[f | m] ω))
      (hv.toLp (fun ω ↦ P[f | m] ω - g ω))).congr ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω hωu hωv
    rw [hωu, hωv]
  have horth : ∫ ω, ⟪f ω - P[f | m] ω, P[f | m] ω - g ω⟫_ℝ ∂P = 0 := by
    have h1 : ⟪hu.toLp (fun ω ↦ f ω - P[f | m] ω),
        hv.toLp (fun ω ↦ P[f | m] ω - g ω)⟫_ℝ = 0 := by
      rw [hu_lp_eq, inner_sub_left,
        inner_condExpL2_eq_inner_fun hm (hf.toLp f) _ hv_meas, sub_self]
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω hωu hωv
    rw [hωu, hωv]
  have hexp : ∀ ω, ‖f ω - g ω‖ ^ 2 =
      (‖f ω - P[f | m] ω‖ ^ 2 + ‖P[f | m] ω - g ω‖ ^ 2) +
        2 * ⟪f ω - P[f | m] ω, P[f | m] ω - g ω⟫_ℝ := fun ω ↦ by
    have hsplit : f ω - g ω = (f ω - P[f | m] ω) + (P[f | m] ω - g ω) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hpyth : ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P =
      ∫ ω, ‖f ω - P[f | m] ω‖ ^ 2 ∂P + ∫ ω, ‖P[f | m] ω - g ω‖ ^ 2 ∂P := by
    calc ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P
        = ∫ ω, ((‖f ω - P[f | m] ω‖ ^ 2 + ‖P[f | m] ω - g ω‖ ^ 2) +
            2 * ⟪f ω - P[f | m] ω, P[f | m] ω - g ω⟫_ℝ) ∂P :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = ∫ ω, (‖f ω - P[f | m] ω‖ ^ 2 + ‖P[f | m] ω - g ω‖ ^ 2) ∂P +
            ∫ ω, 2 * ⟪f ω - P[f | m] ω, P[f | m] ω - g ω⟫_ℝ ∂P :=
          integral_add (hu_int.add hv_int) (huv_int.const_mul 2)
      _ = ∫ ω, ‖f ω - P[f | m] ω‖ ^ 2 ∂P + ∫ ω, ‖P[f | m] ω - g ω‖ ^ 2 ∂P := by
          rw [integral_add hu_int hv_int, integral_const_mul, horth, mul_zero, add_zero]
  have hnonneg : 0 ≤ ∫ ω, ‖P[f | m] ω - g ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma comap_fst_le_comap_pair {Ω H : Type*} [MeasurableSpace H]
    (Xcurr Xprev : Ω → H) :
    MeasurableSpace.comap Xcurr inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance := by
  change MeasurableSpace.comap (Prod.fst ∘ fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

private lemma comap_snd_le_comap_pair {Ω H : Type*} [MeasurableSpace H]
    (Xcurr Xprev : Ω → H) :
    MeasurableSpace.comap Xprev inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance := by
  change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

private lemma memLp_joint_lip {Ω H E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ}
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖) :
    MemLp (fun ω ↦ h (Xcurr ω) (Xprev ω)) 2 P := by
  have hmJoint : MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance ≤ m₀ :=
    (hXcurr.prodMk hXprev).comap_le
  have hH_aesm : AEStronglyMeasurable (fun ω ↦ h (Xcurr ω) (Xprev ω)) P :=
    (stronglyMeasurable_condExp.mono hmJoint).aestronglyMeasurable.congr hh.symm
  refine MemLp.of_bound hH_aesm (‖h 0 0‖ + α + β) ?_
  filter_upwards [hXcurr_unit, hXprev_unit] with ω hxc hxp
  have hsplit : h (Xcurr ω) (Xprev ω) =
      (h (Xcurr ω) (Xprev ω) - h 0 (Xprev ω)) + (h 0 (Xprev ω) - h 0 0) + h 0 0 := by abel
  have htri1 := norm_add_le (h (Xcurr ω) (Xprev ω) - h 0 (Xprev ω)) (h 0 (Xprev ω) - h 0 0)
  have htri2 := norm_add_le
    ((h (Xcurr ω) (Xprev ω) - h 0 (Xprev ω)) + (h 0 (Xprev ω) - h 0 0)) (h 0 0)
  have h1 := hα (Xcurr ω) 0 (Xprev ω)
  have h2 := hβ 0 (Xprev ω) 0
  rw [sub_zero, hxc] at h1
  rw [sub_zero, hxp] at h2
  rw [hsplit]
  linarith

/-- Iterated conditional expectation `P[Z | m] =ᵐ[P] P[h(Xcurr, Xprev) | m]` for any sub-σ-algebra
`m ≤ comap (Xcurr, Xprev)` of an integrable task variable `Z`. -/
private lemma condExp_ae_eq_of_joint_lip {Ω H E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ}
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖)
    {m : MeasurableSpace Ω}
    (hm_joint : m ≤ MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance) :
    P[Z | m] =ᵐ[P] P[fun ω ↦ h (Xcurr ω) (Xprev ω) | m] := by
  have hmJoint : MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance ≤ m₀ :=
    (hXcurr.prodMk hXprev).comap_le
  have hm : m ≤ m₀ := hm_joint.trans hmJoint
  have hH_memLp := memLp_joint_lip (m₀ := m₀) hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
  have hH_int : Integrable (fun ω ↦ h (Xcurr ω) (Xprev ω)) P :=
    hH_memLp.integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hZ
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  calc ∫ ω in s, P[fun ω' ↦ h (Xcurr ω') (Xprev ω') | m] ω ∂P
      = ∫ ω in s, h (Xcurr ω) (Xprev ω) ∂P := setIntegral_condExp hm hH_int hs
    _ = ∫ ω in s, P[Z | MeasurableSpace.comap (fun ω' ↦ (Xcurr ω', Xprev ω'))
          inferInstance] ω ∂P :=
        setIntegral_congr_ae (hm s hs) (hh.mono fun _ hω _ ↦ hω)
    _ = ∫ ω in s, Z ω ∂P := setIntegral_condExp hmJoint hZ (hm_joint s hs)

private lemma memLp_condExp_of_joint_lip {Ω H E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [MeasurableSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ}
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖)
    {m : MeasurableSpace Ω}
    (hm_joint : m ≤ MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance) :
    MemLp P[Z | m] 2 P := by
  have hmJoint : MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance ≤ m₀ :=
    (hXcurr.prodMk hXprev).comap_le
  have hm : m ≤ m₀ := hm_joint.trans hmJoint
  have hH_memLp := memLp_joint_lip (m₀ := m₀) hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
  have hZ_ae : P[Z | m] =ᵐ[P] P[fun ω ↦ h (Xcurr ω) (Xprev ω) | m] :=
    condExp_ae_eq_of_joint_lip (m₀ := m₀) hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      hm_joint
  have hcond_memLp : MemLp P[fun ω ↦ h (Xcurr ω) (Xprev ω) | m] 2 P :=
    (Lp.memLp (condExpL2 E ℝ hm (hH_memLp.toLp _) : Lp E 2 P)).ae_eq
      (hH_memLp.condExpL2_ae_eq_condExp hm)
  exact hcond_memLp.ae_eq hZ_ae.symm

/-- Core variance-Lipschitz inequality relating the functional difference
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²]` to `2 (α² + β²) E[‖Xprev - Xcurr‖²]`. -/
private lemma integral_condExp_sub_sq_le_two_mul_integral_norm_sub_sq
    {Ω H E : Type*} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β)
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖) :
    ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
      2 * (α ^ 2 + β ^ 2) * ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P := by
  have hmCurr : MeasurableSpace.comap Xcurr inferInstance ≤ m₀ := hXcurr.comap_le
  have hmPrev : MeasurableSpace.comap Xprev inferInstance ≤ m₀ := hXprev.comap_le
  have hmCurr_joint := comap_fst_le_comap_pair Xcurr Xprev
  have hmPrev_joint := comap_snd_le_comap_pair Xcurr Xprev
  let H_rv : Ω → E := fun ω ↦ h (Xcurr ω) (Xprev ω)
  let gCurr : Ω → E := fun ω ↦ h (Xcurr ω) (Xcurr ω)
  let gPrev : Ω → E := fun ω ↦ h (Xprev ω) (Xprev ω)
  have hZcurr : P[Z | MeasurableSpace.comap Xcurr inferInstance] =ᵐ[P]
      P[H_rv | MeasurableSpace.comap Xcurr inferInstance] :=
    condExp_ae_eq_of_joint_lip (m₀ := m₀) hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      hmCurr_joint
  have hZprev : P[Z | MeasurableSpace.comap Xprev inferInstance] =ᵐ[P]
      P[H_rv | MeasurableSpace.comap Xprev inferInstance] :=
    condExp_ae_eq_of_joint_lip (m₀ := m₀) hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      hmPrev_joint
  have hdiag_lip :
      LipschitzWith ((⟨α, hα_nn⟩ : NNReal) + (⟨β, hβ_nn⟩ : NNReal)) (fun x : H ↦ h x x) := by
    refine LipschitzWith.of_dist_le_mul (α := H) (β := E) fun x y ↦ ?_
    simp only [dist_eq_norm]
    calc ‖h x x - h y y‖
        = ‖(h x x - h y x) + (h y x - h y y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖h x x - h y x‖ + ‖h y x - h y y‖ := norm_add_le _ _
      _ ≤ α * ‖x - y‖ + β * ‖x - y‖ := add_le_add (hα x y x) (hβ y x y)
      _ = (α + β) * ‖x - y‖ := by ring
  have hdiag_str : StronglyMeasurable (fun x : H ↦ h x x) :=
    hdiag_lip.continuous.stronglyMeasurable
  have hgCurr_str : StronglyMeasurable[MeasurableSpace.comap Xcurr inferInstance] gCurr :=
    hdiag_str.comp_measurable (comap_measurable Xcurr)
  have hgPrev_str : StronglyMeasurable[MeasurableSpace.comap Xprev inferInstance] gPrev :=
    hdiag_str.comp_measurable (comap_measurable Xprev)
  have hH_memLp : MemLp H_rv 2 P :=
    memLp_joint_lip hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
  have hpt_bound : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ‖h x y‖ ≤ ‖h 0 0‖ + α + β := by
    intro x y hx hy
    have hsplit : h x y = (h x y - h 0 y) + (h 0 y - h 0 0) + h 0 0 := by abel
    have htri1 := norm_add_le (h x y - h 0 y) (h 0 y - h 0 0)
    have htri2 := norm_add_le ((h x y - h 0 y) + (h 0 y - h 0 0)) (h 0 0)
    have h1 := hα x 0 y
    have h2 := hβ 0 y 0
    rw [sub_zero, hx] at h1
    rw [sub_zero, hy] at h2
    rw [hsplit]
    linarith
  have hgCurr_memLp : MemLp gCurr 2 P := by
    refine MemLp.of_bound (hgCurr_str.mono hmCurr).aestronglyMeasurable (‖h 0 0‖ + α + β) ?_
    filter_upwards [hXcurr_unit] with ω hxc
    exact hpt_bound (Xcurr ω) (Xcurr ω) hxc hxc
  have hgPrev_memLp : MemLp gPrev 2 P := by
    refine MemLp.of_bound (hgPrev_str.mono hmPrev).aestronglyMeasurable (‖h 0 0‖ + α + β) ?_
    filter_upwards [hXprev_unit] with ω hxp
    exact hpt_bound (Xprev ω) (Xprev ω) hxp hxp
  have hHcurr_memLp : MemLp P[H_rv | MeasurableSpace.comap Xcurr inferInstance] 2 P :=
    (Lp.memLp (condExpL2 E ℝ hmCurr (hH_memLp.toLp H_rv) : Lp E 2 P)).ae_eq
      (hH_memLp.condExpL2_ae_eq_condExp hmCurr)
  have hHprev_memLp : MemLp P[H_rv | MeasurableSpace.comap Xprev inferInstance] 2 P :=
    (Lp.memLp (condExpL2 E ℝ hmPrev (hH_memLp.toLp H_rv) : Lp E 2 P)).ae_eq
      (hH_memLp.condExpL2_ae_eq_condExp hmPrev)
  have hdiff_int : Integrable (fun ω ↦ ‖Xprev ω - Xcurr ω‖ ^ 2) P := by
    have hdiff_memLp : MemLp (fun ω ↦ Xprev ω - Xcurr ω) 2 P :=
      (memLp_two_of_ae_norm_eq_one hXprev.stronglyMeasurable.aestronglyMeasurable hXprev_unit).sub
        (memLp_two_of_ae_norm_eq_one hXcurr.stronglyMeasurable.aestronglyMeasurable hXcurr_unit)
    exact hdiff_memLp.integrable_norm_pow two_ne_zero
  have h_mmse_curr :
      ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω‖ ^ 2 ∂P ≤
        β ^ 2 * ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P := by
    have h1 := integral_norm_sub_condExp_sq_le hmCurr hH_memLp hgCurr_memLp
      hgCurr_str.aestronglyMeasurable
    have h2 : ∫ ω, ‖H_rv ω - gCurr ω‖ ^ 2 ∂P ≤ ∫ ω, β ^ 2 * ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P := by
      refine integral_mono ((hH_memLp.sub hgCurr_memLp).integrable_norm_pow two_ne_zero)
        (hdiff_int.const_mul (β ^ 2)) fun ω ↦ ?_
      have hlip : ‖H_rv ω - gCurr ω‖ ≤ β * ‖Xprev ω - Xcurr ω‖ := by
        simpa only [H_rv, gCurr, norm_sub_rev] using hβ (Xcurr ω) (Xprev ω) (Xcurr ω)
      calc ‖H_rv ω - gCurr ω‖ ^ 2
          ≤ (β * ‖Xprev ω - Xcurr ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = β ^ 2 * ‖Xprev ω - Xcurr ω‖ ^ 2 := by ring
    rw [integral_const_mul] at h2
    exact h1.trans h2
  have h_mmse_prev :
      ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
        α ^ 2 * ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P := by
    have h1 := integral_norm_sub_condExp_sq_le hmPrev hH_memLp hgPrev_memLp
      hgPrev_str.aestronglyMeasurable
    have h2 : ∫ ω, ‖H_rv ω - gPrev ω‖ ^ 2 ∂P ≤ ∫ ω, α ^ 2 * ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P := by
      refine integral_mono ((hH_memLp.sub hgPrev_memLp).integrable_norm_pow two_ne_zero)
        (hdiff_int.const_mul (α ^ 2)) fun ω ↦ ?_
      have hlip : ‖H_rv ω - gPrev ω‖ ≤ α * ‖Xprev ω - Xcurr ω‖ := by
        simpa only [H_rv, gPrev, norm_sub_rev] using hα (Xcurr ω) (Xprev ω) (Xprev ω)
      calc ‖H_rv ω - gPrev ω‖ ^ 2
          ≤ (α * ‖Xprev ω - Xcurr ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = α ^ 2 * ‖Xprev ω - Xcurr ω‖ ^ 2 := by ring
    rw [integral_const_mul] at h2
    exact h1.trans h2
  have h_ae_sq : (fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 := by
    filter_upwards [hZcurr, hZprev] with ω hc hp
    rw [hc, hp]
  have h_tri_int :
      ∫ ω, ‖P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P := by
    have h_intL : Integrable (fun ω ↦ ‖P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P :=
      (hHcurr_memLp.sub hHprev_memLp).integrable_norm_pow two_ne_zero
    have h_intR1 : Integrable (fun ω ↦
        ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω‖ ^ 2) P :=
      (hH_memLp.sub hHcurr_memLp).integrable_norm_pow two_ne_zero
    have h_intR2 : Integrable (fun ω ↦
        ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P :=
      (hH_memLp.sub hHprev_memLp).integrable_norm_pow two_ne_zero
    calc ∫ ω, ‖P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω -
            P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω‖ ^ 2 +
            2 * ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) ∂P := by
          refine integral_mono h_intL ((h_intR1.const_mul 2).add (h_intR2.const_mul 2)) fun ω ↦ ?_
          simpa only [norm_sub_rev (P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω)
            (H_rv ω)] using norm_sub_sq_le_two_mul_add_two_mul
              (P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω)
              (P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω) (H_rv ω)
      _ = 2 * ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω‖ ^ 2 ∂P +
            2 * ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P := by
          rw [integral_add (h_intR1.const_mul 2) (h_intR2.const_mul 2),
            integral_const_mul, integral_const_mul]
  calc ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
          P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P
      = ∫ ω, ‖P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω -
          P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P :=
        integral_congr_ae h_ae_sq
    _ ≤ 2 * ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xcurr inferInstance] ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖H_rv ω - P[H_rv | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P :=
        h_tri_int
    _ ≤ 2 * (β ^ 2 * ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P) +
          2 * (α ^ 2 * ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P) := by linarith
    _ = 2 * (α ^ 2 + β ^ 2) * ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P := by ring

/-- Non-strict geometric-to-functional redundancy bound (`≤`), valid even when `α = β = 0`:
for an integrable task variable `Z`, if `E[cosineDist Xprev Xcurr] < ε / 2` and
`h(x, y) = E[Z | Xcurr = x, Xprev = y]` is `α`-Lipschitz in `x` and `β`-Lipschitz in `y`, then
`E[‖E[Z | Xcurr] - E[Z | Xprev]‖²] ≤ 2 (α² + β²) ε`. -/
theorem functionalRedundant_le_of_geometricRedundant
    {Ω H E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β)
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖)
    {ε : ℝ} (hgeo : IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)) :
    ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ≤ 2 * (α ^ 2 + β ^ 2) * ε := by
  have h1 := integral_condExp_sub_sq_le_two_mul_integral_norm_sub_sq hZ hXprev hXcurr hXprev_unit
    hXcurr_unit hh hα_nn hβ_nn hα hβ
  have h2 : ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P < ε :=
    (integral_norm_sub_sq_lt_of_geometricRedundant
      hXprev.stronglyMeasurable.aestronglyMeasurable
      hXcurr.stronglyMeasurable.aestronglyMeasurable hXprev_unit hXcurr_unit hgeo).2
  have hnonneg : 0 ≤ 2 * (α ^ 2 + β ^ 2) := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_left h2.le hnonneg)

/-- Strict geometric-to-functional redundancy implication (`IsFunctionalRedundant`), requiring
an integrable task variable `Z` and `0 < α² + β²`. -/
theorem functionalRedundant_of_geometricRedundant
    {Ω H E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β)
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖)
    (hpos : 0 < α ^ 2 + β ^ 2)
    {ε : ℝ} (hgeo : IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)) :
    IsFunctionalRedundant Z Xprev Xcurr P (2 * (α ^ 2 + β ^ 2) * ε) := by
  rw [isFunctionalRedundant_iff]
  have hZcurr_memLp : MemLp P[Z | MeasurableSpace.comap Xcurr inferInstance] 2 P :=
    memLp_condExp_of_joint_lip hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      (comap_fst_le_comap_pair Xcurr Xprev)
  have hZprev_memLp : MemLp P[Z | MeasurableSpace.comap Xprev inferInstance] 2 P :=
    memLp_condExp_of_joint_lip hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      (comap_snd_le_comap_pair Xcurr Xprev)
  have hInt_diff : Integrable (fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2) P :=
    (hZcurr_memLp.sub hZprev_memLp).integrable_norm_pow two_ne_zero
  have h1 := integral_condExp_sub_sq_le_two_mul_integral_norm_sub_sq hZ hXprev hXcurr hXprev_unit
    hXcurr_unit hh hα_nn hβ_nn hα hβ
  have h2 : ∫ ω, ‖Xprev ω - Xcurr ω‖ ^ 2 ∂P < ε :=
    (integral_norm_sub_sq_lt_of_geometricRedundant
      hXprev.stronglyMeasurable.aestronglyMeasurable
      hXcurr.stronglyMeasurable.aestronglyMeasurable hXprev_unit hXcurr_unit hgeo).2
  exact ⟨hZ, hInt_diff, lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left h2 (by positivity))⟩

private lemma integral_empirical_sub_sq_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω}
    {gHatCurr gStarCurr gHatPrev gStarPrev : Ω → E}
    (hgHatCurr : MemLp gHatCurr 2 P) (hgStarCurr : MemLp gStarCurr 2 P)
    (hgHatPrev : MemLp gHatPrev 2 P) (hgStarPrev : MemLp gStarPrev 2 P) :
    ∫ ω, ‖gHatCurr ω - gHatPrev ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖gHatCurr ω - gStarCurr ω‖ ^ 2 ∂P) +
        3 * (∫ ω, ‖gHatPrev ω - gStarPrev ω‖ ^ 2 ∂P) +
        3 * (∫ ω, ‖gStarCurr ω - gStarPrev ω‖ ^ 2 ∂P) := by
  have hInt_hat : Integrable (fun ω ↦ ‖gHatCurr ω - gHatPrev ω‖ ^ 2) P :=
    (hgHatCurr.sub hgHatPrev).integrable_norm_pow two_ne_zero
  have hInt_curr : Integrable (fun ω ↦ ‖gHatCurr ω - gStarCurr ω‖ ^ 2) P :=
    (hgHatCurr.sub hgStarCurr).integrable_norm_pow two_ne_zero
  have hInt_prev : Integrable (fun ω ↦ ‖gHatPrev ω - gStarPrev ω‖ ^ 2) P :=
    (hgHatPrev.sub hgStarPrev).integrable_norm_pow two_ne_zero
  have hInt_star : Integrable (fun ω ↦ ‖gStarCurr ω - gStarPrev ω‖ ^ 2) P :=
    (hgStarCurr.sub hgStarPrev).integrable_norm_pow two_ne_zero
  calc ∫ ω, ‖gHatCurr ω - gHatPrev ω‖ ^ 2 ∂P
      ≤ ∫ ω, (3 * ‖gHatCurr ω - gStarCurr ω‖ ^ 2 +
          3 * ‖gHatPrev ω - gStarPrev ω‖ ^ 2 +
          3 * ‖gStarCurr ω - gStarPrev ω‖ ^ 2) ∂P := by
        refine integral_mono hInt_hat
          (((hInt_curr.const_mul 3).add (hInt_prev.const_mul 3)).add (hInt_star.const_mul 3))
          fun ω ↦ ?_
        have hsplit : gHatCurr ω - gHatPrev ω =
            (gHatCurr ω - gStarCurr ω) + (gStarPrev ω - gHatPrev ω) +
              (gStarCurr ω - gStarPrev ω) := by abel
        rw [hsplit]
        have h3 := norm_add_three_sq_le (gHatCurr ω - gStarCurr ω)
          (gStarPrev ω - gHatPrev ω) (gStarCurr ω - gStarPrev ω)
        rw [norm_sub_rev (gStarPrev ω) (gHatPrev ω)] at h3
        linarith
    _ = 3 * (∫ ω, ‖gHatCurr ω - gStarCurr ω‖ ^ 2 ∂P) +
          3 * (∫ ω, ‖gHatPrev ω - gStarPrev ω‖ ^ 2 ∂P) +
          3 * (∫ ω, ‖gStarCurr ω - gStarPrev ω‖ ^ 2 ∂P) := by
        have hInt12 : Integrable (fun ω ↦ 3 * ‖gHatCurr ω - gStarCurr ω‖ ^ 2 +
            3 * ‖gHatPrev ω - gStarPrev ω‖ ^ 2) P :=
          (hInt_curr.const_mul 3).add (hInt_prev.const_mul 3)
        rw [integral_add hInt12 (hInt_star.const_mul 3),
          integral_add (hInt_curr.const_mul 3) (hInt_prev.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- Non-strict empirical functional redundancy bound (`≤`): for an integrable task variable `Z`
and estimators `fHatCurr`, `fHatPrev` approximating optimal predictors `fStarCurr`, `fStarPrev`,
`E[‖fHatCurr(Xcurr) - fHatPrev(Xprev)‖²] ≤ 3 η_curr + 3 η_prev + 6 (α² + β²) ε`. -/
theorem empiricalFunctionalRedundant_le_of_geometricRedundant
    {Ω H E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β)
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖)
    {fHatCurr fStarCurr fHatPrev fStarPrev : H → E}
    (hfHatCurr : MemLp (fun ω ↦ fHatCurr (Xcurr ω)) 2 P)
    (hfHatPrev : MemLp (fun ω ↦ fHatPrev (Xprev ω)) 2 P)
    (hfStarCurr : (fun ω ↦ fStarCurr (Xcurr ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap Xcurr inferInstance])
    (hfStarPrev : (fun ω ↦ fStarPrev (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap Xprev inferInstance])
    {ε : ℝ} (hgeo : IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)) :
    ∫ ω, ‖fHatCurr (Xcurr ω) - fHatPrev (Xprev ω)‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 ∂P) +
        3 * (∫ ω, ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P) +
        6 * (α ^ 2 + β ^ 2) * ε := by
  have hfStarCurr_memLp : MemLp (fun ω ↦ fStarCurr (Xcurr ω)) 2 P :=
    (memLp_condExp_of_joint_lip hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      (comap_fst_le_comap_pair Xcurr Xprev)).ae_eq hfStarCurr.symm
  have hfStarPrev_memLp : MemLp (fun ω ↦ fStarPrev (Xprev ω)) 2 P :=
    (memLp_condExp_of_joint_lip hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      (comap_snd_le_comap_pair Xcurr Xprev)).ae_eq hfStarPrev.symm
  have h_tri := integral_empirical_sub_sq_le hfHatCurr hfStarCurr_memLp hfHatPrev hfStarPrev_memLp
  have h_star_ae : (fun ω ↦ ‖fStarCurr (Xcurr ω) - fStarPrev (Xprev ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 := by
    filter_upwards [hfStarCurr, hfStarPrev] with ω hc hp
    rw [hc, hp]
  have h_star_le := functionalRedundant_le_of_geometricRedundant hZ hXprev hXcurr hXprev_unit
    hXcurr_unit hh hα_nn hβ_nn hα hβ hgeo
  rw [← integral_congr_ae h_star_ae] at h_star_le
  linarith

/-- Strict empirical functional redundancy bound (`<`), requiring an integrable task variable `Z`
and at least one nonzero Lipschitz constant or nonzero estimator MSE:
`0 < η_curr + η_prev + α² + β²`. -/
theorem empiricalFunctionalRedundant_lt_of_geometricRedundant
    {Ω H E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → H} {Z : Ω → E}
    (hZ : Integrable Z P)
    (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (hXprev_unit : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) (hXcurr_unit : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1)
    {h : H → H → E}
    (hh : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance])
    {α β : ℝ} (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β)
    (hα : ∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖)
    (hβ : ∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖)
    {fHatCurr fStarCurr fHatPrev fStarPrev : H → E}
    (hfHatCurr : MemLp (fun ω ↦ fHatCurr (Xcurr ω)) 2 P)
    (hfHatPrev : MemLp (fun ω ↦ fHatPrev (Xprev ω)) 2 P)
    (hfStarCurr : (fun ω ↦ fStarCurr (Xcurr ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap Xcurr inferInstance])
    (hfStarPrev : (fun ω ↦ fStarPrev (Xprev ω)) =ᵐ[P]
      P[Z | MeasurableSpace.comap Xprev inferInstance])
    (hpos : 0 < (∫ ω, ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 ∂P) +
      (∫ ω, ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P) + α ^ 2 + β ^ 2)
    {ε : ℝ} (hgeo : IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)) :
    ∫ ω, ‖fHatCurr (Xcurr ω) - fHatPrev (Xprev ω)‖ ^ 2 ∂P <
      3 * (∫ ω, ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 ∂P) +
        3 * (∫ ω, ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P) +
        6 * (α ^ 2 + β ^ 2) * ε := by
  have hfStarCurr_memLp : MemLp (fun ω ↦ fStarCurr (Xcurr ω)) 2 P :=
    (memLp_condExp_of_joint_lip hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      (comap_fst_le_comap_pair Xcurr Xprev)).ae_eq hfStarCurr.symm
  have hfStarPrev_memLp : MemLp (fun ω ↦ fStarPrev (Xprev ω)) 2 P :=
    (memLp_condExp_of_joint_lip hZ hXprev hXcurr hXprev_unit hXcurr_unit hh hα hβ
      (comap_snd_le_comap_pair Xcurr Xprev)).ae_eq hfStarPrev.symm
  have h_star_ae : (fun ω ↦ ‖fStarCurr (Xcurr ω) - fStarPrev (Xprev ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 := by
    filter_upwards [hfStarCurr, hfStarPrev] with ω hc hp
    rw [hc, hp]
  by_cases hαβ : 0 < α ^ 2 + β ^ 2
  · have h_tri := integral_empirical_sub_sq_le hfHatCurr hfStarCurr_memLp hfHatPrev hfStarPrev_memLp
    have h_star := functionalRedundant_of_geometricRedundant hZ hXprev hXcurr hXprev_unit
      hXcurr_unit hh hα_nn hβ_nn hα hβ hαβ hgeo
    rw [isFunctionalRedundant_iff] at h_star
    have h_star_lt := h_star.2.2
    rw [← integral_congr_ae h_star_ae] at h_star_lt
    linarith
  · have hαβ_eq : α ^ 2 + β ^ 2 = 0 :=
      le_antisymm (not_lt.mp hαβ) (add_nonneg (sq_nonneg α) (sq_nonneg β))
    have h_star_le := functionalRedundant_le_of_geometricRedundant hZ hXprev hXcurr hXprev_unit
      hXcurr_unit hh hα_nn hβ_nn hα hβ hgeo
    rw [← integral_congr_ae h_star_ae, hαβ_eq, mul_zero, zero_mul] at h_star_le
    have h_star_zero : ∫ ω, ‖fStarCurr (Xcurr ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P = 0 :=
      le_antisymm h_star_le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hInt_star : Integrable (fun ω ↦ ‖fStarCurr (Xcurr ω) - fStarPrev (Xprev ω)‖ ^ 2) P :=
      (hfStarCurr_memLp.sub hfStarPrev_memLp).integrable_norm_pow two_ne_zero
    have h_star_ae0 : ∀ᵐ ω ∂P, fStarCurr (Xcurr ω) = fStarPrev (Xprev ω) := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hInt_star).1 h_star_zero
      filter_upwards [h0] with ω hω
      rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hω
      exact hω
    have h_hat_ae : (fun ω ↦ ‖fHatCurr (Xcurr ω) - fHatPrev (Xprev ω)‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖(fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)) -
          (fHatPrev (Xprev ω) - fStarPrev (Xprev ω))‖ ^ 2 := by
      filter_upwards [h_star_ae0] with ω hω
      rw [hω, sub_sub_sub_cancel_right]
    have hInt_curr : Integrable (fun ω ↦ ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2) P :=
      (hfHatCurr.sub hfStarCurr_memLp).integrable_norm_pow two_ne_zero
    have hInt_prev : Integrable (fun ω ↦ ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2) P :=
      (hfHatPrev.sub hfStarPrev_memLp).integrable_norm_pow two_ne_zero
    have h_int_diff : Integrable (fun ω ↦ ‖(fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)) -
        (fHatPrev (Xprev ω) - fStarPrev (Xprev ω))‖ ^ 2) P :=
      ((hfHatCurr.sub hfStarCurr_memLp).sub (hfHatPrev.sub hfStarPrev_memLp)).integrable_norm_pow
        two_ne_zero
    have h_two_int : ∫ ω, ‖fHatCurr (Xcurr ω) - fHatPrev (Xprev ω)‖ ^ 2 ∂P ≤
        2 * (∫ ω, ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P) := by
      calc ∫ ω, ‖fHatCurr (Xcurr ω) - fHatPrev (Xprev ω)‖ ^ 2 ∂P
          = ∫ ω, ‖(fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)) -
              (fHatPrev (Xprev ω) - fStarPrev (Xprev ω))‖ ^ 2 ∂P := integral_congr_ae h_hat_ae
        _ ≤ ∫ ω, (2 * ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 +
              2 * ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2) ∂P := by
            refine integral_mono h_int_diff
              ((hInt_curr.const_mul 2).add (hInt_prev.const_mul 2)) fun ω ↦ ?_
            simpa only [sub_zero, zero_sub, norm_neg] using norm_sub_sq_le_two_mul_add_two_mul
              (fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω))
              (fHatPrev (Xprev ω) - fStarPrev (Xprev ω)) 0
        _ = 2 * (∫ ω, ‖fHatCurr (Xcurr ω) - fStarCurr (Xcurr ω)‖ ^ 2 ∂P) +
              2 * (∫ ω, ‖fHatPrev (Xprev ω) - fStarPrev (Xprev ω)‖ ^ 2 ∂P) := by
            rw [integral_add (hInt_curr.const_mul 2) (hInt_prev.const_mul 2),
              integral_const_mul, integral_const_mul]
    rw [hαβ_eq, mul_zero, zero_mul, add_zero]
    linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`functionalRedundant_of_geometricRedundant`: two independent uniform
random vectors `Xprev, Xcurr` taking orthogonal unit-norm values `{e₀, e₁} ⊂ S¹` satisfy
`0 < ∫ cosineDist (Xprev ω) (Xcurr ω) ∂P`, `IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2)`
for `ε = 2`, Lipschitz joint conditional expectation with `α = 1, β = 0` (`0 < α² + β²`), strictly
positive functional discrepancy `0 < ∫ ‖P[Z | Xcurr] - P[Z | Xprev]‖² ∂P`, and
`IsFunctionalRedundant Z Xprev Xcurr P (2 * (α ^ 2 + β ^ 2) * ε)`. -/
theorem functionalRedundant_of_geometricRedundant_nonvacuous_witness :
    ∃ (P : Measure (Bool × Bool))
      (Xprev Xcurr Z : Bool × Bool → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α β ε : ℝ),
      IsProbabilityMeasure P ∧ Integrable Z P ∧ Measurable Xprev ∧ Measurable Xcurr ∧
      (∀ᵐ ω ∂P, ‖Xprev ω‖ = 1) ∧ (∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1) ∧
      ((fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
        P[Z | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance]) ∧
      0 ≤ α ∧ 0 ≤ β ∧ 0 < α ^ 2 + β ^ 2 ∧
      (∀ x₁ x₂ y, ‖h x₁ y - h x₂ y‖ ≤ α * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖h x y₁ - h x y₂‖ ≤ β * ‖y₁ - y₂‖) ∧
      0 < ∫ ω, cosineDist (Xprev ω) (Xcurr ω) ∂P ∧
      IsGeometricRedundant cosineDist Xprev Xcurr P (ε / 2) ∧
      0 < ∫ ω, ‖P[Z | MeasurableSpace.comap Xcurr inferInstance] ω -
        P[Z | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P ∧
      IsFunctionalRedundant Z Xprev Xcurr P (2 * (α ^ 2 + β ^ 2) * ε) := by
  classical
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 1
  let e₁ : E₂ := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [e₁]
  have hcos01 : cosineDist e₀ e₁ = 1 := by
    rw [cosineDist_of_norm_one he₀ he₁, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have hcos00 : cosineDist e₀ e₀ = 0 := by
    rw [cosineDist_of_norm_one he₀ he₀, real_inner_self_eq_norm_sq, he₀]; norm_num
  have hcos11 : cosineDist e₁ e₁ = 0 := by
    rw [cosineDist_of_norm_one he₁ he₁, real_inner_self_eq_norm_sq, he₁]; norm_num
  let P : Measure (Bool × Bool) :=
    InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure
  have hP_real : ∀ a b : Bool, P.real {(a, b)} = 4⁻¹ := fun a b ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      InformationTheory.uniformBoolMeasure_singleton,
      InformationTheory.uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  let Xprev : Bool × Bool → E₂ := fun ω ↦ if ω.1 then e₀ else e₁
  let Xcurr : Bool × Bool → E₂ := fun ω ↦ if ω.2 then e₀ else e₁
  let h : E₂ → E₂ → E₂ := fun x _ ↦ x
  have hXp_m : Measurable Xprev := measurable_of_finite Xprev
  have hXc_m : Measurable Xcurr := measurable_of_finite Xcurr
  have hXp_u : ∀ᵐ ω ∂P, ‖Xprev ω‖ = 1 := Filter.Eventually.of_forall fun ω ↦ by
    dsimp [Xprev]; split_ifs <;> assumption
  have hXc_u : ∀ᵐ ω ∂P, ‖Xcurr ω‖ = 1 := Filter.Eventually.of_forall fun ω ↦ by
    dsimp [Xcurr]; split_ifs <;> assumption
  have hZ_int : Integrable Xcurr P := Integrable.of_finite
  have hh_ce : (fun ω ↦ h (Xcurr ω) (Xprev ω)) =ᵐ[P]
      P[Xcurr | MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance] := by
    have hm_pair : MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance ≤
        (inferInstance : MeasurableSpace (Bool × Bool)) := (hXc_m.prodMk hXp_m).comap_le
    have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Xcurr ω, Xprev ω)) inferInstance]
        Xcurr := measurable_fst.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm_pair hsm hZ_int).symm
  have hcos_int_eq : ∫ ω, cosineDist (Xprev ω) (Xcurr ω) ∂P = 2⁻¹ := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp [hP_real, Xprev, Xcurr, hcos00, hcos11, hcos01, cosineDist_symm e₁ e₀]
    norm_num
  have hgeo : IsGeometricRedundant cosineDist Xprev Xcurr P ((2 : ℝ) / 2) :=
    (isGeometricRedundant_iff cosineDist Xprev Xcurr P ((2 : ℝ) / 2)).2
      ⟨Integrable.of_finite, by rw [hcos_int_eq]; norm_num⟩
  have hpos_func : 0 < ∫ ω, ‖P[Xcurr | MeasurableSpace.comap Xcurr inferInstance] ω -
      P[Xcurr | MeasurableSpace.comap Xprev inferInstance] ω‖ ^ 2 ∂P := by
    have hce_c : P[Xcurr | MeasurableSpace.comap Xcurr inferInstance] = Xcurr :=
      condExp_of_stronglyMeasurable hXc_m.comap_le
        (measurable_id.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)) hZ_int
    let U := P[Xcurr | MeasurableSpace.comap Xprev inferInstance]
    have hU_eq : U (true, true) = U (true, false) := by
      have hmeas : Measurable[MeasurableSpace.comap Xprev inferInstance] U :=
        stronglyMeasurable_condExp.measurable
      have hmem : (true, true) ∈ U ⁻¹' {U (true, true)} := rfl
      rcases hmeas (measurableSet_singleton (U (true, true))) with ⟨t, _, ht⟩
      rw [← ht] at hmem
      have hmem2 : (true, false) ∈ Xprev ⁻¹' t := by simpa [Xprev] using hmem
      rw [ht] at hmem2
      exact hmem2.symm
    have hne : Xcurr (true, true) - U (true, true) ≠ 0 ∨
        Xcurr (true, false) - U (true, false) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h1 : e₀ = e₁ := by
        calc e₀ = Xcurr (true, true) := rfl
          _ = U (true, true) := sub_eq_zero.mp hboth.1
          _ = U (true, false) := hU_eq
          _ = Xcurr (true, false) := (sub_eq_zero.mp hboth.2).symm
          _ = e₁ := rfl
      have hc := congrArg (fun v : E₂ ↦ v 0) h1
      simp [e₀, e₁] at hc
    rw [hce_c, integral_fintype Integrable.of_finite]
    rcases hne with htt | htf
    · refine (mul_pos (a := P.real {(true, true)}) (by rw [hP_real]; norm_num)
        (pow_pos (norm_pos_iff.2 htt) 2)).trans_le ?_
      simpa only [smul_eq_mul] using Finset.single_le_sum
        (f := fun ω ↦ P.real {ω} * ‖Xcurr ω - U ω‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ (true, true))
    · refine (mul_pos (a := P.real {(true, false)}) (by rw [hP_real]; norm_num)
        (pow_pos (norm_pos_iff.2 htf) 2)).trans_le ?_
      simpa only [smul_eq_mul] using Finset.single_le_sum
        (f := fun ω ↦ P.real {ω} * ‖Xcurr ω - U ω‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ (true, false))
  exact ⟨P, Xprev, Xcurr, Xcurr, h, 1, 0, 2, inferInstance, hZ_int, hXp_m, hXc_m, hXp_u, hXc_u,
    hh_ce, by norm_num, by norm_num, by norm_num, fun x₁ x₂ _ ↦ by simp [h],
    fun _ y₁ y₂ ↦ by simp [h], by rw [hcos_int_eq]; norm_num, hgeo, hpos_func,
    functionalRedundant_of_geometricRedundant hZ_int hXp_m hXc_m hXp_u hXc_u hh_ce
      (by norm_num) (by norm_num) (fun x₁ x₂ _ ↦ by simp [h]) (fun _ y₁ y₂ ↦ by simp [h])
      (by norm_num) hgeo⟩

end FunctionalRedundancyBounds

end Papers.arxiv_2509_25584
