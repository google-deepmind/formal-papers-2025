module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16759.Defs

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Generalized Conditional Expectation Calculus

This module develops the calculus of generalized conditional expectations (`nonnegCondExp` and
`erealCondExp`) and the `eRatio` likelihood-ratio expectation bound used across `arXiv:2512.16759`.

## Main declarations

- **Nonnegative conditional expectation**: `measurable_nonnegCondExpStep`,
  `measurable_nonnegCondExp`, `setLIntegral_nonnegCondExp`, `lintegral_nonnegCondExp`,
  `nonnegCondExp_ae_eq_of_lintegral_eq`, `nonnegCondExp_mono`, `nonnegCondExp_congr_ae`,
  `nonnegCondExp_add`, `nonnegCondExp_const_mul`, `nonnegCondExp_mul_of_measurable`,
  `nonnegCondExp_iSup`, `nonnegCondExp_nonnegCondExp`, `nonnegCondExp_eq_of_measurable`,
  `nonnegCondExp_const`, `nonnegCondExp_ofReal_eq`, `nonnegCondExp_bot`,
  `ae_tendsto_nonnegCondExp_of_monotone`, `ae_tendsto_nonnegCondExp_of_antitone`,
  `ae_tendsto_nonnegCondExp_of_dominated`.
- **Extended-real conditional expectation**: `measurable_erealCondExp`, `erealCondExp_congr_ae`,
  `erealCondExp_mono_ae`, `erealCondExp_eq_condExp`, `hasWellDefinedExpectation_erealCondExp`,
  `erealExpectation_erealCondExp`, `hasWellDefinedExpectation_congr_ae`,
  `hasWellDefinedExpectation_const`, `erealExpectation_congr_ae`, `erealExpectation_mono_ae`,
  `erealExpectation_mono_ae_of_hasWellDefinedExpectation`, `erealExpectation_const`,
  `ae_tendsto_erealCondExp_of_monotone`, `ae_tendsto_erealCondExp_of_antitone`,
  `ae_tendsto_erealCondExp_of_dominated`.
- **Sub-σ-field density and `eRatio` helpers**: `lintegral_mul_eq_of_setLIntegral_eq`,
  `lintegral_eRatio_le_one_of_ae_nonnegCondExp`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):
Section 2 (`main.tex:80-97, 161-165`), Appendix A.4 (`main.tex:304-319`), and
Appendix C (`main.tex:444-531`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Calculus of `nonnegCondExp` and `erealCondExp` -/

section NonnegCondExpCalculus

lemma nonnegCondExpStep_mono {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (ω : Ω) :
    Monotone (fun n ↦ nonnegCondExpStep m P X n ω) := fun _ _ hab ↦ by
  simp_rw [nonnegCondExpStep_def]
  exact iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans hab) le_rfl

lemma measurable_nonnegCondExpTrunc {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (n : ℕ) :
    Measurable[m] (nonnegCondExpTrunc m P X n) := by
  rw [show nonnegCondExpTrunc m P X n =
      fun ω ↦ ENNReal.ofReal ((P[fun ω' ↦ (min (X ω') (n : ℝ≥0∞)).toReal | m]) ω) from
    funext (nonnegCondExpTrunc_def m P X n)]
  exact ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable

lemma measurable_nonnegCondExpStep {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (n : ℕ) :
    Measurable[m] (nonnegCondExpStep m P X n) := by
  have h : nonnegCondExpStep m P X n =
      fun ω ↦ ⨆ k : {k : ℕ // k ≤ n}, nonnegCondExpTrunc m P X k.1 ω := by
    ext ω; rw [nonnegCondExpStep_def]; exact iSup_subtype'
  rw [h]; exact Measurable.iSup fun k ↦ measurable_nonnegCondExpTrunc m P X k.1

lemma measurable_nonnegCondExp {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) :
    Measurable[m] (nonnegCondExp m P X) := by
  rw [funext (nonnegCondExp_def m P X)]
  exact Measurable.iSup fun n ↦ measurable_nonnegCondExpStep m P X n

private lemma integrable_min_nat_toReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X)
    (n : ℕ) : Integrable (fun ω ↦ (min (X ω) (n : ℝ≥0∞)).toReal) P := by
  refine (integrable_const (n : ℝ)).mono'
    ((hX.min measurable_const).ennreal_toReal.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)).trans_eq
    (ENNReal.toReal_natCast n)

private lemma nonnegCondExpTrunc_ae_mono {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) {k n : ℕ} (hkn : k ≤ n) :
    nonnegCondExpTrunc m P X k ≤ᵐ[P] nonnegCondExpTrunc m P X n := by
  have hle : (fun ω ↦ (min (X ω) (k : ℝ≥0∞)).toReal) ≤ᵐ[P]
      fun ω ↦ (min (X ω) (n : ℝ≥0∞)).toReal := .of_forall fun ω ↦
    ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
      (min_le_min_left (X ω) (Nat.cast_le.mpr hkn))
  filter_upwards [condExp_mono (m := m) (integrable_min_nat_toReal P hX k)
    (integrable_min_nat_toReal P hX n) hle] with ω hω
  rw [nonnegCondExpTrunc_def, nonnegCondExpTrunc_def]; exact ENNReal.ofReal_le_ofReal hω

private lemma nonnegCondExpStep_ae_eq_trunc {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) (n : ℕ) :
    nonnegCondExpStep m P X n =ᵐ[P] nonnegCondExpTrunc m P X n := by
  have h_all := (ae_ball_iff (Set.to_countable {k : ℕ | k ≤ n})).mpr
    fun k hk ↦ nonnegCondExpTrunc_ae_mono m P hX hk
  filter_upwards [h_all] with ω hω
  rw [nonnegCondExpStep_def]; exact le_antisymm (iSup₂_le hω) (le_iSup₂_of_le n le_rfl le_rfl)

private lemma setLIntegral_nonnegCondExpTrunc {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, nonnegCondExpTrunc m P X n ω ∂P = ∫⁻ ω in s, min (X ω) (n : ℝ≥0∞) ∂P := by
  have hint := integrable_min_nat_toReal P hX n
  have hnn : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ (min (X ω) (n : ℝ≥0∞)).toReal :=
    .of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P.restrict s] P[fun ω ↦ (min (X ω) (n : ℝ≥0∞)).toReal | m] :=
    ae_restrict_of_ae (condExp_nonneg hnn)
  calc
    ∫⁻ ω in s, nonnegCondExpTrunc m P X n ω ∂P
      = ENNReal.ofReal (∫ ω in s, (P[fun ω' ↦ (min (X ω') (n : ℝ≥0∞)).toReal | m]) ω ∂P) := by
          simp_rw [nonnegCondExpTrunc_def]
          exact (ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn hce_nn).symm
    _ = ENNReal.ofReal (∫ ω in s, (min (X ω) (n : ℝ≥0∞)).toReal ∂P) := by
          rw [setIntegral_condExp hm hint hs]
    _ = ∫⁻ ω in s, min (X ω) (n : ℝ≥0∞) ∂P := by
          rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hnn)]
          refine setLIntegral_congr_fun (hm s hs) fun ω _ ↦ ENNReal.ofReal_toReal ?_
          exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)

theorem setLIntegral_nonnegCondExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, nonnegCondExp m P X ω ∂P = ∫⁻ ω in s, X ω ∂P := by
  have hstep : ∀ n, Measurable[mΩ] (nonnegCondExpStep m P X n) := fun n ↦
    (measurable_nonnegCondExpStep m P X n).mono hm le_rfl
  calc
    ∫⁻ ω in s, nonnegCondExp m P X ω ∂P
      = ⨆ n : ℕ, ∫⁻ ω in s, nonnegCondExpStep m P X n ω ∂P := by
          simp_rw [nonnegCondExp_def]
          exact lintegral_iSup hstep fun a b hab ω ↦ nonnegCondExpStep_mono m P X ω hab
    _ = ⨆ n : ℕ, ∫⁻ ω in s, min (X ω) (n : ℝ≥0∞) ∂P := by
          congr 1 with n
          rw [setLIntegral_congr_fun_ae (hm s hs)
              ((nonnegCondExpStep_ae_eq_trunc m P hX n).mono fun _ h _ ↦ h),
            setLIntegral_nonnegCondExpTrunc hm hX n hs]
    _ = ∫⁻ ω in s, X ω ∂P := by
          rw [← lintegral_iSup (fun n ↦ hX.min measurable_const)
            (fun a b hab ω ↦ min_le_min_left (X ω) (Nat.cast_le.mpr hab))]
          congr 1 with ω; refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
          by_cases htop : X ω = ⊤
          · simp [htop, ENNReal.iSup_natCast]
          · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
            exact le_iSup_of_le n (le_min le_rfl hn.le)

theorem lintegral_nonnegCondExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) :
    ∫⁻ ω, nonnegCondExp m P X ω ∂P = ∫⁻ ω, X ω ∂P := by
  simpa using setLIntegral_nonnegCondExp hm hX MeasurableSet.univ

theorem nonnegCondExp_ae_eq_of_lintegral_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {g₁ g₂ : Ω → ℝ≥0∞} (hg₁ : Measurable[m] g₁) (hg₂ : Measurable[m] g₂)
    (heq : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, g₁ ω ∂P = ∫⁻ ω in s, g₂ ω ∂P) :
    g₁ =ᵐ[P] g₂ := by
  refine ae_eq_of_ae_eq_trim (hm := hm)
    (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P.trim hm) hg₁ hg₂ fun s hs _ ↦ ?_)
  rw [setLIntegral_trim hm hg₁ hs, setLIntegral_trim hm hg₂ hs]; exact heq s hs

private lemma nonnegCondExp_ae_le_of_lintegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {g₁ g₂ : Ω → ℝ≥0∞} (hg₁ : Measurable[m] g₁) (hg₂ : Measurable[m] g₂)
    (hle : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, g₁ ω ∂P ≤ ∫⁻ ω in s, g₂ ω ∂P) :
    g₁ ≤ᵐ[P] g₂ := by
  refine ae_le_of_ae_le_trim (hm := hm)
    (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim hm) hg₁ fun s hs _ ↦ ?_)
  rw [setLIntegral_trim hm hg₁ hs, setLIntegral_trim hm hg₂ hs]; exact hle s hs

theorem nonnegCondExp_mono {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (hXY : X ≤ᵐ[P] Y) :
    nonnegCondExp m P X ≤ᵐ[P] nonnegCondExp m P Y := by
  refine nonnegCondExp_ae_le_of_lintegral_le hm (measurable_nonnegCondExp m P X)
    (measurable_nonnegCondExp m P Y) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm hX hs, setLIntegral_nonnegCondExp hm hY hs]
  exact setLIntegral_mono_ae' (hm s hs) (hXY.mono fun _ h _ ↦ h)

theorem nonnegCondExp_congr_ae {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (hXY : X =ᵐ[P] Y) :
    nonnegCondExp m P X =ᵐ[P] nonnegCondExp m P Y :=
  (nonnegCondExp_mono hm hX hY hXY.le).antisymm (nonnegCondExp_mono hm hY hX hXY.symm.le)

theorem nonnegCondExp_add {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) :
    nonnegCondExp m P (fun ω ↦ X ω + Y ω) =ᵐ[P]
      fun ω ↦ nonnegCondExp m P X ω + nonnegCondExp m P Y ω := by
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_nonnegCondExp m P _)
    ((measurable_nonnegCondExp m P X).add (measurable_nonnegCondExp m P Y)) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm (X := fun ω ↦ X ω + Y ω) (hX.add hY) hs,
    lintegral_add_left hX, lintegral_add_left ((measurable_nonnegCondExp m P X).mono hm le_rfl),
    setLIntegral_nonnegCondExp hm hX hs, setLIntegral_nonnegCondExp hm hY hs]

theorem nonnegCondExp_mul_of_measurable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {h X : Ω → ℝ≥0∞}
    (hh : Measurable[m] h) (hX : Measurable[mΩ] X) :
    nonnegCondExp m P (fun ω ↦ h ω * X ω) =ᵐ[P] fun ω ↦ h ω * nonnegCondExp m P X ω := by
  have hce := (measurable_nonnegCondExp m P X).mono hm le_rfl
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_nonnegCondExp m P _)
    (hh.mul (measurable_nonnegCondExp m P X)) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm (X := fun ω ↦ h ω * X ω) ((hh.mono hm le_rfl).mul hX) hs]
  refine @Measurable.ennreal_induction Ω m
    (fun g ↦ ∫⁻ ω in s, g ω * X ω ∂P = ∫⁻ ω in s, g ω * nonnegCondExp m P X ω ∂P)
    ?_ ?_ ?_ h hh
  · intro c s' hs'
    have hmul : ∀ (Z : Ω → ℝ≥0∞) (ω : Ω),
        s'.indicator (fun _ ↦ c) ω * Z ω = s'.indicator (fun ω ↦ c * Z ω) ω := fun Z ω ↦ by
      by_cases hω : ω ∈ s' <;> simp [hω]
    simp_rw [hmul]
    rw [setLIntegral_indicator (hm s' hs'), setLIntegral_indicator (hm s' hs'),
      lintegral_const_mul _ hX, lintegral_const_mul _ hce,
      setLIntegral_nonnegCondExp hm hX (hs'.inter hs)]
  · intro f g _ hf _ ihf ihg
    have hfX : Measurable[mΩ] (fun ω ↦ f ω * X ω) := (hf.mono hm le_rfl).mul hX
    have hfC : Measurable[mΩ] (fun ω ↦ f ω * nonnegCondExp m P X ω) := (hf.mono hm le_rfl).mul hce
    simp_rw [Pi.add_apply, add_mul]
    rw [lintegral_add_left hfX, lintegral_add_left hfC, ihf, ihg]
  · intro f hf hmono ih
    have hfX : ∀ n, Measurable[mΩ] (fun ω ↦ f n ω * X ω) := fun n ↦ ((hf n).mono hm le_rfl).mul hX
    have hfC : ∀ n, Measurable[mΩ] (fun ω ↦ f n ω * nonnegCondExp m P X ω) := fun n ↦
      ((hf n).mono hm le_rfl).mul hce
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup hfX (fun a b hab ω ↦ mul_le_mul_left (hmono hab ω) _),
      lintegral_iSup hfC (fun a b hab ω ↦ mul_le_mul_left (hmono hab ω) _)]
    simp_rw [ih]

theorem nonnegCondExp_const_mul {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] (c : ℝ≥0∞) {X : Ω → ℝ≥0∞}
    (hX : Measurable[mΩ] X) :
    nonnegCondExp m P (fun ω ↦ c * X ω) =ᵐ[P] fun ω ↦ c * nonnegCondExp m P X ω :=
  nonnegCondExp_mul_of_measurable hm measurable_const hX

theorem nonnegCondExp_iSup {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable[mΩ] (X n)) (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ X n ω) :
    nonnegCondExp m P (fun ω ↦ ⨆ n, X n ω) =ᵐ[P] fun ω ↦ ⨆ n, nonnegCondExp m P (X n) ω := by
  have hce_mono : ∀ n, nonnegCondExp m P (X n) ≤ᵐ[P] nonnegCondExp m P (X (n + 1)) := fun n ↦
    nonnegCondExp_mono hm (hX n) (hX (n + 1)) (hmono.mono fun _ hw ↦ hw (Nat.le_succ n))
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_nonnegCondExp m P _)
    (Measurable.iSup fun n ↦ measurable_nonnegCondExp m P (X n)) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm (Measurable.iSup hX) hs,
    lintegral_iSup' (fun n ↦ (hX n).aemeasurable) (ae_restrict_of_ae hmono),
    lintegral_iSup_ae (fun n ↦ (measurable_nonnegCondExp m P (X n)).mono hm le_rfl)
      fun n ↦ ae_restrict_of_ae (hce_mono n)]
  congr 1 with n; exact (setLIntegral_nonnegCondExp hm (hX n) hs).symm

theorem nonnegCondExp_nonnegCondExp {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) :
    nonnegCondExp m₁ P (nonnegCondExp m₂ P X) =ᵐ[P] nonnegCondExp m₁ P X := by
  have hm₁ : m₁ ≤ mΩ := hm₁₂.trans hm₂
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm₁ (measurable_nonnegCondExp m₁ P _)
    (measurable_nonnegCondExp m₁ P X) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm₁ ((measurable_nonnegCondExp m₂ P X).mono hm₂ le_rfl) hs,
    setLIntegral_nonnegCondExp hm₂ hX (hm₁₂ s hs), setLIntegral_nonnegCondExp hm₁ hX hs]

theorem nonnegCondExp_eq_of_measurable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable[m] X) :
    nonnegCondExp m P X =ᵐ[P] X :=
  nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_nonnegCondExp m P X) hX
    fun _ hs ↦ setLIntegral_nonnegCondExp hm (hX.mono hm le_rfl) hs

theorem nonnegCondExp_const {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] (c : ℝ≥0∞) :
    nonnegCondExp m P (fun _ ↦ c) =ᵐ[P] fun _ ↦ c :=
  nonnegCondExp_eq_of_measurable hm measurable_const

theorem nonnegCondExp_ofReal_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX_meas : Measurable[mΩ] X) (hX_int : Integrable X P) (hX_nn : 0 ≤ᵐ[P] X) :
    nonnegCondExp m P (fun ω ↦ ENNReal.ofReal (X ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((P[X | m]) ω) := by
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_nonnegCondExp m P _)
    (ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm (X := fun ω ↦ ENNReal.ofReal (X ω))
      (ENNReal.measurable_ofReal.comp hX_meas) hs,
    ← ofReal_integral_eq_lintegral_ofReal hX_int.integrableOn (ae_restrict_of_ae hX_nn),
    ← setIntegral_condExp hm hX_int hs,
    ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg hX_nn))]

theorem nonnegCondExp_bot {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) :
    nonnegCondExp ⊥ P X =ᵐ[P] fun _ ↦ ∫⁻ ω, X ω ∂P := by
  refine nonnegCondExp_ae_eq_of_lintegral_eq bot_le (measurable_nonnegCondExp ⊥ P X)
    measurable_const fun s hs ↦ ?_
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;>
    simp [lintegral_nonnegCondExp bot_le hX]

theorem ae_tendsto_nonnegCondExp_of_monotone {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    {X_lim : Ω → ℝ≥0∞} (hX : ∀ n, Measurable[mΩ] (X n)) (hlim : Measurable[mΩ] X_lim)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ X n ω)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ nonnegCondExp m P (X n) ω) atTop
      (𝓝 (nonnegCondExp m P X_lim ω)) := by
  have hsup_ae : (fun ω ↦ ⨆ n, X n ω) =ᵐ[P] X_lim := (hmono.and htend).mono fun _ ⟨hm, ht⟩ ↦
    tendsto_nhds_unique (tendsto_atTop_iSup hm) ht
  have hce_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ nonnegCondExp m P (X n) ω :=
    (ae_all_iff.mpr fun n ↦ nonnegCondExp_mono hm (hX n) (hX (n + 1))
      (hmono.mono fun _ hw ↦ hw (Nat.le_succ n))).mono fun _ hω ↦ monotone_nat_of_le_succ hω
  have hce_sup := (nonnegCondExp_iSup hm hX hmono).symm.trans
    (nonnegCondExp_congr_ae hm (Measurable.iSup hX) hlim hsup_ae)
  filter_upwards [hce_mono, hce_sup] with ω hm_ω hsup_ω
  rw [← hsup_ω]; exact tendsto_atTop_iSup hm_ω

theorem ae_tendsto_nonnegCondExp_of_antitone {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    {X_lim : Ω → ℝ≥0∞} (hX : ∀ n, Measurable[mΩ] (X n)) (hlim : Measurable[mΩ] X_lim)
    (hanti : ∀ᵐ ω ∂P, Antitone fun n ↦ X n ω) (h0 : ∫⁻ ω, X 0 ω ∂P ≠ ⊤)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ nonnegCondExp m P (X n) ω) atTop
      (𝓝 (nonnegCondExp m P X_lim ω)) := by
  have hce_anti : ∀ n, nonnegCondExp m P (X (n + 1)) ≤ᵐ[P] nonnegCondExp m P (X n) := fun n ↦
    nonnegCondExp_mono hm (hX (n + 1)) (hX n) (hanti.mono fun _ hw ↦ hw (Nat.le_succ n))
  have hinf_X : (fun ω ↦ ⨅ n, X n ω) =ᵐ[P] X_lim := (hanti.and htend).mono fun _ ⟨ha, ht⟩ ↦
    tendsto_nhds_unique (tendsto_atTop_iInf ha) ht
  have hce_inf : (fun ω ↦ ⨅ n, nonnegCondExp m P (X n) ω) =ᵐ[P] nonnegCondExp m P X_lim := by
    refine nonnegCondExp_ae_eq_of_lintegral_eq hm
      (Measurable.iInf fun n ↦ measurable_nonnegCondExp m P (X n))
      (measurable_nonnegCondExp m P X_lim) fun s hs ↦ ?_
    have hX0_s : ∫⁻ ω in s, X 0 ω ∂P ≠ ⊤ := ne_top_of_le_ne_top h0 (setLIntegral_le_lintegral _ _)
    have hC0 : ∫⁻ ω in s, nonnegCondExp m P (X 0) ω ∂P ≠ ⊤ := by
      rwa [setLIntegral_nonnegCondExp hm (hX 0) hs]
    rw [lintegral_iInf_ae (fun n ↦ (measurable_nonnegCondExp m P (X n)).mono hm le_rfl)
        (fun n ↦ ae_restrict_of_ae (hce_anti n)) hC0,
      setLIntegral_nonnegCondExp hm hlim hs, ← lintegral_congr_ae (ae_restrict_of_ae hinf_X),
      lintegral_iInf' (fun n ↦ (hX n).aemeasurable) (ae_restrict_of_ae hanti) hX0_s]
    congr 1 with n; exact setLIntegral_nonnegCondExp hm (hX n) hs
  have hce_ae : ∀ᵐ ω ∂P, Antitone fun n ↦ nonnegCondExp m P (X n) ω :=
    (ae_all_iff.mpr hce_anti).mono fun _ hω ↦ antitone_nat_of_succ_le hω
  filter_upwards [hce_ae, hce_inf] with ω ha hinf; rw [← hinf]; exact tendsto_atTop_iInf ha

theorem ae_tendsto_nonnegCondExp_of_dominated {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    {X_lim bound : Ω → ℝ≥0∞} (hX : ∀ n, Measurable[mΩ] (X n))
    (hlim : Measurable[mΩ] X_lim) (hbound : ∀ n, X n ≤ᵐ[P] bound)
    (hfin : ∫⁻ ω, bound ω ∂P ≠ ⊤)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ nonnegCondExp m P (X n) ω) atTop
      (𝓝 (nonnegCondExp m P X_lim ω)) := by
  let L : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨅ k : ℕ, X (n + k) ω
  let U : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ k : ℕ, X (n + k) ω
  have hL_m : ∀ n, Measurable[mΩ] (L n) := fun n ↦ Measurable.iInf fun k ↦ hX (n + k)
  have hU_m : ∀ n, Measurable[mΩ] (U n) := fun n ↦ Measurable.iSup fun k ↦ hX (n + k)
  have hL_eq : ∀ n ω, L n ω = ⨅ k ≥ n, X k ω := fun n ω ↦ le_antisymm
    (le_iInf₂ fun k hk ↦ by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; exact iInf_le _ j)
    (le_iInf fun k ↦ iInf₂_le (n + k) (Nat.le_add_right n k))
  have hU_eq : ∀ n ω, U n ω = ⨆ k ≥ n, X k ω := fun n ω ↦ le_antisymm
    (iSup_le fun k ↦ le_iSup₂_of_le (n + k) (Nat.le_add_right n k) le_rfl)
    (iSup₂_le (f := fun k _ ↦ X k ω) fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact le_iSup (fun j ↦ X (n + j) ω) j)
  have hL_mono : ∀ ω, Monotone (fun n ↦ L n ω) := fun ω a b hab ↦ le_iInf fun k ↦ by
    have : b + k = a + (b - a + k) := by omega
    rw [this]; exact iInf_le (fun j ↦ X (a + j) ω) _
  have hU_anti : ∀ ω, Antitone (fun n ↦ U n ω) := fun ω a b hab ↦ iSup_le fun k ↦ by
    have : b + k = a + (b - a + k) := by omega
    rw [this]; exact le_iSup (fun j ↦ X (a + j) ω) _
  have hL_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ L n ω) atTop (𝓝 (X_lim ω)) :=
    htend.mono fun ω hω ↦ by
      simp_rw [hL_eq]; rw [← hω.liminf_eq, liminf_eq_iSup_iInf_of_nat]
      exact tendsto_atTop_iSup fun a b hab ↦ le_iInf₂ fun k hk ↦ iInf₂_le k (hab.trans hk)
  have hU_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n ω) atTop (𝓝 (X_lim ω)) :=
    htend.mono fun ω hω ↦ by
      simp_rw [hU_eq]; rw [← hω.limsup_eq, limsup_eq_iInf_iSup_of_nat]
      exact tendsto_atTop_iInf fun a b hab ↦
        iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hab.trans hk) le_rfl
  have hU0_fin : ∫⁻ ω, U 0 ω ∂P ≠ ⊤ := ne_top_of_le_ne_top hfin <| lintegral_mono_ae <|
    (ae_all_iff.mpr hbound).mono fun ω hω ↦ iSup_le fun k ↦ hω (0 + k)
  have htL := ae_tendsto_nonnegCondExp_of_monotone hm hL_m hlim (.of_forall hL_mono) hL_lim
  have htU := ae_tendsto_nonnegCondExp_of_antitone hm hU_m hlim (.of_forall hU_anti) hU0_fin hU_lim
  have hsand : ∀ᵐ ω ∂P, ∀ n,
      nonnegCondExp m P (L n) ω ≤ nonnegCondExp m P (X n) ω ∧
      nonnegCondExp m P (X n) ω ≤ nonnegCondExp m P (U n) ω :=
    ae_all_iff.mpr fun n ↦
      (nonnegCondExp_mono hm (hL_m n) (hX n)
        (.of_forall fun ω ↦ iInf_le (fun k ↦ X (n + k) ω) 0)).and
      (nonnegCondExp_mono hm (hX n) (hU_m n)
        (.of_forall fun ω ↦ le_iSup (fun k ↦ X (n + k) ω) 0))
  filter_upwards [htL, htU, hsand] with ω h1 h2 hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n ↦ (hs n).1) (fun n ↦ (hs n).2)

theorem measurable_erealCondExp {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (Y : Ω → EReal) :
    Measurable[m] (erealCondExp m P Y) := by
  rw [funext (erealCondExp_def m P Y)]; simp_rw [sub_eq_add_neg]
  exact (measurable_nonnegCondExp m P _).coe_ereal_ennreal.add
    (measurable_nonnegCondExp m P _).coe_ereal_ennreal.neg

theorem erealCondExp_congr_ae {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y₁ Y₂ : Ω → EReal}
    (hY₁ : Measurable[mΩ] Y₁) (hY₂ : Measurable[mΩ] Y₂) (hY : Y₁ =ᵐ[P] Y₂) :
    erealCondExp m P Y₁ =ᵐ[P] erealCondExp m P Y₂ := by
  have hp : nonnegCondExp m P (fun ω ↦ erealPosPart (Y₁ ω)) =ᵐ[P]
      nonnegCondExp m P (fun ω ↦ erealPosPart (Y₂ ω)) :=
    nonnegCondExp_congr_ae hm (measurable_erealPosPart.comp hY₁)
      (measurable_erealPosPart.comp hY₂) (hY.mono fun _ h ↦ congrArg erealPosPart h)
  have hn : nonnegCondExp m P (fun ω ↦ erealNegPart (Y₁ ω)) =ᵐ[P]
      nonnegCondExp m P (fun ω ↦ erealNegPart (Y₂ ω)) :=
    nonnegCondExp_congr_ae hm (measurable_erealNegPart.comp hY₁)
      (measurable_erealNegPart.comp hY₂) (hY.mono fun _ h ↦ congrArg erealNegPart h)
  filter_upwards [hp, hn] with ω h1 h2; simp_rw [erealCondExp_def]; rw [h1, h2]

theorem erealCondExp_mono_ae {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y₁ Y₂ : Ω → EReal}
    (hY₁ : Measurable[mΩ] Y₁) (hY₂ : Measurable[mΩ] Y₂) (hY : Y₁ ≤ᵐ[P] Y₂) :
    erealCondExp m P Y₁ ≤ᵐ[P] erealCondExp m P Y₂ := by
  have hp : nonnegCondExp m P (fun ω ↦ erealPosPart (Y₁ ω)) ≤ᵐ[P]
      nonnegCondExp m P (fun ω ↦ erealPosPart (Y₂ ω)) :=
    nonnegCondExp_mono hm (measurable_erealPosPart.comp hY₁) (measurable_erealPosPart.comp hY₂)
      (hY.mono fun _ h ↦ by simp_rw [erealPosPart_def]; exact EReal.toENNReal_le_toENNReal h)
  have hn : nonnegCondExp m P (fun ω ↦ erealNegPart (Y₂ ω)) ≤ᵐ[P]
      nonnegCondExp m P (fun ω ↦ erealNegPart (Y₁ ω)) :=
    nonnegCondExp_mono hm (measurable_erealNegPart.comp hY₂) (measurable_erealNegPart.comp hY₁)
      (hY.mono fun _ h ↦ by
        simp_rw [erealNegPart_def]; exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))
  filter_upwards [hp, hn] with ω h1 h2
  rw [erealCondExp_def, erealCondExp_def]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h2)

theorem erealCondExp_eq_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY_meas : Measurable[mΩ] Y) (hY_int : Integrable Y P) :
    erealCondExp m P (fun ω ↦ (Y ω : EReal)) =ᵐ[P] fun ω ↦ ((P[Y | m]) ω : EReal) := by
  let Yp : Ω → ℝ := fun ω ↦ max (Y ω) 0; let Yn : Ω → ℝ := fun ω ↦ max (-Y ω) 0
  have hpos_eq : (fun ω ↦ erealPosPart (Y ω : EReal)) = fun ω ↦ ENNReal.ofReal (Yp ω) := by
    ext ω; rw [erealPosPart_coe]; rcases le_total 0 (Y ω) with h | h <;> simp [Yp, h]
  have hneg_eq : (fun ω ↦ erealNegPart (Y ω : EReal)) = fun ω ↦ ENNReal.ofReal (Yn ω) := by
    ext ω; rw [erealNegPart_coe]; rcases le_total 0 (-Y ω) with h | h <;> simp [Yn, h]
  have hp_ce : nonnegCondExp m P (fun ω ↦ ENNReal.ofReal (Yp ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((P[Yp | m]) ω) :=
    nonnegCondExp_ofReal_eq hm (hY_meas.max measurable_const) hY_int.pos_part
      (.of_forall fun _ ↦ le_max_right _ _)
  have hn_ce : nonnegCondExp m P (fun ω ↦ ENNReal.ofReal (Yn ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((P[Yn | m]) ω) :=
    nonnegCondExp_ofReal_eq hm (hY_meas.neg.max measurable_const) hY_int.neg_part
      (.of_forall fun _ ↦ le_max_right _ _)
  have hsub : P[Y | m] =ᵐ[P] P[Yp | m] - P[Yn | m] := by
    have hY_eq : Y = Yp - Yn := by
      ext ω; change Y ω = Yp ω - Yn ω; rcases le_total 0 (Y ω) with h | h <;> simp [Yp, Yn, h]
    rw [hY_eq]; exact condExp_sub hY_int.pos_part hY_int.neg_part m
  filter_upwards [hp_ce, hn_ce, hsub,
    condExp_nonneg (m := m) (.of_forall fun ω ↦ le_max_right (Y ω) 0),
    condExp_nonneg (m := m) (.of_forall fun ω ↦ le_max_right (-Y ω) 0)] with ω hp hn hs hp0 hn0
  rw [erealCondExp_def, hpos_eq, hneg_eq]
  change (nonnegCondExp m P (fun ω' ↦ ENNReal.ofReal (Yp ω')) ω : EReal) -
    (nonnegCondExp m P (fun ω' ↦ ENNReal.ofReal (Yn ω')) ω : EReal) = _
  dsimp only [Pi.zero_apply] at hp0 hn0
  rw [hp, hn, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hp0,
    max_eq_left hn0, hs, Pi.sub_apply, EReal.coe_sub]

private lemma ereal_sub_eq_of_add_eq {a b c d : ℝ≥0∞} (hadd : a + d = c + b)
    (hfin : (a < ⊤ ∧ c < ⊤) ∨ (b < ⊤ ∧ d < ⊤)) :
    (a : EReal) - (b : EReal) = (c : EReal) - (d : EReal) := by
  have h_top : ∀ {x y z w : ℝ≥0∞}, x + w = z + y → x < ⊤ → z < ⊤ → y = ⊤ → w = ⊤ :=
    fun h hx _ hy ↦ (ENNReal.add_eq_top.mp (h.trans (by simp [hy]))).resolve_left hx.ne
  rcases hfin with ⟨ha, hc⟩ | ⟨hb, hd⟩
  · by_cases hb : b = ⊤
    · subst hb; rw [h_top hadd ha hc rfl, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top]
    have hd : d < ⊤ := (ENNReal.add_lt_top.mp (hadd ▸ ENNReal.add_lt_top.mpr
      ⟨hc, lt_top_iff_ne_top.mpr hb⟩)).2
    lift a to ℝ≥0 using ha.ne; lift b to ℝ≥0 using hb
    lift c to ℝ≥0 using hc.ne; lift d to ℝ≥0 using hd.ne
    simp only [ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, NNReal.zero_le_coe, max_eq_left,
      ← EReal.coe_sub]
    congr 1; linarith [show (a : ℝ) + d = c + b from by exact_mod_cast hadd]
  · by_cases ha : a = ⊤
    · subst ha
      have hc : c = ⊤ :=
        (ENNReal.add_eq_top.mp (hadd.symm.trans (top_add d))).resolve_right hb.ne
      subst hc
      rw [EReal.coe_ennreal_top,
        EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hb.ne),
        EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hd.ne)]
    have hc : c < ⊤ := (ENNReal.add_lt_top.mp (hadd.symm ▸ ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr ha, hd⟩)).1
    lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb.ne
    lift c to ℝ≥0 using hc.ne; lift d to ℝ≥0 using hd.ne
    simp only [ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, NNReal.zero_le_coe, max_eq_left,
      ← EReal.coe_sub]
    congr 1; linarith [show (a : ℝ) + d = c + b from by exact_mod_cast hadd]

theorem erealExpectation_erealCondExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : Ω → EReal}
    (hY : Measurable[mΩ] Y) (hwell : HasWellDefinedExpectation P Y) :
    erealExpectation P (erealCondExp m P Y) = erealExpectation P Y := by
  let U := nonnegCondExp m P (fun ω ↦ erealPosPart (Y ω))
  let V := nonnegCondExp m P (fun ω ↦ erealNegPart (Y ω))
  have hce_m : Measurable[mΩ] (erealCondExp m P Y) := (measurable_erealCondExp m P Y).mono hm le_rfl
  have hU_int : ∫⁻ ω, U ω ∂P = ∫⁻ ω, erealPosPart (Y ω) ∂P :=
    lintegral_nonnegCondExp hm (measurable_erealPosPart.comp hY)
  have hV_int : ∫⁻ ω, V ω ∂P = ∫⁻ ω, erealNegPart (Y ω) ∂P :=
    lintegral_nonnegCondExp hm (measurable_erealNegPart.comp hY)
  have hpos_eq : ∀ ω, erealPosPart (erealCondExp m P Y ω) = U ω - V ω := fun ω ↦ by
    rw [erealCondExp_def, erealPosPart_def, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
      EReal.toENNReal_coe, EReal.toENNReal_coe]
  have hneg_eq : ∀ ω, U ω ≠ ⊤ ∨ V ω ≠ ⊤ → erealNegPart (erealCondExp m P Y ω) = V ω - U ω :=
    fun ω huv ↦ by
      rw [erealCondExp_def, erealNegPart_def,
        EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _))
          (by simpa [EReal.coe_ennreal_eq_top_iff] using huv),
        add_comm, ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
        EReal.toENNReal_coe, EReal.toENNReal_coe]
  have hadd_of : (∀ᵐ ω ∂P, U ω ≠ ⊤ ∨ V ω ≠ ⊤) →
      (∫⁻ ω, erealPosPart (erealCondExp m P Y ω) ∂P) + ∫⁻ ω, V ω ∂P =
        (∫⁻ ω, U ω ∂P) + ∫⁻ ω, erealNegPart (erealCondExp m P Y ω) ∂P := fun huv ↦ by
    rw [← lintegral_add_left (f := fun ω ↦ erealPosPart (erealCondExp m P Y ω))
        (measurable_erealPosPart.comp hce_m) V,
      add_comm (∫⁻ ω, U ω ∂P),
      ← lintegral_add_left (f := fun ω ↦ erealNegPart (erealCondExp m P Y ω))
        (measurable_erealNegPart.comp hce_m) U]
    exact lintegral_congr_ae (huv.mono fun ω h ↦ by
      dsimp only
      rw [hpos_eq ω, hneg_eq ω h, tsub_add_eq_max, tsub_add_eq_max, max_comm])
  rw [erealExpectation_def, erealExpectation_def, ← hU_int, ← hV_int]
  rcases hasWellDefinedExpectation_iff.mp hwell with hpos | hneg
  · have hU_ae : ∀ᵐ ω ∂P, U ω ≠ ⊤ :=
      (ae_lt_top ((measurable_nonnegCondExp m P _).mono hm le_rfl) (hU_int ▸ hpos).ne).mono
        fun _ h ↦ h.ne
    have hle : ∫⁻ ω, erealPosPart (erealCondExp m P Y ω) ∂P ≤ ∫⁻ ω, U ω ∂P :=
      lintegral_mono fun ω ↦ (hpos_eq ω).symm ▸ tsub_le_self
    exact ereal_sub_eq_of_add_eq (hadd_of (hU_ae.mono fun _ h ↦ .inl h))
      (.inl ⟨hle.trans_lt (hU_int ▸ hpos), hU_int ▸ hpos⟩)
  · have hV_ae : ∀ᵐ ω ∂P, V ω ≠ ⊤ :=
      (ae_lt_top ((measurable_nonnegCondExp m P _).mono hm le_rfl) (hV_int ▸ hneg).ne).mono
        fun _ h ↦ h.ne
    have hle : ∫⁻ ω, erealNegPart (erealCondExp m P Y ω) ∂P ≤ ∫⁻ ω, V ω ∂P :=
      lintegral_mono_ae (hV_ae.mono fun ω h ↦ (hneg_eq ω (.inr h)).symm ▸ tsub_le_self)
    exact ereal_sub_eq_of_add_eq (hadd_of (hV_ae.mono fun _ h ↦ .inr h))
      (.inr ⟨hle.trans_lt (hV_int ▸ hneg), hV_int ▸ hneg⟩)

lemma hasWellDefinedExpectation_erealCondExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : Ω → EReal}
    (hY : Measurable[mΩ] Y) (hwell : HasWellDefinedExpectation P Y) :
    HasWellDefinedExpectation P (erealCondExp m P Y) := by
  let U := nonnegCondExp m P (fun ω ↦ erealPosPart (Y ω))
  let V := nonnegCondExp m P (fun ω ↦ erealNegPart (Y ω))
  have hU_int : ∫⁻ ω, U ω ∂P = ∫⁻ ω, erealPosPart (Y ω) ∂P :=
    lintegral_nonnegCondExp hm (measurable_erealPosPart.comp hY)
  have hV_int : ∫⁻ ω, V ω ∂P = ∫⁻ ω, erealNegPart (Y ω) ∂P :=
    lintegral_nonnegCondExp hm (measurable_erealNegPart.comp hY)
  rw [hasWellDefinedExpectation_iff]
  rcases hasWellDefinedExpectation_iff.mp hwell with hpos | hneg
  · left
    have hle : ∀ ω, erealPosPart (erealCondExp m P Y ω) ≤ U ω := fun ω ↦ by
      rw [erealCondExp_def, erealPosPart_def, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
        EReal.toENNReal_coe, EReal.toENNReal_coe]
      exact tsub_le_self
    exact (lintegral_mono hle).trans_lt (hU_int.symm ▸ hpos)
  · right
    have hV_ae : ∀ᵐ ω ∂P, V ω ≠ ⊤ :=
      (ae_lt_top ((measurable_nonnegCondExp m P _).mono hm le_rfl) (hV_int ▸ hneg).ne).mono
        fun _ h ↦ h.ne
    have hle : (fun ω ↦ erealNegPart (erealCondExp m P Y ω)) ≤ᵐ[P] V :=
      hV_ae.mono fun ω hV ↦ by
        dsimp only
        rw [erealCondExp_def, erealNegPart_def,
          EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _))
            (.inr (by simpa [EReal.coe_ennreal_eq_top_iff] using hV)),
          add_comm, ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
          EReal.toENNReal_coe, EReal.toENNReal_coe]
        exact tsub_le_self
    exact (lintegral_mono_ae hle).trans_lt (hV_int.symm ▸ hneg)

lemma hasWellDefinedExpectation_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → EReal} (hY : Y₁ =ᵐ[P] Y₂) :
    HasWellDefinedExpectation P Y₁ ↔ HasWellDefinedExpectation P Y₂ := by
  have hp : ∫⁻ ω, erealPosPart (Y₁ ω) ∂P = ∫⁻ ω, erealPosPart (Y₂ ω) ∂P :=
    lintegral_congr_ae (hY.mono fun ω h ↦ by dsimp only; rw [h])
  have hn : ∫⁻ ω, erealNegPart (Y₁ ω) ∂P = ∫⁻ ω, erealNegPart (Y₂ ω) ∂P :=
    lintegral_congr_ae (hY.mono fun ω h ↦ by dsimp only; rw [h])
  rw [hasWellDefinedExpectation_iff, hasWellDefinedExpectation_iff, hp, hn]

lemma hasWellDefinedExpectation_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (c : EReal) :
    HasWellDefinedExpectation P (fun _ ↦ c) := by
  rw [hasWellDefinedExpectation_iff, lintegral_const, lintegral_const, erealPosPart_def,
    erealNegPart_def]
  induction c with
  | bot => left; simp
  | top => right; simp
  | coe r =>
      left
      rw [EReal.real_coe_toENNReal]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)

lemma erealExpectation_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → EReal} (hY : Y₁ =ᵐ[P] Y₂) :
    erealExpectation P Y₁ = erealExpectation P Y₂ := by
  have hp : ∫⁻ ω, erealPosPart (Y₁ ω) ∂P = ∫⁻ ω, erealPosPart (Y₂ ω) ∂P :=
    lintegral_congr_ae (hY.mono fun ω h ↦ by dsimp only; rw [h])
  have hn : ∫⁻ ω, erealNegPart (Y₁ ω) ∂P = ∫⁻ ω, erealNegPart (Y₂ ω) ∂P :=
    lintegral_congr_ae (hY.mono fun ω h ↦ by dsimp only; rw [h])
  rw [erealExpectation_def, erealExpectation_def, hp, hn]

private lemma ereal_sub_le_sub_of_wellDefined {a b c d : ℝ≥0∞}
    (hac : a ≤ c) (hdb : d ≤ b)
    (hfin₁ : a < ⊤ ∨ b < ⊤) (hfin₂ : c < ⊤ ∨ d < ⊤) :
    (a : EReal) - (b : EReal) ≤ (c : EReal) - (d : EReal) := by
  have lift_le : ∀ {x y z w : ℝ≥0∞}, x ≤ z → w ≤ y → x < ⊤ → y < ⊤ → z < ⊤ → w < ⊤ →
      (x : EReal) - (y : EReal) ≤ (z : EReal) - (w : EReal) := by
    intro x y z w hxz hwy hx hy hz hw
    lift x to ℝ≥0 using hx.ne; lift y to ℝ≥0 using hy.ne
    lift z to ℝ≥0 using hz.ne; lift w to ℝ≥0 using hw.ne
    simp only [ENNReal.coe_nnreal_eq, EReal.coe_ennreal_ofReal, NNReal.zero_le_coe, max_eq_left,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hx' : (x : ℝ) ≤ z := by exact_mod_cast hxz
    have hw' : (w : ℝ) ≤ y := by exact_mod_cast hwy
    linarith
  rcases hfin₁ with ha | hb <;> rcases hfin₂ with hc | hd
  · by_cases hb' : b = ⊤
    · subst hb'; rw [EReal.coe_ennreal_top, EReal.sub_top]
      exact bot_le
    · have hd' : d < ⊤ := hdb.trans_lt (lt_top_iff_ne_top.mpr hb')
      exact lift_le hac hdb ha (lt_top_iff_ne_top.mpr hb') hc hd'
  · by_cases hb' : b = ⊤
    · subst hb'; rw [EReal.coe_ennreal_top, EReal.sub_top]
      by_cases hc' : c = ⊤
      · subst hc'; rw [EReal.coe_ennreal_top,
          EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hd.ne)]
        exact bot_le
      · exact bot_le
    · have hb_lt : b < ⊤ := lt_top_iff_ne_top.mpr hb'
      by_cases hc' : c = ⊤
      · subst hc'; rw [EReal.coe_ennreal_top,
          EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hd.ne)]
        exact le_top
      · exact lift_le hac hdb ha hb_lt (lt_top_iff_ne_top.mpr hc') hd
  · have hd' : d < ⊤ := hdb.trans_lt hb
    exact lift_le hac hdb (hac.trans_lt hc) hb hc hd'
  · by_cases hc' : c = ⊤
    · subst hc'; rw [EReal.coe_ennreal_top,
        EReal.top_sub (by simpa [EReal.coe_ennreal_eq_top_iff] using hd.ne)]
      exact le_top
    · have hc_lt : c < ⊤ := lt_top_iff_ne_top.mpr hc'
      exact lift_le hac hdb (hac.trans_lt hc_lt) hb hc_lt hd

theorem erealExpectation_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → EReal} (hY : Y₁ ≤ᵐ[P] Y₂) :
    erealExpectation P Y₁ ≤ erealExpectation P Y₂ := by
  have hpos : ∫⁻ ω, erealPosPart (Y₁ ω) ∂P ≤ ∫⁻ ω, erealPosPart (Y₂ ω) ∂P :=
    lintegral_mono_ae (hY.mono fun _ h ↦ by
      simp_rw [erealPosPart_def]; exact EReal.toENNReal_le_toENNReal h)
  have hneg : ∫⁻ ω, erealNegPart (Y₂ ω) ∂P ≤ ∫⁻ ω, erealNegPart (Y₁ ω) ∂P :=
    lintegral_mono_ae (hY.mono fun _ h ↦ by
      simp_rw [erealNegPart_def]; exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))
  rw [erealExpectation_def, erealExpectation_def]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg)

theorem erealExpectation_mono_ae_of_hasWellDefinedExpectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₁ Y₂ : Ω → EReal}
    (hwell₁ : HasWellDefinedExpectation P Y₁) (hwell₂ : HasWellDefinedExpectation P Y₂)
    (hY : Y₁ ≤ᵐ[P] Y₂) :
    erealExpectation P Y₁ ≤ erealExpectation P Y₂ := by
  have hpos : ∫⁻ ω, erealPosPart (Y₁ ω) ∂P ≤ ∫⁻ ω, erealPosPart (Y₂ ω) ∂P :=
    lintegral_mono_ae (hY.mono fun _ h ↦ by
      simp_rw [erealPosPart_def]; exact EReal.toENNReal_le_toENNReal h)
  have hneg : ∫⁻ ω, erealNegPart (Y₂ ω) ∂P ≤ ∫⁻ ω, erealNegPart (Y₁ ω) ∂P :=
    lintegral_mono_ae (hY.mono fun _ h ↦ by
      simp_rw [erealNegPart_def]; exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))
  rw [erealExpectation_def, erealExpectation_def]
  exact ereal_sub_le_sub_of_wellDefined hpos hneg
    (hasWellDefinedExpectation_iff.mp hwell₁) (hasWellDefinedExpectation_iff.mp hwell₂)

lemma erealExpectation_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : EReal) : erealExpectation P (fun _ ↦ c) = c := by
  rw [erealExpectation_def, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one,
    erealPosPart_def, erealNegPart_def]
  induction c with
  | bot => simp
  | top => simp
  | coe r =>
      simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg, EReal.coe_ennreal_ofReal,
        ← EReal.coe_sub]
      congr 1; rcases le_total 0 r with h | h <;> simp [h]

private lemma tendsto_ereal_sub_of_ennreal {α : Type*} {l : Filter α} {u v : α → ℝ≥0∞}
    {a b : ℝ≥0∞} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hfin : a ≠ ⊤ ∨ b ≠ ⊤) :
    Tendsto (fun x ↦ (u x : EReal) - (v x : EReal)) l (𝓝 ((a : EReal) - (b : EReal))) := by
  have h1 := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hu
  have h2 := continuous_neg.continuousAt.tendsto.comp
    (continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hv)
  have hadd := EReal.continuousAt_add (p := ((a : EReal), -(b : EReal)))
    (by rcases hfin with ha | hb
        · left; simpa [EReal.coe_ennreal_eq_top_iff]
        · right; simpa [EReal.coe_ennreal_eq_top_iff])
    (.inl (EReal.coe_ennreal_ne_bot a))
  simpa only [sub_eq_add_neg, Function.comp_def] using hadd.tendsto.comp (h1.prodMk_nhds h2)

private lemma ae_tendsto_erealPosPart_negPart {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {Y : ℕ → Ω → EReal} {Y_lim : Ω → EReal}
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_lim ω))) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ erealPosPart (Y n ω)) atTop (𝓝 (erealPosPart (Y_lim ω)))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ erealNegPart (Y n ω)) atTop (𝓝 (erealNegPart (Y_lim ω)))) :=
  ⟨htend.mono fun _ h ↦ by
      simpa only [erealPosPart_def, Function.comp_def] using
        EReal.continuous_toENNReal.continuousAt.tendsto.comp h,
   htend.mono fun _ h ↦ by
      simpa only [erealNegPart_def, Function.comp_def] using
        EReal.continuous_toENNReal.continuousAt.tendsto.comp
          (continuous_neg.continuousAt.tendsto.comp h)⟩

lemma ae_tendsto_erealCondExp_of_parts {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → EReal}
    {Y_lim : Ω → EReal} (hlim : Measurable[mΩ] Y_lim)
    (htpos : ∀ᵐ ω ∂P, Tendsto (fun n ↦ nonnegCondExp m P (fun ω' ↦ erealPosPart (Y n ω')) ω)
      atTop (𝓝 (nonnegCondExp m P (fun ω' ↦ erealPosPart (Y_lim ω')) ω)))
    (htneg : ∀ᵐ ω ∂P, Tendsto (fun n ↦ nonnegCondExp m P (fun ω' ↦ erealNegPart (Y n ω')) ω)
      atTop (𝓝 (nonnegCondExp m P (fun ω' ↦ erealNegPart (Y_lim ω')) ω)))
    (hfin : ∫⁻ ω, erealPosPart (Y_lim ω) ∂P ≠ ⊤ ∨ ∫⁻ ω, erealNegPart (Y_lim ω) ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ erealCondExp m P (Y n) ω) atTop (𝓝 (erealCondExp m P Y_lim ω)) := by
  have hce_fin : ∀ᵐ ω ∂P, nonnegCondExp m P (fun ω' ↦ erealPosPart (Y_lim ω')) ω ≠ ⊤ ∨
      nonnegCondExp m P (fun ω' ↦ erealNegPart (Y_lim ω')) ω ≠ ⊤ := by
    rcases hfin with hp | hn
    · refine (ae_lt_top ((measurable_nonnegCondExp m P _).mono hm le_rfl) ?_).mono
        fun _ h ↦ .inl h.ne
      rwa [lintegral_nonnegCondExp hm (X := fun ω' ↦ erealPosPart (Y_lim ω'))
        (measurable_erealPosPart.comp hlim)]
    · refine (ae_lt_top ((measurable_nonnegCondExp m P _).mono hm le_rfl) ?_).mono
        fun _ h ↦ .inr h.ne
      rwa [lintegral_nonnegCondExp hm (X := fun ω' ↦ erealNegPart (Y_lim ω'))
        (measurable_erealNegPart.comp hlim)]
  filter_upwards [htpos, htneg, hce_fin] with ω hp hn hf
  simp_rw [erealCondExp_def]; exact tendsto_ereal_sub_of_ennreal hp hn hf

theorem ae_tendsto_erealCondExp_of_monotone {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → EReal}
    {Y_lim : Ω → EReal} (hY : ∀ n, Measurable[mΩ] (Y n)) (hlim : Measurable[mΩ] Y_lim)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ Y n ω)
    (h0_neg : ∫⁻ ω, erealNegPart (Y 0 ω) ∂P ≠ ⊤)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ erealCondExp m P (Y n) ω) atTop (𝓝 (erealCondExp m P Y_lim ω)) := by
  have ⟨hpt, hnt⟩ := ae_tendsto_erealPosPart_negPart htend
  have hpm : ∀ᵐ ω ∂P, Monotone fun n ↦ erealPosPart (Y n ω) := hmono.mono fun _ h _ _ hab ↦ by
    simp_rw [erealPosPart_def]; exact EReal.toENNReal_le_toENNReal (h hab)
  have hna : ∀ᵐ ω ∂P, Antitone fun n ↦ erealNegPart (Y n ω) := hmono.mono fun _ h _ _ hab ↦ by
    simp_rw [erealNegPart_def]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h hab))
  have hlim_le : (fun ω ↦ erealNegPart (Y_lim ω)) ≤ᵐ[P] fun ω ↦ erealNegPart (Y 0 ω) :=
    (hna.and hnt).mono fun _ ⟨ha, ht⟩ ↦ le_of_tendsto ht (Eventually.of_forall fun n ↦ ha n.zero_le)
  exact ae_tendsto_erealCondExp_of_parts hm hlim
    (ae_tendsto_nonnegCondExp_of_monotone hm (fun n ↦ measurable_erealPosPart.comp (hY n))
      (measurable_erealPosPart.comp hlim) hpm hpt)
    (ae_tendsto_nonnegCondExp_of_antitone hm (fun n ↦ measurable_erealNegPart.comp (hY n))
      (measurable_erealNegPart.comp hlim) hna h0_neg hnt)
    (.inr ((lintegral_mono_ae hlim_le).trans_lt h0_neg.lt_top).ne)

theorem ae_tendsto_erealCondExp_of_antitone {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → EReal}
    {Y_lim : Ω → EReal} (hY : ∀ n, Measurable[mΩ] (Y n)) (hlim : Measurable[mΩ] Y_lim)
    (hanti : ∀ᵐ ω ∂P, Antitone fun n ↦ Y n ω)
    (h0_pos : ∫⁻ ω, erealPosPart (Y 0 ω) ∂P ≠ ⊤)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ erealCondExp m P (Y n) ω) atTop (𝓝 (erealCondExp m P Y_lim ω)) := by
  have ⟨hpt, hnt⟩ := ae_tendsto_erealPosPart_negPart htend
  have hpa : ∀ᵐ ω ∂P, Antitone fun n ↦ erealPosPart (Y n ω) := hanti.mono fun _ h _ _ hab ↦ by
    simp_rw [erealPosPart_def]; exact EReal.toENNReal_le_toENNReal (h hab)
  have hnm : ∀ᵐ ω ∂P, Monotone fun n ↦ erealNegPart (Y n ω) := hanti.mono fun _ h _ _ hab ↦ by
    simp_rw [erealNegPart_def]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h hab))
  have hlim_le : (fun ω ↦ erealPosPart (Y_lim ω)) ≤ᵐ[P] fun ω ↦ erealPosPart (Y 0 ω) :=
    (hpa.and hpt).mono fun _ ⟨ha, ht⟩ ↦ le_of_tendsto ht (Eventually.of_forall fun n ↦ ha n.zero_le)
  exact ae_tendsto_erealCondExp_of_parts hm hlim
    (ae_tendsto_nonnegCondExp_of_antitone hm (fun n ↦ measurable_erealPosPart.comp (hY n))
      (measurable_erealPosPart.comp hlim) hpa h0_pos hpt)
    (ae_tendsto_nonnegCondExp_of_monotone hm (fun n ↦ measurable_erealNegPart.comp (hY n))
      (measurable_erealNegPart.comp hlim) hnm hnt)
    (.inl ((lintegral_mono_ae hlim_le).trans_lt h0_pos.lt_top).ne)

theorem ae_tendsto_erealCondExp_of_dominated {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → EReal}
    {Y_lim : Ω → EReal} {bound : Ω → ℝ≥0∞} (hY : ∀ n, Measurable[mΩ] (Y n))
    (hlim : Measurable[mΩ] Y_lim)
    (hbound_pos : ∀ n, (fun ω ↦ erealPosPart (Y n ω)) ≤ᵐ[P] bound)
    (hbound_neg : ∀ n, (fun ω ↦ erealNegPart (Y n ω)) ≤ᵐ[P] bound)
    (hfin : ∫⁻ ω, bound ω ∂P ≠ ⊤)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_lim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ erealCondExp m P (Y n) ω) atTop (𝓝 (erealCondExp m P Y_lim ω)) := by
  have ⟨hpt, hnt⟩ := ae_tendsto_erealPosPart_negPart htend
  have hlim_le : (fun ω ↦ erealPosPart (Y_lim ω)) ≤ᵐ[P] bound :=
    ((ae_all_iff.mpr hbound_pos).and hpt).mono fun _ ⟨hb, ht⟩ ↦ le_of_tendsto ht (.of_forall hb)
  exact ae_tendsto_erealCondExp_of_parts hm hlim
    (ae_tendsto_nonnegCondExp_of_dominated hm (fun n ↦ measurable_erealPosPart.comp (hY n))
      (measurable_erealPosPart.comp hlim) hbound_pos hfin hpt)
    (ae_tendsto_nonnegCondExp_of_dominated hm (fun n ↦ measurable_erealNegPart.comp (hY n))
      (measurable_erealNegPart.comp hlim) hbound_neg hfin hnt)
    (.inl ((lintegral_mono_ae hlim_le).trans_lt hfin.lt_top).ne)

end NonnegCondExpCalculus

/-! ### Sub-σ-field density and `eRatio` likelihood-ratio expectation bound -/

section SubSigmaAndERatio

lemma lintegral_mul_eq_of_setLIntegral_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} {f g h : Ω → ℝ≥0∞}
    (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) (hh : Measurable[m] h)
    (heq : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, g ω ∂P = ∫⁻ ω in s, f ω ∂P) :
    ∫⁻ ω, h ω * g ω ∂P = ∫⁻ ω, h ω * f ω ∂P := by
  have htrim : (P.withDensity g).trim hm = (P.withDensity f).trim hm := by
    refine @Measure.ext _ m _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      withDensity_apply _ (hm s hs), withDensity_apply _ (hm s hs)]
    exact heq s hs
  have hconv : ∀ {u : Ω → ℝ≥0∞}, Measurable[mΩ] u →
      ∫⁻ ω, h ω * u ω ∂P = ∫⁻ ω, h ω ∂((P.withDensity u).trim hm) := fun hu ↦ by
    rw [lintegral_trim hm hh, lintegral_withDensity_eq_lintegral_mul _ hu (hh.mono hm le_rfl)]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  rw [hconv hg, htrim, ← hconv hf]

lemma lintegral_eRatio_le_one_of_ae_nonnegCondExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {E G : Ω → ℝ≥0∞} (hE : Measurable[mΩ] E) (hG : Measurable[m] G)
    (hGE : G =ᵐ[P] nonnegCondExp m P E) :
    (∀ᵐ ω ∂P, G ω = 0 → E ω = 0) ∧ ∫⁻ ω, eRatio (E ω) (G ω) ∂P ≤ 1 := by
  have hset : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, G ω ∂P = ∫⁻ ω in s, E ω ∂P :=
    fun s hs ↦ by
      rw [lintegral_congr_ae (ae_restrict_of_ae hGE), setLIntegral_nonnegCondExp hm hE hs]
  have hs0 : MeasurableSet[m] {ω | G ω = 0} := hG (measurableSet_singleton 0)
  have hzero : ∀ᵐ ω ∂P, G ω = 0 → E ω = 0 := by
    have h0 : ∫⁻ ω in {ω | G ω = 0}, E ω ∂P = 0 := by
      rw [← hset _ hs0]; exact setLIntegral_eq_zero (hm _ hs0) fun _ hω ↦ hω
    exact (ae_restrict_iff' (hm _ hs0)).mp ((lintegral_eq_zero_iff hE).mp h0)
  let Spos : Set Ω := {ω | 0 < G ω ∧ G ω < ⊤}
  let Stop : Set Ω := {ω | G ω = ⊤}
  have hSpos_m : MeasurableSet[m] Spos := (hG measurableSet_Ioi).inter (hG measurableSet_Iio)
  have hStop_m : MeasurableSet[m] Stop := hG (measurableSet_singleton ⊤)
  have hG_mΩ : Measurable[mΩ] G := hG.mono hm le_rfl
  have hSpos_int : ∫⁻ ω in Spos, E ω / G ω ∂P = P Spos := by
    let h : Ω → ℝ≥0∞ := Spos.indicator fun ω ↦ (G ω)⁻¹
    have hmul := lintegral_mul_eq_of_setLIntegral_eq hm hE hG_mΩ (hG.inv.indicator hSpos_m) hset
    have hl : ∫⁻ ω in Spos, E ω / G ω ∂P = ∫⁻ ω, h ω * E ω ∂P := by
      rw [← lintegral_indicator (hm Spos hSpos_m)]
      exact lintegral_congr fun ω ↦ by
        by_cases hω : ω ∈ Spos <;> simp [h, hω, div_eq_mul_inv, mul_comm]
    have hr : ∫⁻ ω, h ω * G ω ∂P = P Spos := by
      rw [show P Spos = ∫⁻ _ in Spos, (1 : ℝ≥0∞) ∂P by simp,
        ← lintegral_indicator (hm Spos hSpos_m)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ Spos
      · simp only [Set.indicator_of_mem hω, h]; exact ENNReal.inv_mul_cancel hω.1.ne' hω.2.ne
      · simp [h, hω]
    exact hl.trans (hmul.symm.trans hr)
  have hle_ae : (fun ω ↦ eRatio (E ω) (G ω)) ≤ᵐ[P]
      fun ω ↦ Spos.indicator (fun ω' ↦ E ω' / G ω') ω + Stop.indicator (fun _ ↦ 1) ω := by
    filter_upwards [hzero] with ω hω
    by_cases h0 : G ω = 0
    · rw [hω h0, h0, eRatio_zero_zero]; exact zero_le
    · by_cases htop : G ω = ⊤
      · have hS1 : ω ∉ Spos := fun ⟨_, ht⟩ ↦ ht.ne htop
        have hmem : ω ∈ Stop := htop
        simp only [Set.indicator_of_notMem hS1, Set.indicator_of_mem hmem, zero_add]
        by_cases hEt : E ω = ⊤
        · rw [htop, hEt, eRatio_top_top]
        · rw [htop, eRatio_top_of_ne_top hEt]; exact zero_le_one
      · have hS1 : ω ∈ Spos := ⟨pos_iff_ne_zero.mpr h0, lt_top_iff_ne_top.mpr htop⟩
        have hnmem : ω ∉ Stop := htop
        simp only [Set.indicator_of_mem hS1, Set.indicator_of_notMem hnmem, eRatio_of_ne_top htop,
          add_zero, le_rfl]
  have hm_ind : Measurable fun ω ↦ Spos.indicator (fun ω' ↦ E ω' / G ω') ω :=
    (hE.div hG_mΩ).indicator (hm Spos hSpos_m)
  have hint_le : ∫⁻ ω, eRatio (E ω) (G ω) ∂P ≤ P Spos + P Stop := by
    refine (lintegral_mono_ae hle_ae).trans_eq ?_
    rw [lintegral_add_left hm_ind, lintegral_indicator (hm Spos hSpos_m),
      lintegral_indicator (hm Stop hStop_m), hSpos_int]
    simp
  have hdisj : Disjoint Spos Stop := Set.disjoint_left.mpr fun ω ⟨_, hlt⟩ htop ↦ hlt.ne htop
  exact ⟨hzero, hint_le.trans ((measure_union hdisj (hm Stop hStop_m)).symm.trans_le
    ((measure_mono (Set.subset_univ _)).trans measure_univ.le))⟩

end SubSigmaAndERatio

end Papers.arxiv_2512_16759
