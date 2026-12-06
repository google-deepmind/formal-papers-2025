module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.DeterministicLemmas
public import Papers.arxiv_2511_13554.JumpFunctional
public import PaperLib.Probability.SkorokhodSpace.Compactness
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Tightness and C-Tightness of the Hawkes iVi Scheme

This module proves Lemma 5.7 (`main.tex` L1163–1211) of Abi Jaber, Attal,
and Sotnikov (`arXiv:2511.13554`) under standard Lean axioms:

1. Modulus of continuity and C-tightness of $(\Lambda^n)$ (`contModulus01_schemeLambdaD01_le`,
   Equation (5.10), `isTightMeasureSet_schemeLambdaD01`,
   `ae_continuous_of_tendsto_schemeLambdaD01`).
2. Discrete optional stopping and Aldous criterion for $(Z^n)$ (`IsDiscreteStoppingTime`,
   `integral_schemeZ_sub_sq_stopping_eq`, `measureReal_abs_schemeZ_sub_stopping_gt_le`,
   `integral_sup_schemeZ_left_sq_le`, `integral_sup_schemeZ_right_sq_le`,
   `isTightMeasureSet_schemeZD01`).
3. Tightness of $(N^n)$ via $N^n = Z^n + \Lambda^n$ (`isTightMeasureSet_schemeCountD01`) and joint
   tightness of $(\Lambda^n, N^n)$ (`isTightMeasureSet_schemePairD01`, `lemma_tightness`).

## Source correspondence

* Lemma 5.7 (`main.tex` L1163–1211) and Equation (5.10) (`main.tex` L1191): `lemma_tightness`,
  `tendsto_nhdsGT_zero_limsup_integral_contModulus01_schemeLambdaD01`,
  `isTightMeasureSet_schemeLambdaD01`, `ae_continuous_of_tendsto_schemeLambdaD01`,
  `HawkesIviScheme.integral_schemeZ_sub_sq_stopping_eq`,
  `HawkesIviScheme.measureReal_abs_schemeZ_sub_stopping_gt_le`,
  `isTightMeasureSet_schemeZD01`, `isTightMeasureSet_schemeCountD01`,
  `isTightMeasureSet_schemePairD01`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_13554

local notation "I" => Set.Icc (0 : ℝ) 1

/-! ### 1. Modulus of Continuity of `Λ^n` and C-Tightness -/

section ContinuityModulusAndCTightness

private lemma floor_mul_I_le {n : ℕ} (u : I) : ⌊(n : ℝ) * (u : ℝ)⌋₊ ≤ n :=
  Nat.floor_le_of_le (by nlinarith [u.2.2, Nat.cast_nonneg (α := ℝ) n])

private lemma contModulus01_le_two_mul_supAbs (f : SkorokhodD01) (δ : ℝ) :
    contModulus01 f δ ≤ 2 * supAbsFunctional f :=
  contModulus01_le (by linarith [supAbsFunctional_nonneg f]) fun u v _ ↦ by
    linarith [abs_sub (f v) (f u), abs_apply_le_supAbsFunctional f v,
      abs_apply_le_supAbsFunctional f u]

private lemma measurableSet_supAbs_gt (M : ℝ) :
    MeasurableSet {f : SkorokhodD01 | M < supAbsFunctional f} :=
  (isOpen_Ioi.preimage continuous_supAbsFunctional).measurableSet

private def gridModulusPairs (n : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p ↦ ∃ u v : I, |(v : ℝ) - (u : ℝ)| ≤ δ ∧
      ⌊(n : ℝ) * (u : ℝ)⌋₊ = p.1 ∧ ⌊(n : ℝ) * (v : ℝ)⌋₊ = p.2

private lemma gridModulusPairs_nonempty (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gridModulusPairs n δ).Nonempty := by
  classical
  exact ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos n), Finset.mem_range.mpr (Nat.succ_pos n)⟩,
    0, 0, by simpa using hδ, by simp, by simp⟩⟩

private lemma contModulus01_flatRightInterpD01_eq_sup' (a : ℕ → ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    contModulus01 (flatRightInterpD01 a n) δ =
      (gridModulusPairs n δ).sup' (gridModulusPairs_nonempty n hδ) (fun p ↦ |a p.2 - a p.1|) := by
  classical
  have hS := gridModulusPairs_nonempty n hδ
  refine le_antisymm (contModulus01_le ((abs_nonneg _).trans
      (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ |a p.2 - a p.1|) hS.choose_spec)) fun u v huv ↦ ?_)
    (Finset.sup'_le hS _ fun p hp ↦ ?_)
  · rw [flatRightInterpD01_apply, flatRightInterpD01_apply]
    exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ |a p.2 - a p.1|)
      (b := (⌊(n : ℝ) * (u : ℝ)⌋₊, ⌊(n : ℝ) * (v : ℝ)⌋₊)) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (floor_mul_I_le u)),
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (floor_mul_I_le v))⟩, u, v, huv, rfl, rfl⟩)
  · rcases (Finset.mem_filter.mp hp).2 with ⟨u, v, huv, hu, hv⟩
    simpa [flatRightInterpD01_apply, hv, hu] using
      abs_sub_le_contModulus01 (flatRightInterpD01 a n) huv

/-- For any `n ≥ 1` and `0 < δ < 1 / n`, the Skorokhod step modulus of a grid-step interpolation
`flatRightInterpD01 a n` vanishes identically. -/
theorem skorokhodStepModulus_flatRightInterpD01_eq_zero (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (_hδ0 : 0 < δ) (hδn : δ < 1 / (n : ℝ)) :
    skorokhodStepModulus (flatRightInterpD01 a n) δ = 0 := by
  refine le_antisymm ?_ (skorokhodStepModulus_nonneg _ δ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let k : ℕ := n - 1
  have hk1 : k + 1 = n := Nat.sub_add_cancel hn
  let t : Fin (k + 2) → I := fun j ↦
    ⟨(j.1 : ℝ) / (n : ℝ), by positivity,
      (div_le_one hn_pos).mpr (by exact_mod_cast (show j.1 ≤ n by omega))⟩
  refine skorokhodStepModulus_le_of_partition (k := k) (t := t) le_rfl (Subtype.ext (by simp [t]))
    (Subtype.ext (by change ((k + 1 : ℕ) : ℝ) / (n : ℝ) = 1; rw [hk1, div_self hn_pos.ne']))
    (fun j ↦ by
      have : (t j.succ : ℝ) - (t j.castSucc : ℝ) = 1 / (n : ℝ) := by
        change ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ); push_cast; ring
      rwa [this]) (fun j u v hu1 hu2 hv1 hv2 ↦ ?_)
  have hfl : ∀ w : I, t j.castSucc ≤ w → w < t j.succ → ⌊(n : ℝ) * (w : ℝ)⌋₊ = j.1 := fun w h1 h2 ↦
    (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) w.2.1)).mpr ⟨by
      have := mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr h1) hn_pos.le
      rwa [show (t j.castSucc : ℝ) = (j.1 : ℝ) / (n : ℝ) from rfl,
        mul_div_cancel₀ _ hn_pos.ne'] at this, by
      have := mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr h2) hn_pos
      rw [show (t j.succ : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) from rfl,
        mul_div_cancel₀ _ hn_pos.ne'] at this
      simpa [Nat.cast_add, Nat.cast_one] using this⟩
  rw [flatRightInterpD01_apply, flatRightInterpD01_apply, hfl u hu1 hu2, hfl v hv1 hv2,
    sub_self, abs_zero]

private lemma memLp_indicator_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : MemLp f p P) :
    MemLp (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * f ω) p P :=
  hf.mono (((stronglyMeasurable_const.indicator hA).aestronglyMeasurable).mul
    hf.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [norm_mul]; have : ‖A.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := by
        dsimp only [Set.indicator]; split_ifs <;> norm_num
      nlinarith [norm_nonneg (f ω)])

private lemma integrable_indicator_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * f ω) P :=
  memLp_one_iff_integrable.mp (memLp_indicator_mul hA (memLp_one_iff_integrable.mpr hf))

private lemma measure_le_of_measureReal_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} {η : ℝ≥0∞} (hη : η ≠ ⊤) (h : μ.real s ≤ η.toReal) :
    μ s ≤ η := by
  rw [← MeasureTheory.ofReal_measureReal (μ := μ), ← ENNReal.ofReal_toReal hη]
  exact ENNReal.ofReal_le_ofReal h

private lemma measureReal_le_integral_sq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {f : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Integrable (fun ω ↦ f ω ^ 2) P) (hsub : E ⊆ {ω | a ^ 2 ≤ f ω ^ 2}) :
    P.real E ≤ (∫ ω, f ω ^ 2 ∂P) / a ^ 2 := by
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
  rw [le_div_iff₀ (sq_pos_of_pos ha), mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (f ω)) hf (a ^ 2)

private lemma exists_supAbs_bound_of_L1 {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {X : ∀ k, Ω k → SkorokhodD01}
    (hX : ∀ k, Measurable (X k)) (hint : ∀ k, Integrable (fun ω ↦ supAbsFunctional (X k ω)) (P k))
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ k, ∫ ω, supAbsFunctional (X k ω) ∂(P k) ≤ C) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ μ ∈ Set.range fun k ↦ (P k).map (X k),
        μ {f : SkorokhodD01 | M < supAbsFunctional f} ≤ η := by
  intro η hη
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨0, le_rfl, fun _ _ ↦ le_top⟩
  have hr_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  let M : ℝ := (C + 1) / η.toReal
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos.le, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Measure.map_apply (hX k) (measurableSet_supAbs_gt M)]
  have hsub : X k ⁻¹' {f : SkorokhodD01 | M < supAbsFunctional f} ⊆
      {ω | M ≤ supAbsFunctional (X k ω)} := fun _ h ↦ (show M < _ from h).le
  have h1 : (P k).real {ω | M ≤ supAbsFunctional (X k ω)} ≤ C / M := by
    rw [le_div_iff₀ hM_pos, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ supAbsFunctional_nonneg _)
      (hint k) M).trans (hC k)
  have h2 : C / M ≤ η.toReal := by
    dsimp only [M]; rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  exact (measure_mono hsub).trans (measure_le_of_measureReal_le hη_top (h1.trans h2))

private lemma measure_preimage_stepModulus_eq_zero_of_flatRight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → SkorokhodD01} {a : Ω → ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX : ∀ ω, X ω = flatRightInterpD01 (a ω) n) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδn : δ < 1 / (n : ℝ)) :
    P (X ⁻¹' {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ}) = 0 := by
  have hempty : X ⁻¹' {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hX ω, skorokhodStepModulus_flatRightInterpD01_eq_zero _ hn hδ0 hδn]; exact hε
  rw [hempty, measure_empty]

private lemma lt_one_div_of_le_sup {ν : ℕ → ℕ} {K₀ k : ℕ} (hk : k < K₀) (hn : 1 ≤ ν k)
    {δ : ℝ} (hδ : δ ≤ 1 / (2 * (((Finset.range K₀).sup ν + 1 : ℕ) : ℝ))) :
    δ < 1 / (ν k : ℝ) :=
  hδ.trans_lt (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hn) (by
    have : (ν k : ℝ) < (((Finset.range K₀).sup ν + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := ν) (Finset.mem_range.mpr hk))
    linarith))

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc 0 T) volume by rwa [uIcc_of_le hT])
  rwa [uIcc_of_le hT] at hc

namespace HawkesIviScheme

section ModulusBounds

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

/-- Law of `S.schemeLambdaD01` as a probability measure on `SkorokhodD01`. -/
@[nolint defsWithUnderscore]
def schemeLambdaD01Law : ProbabilityMeasure SkorokhodD01 :=
  ⟨P.map S.schemeLambdaD01,
    (Measure.isProbabilityMeasure_map_iff S.measurable_schemeLambdaD01.aemeasurable).mpr
      inferInstance⟩

/-- Underlying measure of `S.schemeLambdaD01Law`. -/
@[simp]
theorem coe_schemeLambdaD01Law :
    (S.schemeLambdaD01Law : Measure SkorokhodD01) = P.map S.schemeLambdaD01 := by
  rw [schemeLambdaD01Law]; rfl

private lemma kernelWeight_quadCoeff_le_one (S : HawkesIviScheme P T g₀ K n) :
    kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2 ≤ 1 := by
  have := kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn; nlinarith [S.hk0]

/-- Measurability of `ω ↦ contModulus01 (S.schemeLambdaD01 ω) δ` for `0 ≤ δ`. -/
lemma measurable_contModulus01_schemeLambdaD01 {δ : ℝ} (hδ : 0 ≤ δ) :
    Measurable (fun ω ↦ contModulus01 (S.schemeLambdaD01 ω) δ) := by
  have hS := gridModulusPairs_nonempty n hδ
  rw [show (fun ω ↦ contModulus01 (S.schemeLambdaD01 ω) δ) =
      (gridModulusPairs n δ).sup' hS (fun p ω ↦
        |(∑ i ∈ Finset.range p.2, S.lamHat i ω) - ∑ i ∈ Finset.range p.1, S.lamHat i ω|) from by
    ext ω; rw [S.schemeLambdaD01_def, Finset.sup'_apply]
    exact contModulus01_flatRightInterpD01_eq_sup' _ n hδ]
  exact Finset.sup'_induction hS _ (p := fun f ↦ Measurable f) (fun _ hf _ hg ↦ hf.sup hg)
    fun p _ ↦ continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ S.measurable_lamHat i).sub
        (Finset.measurable_sum _ fun i _ ↦ S.measurable_lamHat i))

/-- Square-integrability of `ω ↦ contModulus01 (S.schemeLambdaD01 ω) δ` for `0 ≤ δ`. -/
lemma memLp_contModulus01_schemeLambdaD01 {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (fun ω ↦ contModulus01 (S.schemeLambdaD01 ω) δ) 2 P :=
  (S.memLp_supAbsFunctional_schemeLambdaD01.const_mul 2).mono'
    (S.measurable_contModulus01_schemeLambdaD01 hδ).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (contModulus01_nonneg _ _)]
      exact contModulus01_le_two_mul_supAbs _ _)

/-- Pathwise bound for the classical modulus of continuity of `Λ^n` on `[0, 1]`. -/
theorem contModulus01_schemeLambdaD01_le (δ : ℝ) (hδ : 0 ≤ δ) (ω : Ω) :
    contModulus01 (S.schemeLambdaD01 ω) δ ≤
      contModulusOnIcc (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) T (δ * T + T / n) +
        supAbsFunctional (S.schemeCountD01 ω) *
          (l1TranslationModulus K T (δ * T + T / n) +
            ∫ s in (0 : ℝ)..min T (δ * T + T / n), K s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  have hlag_nn : 0 ≤ δ * T + T / (n : ℝ) := by positivity [S.hT.le]
  have hmin_nn : 0 ≤ min T (δ * T + T / (n : ℝ)) := le_min S.hT.le hlag_nn
  have hmin_le : min T (δ * T + T / (n : ℝ)) ≤ T := min_le_left _ _
  have hRHS_nn : 0 ≤ contModulusOnIcc (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) T (δ * T + T / n) +
      supAbsFunctional (S.schemeCountD01 ω) *
        (l1TranslationModulus K T (δ * T + T / n) + ∫ s in (0 : ℝ)..min T (δ * T + T / n), K s) :=
    add_nonneg (contModulusOnIcc_nonneg _ _ _) (mul_nonneg (supAbsFunctional_nonneg _)
      (add_nonneg (l1TranslationModulus_nonneg S.hK_int hlag_nn)
        (intervalIntegral.integral_nonneg hmin_nn fun s hs ↦
          S.hK_nonneg s ⟨hs.1, hs.2.trans hmin_le⟩)))
  refine contModulus01_le hRHS_nn fun u v huv ↦ ?_
  wlog hle : u ≤ v generalizing u v
  · rw [abs_sub_comm]; exact this v u (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  rw [S.schemeLambdaD01_def, flatRightInterpD01_apply, flatRightInterpD01_apply,
    ← S.schemeLambda_gridPt, ← S.schemeLambda_gridPt]
  set j := ⌊(n : ℝ) * (u : ℝ)⌋₊; set i := ⌊(n : ℝ) * (v : ℝ)⌋₊
  have hj_le : j ≤ i := Nat.floor_mono (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  have hi_le : i ≤ n := floor_mul_I_le v
  rcases eq_or_lt_of_le hj_le with hji | hji
  · rw [hji, sub_self, abs_zero]; exact hRHS_nn
  · have hti : gridPt T n i ∈ Icc 0 T := ⟨gridPt_nonneg S.hT.le n i, gridPt_le_T S.hT.le S.hn hi_le⟩
    have htj : gridPt T n j ∈ Icc 0 T :=
      ⟨gridPt_nonneg S.hT.le n j, gridPt_le_T S.hT.le S.hn (hj_le.trans hi_le)⟩
    have htj_le : gridPt T n j ≤ gridPt T n i := gridPt_mono S.hT.le n hji.le
    rw [abs_of_nonneg (sub_nonneg.mpr (S.monotoneOn_schemeLambda ω htj hti htj_le))]
    let η : ℝ := gridPt T n i - gridPt T n j
    have hη_nn : 0 ≤ η := sub_nonneg.mpr htj_le
    have hη_le_T : η ≤ T := by dsimp only [η]; linarith [hti.2, htj.1]
    have hη_le_lag : η ≤ δ * T + T / (n : ℝ) := by
      have : (i : ℝ) ≤ (n : ℝ) * (v : ℝ) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) v.2.1)
      have : (n : ℝ) * (u : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (v : ℝ) - (u : ℝ) ≤ δ := by
        rwa [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle))] at huv
      have hdiff : (i : ℝ) - (j : ℝ) ≤ (n : ℝ) * δ + 1 := by nlinarith
      rw [show η = ((i : ℝ) - (j : ℝ)) * T / (n : ℝ) by
        dsimp only [η]; simp only [gridPt_def]; ring]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff S.hT.le)
        hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
    have hg₀_bound : ∫ s in gridPt T n j..gridPt T n i, g₀ s ≤
        contModulusOnIcc (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) T (δ * T + T / n) := by
      rw [show ∫ s in gridPt T n j..gridPt T n i, g₀ s =
          (∫ s in (0 : ℝ)..gridPt T n i, g₀ s) - ∫ s in (0 : ℝ)..gridPt T n j, g₀ s by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le htj.1).mpr
            (S.hg₀_int.mono_set (Icc_subset_Icc_right htj.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le htj_le).mpr
            (S.hg₀_int.mono_set fun s hs ↦ ⟨htj.1.trans hs.1, hs.2.trans hti.2⟩))]; ring]
      exact (le_abs_self _).trans (abs_sub_le_contModulusOnIcc
        (continuousOn_primitive_Icc S.hT.le S.hg₀_int) htj hti (by rwa [abs_of_nonneg hη_nn]))
    have hk_trans : ∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s| ≤
        l1TranslationModulus K T (δ * T + T / n) := by
      rw [show (fun s ↦ |K (s + gridPt T n i - gridPt T n j) - K s|) = fun s ↦ |K (s + η) - K s|
        from funext fun s ↦ by dsimp only [η]; rw [add_sub_assoc]]
      have htj_sub : gridPt T n j ≤ T - η := by dsimp only [η]; linarith [hti.2]
      have hK1 : IntervalIntegrable K volume 0 (T - η) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (htj.1.trans htj_sub)).mpr
          (S.hK_int.mono_set (Icc_subset_Icc_right (sub_le_self T hη_nn)))
      have hK2 : IntervalIntegrable (fun s ↦ K (s + η)) volume 0 (T - η) := by
        rw [IntervalIntegrable.comp_add_right_iff, zero_add, sub_add_cancel,
          intervalIntegrable_iff_integrableOn_Icc_of_le hη_le_T]
        exact S.hK_int.mono_set (Icc_subset_Icc_left hη_nn)
      exact (intervalIntegral.integral_mono_interval le_rfl htj.1 htj_sub
        (ae_of_all _ fun _ ↦ abs_nonneg _) (hK2.sub hK1).norm).trans
        (le_l1TranslationModulus S.hK_int hη_nn hη_le_lag)
    have hk_tail : ∫ s in (0 : ℝ)..η, K s ≤ ∫ s in (0 : ℝ)..min T (δ * T + T / n), K s :=
      intervalIntegral.integral_mono_interval le_rfl hη_nn (le_min hη_le_T hη_le_lag)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          S.hK_nonneg s ⟨hs.1.le, hs.2.trans hmin_le⟩)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hmin_nn).mpr
          (S.hK_int.mono_set (Icc_subset_Icc_right hmin_le)))
    linarith [S.schemeLambda_gridPt_sub_le hji hi_le ω, hg₀_bound,
      mul_le_mul_of_nonneg_left (add_le_add hk_trans hk_tail)
        (supAbsFunctional_nonneg (S.schemeCountD01 ω))]

end ModulusBounds

end HawkesIviScheme

private lemma tendsto_integral_K_min_nhdsGT_zero {K : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hK_int : IntegrableOn K (Icc 0 T)) :
    Tendsto (fun η : ℝ ↦ ∫ s in (0 : ℝ)..min T η, K s) (𝓝[>] 0) (𝓝 0) := by
  have hmin_tend : Tendsto (fun η : ℝ ↦ min T η) (𝓝[>] 0) (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have h1 : Tendsto (fun η : ℝ ↦ min T η) (𝓝[>] 0) (𝓝 (min T 0)) :=
        (continuous_const.min continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [min_eq_right hT.le] at h1)
      (by filter_upwards [self_mem_nhdsWithin] with η hη
          exact ⟨le_min hT.le (le_of_lt hη), min_le_left T η⟩)
  simpa only [Function.comp_def, intervalIntegral.integral_same] using
    (continuousOn_primitive_Icc hT.le hK_int 0 ⟨le_rfl, hT.le⟩).tendsto.comp hmin_tend

section SequenceLambda

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ}
  (hν : Tendsto ν atTop atTop) (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
include hν

/-- Quantitative vanishing of the expected modulus of continuity of `Λ^{ν_k}`. -/
theorem exists_delta_eventually_integral_contModulus01_schemeLambdaD01_le :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k) ≤ ε := by
  intro ε hε
  have hT := (S 0).hT; have hK_nn := (S 0).hK_nonneg; have hK_int := (S 0).hK_int
  obtain ⟨C_N, hCN_nn, hCN⟩ := exists_uniform_bound_schemeCount (g₀ := g₀) hT hK_nn hK_int
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_contModulusOnIcc_nhdsGT_zero hT.le (continuousOn_primitive_Icc hT.le (S 0).hg₀_int))
    (ε / 3) (by positivity)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_l1TranslationModulus_nhdsGT_zero hK_int) (ε / (3 * (C_N + 1))) (by positivity)
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_integral_K_min_nhdsGT_zero hT hK_int) (ε / (3 * (C_N + 1))) (by positivity)
  let η₀ : ℝ := min η₁ (min η₂ η₃)
  have hη₀_pos : 0 < η₀ := lt_min hη₁_pos (lt_min hη₂_pos hη₃_pos)
  let δ : ℝ := η₀ / (3 * T); have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hν) :
        Tendsto (fun k : ℕ ↦ T / (ν k : ℝ)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < η₀ / 2 by positivity)))
  refine ⟨δ, hδ_pos, K₀, fun k hk ↦ ?_⟩
  let lag : ℝ := δ * T + T / (ν k : ℝ)
  have hlag_pos : 0 < lag := by dsimp only [lag]; positivity
  have hlag_lt : lag < η₀ := by
    have : δ * T = η₀ / 3 := by dsimp only [δ]; field_simp [hT.ne']
    have := hK₀ k hk; dsimp only [lag]; linarith
  have hdist : ∀ {r : ℝ}, η₀ ≤ r → dist lag 0 < r := fun hr ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlag_pos]; exact hlag_lt.trans_le hr
  have hle_of_dist : ∀ {x r : ℝ}, 0 ≤ x → dist x 0 < r → x ≤ r := fun hx hd ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at hd; exact hd.le
  have hKmin_nn : 0 ≤ ∫ s in (0 : ℝ)..min T lag, K s :=
    intervalIntegral.integral_nonneg (le_min hT.le hlag_pos.le) fun s hs ↦
      hK_nn s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hG_le := hle_of_dist (contModulusOnIcc_nonneg _ _ _) (hη₁ hlag_pos (hdist (min_le_left _ _)))
  have hL1_le := hle_of_dist (l1TranslationModulus_nonneg hK_int hlag_pos.le)
    (hη₂ hlag_pos (hdist ((min_le_right _ _).trans (min_le_left _ _))))
  have hKmin_le := hle_of_dist hKmin_nn
    (hη₃ hlag_pos (hdist ((min_le_right _ _).trans (min_le_right _ _))))
  let a_k : ℝ := contModulusOnIcc (fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s) T lag
  let b_k : ℝ := l1TranslationModulus K T lag + ∫ s in (0 : ℝ)..min T lag, K s
  have hb_nn : 0 ≤ b_k := add_nonneg (l1TranslationModulus_nonneg hK_int hlag_pos.le) hKmin_nn
  have hN_int := (S k).memLp_supAbsFunctional_schemeCountD01.integrable one_le_two
  have hm : ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k) ≤
      ∫ ω, a_k + b_k * supAbsFunctional ((S k).schemeCountD01 ω) ∂(P k) :=
    integral_mono (((S k).memLp_contModulus01_schemeLambdaD01 hδ_pos.le).integrable one_le_two)
      ((integrable_const a_k).add (hN_int.const_mul b_k)) fun ω ↦ by
        rw [mul_comm b_k]; exact (S k).contModulus01_schemeLambdaD01_le δ hδ_pos.le ω
  rw [integral_add (integrable_const a_k) (hN_int.const_mul b_k), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hm
  have hCb : C_N * b_k ≤ 2 * ε / 3 := by
    have : C_N * b_k ≤ (C_N / (C_N + 1)) * (2 * ε / 3) :=
      (mul_le_mul_of_nonneg_left (c := 2 * (ε / (3 * (C_N + 1))))
        (by dsimp only [b_k]; linarith) hCN_nn).trans_eq (by field_simp)
    have : C_N / (C_N + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  linarith [mul_le_mul_of_nonneg_right (hCN (P k) (ν k) (S k)).1 hb_nn]

/-- Limit-superior vanishing of the expected modulus of continuity of `Λ^{ν_k}`:
$\lim_{\delta \to 0^+} \limsup_{k \to \infty} \mathbb{E}[w(\Lambda^{\nu_k}, \delta)] = 0$. -/
theorem tendsto_nhdsGT_zero_limsup_integral_contModulus01_schemeLambdaD01 :
    Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun k ↦ ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k)) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_uniform_bound_schemeLambda (g₀ := g₀)
    (S 0).hT (S 0).hK_nonneg (S 0).hK_int
  have hbdd : ∀ δ ≥ 0, ∀ k, 0 ≤ ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k) ∧
      ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k) ≤ 2 * C₁ := fun δ hδ k ↦ by
    refine ⟨integral_nonneg fun _ ↦ contModulus01_nonneg _ _, ?_⟩
    have hm := integral_mono (((S k).memLp_contModulus01_schemeLambdaD01 hδ).integrable one_le_two)
      (((S k).memLp_supAbsFunctional_schemeLambdaD01.integrable one_le_two).const_mul 2)
      fun ω ↦ contModulus01_le_two_mul_supAbs _ _
    change (∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k)) ≤
      ∫ ω, 2 * supAbsFunctional ((S k).schemeLambdaD01 ω) ∂(P k) at hm
    rw [integral_const_mul] at hm; linarith [(hC₁ (P k) (ν k) (S k)).2.1]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, K₀, hK₀⟩ :=
    exists_delta_eventually_integral_contModulus01_schemeLambdaD01_le hν S (ε / 2) (half_pos hε)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
  have hls_nn : 0 ≤ Filter.limsup
      (fun k ↦ ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k)) atTop :=
    Filter.le_limsup_of_le (isBoundedUnder_of ⟨2 * C₁, fun k ↦ (hbdd δ hδ_pos.le k).2⟩)
      fun _ hb ↦ by obtain ⟨k, hk⟩ := hb.exists; exact (hbdd δ hδ_pos.le k).1.trans hk
  have hls_le : Filter.limsup
      (fun k ↦ ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) δ ∂(P k)) atTop ≤ ε / 2 :=
    Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun k ↦ (hbdd δ hδ_pos.le k).1)
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (integral_mono
        (((S k).memLp_contModulus01_schemeLambdaD01 hδ_pos.le).integrable one_le_two)
        (((S k).memLp_contModulus01_schemeLambdaD01 hδ₀_pos.le).integrable one_le_two)
        fun ω ↦ contModulus01_mono _ hδ_dist.le).trans (hK₀ k hk)⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hls_nn]; linarith

/-- Tightness of the sequence of laws of `Λ^{ν_k}` in `SkorokhodD01`. -/
theorem isTightMeasureSet_schemeLambdaD01 :
    IsTightMeasureSet (Set.range fun k ↦ (P k).map (S k).schemeLambdaD01) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_bound_schemeLambda (g₀ := g₀)
    (S 0).hT (S 0).hK_nonneg (S 0).hK_int
  refine isTightMeasureSet_skorokhodD01_of_modulus
    (exists_supAbs_bound_of_L1 (fun k ↦ (S k).measurable_schemeLambdaD01)
      (fun k ↦ (S k).memLp_supAbsFunctional_schemeLambdaD01.integrable one_le_two) hC₁_nn
      fun k ↦ (hC₁ (P k) (ν k) (S k)).2.1) fun ε hε η hη ↦ ?_
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ ↦ le_top⟩
  obtain ⟨δ₀, hδ₀_pos, K₀, hK₀⟩ := exists_delta_eventually_integral_contModulus01_schemeLambdaD01_le
    hν S (ε * η.toReal) (mul_pos hε (ENNReal.toReal_pos hη.ne' hη_top))
  let δ : ℝ := min (δ₀ / 2) (min (1 / 4) (1 / (2 * (((Finset.range K₀).sup ν + 1 : ℕ) : ℝ))))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min (by norm_num) (by positivity))
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have h2δ_le : 2 * δ ≤ δ₀ := by have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Measure.map_apply (S k).measurable_schemeLambdaD01
    (isClosed_skorokhodStepModulus_ge hδ_lt1 ε).measurableSet]
  by_cases hk : k < K₀
  · rw [measure_preimage_stepModulus_eq_zero_of_flatRight (S k).hn
      (fun ω ↦ (S k).schemeLambdaD01_def ω) hε hδ_pos
      (lt_one_div_of_le_sup hk (S k).hn ((min_le_right _ _).trans (min_le_right _ _)))]
    exact zero_le
  · refine (measure_mono fun ω hω ↦
      (show ε ≤ skorokhodStepModulus ((S k).schemeLambdaD01 ω) δ from hω).trans
        ((skorokhodStepModulus_le_contModulus01 _ hδ_pos hδ_lt1).trans
          (contModulus01_mono _ h2δ_le))).trans
      (measure_le_of_measureReal_le hη_top (le_of_mul_le_mul_left
        ((mul_meas_ge_le_integral_of_nonneg (μ := P k)
          (ae_of_all _ fun _ ↦ contModulus01_nonneg _ δ₀)
          (((S k).memLp_contModulus01_schemeLambdaD01 hδ₀_pos.le).integrable one_le_two) ε).trans
          (hK₀ k (le_of_not_gt hk))) hε))

/-- **C-tightness limit continuity**: every weak accumulation point `μ` of a subsequence of the
laws of `Λ^{ν_k}` is supported on continuous paths `C([0, 1], ℝ)`. -/
theorem ae_continuous_of_tendsto_schemeLambdaD01 {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure SkorokhodD01}
    (hμ : Tendsto (fun j ↦ (S (φ j)).schemeLambdaD01Law) atTop (𝓝 μ)) :
    ∀ᵐ (f : SkorokhodD01) ∂(μ : Measure SkorokhodD01), Continuous (f : I → ℝ) := by
  have hjump_zero : ∀ ε : ℝ, 0 < ε →
      (μ : Measure SkorokhodD01) {f : SkorokhodD01 | ε < maxJumpFunctional f} = 0 := fun ε hε ↦ by
    let G : Set SkorokhodD01 := {f : SkorokhodD01 | ε < maxJumpFunctional f}
    have hG_open : IsOpen G := isOpen_Ioi.preimage continuous_maxJumpFunctional
    have htend_real : Tendsto
        (fun j ↦ ((P (φ j)).map (S (φ j)).schemeLambdaD01).real G) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_) (by
        simpa using ((tendsto_integral_maxJumpFunctional_schemeLambdaD01 hν S).comp hφ).div_const ε)
      rw [Measure.real_def, Measure.map_apply (S (φ j)).measurable_schemeLambdaD01
        hG_open.measurableSet, ← Measure.real_def]
      have hJ_int : Integrable (fun ω ↦ maxJumpFunctional ((S (φ j)).schemeLambdaD01 ω))
          (P (φ j)) :=
        ((S (φ j)).memLp_supAbsFunctional_schemeLambdaD01.integrable one_le_two).mono'
          (continuous_maxJumpFunctional.measurable.comp
            (S (φ j)).measurable_schemeLambdaD01).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (maxJumpFunctional_nonneg _),
              (S (φ j)).maxJumpFunctional_schemeLambdaD01 ω,
              (S (φ j)).supAbsFunctional_schemeLambdaD01]
            have hT_eq := (S (φ j)).schemeLambda_gridPt (ν (φ j)) ω
            rw [gridPt_self T (Nat.one_le_iff_ne_zero.mp (S (φ j)).hn)] at hT_eq; rw [hT_eq]
            exact Finset.sup'_le _ _ fun i hi ↦ Finset.single_le_sum
              (fun l hl ↦ (S (φ j)).lamHat_nonneg (Finset.mem_range.mp hl) ω) hi)
      refine (measureReal_mono (s₂ := {ω | ε ≤ maxJumpFunctional ((S (φ j)).schemeLambdaD01 ω)})
        (fun _ h ↦ (show ε < _ from h).le) (measure_ne_top _ _)).trans ?_
      rw [le_div_iff₀ hε, mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ maxJumpFunctional_nonneg _)
        hJ_int ε
    have htend_enn : Tendsto
        (fun j ↦ ((S (φ j)).schemeLambdaD01Law : Measure SkorokhodD01) G) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero, HawkesIviScheme.coe_schemeLambdaD01Law]
        using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real).congr
          fun _ ↦ MeasureTheory.ofReal_measureReal
    exact le_antisymm (by simpa only [htend_enn.liminf_eq] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG_open) zero_le
  rw [ae_iff]
  refine measure_mono_null (fun f hf ↦ ?_)
    (measure_iUnion_null fun m : ℕ ↦ hjump_zero (1 / ((m : ℝ) + 1)) (by positivity))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (maxJumpFunctional_nonneg f) fun heq ↦
    hf ((continuous_iff_maxJumpFunctional_eq_zero f).mpr heq.symm))
  exact Set.mem_iUnion.mpr ⟨m, hm⟩

end SequenceLambda

end ContinuityModulusAndCTightness

/-! ### 2. Discrete Optional Stopping and Aldous Criterion for `Z^n` -/

namespace HawkesIviScheme

section DiscreteStoppingAndAldous

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

/-- A discrete `S.filtration`-stopping time taking values in `{0, …, n}`. -/
@[nolint defsWithUnderscore]
def IsDiscreteStoppingTime (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ n) ∧ ∀ k ≤ n, MeasurableSet[S.filtration (gridPt T n k)] {ω | τ ω ≤ k}

/-- Unfolding characterization of `S.IsDiscreteStoppingTime`. -/
theorem isDiscreteStoppingTime_iff (τ : Ω → ℕ) :
    S.IsDiscreteStoppingTime τ ↔
      (∀ ω, τ ω ≤ n) ∧ ∀ k ≤ n, MeasurableSet[S.filtration (gridPt T n k)] {ω | τ ω ≤ k} :=
  Iff.rfl

private lemma isDiscreteStoppingTime_const {c : ℕ} (hc : c ≤ n) :
    S.IsDiscreteStoppingTime (fun _ ↦ c) := ⟨fun _ ↦ hc, fun k _ ↦ by
  by_cases hck : c ≤ k
  · convert @MeasurableSet.univ Ω (S.filtration (gridPt T n k)) using 1; ext ω; simp [hck]
  · convert @MeasurableSet.empty Ω (S.filtration (gridPt T n k)) using 1; ext ω; simp [hck]⟩

private lemma isDiscreteStoppingTime_min {τ₁ τ₂ : Ω → ℕ}
    (h₁ : S.IsDiscreteStoppingTime τ₁) (h₂ : S.IsDiscreteStoppingTime τ₂) :
    S.IsDiscreteStoppingTime (fun ω ↦ min (τ₁ ω) (τ₂ ω)) :=
  ⟨fun ω ↦ (min_le_left _ _).trans (h₁.1 ω), fun k hk ↦ by
    rw [show {ω | min (τ₁ ω) (τ₂ ω) ≤ k} = {ω | τ₁ ω ≤ k} ∪ {ω | τ₂ ω ≤ k} by
      ext ω; simp [min_le_iff]]
    exact (h₁.2 k hk).union (h₂.2 k hk)⟩

private lemma isDiscreteStoppingTime_min_add {τ : Ω → ℕ}
    (hτ : S.IsDiscreteStoppingTime τ) (L : ℕ) :
    S.IsDiscreteStoppingTime (fun ω ↦ min n (τ ω + L)) := ⟨fun _ ↦ min_le_left _ _, fun k hk ↦ by
  rcases eq_or_lt_of_le hk with hk_eq | hk_lt
  · convert @MeasurableSet.univ Ω (S.filtration (gridPt T n k)) using 1; ext ω; simp [hk_eq]
  · rw [show {ω | min n (τ ω + L) ≤ k} = {ω | τ ω + L ≤ k} by
      ext ω; simp only [Set.mem_ofPred_eq, min_le_iff]; omega]
    by_cases hLk : L ≤ k
    · rw [show {ω | τ ω + L ≤ k} = {ω | τ ω ≤ k - L} by
        ext ω; simp only [Set.mem_ofPred_eq]; omega]
      exact S.filtration.mono (gridPt_mono S.hT.le n (Nat.sub_le k L)) _
        (hτ.2 (k - L) ((Nat.sub_le k L).trans hk))
    · convert @MeasurableSet.empty Ω (S.filtration (gridPt T n k)) using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega⟩

private lemma isDiscreteStoppingTime_measurableSet_eq {τ : Ω → ℕ}
    (hτ : S.IsDiscreteStoppingTime τ) {a : ℕ} (ha : a ≤ n) :
    MeasurableSet[S.filtration (gridPt T n a)] {ω | τ ω = a} := by
  cases a with
  | zero => rw [show {ω | τ ω = 0} = {ω | τ ω ≤ 0} by ext ω; simp]; exact hτ.2 0 ha
  | succ a' =>
    rw [show {ω | τ ω = a' + 1} = {ω | τ ω ≤ a' + 1} ∩ {ω | τ ω ≤ a'}ᶜ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]; omega]
    exact (hτ.2 (a' + 1) ha).inter ((S.filtration.mono (gridPt_mono S.hT.le n (Nat.le_succ a')) _
      (hτ.2 a' ((Nat.le_succ a').trans ha))).compl)

omit m in
private lemma sum_stopping_sub_eq_sum {f : ℕ → Ω → ℝ} {τ₁ τ₂ : Ω → ℕ} (hτ₂ : ∀ ω, τ₂ ω ≤ n)
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) (ω : Ω) :
    (∑ i ∈ Finset.range (τ₂ ω), f i ω) - ∑ i ∈ Finset.range (τ₁ ω), f i ω =
      ∑ i ∈ Finset.range n,
        ({ω' | τ₁ ω' ≤ i ∧ i < τ₂ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) * f i ω := by
  have h2 := hτ₂ ω; have h12 := hle ω
  rw [show (∑ i ∈ Finset.range (τ₂ ω), f i ω) - ∑ i ∈ Finset.range (τ₁ ω), f i ω =
        ∑ i ∈ Finset.Ico (τ₁ ω) (τ₂ ω), f i ω by
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ f i ω) h12, add_sub_cancel_left],
    show Finset.Ico (τ₁ ω) (τ₂ ω) = (Finset.range n).filter (fun i ↦ τ₁ ω ≤ i ∧ i < τ₂ ω) by
      ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [Set.indicator]; simp only [Set.mem_ofPred_eq]; split_ifs <;> ring

private lemma measurableSet_stopping_interval {τ₁ τ₂ : Ω → ℕ}
    (hτ₁ : S.IsDiscreteStoppingTime τ₁) (hτ₂ : S.IsDiscreteStoppingTime τ₂) {i : ℕ} (hi : i < n) :
    MeasurableSet[S.filtration (gridPt T n i)] {ω | τ₁ ω ≤ i ∧ i < τ₂ ω} := by
  rw [show {ω | τ₁ ω ≤ i ∧ i < τ₂ ω} = {ω | τ₁ ω ≤ i} ∩ {ω | τ₂ ω ≤ i}ᶜ by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]; omega]
  exact (hτ₁.2 i hi.le).inter (hτ₂.2 i hi.le).compl

private lemma memLp_schemeZ_sub_stopping {τ₁ τ₂ : Ω → ℕ}
    (hτ₁ : S.IsDiscreteStoppingTime τ₁) (hτ₂ : S.IsDiscreteStoppingTime τ₂)
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) :
    MemLp (fun ω ↦ S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω) 2 P := by
  rw [show (fun ω ↦ S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω) =
      ∑ i ∈ Finset.range n, fun ω ↦ ({ω' | τ₁ ω' ≤ i ∧ i < τ₂ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        ((S.Nhat i ω : ℝ) - S.lamHat i ω) from funext fun ω ↦ by
    simp only [Finset.sum_apply, S.schemeZ_gridPt]
    exact sum_stopping_sub_eq_sum (f := fun i ω' ↦ (S.Nhat i ω' : ℝ) - S.lamHat i ω') hτ₂.1 hle ω]
  exact memLp_finsetSum' (ε' := ℝ) _ fun i hi ↦ memLp_indicator_mul
    (S.filtration.le _ _ (S.measurableSet_stopping_interval hτ₁ hτ₂ (Finset.mem_range.mp hi)))
    ((S.memLp_Nhat (Finset.mem_range.mp hi)).sub (S.memLp_lamHat (Finset.mem_range.mp hi)))

private lemma integrable_schemeLambda_sub_stopping {τ₁ τ₂ : Ω → ℕ}
    (hτ₁ : S.IsDiscreteStoppingTime τ₁) (hτ₂ : S.IsDiscreteStoppingTime τ₂)
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) :
    Integrable
      (fun ω ↦ S.schemeLambda (gridPt T n (τ₂ ω)) ω - S.schemeLambda (gridPt T n (τ₁ ω)) ω) P := by
  rw [show (fun ω ↦ S.schemeLambda (gridPt T n (τ₂ ω)) ω - S.schemeLambda (gridPt T n (τ₁ ω)) ω) =
      ∑ i ∈ Finset.range n, fun ω ↦ ({ω' | τ₁ ω' ≤ i ∧ i < τ₂ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        S.lamHat i ω from funext fun ω ↦ by
    simp only [Finset.sum_apply, S.schemeLambda_gridPt]
    exact sum_stopping_sub_eq_sum hτ₂.1 hle ω]
  exact integrable_finsetSum' _ fun i hi ↦ integrable_indicator_mul
    (S.filtration.le _ _ (S.measurableSet_stopping_interval hτ₁ hτ₂ (Finset.mem_range.mp hi)))
    ((S.memLp_lamHat (Finset.mem_range.mp hi)).integrable one_le_two)

/-- Discrete optional stopping $L^2$-isometry for `Z^n`: for bounded discrete stopping times
`τ₁ ≤ τ₂ ≤ n`,
`𝔼[(Z_{t_{τ₂}}^n - Z_{t_{τ₁}}^n)^2] = ((k₀^n)^2 + (1 - k₀^n)^2) 𝔼[Λ_{t_{τ₂}}^n - Λ_{t_{τ₁}}^n]`. -/
theorem integral_schemeZ_sub_sq_stopping_eq {τ₁ τ₂ : Ω → ℕ}
    (hτ₁ : S.IsDiscreteStoppingTime τ₁) (hτ₂ : S.IsDiscreteStoppingTime τ₂)
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) :
    ∫ ω, (S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω) ^ 2 ∂P =
      (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        ∫ ω, (S.schemeLambda (gridPt T n (τ₂ ω)) ω -
          S.schemeLambda (gridPt T n (τ₁ ω)) ω) ∂P := by
  let c : ℝ := kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2
  let A : ℕ → Set Ω := fun i ↦ {ω | τ₁ ω ≤ i ∧ i < τ₂ ω}
  let ind : ℕ → Ω → ℝ := fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  let d : ℕ → Ω → ℝ := fun i ω ↦ (S.Nhat i ω : ℝ) - S.lamHat i ω
  have hA : ∀ i < n, MeasurableSet[S.filtration (gridPt T n i)] (A i) :=
    fun i hi ↦ S.measurableSet_stopping_interval hτ₁ hτ₂ hi
  have hind_sm : ∀ i < n, StronglyMeasurable[S.filtration (gridPt T n i)] (ind i) :=
    fun i hi ↦ stronglyMeasurable_const.indicator (hA i hi)
  have hind_sq : ∀ i ω, ind i ω ^ 2 = ind i ω := fun i ω ↦ by
    dsimp only [ind, Set.indicator]; split_ifs <;> norm_num
  have hd_L2 : ∀ i < n, MemLp (d i) 2 P := fun i hi ↦ (S.memLp_Nhat hi).sub (S.memLp_lamHat hi)
  have hind_d_L2 : ∀ i < n, MemLp (fun ω ↦ ind i ω * d i ω) 2 P := fun i hi ↦
    memLp_indicator_mul (S.filtration.le _ _ (hA i hi)) (hd_L2 i hi)
  have hind_lam_int : ∀ i ∈ Finset.range n, Integrable (fun ω ↦ ind i ω * S.lamHat i ω) P :=
    fun i hi ↦ integrable_indicator_mul (S.filtration.le _ _ (hA i (Finset.mem_range.mp hi)))
      ((S.memLp_lamHat (Finset.mem_range.mp hi)).integrable one_le_two)
  have horth : ∀ k ≤ n, ∫ ω, (∑ i ∈ Finset.range k, ind i ω * d i ω) ^ 2 ∂P =
      ∑ i ∈ Finset.range k, ∫ ω, ind i ω * (d i ω) ^ 2 ∂P := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have hk_lt : k < n := Nat.lt_of_succ_le hk
      let X : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, ind i ω * d i ω
      let Y : Ω → ℝ := fun ω ↦ ind k ω * d k ω
      have hX_eq : X = ∑ i ∈ Finset.range k, fun ω ↦ ind i ω * d i ω :=
        funext fun ω ↦ by simp [X]
      have hX_L2 : MemLp X 2 P := hX_eq ▸ memLp_finsetSum' (ε' := ℝ) _ fun i hi ↦
        hind_d_L2 i ((Finset.mem_range.mp hi).trans hk_lt)
      have hX_sm : StronglyMeasurable[S.filtration (gridPt T n k)] X := hX_eq ▸
        Finset.stronglyMeasurable_sum (Finset.range k) fun i hi ↦ by
          have hi_lt : i < k := Finset.mem_range.mp hi
          have hd_sm : StronglyMeasurable[S.filtration (gridPt T n (i + 1))] (d i) := by
            rw [show d i = fun ω ↦ S.schemeZ (gridPt T n (i + 1)) ω - S.schemeZ (gridPt T n i) ω
              from funext fun ω ↦ by
                dsimp only [d]
                rw [S.schemeZ_gridPt, S.schemeZ_gridPt, Finset.sum_range_succ, add_sub_cancel_left]]
            exact (S.stronglyAdapted_schemeZ (gridPt T n (i + 1))).sub
              ((S.stronglyAdapted_schemeZ (gridPt T n i)).mono
                (S.filtration.mono (gridPt_mono S.hT.le n (Nat.le_succ i))))
          exact ((hind_sm i (hi_lt.trans hk_lt)).mono
              (S.filtration.mono (gridPt_mono S.hT.le n hi_lt.le))).mul
            (hd_sm.mono (S.filtration.mono (gridPt_mono S.hT.le n (Nat.succ_le_of_lt hi_lt))))
      have hXind_L2 : MemLp (fun ω ↦ X ω * ind k ω) 2 P := by
        simpa [mul_comm] using memLp_indicator_mul (S.filtration.le _ _ (hA k hk_lt)) hX_L2
      have hcross_zero : ∫ ω, X ω * Y ω ∂P = 0 := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (m := S.filtration (gridPt T n k))
          (hX_sm.mul (hind_sm k hk_lt)) (hXind_L2.integrable_mul (hd_L2 k hk_lt))
          ((hd_L2 k hk_lt).integrable one_le_two)
        have hae : P[fun ω' ↦ (X ω' * ind k ω') * d k ω' |
            S.filtration (gridPt T n k)] =ᵐ[P] 0 := by
          filter_upwards [hpull, condExp_sub ((S.memLp_Nhat hk_lt).integrable one_le_two)
            ((S.memLp_lamHat hk_lt).integrable one_le_two) (S.filtration (gridPt T n k)),
            S.condExp_Nhat_eq le_rfl hk_lt] with ω hp hs hN
          have hd0 : P[d k | S.filtration (gridPt T n k)] ω = 0 := by
            change P[(fun ω' ↦ (S.Nhat k ω' : ℝ)) - S.lamHat k | S.filtration (gridPt T n k)] ω = 0
            rw [hs, Pi.sub_apply, hN, sub_self]
          rw [show P[fun ω' ↦ (X ω' * ind k ω') * d k ω' | S.filtration (gridPt T n k)] ω =
            (X ω * ind k ω) * P[d k | S.filtration (gridPt T n k)] ω from hp, hd0, mul_zero]; rfl
        rw [show (fun ω ↦ X ω * Y ω) = fun ω ↦ (X ω * ind k ω) * d k ω from
            funext fun ω ↦ by dsimp only [Y]; ring,
          ← integral_condExp (S.filtration.le (gridPt T n k)), integral_congr_ae hae]; simp
      have hY_L2 : MemLp Y 2 P := hind_d_L2 k hk_lt
      rw [show (fun ω ↦ (∑ i ∈ Finset.range (k + 1), ind i ω * d i ω) ^ 2) =
            fun ω ↦ (X ω ^ 2 + 2 * (X ω * Y ω)) + Y ω ^ 2 from
          funext fun ω ↦ by simp only [X, Y, Finset.sum_range_succ]; ring,
        integral_add (f := fun ω ↦ X ω ^ 2 + 2 * (X ω * Y ω)) (g := fun ω ↦ Y ω ^ 2)
          (hX_L2.integrable_sq.add ((hX_L2.integrable_mul hY_L2).const_mul 2)) hY_L2.integrable_sq,
        integral_add (f := fun ω ↦ X ω ^ 2) (g := fun ω ↦ 2 * (X ω * Y ω))
          hX_L2.integrable_sq ((hX_L2.integrable_mul hY_L2).const_mul 2),
        integral_const_mul, hcross_zero, mul_zero, add_zero, ih hk_lt.le, Finset.sum_range_succ,
        show (fun ω ↦ Y ω ^ 2) = fun ω ↦ ind k ω * d k ω ^ 2 from
          funext fun ω ↦ by dsimp only [Y]; rw [mul_pow, hind_sq]]
  have hdiag : ∀ i ∈ Finset.range n,
      ∫ ω, ind i ω * d i ω ^ 2 ∂P = c * ∫ ω, ind i ω * S.lamHat i ω ∂P := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.mp hi; have hm_i := S.filtration.le (gridPt T n i)
    have hpull1 := condExp_mul_of_stronglyMeasurable_left (m := S.filtration (gridPt T n i))
      (hind_sm i hi_lt) (by
        rw [show (ind i * fun x ↦ d i x ^ 2) = fun ω ↦ (ind i ω * d i ω) ^ 2 from
          funext fun ω ↦ by simp only [Pi.mul_apply, mul_pow, hind_sq]]
        exact (hind_d_L2 i hi_lt).integrable_sq) (hd_L2 i hi_lt).integrable_sq
    have hpull2 := condExp_mul_of_stronglyMeasurable_left (m := S.filtration (gridPt T n i))
      (hind_sm i hi_lt) (hind_lam_int i hi) ((S.memLp_lamHat hi_lt).integrable one_le_two)
    conv_lhs => rw [← integral_condExp hm_i]
    conv_rhs => rw [← integral_condExp hm_i, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hpull1, hpull2, S.condExp_Zhat_sq_eq le_rfl hi_lt] with ω hp1 hp2 hsq
    change P[fun ω' ↦ ind i ω' * d i ω' ^ 2 | S.filtration (gridPt T n i)] ω =
      c * P[fun ω' ↦ ind i ω' * S.lamHat i ω' | S.filtration (gridPt T n i)] ω
    rw [show P[fun ω' ↦ ind i ω' * d i ω' ^ 2 | S.filtration (gridPt T n i)] ω =
        ind i ω * P[fun ω' ↦ d i ω' ^ 2 | S.filtration (gridPt T n i)] ω from hp1, hsq,
      show P[fun ω' ↦ ind i ω' * S.lamHat i ω' | S.filtration (gridPt T n i)] ω =
        ind i ω * P[S.lamHat i | S.filtration (gridPt T n i)] ω from hp2]; ring
  rw [show (fun ω ↦ (S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω) ^ 2) =
        fun ω ↦ (∑ i ∈ Finset.range n, ind i ω * d i ω) ^ 2 from funext fun ω ↦ by
      rw [S.schemeZ_gridPt, S.schemeZ_gridPt, sum_stopping_sub_eq_sum (f := d) hτ₂.1 hle ω],
    horth n le_rfl, Finset.sum_congr rfl hdiag, ← Finset.mul_sum,
    show (fun ω ↦ S.schemeLambda (gridPt T n (τ₂ ω)) ω - S.schemeLambda (gridPt T n (τ₁ ω)) ω) =
        fun ω ↦ ∑ i ∈ Finset.range n, ind i ω * S.lamHat i ω from funext fun ω ↦ by
      rw [S.schemeLambda_gridPt, S.schemeLambda_gridPt, sum_stopping_sub_eq_sum hτ₂.1 hle ω],
    integral_finsetSum (Finset.range n) hind_lam_int]

private lemma schemeLambda_gridPt_sub_le_contModulus01 {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    {δ : ℝ} (hgap : ((b : ℝ) - (a : ℝ)) / (n : ℝ) ≤ δ) (ω : Ω) :
    S.schemeLambda (gridPt T n b) ω - S.schemeLambda (gridPt T n a) ω ≤
      contModulus01 (S.schemeLambdaD01 ω) δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  let u : I := ⟨(a : ℝ) / (n : ℝ), by positivity,
    (div_le_one hn_pos).mpr (Nat.cast_le.mpr (hab.trans hb))⟩
  let v : I := ⟨(b : ℝ) / (n : ℝ), by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hb)⟩
  have hmod := abs_sub_le_contModulus01 (S.schemeLambdaD01 ω) (show |(v : ℝ) - (u : ℝ)| ≤ δ by
    change |(b : ℝ) / (n : ℝ) - (a : ℝ) / (n : ℝ)| ≤ δ
    rwa [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hn_pos.le)])
  have h1 : S.schemeLambdaD01 ω v = S.schemeLambda (gridPt T n b) ω := by
    rw [S.schemeLambdaD01_def, flatRightInterpD01_grid _ S.hn v.2, ← S.schemeLambda_gridPt]
  have h0 : S.schemeLambdaD01 ω u = S.schemeLambda (gridPt T n a) ω := by
    rw [S.schemeLambdaD01_def, flatRightInterpD01_grid _ S.hn u.2, ← S.schemeLambda_gridPt]
  rw [h1, h0] at hmod
  exact (le_abs_self _).trans hmod

/-- Aldous stopping-time tail inequality: for bounded discrete stopping times `τ₁ ≤ τ₂ ≤ n` with
`t_{τ₂}^n - t_{τ₁}^n ≤ δ T` and any `ε > 0`,
`ℙ(|Z_{t_{τ₂}}^n - Z_{t_{τ₁}}^n| > ε) ≤ (((k₀^n)^2 + (1 - k₀^n)^2) / ε^2) 𝔼[w(Λ^n, δ)]`. -/
theorem measureReal_abs_schemeZ_sub_stopping_gt_le {τ₁ τ₂ : Ω → ℕ}
    (hτ₁ : S.IsDiscreteStoppingTime τ₁) (hτ₂ : S.IsDiscreteStoppingTime τ₂)
    (hle : ∀ ω, τ₁ ω ≤ τ₂ ω) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ ω, gridPt T n (τ₂ ω) - gridPt T n (τ₁ ω) ≤ δ * T)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω|} ≤
      ((kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) / ε ^ 2) *
        ∫ ω, contModulus01 (S.schemeLambdaD01 ω) δ ∂P := by
  have hP_le := measureReal_le_integral_sq_div
    (E := {ω | ε < |S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω|})
    hε (S.memLp_schemeZ_sub_stopping hτ₁ hτ₂ hle).integrable_sq fun ω hω ↦ by
      have hω' : ε < |S.schemeZ (gridPt T n (τ₂ ω)) ω - S.schemeZ (gridPt T n (τ₁ ω)) ω| := hω
      change ε ^ 2 ≤ _; rw [← sq_abs (_ - _)]; nlinarith
  have hL_le := integral_mono (S.integrable_schemeLambda_sub_stopping hτ₁ hτ₂ hle)
    ((S.memLp_contModulus01_schemeLambdaD01 hδ).integrable one_le_two) fun ω ↦
      S.schemeLambda_gridPt_sub_le_contModulus01 (hle ω) (hτ₂.1 ω) (le_of_mul_le_mul_right (by
        have hT_mul : (((τ₂ ω : ℝ) - (τ₁ ω : ℝ)) / (n : ℝ)) * T =
            gridPt T n (τ₂ ω) - gridPt T n (τ₁ ω) := by simp only [gridPt_def]; ring
        exact hT_mul.symm ▸ hdiff ω) S.hT) ω
  rw [S.integral_schemeZ_sub_sq_stopping_eq hτ₁ hτ₂ hle, mul_div_right_comm] at hP_le
  exact hP_le.trans (mul_le_mul_of_nonneg_left hL_le (by positivity))

private lemma integral_sup_schemeZ_sub_sq_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ∫ ω, ((Finset.range (b - a + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos (b - a))⟩
        (fun j ↦ |S.schemeZ (gridPt T n (a + j)) ω - S.schemeZ (gridPt T n a) ω|)) ^ 2 ∂P ≤
      4 * (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        ∫ ω, (S.schemeLambda (gridPt T n b) ω - S.schemeLambda (gridPt T n a) ω) ∂P := by
  have ha : a ≤ n := hab.trans hb
  let τ : ℕ → Icc (0 : ℝ) T := fun k ↦
    ⟨gridPt T n (min (a + k) b), gridPt_nonneg S.hT.le n _,
      gridPt_le_T S.hT.le S.hn ((min_le_right _ b).trans hb)⟩
  let 𝒢 : Filtration ℕ m := ⟨fun k ↦ S.filtration (τ k).1,
    fun i j hij ↦ S.filtration.mono (gridPt_mono S.hT.le n
      (min_le_min_right b (Nat.add_le_add_left hij a))), fun k ↦ S.filtration.le (τ k).1⟩
  let M : ℕ → Ω → ℝ := fun k ω ↦ S.schemeZ (τ k).1 ω - S.schemeZ (gridPt T n a) ω
  have hZa_sm : ∀ k, StronglyMeasurable[𝒢 k] (S.schemeZ (gridPt T n a)) := fun k ↦
    (S.stronglyAdapted_schemeZ (gridPt T n a)).mono
      (S.filtration.mono (gridPt_mono S.hT.le n (le_min (Nat.le_add_right a k) hab)))
  have hM : Martingale M 𝒢 P := ⟨fun k ↦ (S.martingale_schemeZ.1.1 (τ k)).sub (hZa_sm k),
    fun i j hij ↦ by
      have hZ0 := condExp_of_stronglyMeasurable (𝒢.le i) (hZa_sm i)
        ((S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn ha)).integrable one_le_two)
      filter_upwards [condExp_sub ((S.memLp_schemeZ (τ j).2.2).integrable one_le_two)
          ((S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn ha)).integrable one_le_two) (𝒢 i),
        S.martingale_schemeZ.1.2 (τ i) (τ j)
          (gridPt_mono S.hT.le n (min_le_min_right b (Nat.add_le_add_left hij a)))] with ω hs hm'
      change P[S.schemeZ (τ j).1 - S.schemeZ (gridPt T n a) | 𝒢 i] ω = M i ω
      rw [hs, Pi.sub_apply, hm', hZ0]⟩
  have hMb_eq : M (b - a) = fun ω ↦ S.schemeZ (gridPt T n b) ω - S.schemeZ (gridPt T n a) ω :=
    funext fun ω ↦ by dsimp only [M, τ]; rw [Nat.add_sub_cancel' hab, min_self]
  have hdoob := hM.integral_sq_partialSups_norm_le (b - a)
    (hMb_eq ▸ (S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn hb)).sub
      (S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn ha)))
  have hsup_eq : ∀ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) (b - a) ω =
      (Finset.range (b - a + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos (b - a))⟩
        (fun j ↦ |S.schemeZ (gridPt T n (a + j)) ω - S.schemeZ (gridPt T n a) ω|) := fun ω ↦ by
    rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
    refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.succ_pos (b - a))⟩ rfl fun k hk ↦ ?_
    have hk_le : a + k ≤ b := by have := Finset.mem_range.mp hk; omega
    simp [M, τ, min_eq_left hk_le, Real.norm_eq_abs]
  simp_rw [hsup_eq, show ∀ ω, ‖M (b - a) ω‖ ^ 2 =
    (S.schemeZ (gridPt T n b) ω - S.schemeZ (gridPt T n a) ω) ^ 2 from
    fun ω ↦ by rw [hMb_eq, Real.norm_eq_abs, sq_abs]] at hdoob
  exact hdoob.trans_eq (by
    rw [S.integral_schemeZ_sub_sq_stopping_eq (S.isDiscreteStoppingTime_const ha)
      (S.isDiscreteStoppingTime_const hb) (fun _ ↦ hab), ← mul_assoc])

/-- Left-endpoint Doob `L²` maximal inequality for `Z^n` on `{0, …, m_idx}` (`m_idx ≤ n`). -/
theorem integral_sup_schemeZ_left_sq_le {m_idx : ℕ} (hm : m_idx ≤ n) :
    ∫ ω, ((Finset.range (m_idx + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m_idx)⟩
        (fun j ↦ |S.schemeZ (gridPt T n j) ω|)) ^ 2 ∂P ≤
      4 * (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        ∫ ω, S.schemeLambda (gridPt T n m_idx) ω ∂P := by
  simpa only [Nat.sub_zero, zero_add, gridPt_zero, S.schemeZ_zero, S.schemeLambda_zero, sub_zero]
    using S.integral_sup_schemeZ_sub_sq_le (Nat.zero_le m_idx) hm

/-- Right-endpoint Doob `L²` maximal inequality for `Z^n - Z_{t_{m₀}}^n` on `{m₀, …, n}`
(`m₀ ≤ n`). -/
theorem integral_sup_schemeZ_right_sq_le {m₀ : ℕ} (hm₀ : m₀ ≤ n) :
    ∫ ω, ((Finset.range (n - m₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos (n - m₀))⟩
        (fun j ↦ |S.schemeZ (gridPt T n (m₀ + j)) ω - S.schemeZ (gridPt T n m₀) ω|)) ^ 2 ∂P ≤
      4 * (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
        ∫ ω, (S.schemeLambda T ω - S.schemeLambda (gridPt T n m₀) ω) ∂P := by
  simpa only [gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)]
    using S.integral_sup_schemeZ_sub_sq_le hm₀ le_rfl

private def exitStop (S : HawkesIviScheme P T g₀ K n) (η : ℝ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | k + 1, ω =>
    let s := (Finset.Ioc (exitStop S η k ω) n).filter
      (fun i ↦ η / 2 < |S.schemeZ (gridPt T n i) ω -
        S.schemeZ (gridPt T n (exitStop S η k ω)) ω|)
    if h : s.Nonempty then s.min' h else n

private lemma exitStop_le_n (η : ℝ) : ∀ k ω, exitStop S η k ω ≤ n
  | 0, _ => Nat.zero_le n
  | k + 1, ω => by
    dsimp only [exitStop]; split_ifs with h
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
    · exact le_rfl

private lemma exitStop_mono_step (η : ℝ) (k : ℕ) (ω : Ω) :
    exitStop S η k ω ≤ exitStop S η (k + 1) ω := by
  dsimp only [exitStop]; split_ifs with h
  · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1.le
  · exact S.exitStop_le_n η k ω

private lemma exitStop_abs_le_of_lt {η : ℝ} (hη : 0 ≤ η) (k : ℕ) (ω : Ω) {i : ℕ}
    (h1 : exitStop S η k ω ≤ i) (h2 : i < exitStop S η (k + 1) ω) :
    |S.schemeZ (gridPt T n i) ω - S.schemeZ (gridPt T n (exitStop S η k ω)) ω| ≤ η / 2 := by
  rcases eq_or_lt_of_le h1 with rfl | h1_lt
  · simp [sub_self, abs_zero]; linarith
  · by_contra! hgt
    have hi_mem : i ∈ (Finset.Ioc (exitStop S η k ω) n).filter
        (fun j ↦ η / 2 < |S.schemeZ (gridPt T n j) ω -
          S.schemeZ (gridPt T n (exitStop S η k ω)) ω|) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨h1_lt, h2.le.trans (S.exitStop_le_n η (k + 1) ω)⟩, hgt⟩
    have : exitStop S η (k + 1) ω ≤ i := by
      dsimp only [exitStop]; split_ifs with hne
      · exact Finset.min'_le _ i hi_mem
      · exact absurd ⟨i, hi_mem⟩ hne
    omega

private lemma isDiscreteStoppingTime_exitStop (S : HawkesIviScheme P T g₀ K n) (η : ℝ) :
    ∀ k : ℕ, S.IsDiscreteStoppingTime (exitStop S η k)
  | 0 => S.isDiscreteStoppingTime_const (Nat.zero_le n)
  | k + 1 => by
    have ih := isDiscreteStoppingTime_exitStop S η k
    refine ⟨S.exitStop_le_n η (k + 1), fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le hj with hj_eq | hj_lt
    · convert @MeasurableSet.univ Ω (S.filtration (gridPt T n j)) using 1
      ext ω; simp [hj_eq, S.exitStop_le_n η (k + 1) ω]
    · rw [show {ω | exitStop S η (k + 1) ω ≤ j} = ⋃ a ∈ Finset.range (j + 1),
          ({ω | exitStop S η k ω = a} ∩ ⋃ i ∈ Finset.Ioc a j,
            {ω | η / 2 < |S.schemeZ (gridPt T n i) ω - S.schemeZ (gridPt T n a) ω|}) by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
          Finset.mem_Ioc]
        refine ⟨fun hle ↦ ?_, ?_⟩
        · have hlt_n : exitStop S η (k + 1) ω < n := hle.trans_lt hj_lt
          dsimp only [exitStop] at hle hlt_n; split_ifs at hle hlt_n with hne
          · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
            exact ⟨exitStop S η k ω, by have := (Finset.mem_Ioc.mp hmem.1).1; omega, rfl,
              _, ⟨(Finset.mem_Ioc.mp hmem.1).1, hle⟩, hmem.2⟩
          · omega
        · rintro ⟨a, _, rfl, i, ⟨hai, hij⟩, hgt⟩
          have hi_mem : i ∈ (Finset.Ioc (exitStop S η k ω) n).filter
              (fun l ↦ η / 2 < |S.schemeZ (gridPt T n l) ω -
                S.schemeZ (gridPt T n (exitStop S η k ω)) ω|) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hai, hij.trans hj⟩, hgt⟩
          dsimp only [exitStop]; split_ifs with hne
          · exact (Finset.min'_le _ i hi_mem).trans hij
          · exact absurd ⟨i, hi_mem⟩ hne]
      refine Finset.measurableSet_biUnion _ fun a ha ↦ ?_
      have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      refine (S.filtration.mono (gridPt_mono S.hT.le n ha_le) _
        (S.isDiscreteStoppingTime_measurableSet_eq ih (ha_le.trans hj))).inter
        (Finset.measurableSet_biUnion _ fun i hi ↦ (continuous_abs.measurable.comp
          (((S.stronglyAdapted_schemeZ (gridPt T n i)).mono
            (S.filtration.mono (gridPt_mono S.hT.le n (Finset.mem_Ioc.mp hi).2))).sub
            ((S.stronglyAdapted_schemeZ (gridPt T n a)).mono
              (S.filtration.mono (gridPt_mono S.hT.le n ha_le)))).measurable) measurableSet_Ioi)

private lemma measureReal_exitStop_lt_n_le {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 1 ≤ M) :
    P.real {ω | exitStop S η M ω < n} ≤
      (4 / ((M : ℝ) * η ^ 2)) * ∫ ω, (S.schemeZ T ω) ^ 2 ∂P := by
  let D : ℕ → Ω → ℝ := fun k ω ↦ (S.schemeZ (gridPt T n (exitStop S η (k + 1) ω)) ω -
    S.schemeZ (gridPt T n (exitStop S η k ω)) ω) ^ 2
  have hD_int : ∀ k, Integrable (D k) P := fun k ↦
    (S.memLp_schemeZ_sub_stopping (isDiscreteStoppingTime_exitStop S η k)
      (isDiscreteStoppingTime_exitStop S η (k + 1)) (S.exitStop_mono_step η k)).integrable_sq
  have hsub : {ω | exitStop S η M ω < n} ⊆
      {ω | (M : ℝ) * (η / 2) ^ 2 ≤ ∑ k ∈ Finset.range M, D k ω} := fun ω hω ↦ by
    have hterm : ∀ k ∈ Finset.range M, (η / 2) ^ 2 ≤ D k ω := fun k hk ↦ by
      have hlt : exitStop S η (k + 1) ω < n :=
        ((monotone_nat_of_le_succ fun j ↦ S.exitStop_mono_step η j ω)
          (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_lt hω
      have hgt : η / 2 < |S.schemeZ (gridPt T n (exitStop S η (k + 1) ω)) ω -
          S.schemeZ (gridPt T n (exitStop S η k ω)) ω| := by
        dsimp only [exitStop] at hlt ⊢; split_ifs at hlt ⊢ with h
        · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
        · omega
      dsimp only [D]; rw [← sq_abs (_ - _)]; nlinarith
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hsum_eq : ∫ ω, ∑ k ∈ Finset.range M, D k ω ∂P ≤ ∫ ω, (S.schemeZ T ω) ^ 2 ∂P := by
    rw [integral_finsetSum (Finset.range M) fun k _ ↦ hD_int k,
      Finset.sum_congr rfl fun k _ ↦ S.integral_schemeZ_sub_sq_stopping_eq
        (isDiscreteStoppingTime_exitStop S η k) (isDiscreteStoppingTime_exitStop S η (k + 1))
        (S.exitStop_mono_step η k),
      ← Finset.mul_sum, ← integral_finsetSum (Finset.range M) fun k _ ↦
        S.integrable_schemeLambda_sub_stopping (isDiscreteStoppingTime_exitStop S η k)
          (isDiscreteStoppingTime_exitStop S η (k + 1)) (S.exitStop_mono_step η k)]
    have hZT := S.integral_schemeZ_sub_sq_stopping_eq
      (S.isDiscreteStoppingTime_const (Nat.zero_le n))
      (S.isDiscreteStoppingTime_const le_rfl) (fun _ ↦ Nat.zero_le n)
    simp only [gridPt_zero, gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn),
      S.schemeZ_zero, S.schemeLambda_zero, sub_zero] at hZT
    rw [show (fun ω ↦ ∑ k ∈ Finset.range M,
          (S.schemeLambda (gridPt T n (exitStop S η (k + 1) ω)) ω -
            S.schemeLambda (gridPt T n (exitStop S η k ω)) ω)) =
        fun ω ↦ S.schemeLambda (gridPt T n (exitStop S η M ω)) ω from funext fun ω ↦ by
      rw [Finset.sum_range_sub (fun k ↦ S.schemeLambda (gridPt T n (exitStop S η k ω)) ω) M]
      simp [exitStop, gridPt_zero, S.schemeLambda_zero], hZT]
    exact mul_le_mul_of_nonneg_left (integral_mono (by
        simpa [gridPt_zero, S.schemeLambda_zero] using S.integrable_schemeLambda_sub_stopping
          (S.isDiscreteStoppingTime_const (Nat.zero_le n))
          (isDiscreteStoppingTime_exitStop S η M) (fun _ ↦ Nat.zero_le _))
      ((S.memLp_schemeLambda le_rfl).integrable one_le_two) fun ω ↦ S.monotoneOn_schemeLambda ω
        ⟨gridPt_nonneg S.hT.le n _, gridPt_le_T S.hT.le S.hn (S.exitStop_le_n η M ω)⟩
        ⟨S.hT.le, le_rfl⟩ (gridPt_le_T S.hT.le S.hn (S.exitStop_le_n η M ω))) (by positivity)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    (le_trans (b := (∫ ω, (S.schemeZ T ω) ^ 2 ∂P) / ((M : ℝ) * (η / 2) ^ 2)) ?_ (le_of_eq (by
      field_simp [hM_pos.ne', hη.ne']; ring)))
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _) (integrable_finsetSum (Finset.range M) fun k _ ↦ hD_int k) _).trans hsum_eq

private lemma skorokhodModulus3_schemeZD01_subset {η δ : ℝ} (hη : 0 < η) (_hδ : 0 < δ) (M : ℕ) :
    let L : ℕ := ⌊3 * δ * (n : ℝ)⌋₊ + 1
    {ω | η < skorokhodModulus3 (S.schemeZD01 ω) (3 * δ)} ⊆ {ω | exitStop S η M ω < n} ∪
      ⋃ k ∈ Finset.range M, {ω | η / 2 < |S.schemeZ (gridPt T n
        (min (exitStop S η (k + 1) ω) (min n (exitStop S η k ω + L)))) ω -
          S.schemeZ (gridPt T n (exitStop S η k ω)) ω|} := by
  intro L ω hω
  by_cases hM : exitStop S η M ω < n
  · exact Or.inl hM
  · right
    have hM_eq : exitStop S η M ω = n := le_antisymm (S.exitStop_le_n η M ω) (not_lt.mp hM)
    obtain ⟨t₁, t, t₂, h1, h2, hgap, hmin⟩ : ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧
        (t₂ : ℝ) - (t₁ : ℝ) ≤ 3 * δ ∧
        η < min |S.schemeZD01 ω t - S.schemeZD01 ω t₁| |S.schemeZD01 ω t₂ - S.schemeZD01 ω t| := by
      by_contra! hall; exact (not_le.mpr hω) (skorokhodModulus3_le hη.le hall)
    rw [S.schemeZD01_def, flatRightInterpD01_apply, flatRightInterpD01_apply,
      flatRightInterpD01_apply, ← S.schemeZ_gridPt, ← S.schemeZ_gridPt, ← S.schemeZ_gridPt,
      lt_min_iff] at hmin
    set i₁ := ⌊(n : ℝ) * (t₁ : ℝ)⌋₊; set i := ⌊(n : ℝ) * (t : ℝ)⌋₊; set i₂ := ⌊(n : ℝ) * (t₂ : ℝ)⌋₊
    have hi1_le : i₁ ≤ i := Nat.floor_mono (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))
    have hi_le : i ≤ i₂ := Nat.floor_mono (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
    have hi2_n : i₂ ≤ n := floor_mul_I_le t₂
    have hi1_lt : i₁ < i := lt_of_le_of_ne hi1_le fun h ↦ by
      have := hmin.1; rw [h, sub_self, abs_zero] at this; linarith
    have hi_lt : i < i₂ := lt_of_le_of_ne hi_le fun h ↦ by
      have := hmin.2; rw [h, sub_self, abs_zero] at this; linarith
    have hi2_add : i₂ ≤ i₁ + L := by
      have h_i2 : (i₂ : ℝ) ≤ (n : ℝ) * (t₂ : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t₂.2.1)
      have h_i1 : (n : ℝ) * (t₁ : ℝ) < (i₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h_fl : 3 * δ * (n : ℝ) < (⌊3 * δ * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have : i₂ < i₁ + L + 1 := by
        exact_mod_cast (show (i₂ : ℝ) < ((i₁ + L : ℕ) : ℝ) + 1 by
          dsimp only [L]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      omega
    have hex_r : ∃ r ≤ M, i₁ < exitStop S η r ω := ⟨M, le_rfl, by omega⟩
    let r := Nat.find hex_r
    have hr : r ≤ M ∧ i₁ < exitStop S η r ω := Nat.find_spec hex_r
    have hr_pos : 0 < r := by
      by_contra! h0; have := hr.2; rw [Nat.le_zero.mp h0] at this; simp [exitStop] at this
    let k := r - 1; have hk1 : k + 1 = r := Nat.sub_add_cancel hr_pos
    have hk_le : exitStop S η k ω ≤ i₁ := by
      by_contra! hgt; exact Nat.find_min hex_r (show k < r by omega) ⟨by omega, hgt⟩
    have hsk1_le : exitStop S η (k + 1) ω ≤ i := by
      by_contra! hgt
      have := S.exitStop_abs_le_of_lt hη.le k ω hk_le (hi1_lt.trans hgt)
      have := S.exitStop_abs_le_of_lt hη.le k ω (hk_le.trans hi1_lt.le) hgt
      have htri := abs_sub_le (S.schemeZ (gridPt T n i) ω)
        (S.schemeZ (gridPt T n (exitStop S η k ω)) ω) (S.schemeZ (gridPt T n i₁) ω)
      rw [abs_sub_comm (S.schemeZ (gridPt T n (exitStop S η k ω)) ω)] at htri; linarith [hmin.1]
    have hk1_lt_M : k + 1 < M := lt_of_le_of_ne (by omega) fun h ↦ by
      rw [h, hM_eq] at hsk1_le; omega
    let m' := k + 1
    have hi1_sm' : i₁ < exitStop S η m' ω := by dsimp only [m']; rw [hk1]; exact hr.2
    let F := (Finset.Ioc (exitStop S η m' ω) n).filter
      (fun j ↦ η / 2 < |S.schemeZ (gridPt T n j) ω - S.schemeZ (gridPt T n (exitStop S η m' ω)) ω|)
    obtain ⟨j₀, hj₀, hj₀_le⟩ : ∃ j ∈ F, j ≤ i₂ := by
      by_cases hci : η / 2 < |S.schemeZ (gridPt T n i) ω -
          S.schemeZ (gridPt T n (exitStop S η m' ω)) ω|
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hsk1_le fun h ↦ by
          rw [h, sub_self, abs_zero] at hci; linarith, hi_le.trans hi2_n⟩, hci⟩, hi_le⟩
      · have htri := abs_sub_le (S.schemeZ (gridPt T n i₂) ω)
          (S.schemeZ (gridPt T n (exitStop S η m' ω)) ω) (S.schemeZ (gridPt T n i) ω)
        rw [abs_sub_comm (S.schemeZ (gridPt T n (exitStop S η m' ω)) ω)] at htri
        exact ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hsk1_le.trans_lt hi_lt, hi2_n⟩,
          by linarith [not_lt.mp hci, hmin.2]⟩, le_rfl⟩
    have hsm'1 : exitStop S η (m' + 1) ω ≤ i₂ ∧
        η / 2 < |S.schemeZ (gridPt T n (exitStop S η (m' + 1) ω)) ω -
          S.schemeZ (gridPt T n (exitStop S η m' ω)) ω| := by
      dsimp only [exitStop]; split_ifs with hne
      · exact ⟨(Finset.min'_le _ j₀ hj₀).trans hj₀_le,
          (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
      · exact absurd ⟨j₀, hj₀⟩ hne
    refine Set.mem_iUnion₂.mpr ⟨m', Finset.mem_range.mpr hk1_lt_M, ?_⟩
    change η / 2 < _
    rw [min_eq_left (le_min (S.exitStop_le_n η (m' + 1) ω) (by omega))]; exact hsm'1.2

private lemma measureReal_sup_schemeZ_sub_gt_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    {M₀ δ : ℝ} (hM₀ : 0 < M₀) (hδ : 0 ≤ δ) (hgap : ((b : ℝ) - (a : ℝ)) / (n : ℝ) ≤ δ)
    {E : Set Ω} (hE : E ⊆ {ω | M₀ < (Finset.range (b - a + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos (b - a))⟩
      (fun j ↦ |S.schemeZ (gridPt T n (a + j)) ω - S.schemeZ (gridPt T n a) ω|)}) :
    P.real E ≤ (4 / M₀ ^ 2) * ∫ ω, contModulus01 (S.schemeLambdaD01 ω) δ ∂P := by
  have ha : a ≤ n := hab.trans hb
  have hne : (Finset.range (b - a + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let Ssup : Ω → ℝ := fun ω ↦ (Finset.range (b - a + 1)).sup' hne
    (fun j ↦ |S.schemeZ (gridPt T n (a + j)) ω - S.schemeZ (gridPt T n a) ω|)
  have hSsup_L2 : MemLp Ssup 2 P := by
    rw [show Ssup = (Finset.range (b - a + 1)).sup' hne
        (fun j ω ↦ |S.schemeZ (gridPt T n (a + j)) ω - S.schemeZ (gridPt T n a) ω|) from
      funext fun ω ↦ (Finset.sup'_apply (H := hne)
        (f := fun j ω ↦ |S.schemeZ (gridPt T n (a + j)) ω - S.schemeZ (gridPt T n a) ω|) ω).symm]
    exact Finset.sup'_induction hne _ (p := fun g ↦ MemLp g 2 P) (fun _ hf _ hg ↦ hf.sup hg)
      fun j hj ↦ ((S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn
        (by have := Finset.mem_range.mp hj; omega))).sub
        (S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn ha))).abs
  have hLam_le : ∫ ω, (S.schemeLambda (gridPt T n b) ω - S.schemeLambda (gridPt T n a) ω) ∂P ≤
      ∫ ω, contModulus01 (S.schemeLambdaD01 ω) δ ∂P :=
    integral_mono (((S.memLp_schemeLambda (gridPt_le_T S.hT.le S.hn hb)).sub
      (S.memLp_schemeLambda (gridPt_le_T S.hT.le S.hn ha))).integrable one_le_two)
      ((S.memLp_contModulus01_schemeLambdaD01 hδ).integrable one_le_two)
      (S.schemeLambda_gridPt_sub_le_contModulus01 hab hb hgap)
  have hLam_nn : 0 ≤ ∫ ω, (S.schemeLambda (gridPt T n b) ω - S.schemeLambda (gridPt T n a) ω) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (S.monotoneOn_schemeLambda ω
      ⟨gridPt_nonneg S.hT.le _ _, gridPt_le_T S.hT.le S.hn ha⟩
      ⟨gridPt_nonneg S.hT.le _ _, gridPt_le_T S.hT.le S.hn hb⟩ (gridPt_mono S.hT.le n hab))
  have hc_le1 := S.kernelWeight_quadCoeff_le_one
  refine ((measureReal_le_integral_sq_div hM₀ hSsup_L2.integrable_sq fun ω hω ↦ by
    have hgt : M₀ < Ssup ω := hE hω; change M₀ ^ 2 ≤ Ssup ω ^ 2; nlinarith).trans
    (div_le_div_of_nonneg_right (S.integral_sup_schemeZ_sub_sq_le hab hb) (sq_nonneg M₀))).trans ?_
  calc _ ≤ (4 * 1 * ∫ ω, (S.schemeLambda (gridPt T n b) ω -
            S.schemeLambda (gridPt T n a) ω) ∂P) / M₀ ^ 2 := by gcongr
    _ = (4 / M₀ ^ 2) * ∫ ω, (S.schemeLambda (gridPt T n b) ω -
          S.schemeLambda (gridPt T n a) ω) ∂P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLam_le (by positivity)

private lemma measureReal_left_endpoint_schemeZD01_le {M₀ δ₀ : ℝ} (hM₀ : 0 < M₀) (hδ₀ : 0 < δ₀) :
    P.real {ω | ∃ s : I, (s : ℝ) < 2 * δ₀ ∧ M₀ < |S.schemeZD01 ω s - S.schemeZD01 ω 0|} ≤
      (4 / M₀ ^ 2) * ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  let b : ℕ := min n ⌊2 * δ₀ * (n : ℝ)⌋₊
  refine S.measureReal_sup_schemeZ_sub_gt_le (Nat.zero_le b) (min_le_left _ _) hM₀ (by positivity)
    (by
      rw [Nat.cast_zero, sub_zero, div_le_iff₀ hn_pos]
      have : (b : ℝ) ≤ (⌊2 * δ₀ * (n : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have : (⌊2 * δ₀ * (n : ℝ)⌋₊ : ℝ) ≤ 2 * δ₀ * (n : ℝ) := Nat.floor_le (by positivity)
      nlinarith) ?_
  rintro ω ⟨s, hs, hgt⟩
  rw [S.schemeZD01_def, flatRightInterpD01_zero, flatRightInterpD01_apply, Finset.sum_range_zero,
    ← S.schemeZ_gridPt] at hgt
  have hle : ⌊(n : ℝ) * (s : ℝ)⌋₊ ≤ b := le_min (floor_mul_I_le s) (Nat.floor_mono (by nlinarith))
  exact hgt.trans_le (by
    simpa only [zero_add, gridPt_zero, S.schemeZ_zero, sub_zero] using
      Finset.le_sup' (f := fun j ↦ |S.schemeZ (gridPt T n (0 + j)) ω - S.schemeZ (gridPt T n 0) ω|)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega))))

private lemma measureReal_right_endpoint_schemeZD01_le {M₀ δ₀ : ℝ} (hM₀ : 0 < M₀)
    (hδ₀ : 0 < δ₀) (hδ4 : δ₀ < 1 / 4) (hinv : (1 : ℝ) / (n : ℝ) ≤ δ₀) :
    let s1 : I := ⟨1 - 4 * δ₀, by linarith, by linarith⟩
    P.real {ω | ∃ s : I, 1 - 4 * δ₀ ≤ (s : ℝ) ∧ s < 1 ∧
        M₀ < |S.schemeZD01 ω s - S.schemeZD01 ω s1|} ≤
      (4 / M₀ ^ 2) * ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P := by
  intro s1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  let m₀ : ℕ := ⌊(n : ℝ) * (s1 : ℝ)⌋₊
  refine S.measureReal_sup_schemeZ_sub_gt_le (floor_mul_I_le s1) le_rfl hM₀ (by positivity) (by
    have := (div_lt_div_iff_of_pos_right hn_pos).mpr (Nat.lt_floor_add_one ((n : ℝ) * (1 - 4 * δ₀)))
    have : (n : ℝ) * (1 - 4 * δ₀) / (n : ℝ) = 1 - 4 * δ₀ := mul_div_cancel_left₀ _ hn_pos.ne'
    have : ((m₀ : ℝ) + 1) / (n : ℝ) = (m₀ : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
    have : ((n : ℝ) - (m₀ : ℝ)) / (n : ℝ) = 1 - (m₀ : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith) ?_
  rintro ω ⟨s, hs1, _, hgt⟩
  rw [S.schemeZD01_def, flatRightInterpD01_apply, flatRightInterpD01_apply,
    ← S.schemeZ_gridPt, ← S.schemeZ_gridPt] at hgt
  have hm₀_fl : m₀ ≤ ⌊(n : ℝ) * (s : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _))
  have hfl_n : ⌊(n : ℝ) * (s : ℝ)⌋₊ ≤ n := floor_mul_I_le s
  refine hgt.trans_le (by
    rw [← Nat.add_sub_cancel' hm₀_fl]
    exact Finset.le_sup'
      (f := fun l ↦ |S.schemeZ (gridPt T n (m₀ + l)) ω - S.schemeZ (gridPt T n m₀) ω|)
      (Finset.mem_range.mpr (by omega)))

private lemma measureReal_skorokhodModulus3_schemeZD01_le {M₀ δ₀ : ℝ} (hM₀ : 0 < M₀)
    (hδ₀ : 0 < δ₀) (hinv : (1 : ℝ) / (n : ℝ) ≤ δ₀) {M : ℕ} (hM : 1 ≤ M) :
    P.real {ω | M₀ < skorokhodModulus3 (S.schemeZD01 ω) (3 * δ₀)} ≤
      (4 / ((M : ℝ) * M₀ ^ 2)) * (∫ ω, (supAbsFunctional (S.schemeZD01 ω)) ^ 2 ∂P) +
        (M : ℝ) * (4 / M₀ ^ 2) * ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr S.hn
  let L : ℕ := ⌊3 * δ₀ * (n : ℝ)⌋₊ + 1
  have hunion : P.real {ω | M₀ < skorokhodModulus3 (S.schemeZD01 ω) (3 * δ₀)} ≤
      P.real {ω | exitStop S M₀ M ω < n} + ∑ j ∈ Finset.range M,
        P.real {ω | M₀ / 2 < |S.schemeZ (gridPt T n
            (min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L)))) ω -
          S.schemeZ (gridPt T n (exitStop S M₀ j ω)) ω|} :=
    ((measureReal_mono (S.skorokhodModulus3_schemeZD01_subset hM₀ hδ₀ M)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
  have hfirst := (S.measureReal_exitStop_lt_n_le hM₀ hM).trans (mul_le_mul_of_nonneg_left
    (integral_mono (S.memLp_schemeZ le_rfl).integrable_sq
      S.memLp_supAbsFunctional_schemeZD01.integrable_sq fun ω ↦ by
        have hZ : |S.schemeZ T ω| ≤ supAbsFunctional (S.schemeZD01 ω) := by
          rw [S.supAbsFunctional_schemeZD01]
          have hle := Finset.le_sup' (f := fun j ↦ |S.schemeZ (gridPt T n j) ω|)
            (Finset.mem_range.mpr (Nat.lt_succ_self n))
          rwa [gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)] at hle
        rw [← sq_abs (S.schemeZ T ω)]; nlinarith [abs_nonneg (S.schemeZ T ω)]) (by positivity))
  have hc_le1 := S.kernelWeight_quadCoeff_le_one
  have hEL_nn : 0 ≤ ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P :=
    integral_nonneg fun _ ↦ contModulus01_nonneg _ _
  have hterm : ∀ j ∈ Finset.range M, P.real {ω | M₀ / 2 < |S.schemeZ (gridPt T n
          (min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L)))) ω -
        S.schemeZ (gridPt T n (exitStop S M₀ j ω)) ω|} ≤
      (4 / M₀ ^ 2) * ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P := fun j _ ↦ by
    have hτ₁ := isDiscreteStoppingTime_exitStop S M₀ j
    have hτ₂ := S.isDiscreteStoppingTime_min (isDiscreteStoppingTime_exitStop S M₀ (j + 1))
      (S.isDiscreteStoppingTime_min_add hτ₁ L)
    have hdiff : ∀ ω, gridPt T n (min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L))) -
        gridPt T n (exitStop S M₀ j ω) ≤ (5 * δ₀) * T := fun ω ↦ by
      have hsub : ((min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L)) : ℕ) : ℝ) -
          (exitStop S M₀ j ω : ℝ) ≤ (L : ℝ) := by
        have : ((min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L)) : ℕ) : ℝ) ≤
            (exitStop S M₀ j ω : ℝ) + (L : ℝ) := by
          exact_mod_cast ((min_le_right _ _).trans (min_le_right _ _) :
            min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L)) ≤ exitStop S M₀ j ω + L)
        linarith
      have hL : (L : ℝ) / (n : ℝ) ≤ 5 * δ₀ := by
        have : (⌊3 * δ₀ * (n : ℝ)⌋₊ : ℝ) ≤ 3 * δ₀ * (n : ℝ) := Nat.floor_le (by positivity)
        have : (L : ℝ) / (n : ℝ) = (⌊3 * δ₀ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
          dsimp only [L]; push_cast; ring
        have : (⌊3 * δ₀ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤ 3 * δ₀ := by rw [div_le_iff₀ hn_pos]; linarith
        linarith
      rw [show gridPt T n (min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L))) -
        gridPt T n (exitStop S M₀ j ω) =
        (((min (exitStop S M₀ (j + 1) ω) (min n (exitStop S M₀ j ω + L)) : ℕ) : ℝ) -
          (exitStop S M₀ j ω : ℝ)) / (n : ℝ) * T by simp only [gridPt_def]; ring]
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right hsub hn_pos.le).trans hL) S.hT.le
    calc P.real _ ≤ ((kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) / (M₀ / 2) ^ 2) *
            ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P :=
          S.measureReal_abs_schemeZ_sub_stopping_gt_le hτ₁ hτ₂ (fun ω ↦
            le_min (S.exitStop_mono_step M₀ j ω) (le_min (S.exitStop_le_n M₀ j ω)
              (Nat.le_add_right _ L))) (by positivity) hdiff (half_pos hM₀)
      _ ≤ (1 / (M₀ / 2) ^ 2) * ∫ ω, contModulus01 (S.schemeLambdaD01 ω) (5 * δ₀) ∂P := by gcongr
      _ = _ := by congr 1; field_simp [hM₀.ne']; ring
  have hsum_le := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le; linarith

end DiscreteStoppingAndAldous

end HawkesIviScheme

/-- General product tightness helper: if the marginal laws of `X i` and `Y i` are each tight, then
the joint laws of `(X i, Y i)` are tight in `E × F`. -/
theorem isTightMeasureSet_map_prod {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [MeasurableSpace F] [TopologicalSpace F]
    {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F}
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (hX : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)))
    (hY : IsTightMeasureSet (Set.range fun i ↦ (P i).map (Y i))) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ (X i ω, Y i ω)) := by
  refine IsTightMeasureSet.prodMk (hX.subset ?_) (hY.subset ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by
      rw [Measure.fst, Measure.map_map measurable_fst ((hX_meas i).prodMk (hY_meas i))]; rfl⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by
      rw [Measure.snd, Measure.map_map measurable_snd ((hX_meas i).prodMk (hY_meas i))]; rfl⟩

section SequenceTightness

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {T : ℝ} {g₀ K : ℝ → ℝ} {ν : ℕ → ℕ}
  (hν : Tendsto ν atTop atTop) (S : ∀ k, HawkesIviScheme (P k) T g₀ K (ν k))
include hν

private lemma exists_delta_measure_skorokhodStepModulus_schemeZD01_le :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ k : ℕ, ((P k).map (S k).schemeZD01)
          {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} ≤ η := by
  intro ε hε η hη
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨1 / 2, by norm_num, by norm_num, fun _ ↦ le_top⟩
  have hr_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  obtain ⟨C_Z, hCZ_nn, hCZ⟩ := exists_uniform_bound_schemeZ_sq (g₀ := g₀)
    (S 0).hT (S 0).hK_nonneg (S 0).hK_int
  let M₀ : ℝ := ε / 5; have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨M_nat, hM_gt⟩ := exists_nat_gt (24 * (C_Z + 1) / (M₀ ^ 2 * η.toReal))
  let M : ℕ := max M_nat 1; have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_tail : (4 / ((M : ℝ) * M₀ ^ 2)) * C_Z ≤ η.toReal / 6 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
    have := (div_lt_iff₀ (by positivity)).mp
      (hM_gt.trans_le (Nat.cast_le.mpr (le_max_left M_nat 1)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let α : ℝ := ((M : ℝ) + 2) * (4 / M₀ ^ 2)
  have hα_pos : 0 < α := by have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1; positivity
  obtain ⟨δ₁, hδ₁_pos, K₁, hK₁⟩ :=
    exists_delta_eventually_integral_contModulus01_schemeLambdaD01_le hν S
      (η.toReal / (6 * α)) (by positivity)
  let δ₀ : ℝ := min (δ₁ / 5) (1 / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_lt4 : δ₀ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have h5δ₀_le : 5 * δ₀ ≤ δ₁ := by have : δ₀ ≤ δ₁ / 5 := min_le_left _ _; linarith
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hν) :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / (ν k : ℝ)) atTop (𝓝 0)).eventually (Iio_mem_nhds hδ₀_pos))
  let K₀ : ℕ := max K₁ K₂
  let δ : ℝ := min δ₀ (1 / (2 * (((Finset.range K₀).sup ν + 1 : ℕ) : ℝ)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_lt1 : δ < 1 := hδ_le_δ₀.trans_lt (hδ₀_lt4.trans (by norm_num))
  refine ⟨δ, hδ_pos, hδ_lt1, fun k ↦ ?_⟩
  rw [Measure.map_apply (S k).measurable_schemeZD01
    (isClosed_skorokhodStepModulus_ge hδ_lt1 ε).measurableSet]
  by_cases hk : k < K₀
  · rw [measure_preimage_stepModulus_eq_zero_of_flatRight (S k).hn
      (fun ω ↦ (S k).schemeZD01_def ω) hε hδ_pos
      (lt_one_div_of_le_sup hk (S k).hn (min_le_right _ _))]
    exact zero_le
  · have hk_ge : K₀ ≤ k := le_of_not_gt hk
    have hinv : (1 : ℝ) / (ν k : ℝ) ≤ δ₀ := (hK₂ k ((le_max_right K₁ K₂).trans hk_ge)).le
    let s1 : I := ⟨1 - 4 * δ₀, by linarith, by linarith⟩
    let E_mod : Set (Ω k) := {ω | M₀ < skorokhodModulus3 ((S k).schemeZD01 ω) (3 * δ₀)}
    let E_l : Set (Ω k) :=
      {ω | ∃ s : I, (s : ℝ) < 2 * δ₀ ∧ M₀ < |(S k).schemeZD01 ω s - (S k).schemeZD01 ω 0|}
    let E_r : Set (Ω k) := {ω | ∃ s : I, 1 - 4 * δ₀ ≤ (s : ℝ) ∧ s < 1 ∧
      M₀ < |(S k).schemeZD01 ω s - (S k).schemeZD01 ω s1|}
    have hsub : (S k).schemeZD01 ⁻¹' {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} ⊆
        E_mod ∪ (E_l ∪ E_r) := fun ω hω ↦ by
      have hω₀ := (show ε ≤ skorokhodStepModulus ((S k).schemeZD01 ω) δ from hω).trans
        (skorokhodStepModulus_mono _ hδ_le_δ₀)
      by_contra hnot; simp only [Set.mem_union, not_or] at hnot
      have := skorokhodStepModulus_le_of_skorokhodModulus3 ((S k).schemeZD01 ω)
        hδ₀_pos hδ₀_lt4 hM₀_pos.le (not_lt.mp hnot.1)
        (fun s hs ↦ by by_contra! hgt; exact hnot.2.1 ⟨s, hs, hgt⟩)
        (fun s hs1 hs2 ↦ by by_contra! hgt; exact hnot.2.2 ⟨s, hs1, hs2, hgt⟩)
      have : 4 * M₀ < ε := by dsimp only [M₀]; linarith
      linarith
    have hEL : ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) (5 * δ₀) ∂(P k) ≤ η.toReal / (6 * α) :=
      (integral_mono (((S k).memLp_contModulus01_schemeLambdaD01 (by positivity)).integrable
          one_le_two) (((S k).memLp_contModulus01_schemeLambdaD01 hδ₁_pos.le).integrable one_le_two)
        fun ω ↦ contModulus01_mono _ h5δ₀_le).trans (hK₁ k ((le_max_left K₁ K₂).trans hk_ge))
    have hP_u : (P k).real ((S k).schemeZD01 ⁻¹'
        {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ}) ≤
        (P k).real E_mod + ((P k).real E_l + (P k).real E_r) :=
      ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
        (add_le_add le_rfl (measureReal_union_le _ _))
    have hP_mod := (S k).measureReal_skorokhodModulus3_schemeZD01_le hM₀_pos hδ₀_pos hinv hM_ge1
    have hP_l := (S k).measureReal_left_endpoint_schemeZD01_le hM₀_pos hδ₀_pos
    have hP_r := (S k).measureReal_right_endpoint_schemeZD01_le hM₀_pos hδ₀_pos hδ₀_lt4 hinv
    have hC_mul := mul_le_mul_of_nonneg_left (hCZ (P k) (ν k) (S k)).1
      (show 0 ≤ 4 / ((M : ℝ) * M₀ ^ 2) by positivity)
    have hα_b : α * ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) (5 * δ₀) ∂(P k) ≤ η.toReal / 6 :=
      (mul_le_mul_of_nonneg_left hEL hα_pos.le).trans_eq (by field_simp [hα_pos.ne'])
    have hid : (M : ℝ) * (4 / M₀ ^ 2) *
          ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) (5 * δ₀) ∂(P k) +
        ((4 / M₀ ^ 2) * ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) (5 * δ₀) ∂(P k) +
          (4 / M₀ ^ 2) * ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) (5 * δ₀) ∂(P k)) =
        α * ∫ ω, contModulus01 ((S k).schemeLambdaD01 ω) (5 * δ₀) ∂(P k) := by dsimp only [α]; ring
    exact measure_le_of_measureReal_le hη_top
      (by linarith [hP_u, hP_mod, hP_l, hP_r, hC_mul, hM_tail, hα_b, hid])

/-- Tightness of the sequence of laws of the compensated martingales `Z^{ν_k}` in `SkorokhodD01`
via Aldous' criterion. -/
theorem isTightMeasureSet_schemeZD01 :
    IsTightMeasureSet (Set.range fun k ↦ (P k).map (S k).schemeZD01) := by
  obtain ⟨C_Z, hCZ_nn, hCZ⟩ := exists_uniform_bound_schemeZ_sq (g₀ := g₀)
    (S 0).hT (S 0).hK_nonneg (S 0).hK_int
  refine isTightMeasureSet_skorokhodD01_of_modulus (fun η hη ↦ ?_) fun ε hε η hη ↦ ?_
  · by_cases hη_top : η = ⊤
    · subst hη_top; exact ⟨0, le_rfl, fun _ _ ↦ le_top⟩
    have hr_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    let M : ℝ := Real.sqrt ((C_Z + 1) / η.toReal)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
    refine ⟨M, hM_pos.le, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Measure.map_apply (S k).measurable_schemeZD01 (measurableSet_supAbs_gt M)]
    have h1 := (measureReal_le_integral_sq_div
      (E := (S k).schemeZD01 ⁻¹' {f : SkorokhodD01 | M < supAbsFunctional f}) hM_pos
      (S k).memLp_supAbsFunctional_schemeZD01.integrable_sq fun ω h ↦ by
        have h' : M < supAbsFunctional ((S k).schemeZD01 ω) := h
        change M ^ 2 ≤ (supAbsFunctional ((S k).schemeZD01 ω)) ^ 2; nlinarith).trans
      (div_le_div_of_nonneg_right (hCZ (P k) (ν k) (S k)).1 (sq_nonneg M))
    exact measure_le_of_measureReal_le hη_top (h1.trans (show C_Z / M ^ 2 ≤ η.toReal by
      dsimp only [M]; rw [Real.sq_sqrt (by positivity), div_div_eq_mul_div,
        div_le_iff₀ (by positivity)]; nlinarith))
  · obtain ⟨δ, hδ_pos, hδ_lt1, hbound⟩ :=
      exists_delta_measure_skorokhodStepModulus_schemeZD01_le hν S ε hε η hη
    exact ⟨δ, hδ_pos, hδ_lt1, by rintro _ ⟨k, rfl⟩; exact hbound k⟩

/-! ### 3. Tightness of `(N^n)` and Joint Tightness of `(Λ^n, N^n)` -/

/-- Tightness of the sequence of laws of the counting processes `N^{ν_k} = Z^{ν_k} + Λ^{ν_k}`
in `SkorokhodD01`. -/
theorem isTightMeasureSet_schemeCountD01 :
    IsTightMeasureSet (Set.range fun k ↦ (P k).map (S k).schemeCountD01) := by
  obtain ⟨C_N, hCN_nn, hCN⟩ := exists_uniform_bound_schemeCount (g₀ := g₀)
    (S 0).hT (S 0).hK_nonneg (S 0).hK_int
  refine isTightMeasureSet_skorokhodD01_of_modulus
    (exists_supAbs_bound_of_L1 (fun k ↦ (S k).measurable_schemeCountD01)
      (fun k ↦ (S k).memLp_supAbsFunctional_schemeCountD01.integrable one_le_two) hCN_nn
      fun k ↦ (hCN (P k) (ν k) (S k)).1) fun ε hε η hη ↦ ?_
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ ↦ le_top⟩
  have hr_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
  obtain ⟨δZ, hδZ_pos, hδZ_lt1, hZ_bound⟩ :=
    exists_delta_measure_skorokhodStepModulus_schemeZD01_le hν S (ε / 2) (half_pos hε)
      (η / 2) (ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top)
  obtain ⟨δL, hδL_pos, K₀, hL_bound⟩ :=
    exists_delta_eventually_integral_contModulus01_schemeLambdaD01_le hν S
      ((ε / 2) * (η.toReal / 2)) (by positivity)
  let δ : ℝ := min δZ (min (δL / 2) (1 / (2 * (((Finset.range K₀).sup ν + 1 : ℕ) : ℝ))))
  have hδ_pos : 0 < δ := lt_min hδZ_pos (lt_min (half_pos hδL_pos) (by positivity))
  have hδ_le_Z : δ ≤ δZ := min_le_left _ _
  have hδ_lt1 : δ < 1 := hδ_le_Z.trans_lt hδZ_lt1
  have h2δ_le_L : 2 * δ ≤ δL := by
    have : δ ≤ δL / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Measure.map_apply (S k).measurable_schemeCountD01
    (isClosed_skorokhodStepModulus_ge hδ_lt1 ε).measurableSet]
  by_cases hk : k < K₀
  · rw [measure_preimage_stepModulus_eq_zero_of_flatRight (S k).hn
      (fun ω ↦ (S k).schemeCountD01_def ω) hε hδ_pos
      (lt_one_div_of_le_sup hk (S k).hn ((min_le_right _ _).trans (min_le_right _ _)))]
    exact zero_le
  · have hsub : (S k).schemeCountD01 ⁻¹' {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} ⊆
        ((S k).schemeZD01 ⁻¹' {f : SkorokhodD01 | ε / 2 ≤ skorokhodStepModulus f δZ}) ∪
          {ω | ε / 2 ≤ contModulus01 ((S k).schemeLambdaD01 ω) δL} := fun ω hω ↦ by
      have heq : (S k).schemeCountD01 ω = (S k).schemeZD01 ω + (S k).schemeLambdaD01 ω := by
        ext u; rw [SkorokhodD01.add_apply, (S k).schemeCountD01_apply, (S k).schemeZD01_apply,
          (S k).schemeLambdaD01_apply, (S k).schemeZ_def]; ring
      have hω' : ε ≤ skorokhodStepModulus ((S k).schemeZD01 ω + (S k).schemeLambdaD01 ω) δ :=
        heq ▸ hω
      have hadd := skorokhodStepModulus_add_le ((S k).schemeZD01 ω) ((S k).schemeLambdaD01 ω)
        hδ_pos hδ_lt1
      have hZ_m := skorokhodStepModulus_mono ((S k).schemeZD01 ω) hδ_le_Z
      have hL_m := contModulus01_mono ((S k).schemeLambdaD01 ω) h2δ_le_L
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hnot
      linarith
    have hZ_le : (P k) ((S k).schemeZD01 ⁻¹'
        {f : SkorokhodD01 | ε / 2 ≤ skorokhodStepModulus f δZ}) ≤ η / 2 := by
      have h := hZ_bound k
      rwa [Measure.map_apply (S k).measurable_schemeZD01
        (isClosed_skorokhodStepModulus_ge hδZ_lt1 (ε / 2)).measurableSet] at h
    have hL_le : (P k) {ω | ε / 2 ≤ contModulus01 ((S k).schemeLambdaD01 ω) δL} ≤ η / 2 := by
      have hreal := le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (μ := P k)
        (ae_of_all _ fun _ ↦ contModulus01_nonneg _ δL)
        (((S k).memLp_contModulus01_schemeLambdaD01 hδL_pos.le).integrable one_le_two)
        (ε / 2)).trans (hL_bound k (le_of_not_gt hk))) (half_pos hε)
      rw [← MeasureTheory.ofReal_measureReal (μ := P k)]
      exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hη_top,
          ENNReal.ofReal_ofNat])
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add hZ_le hL_le).trans_eq (ENNReal.add_halves η))

/-- Joint tightness of the laws of `(Λ^{ν_k}, N^{ν_k})` in `SkorokhodD01 × SkorokhodD01`. -/
theorem isTightMeasureSet_schemePairD01 :
    IsTightMeasureSet
      (Set.range fun k ↦ (P k).map fun ω ↦ ((S k).schemeLambdaD01 ω, (S k).schemeCountD01 ω)) :=
  isTightMeasureSet_map_prod (fun k ↦ (S k).measurable_schemeLambdaD01)
    (fun k ↦ (S k).measurable_schemeCountD01)
    (isTightMeasureSet_schemeLambdaD01 hν S) (isTightMeasureSet_schemeCountD01 hν S)

/-- **Tightness Lemma**: for any sequence of Hawkes iVi schemes with step counts `ν k → ∞`,
1. `(Λ^{ν_k})` is C-tight (tight in `SkorokhodD01`, and every weak accumulation point is a.s.
   continuous),
2. `(Z^{ν_k})` is tight in `SkorokhodD01`,
3. `(N^{ν_k})` is tight in `SkorokhodD01`, and
4. the joint sequence `(Λ^{ν_k}, N^{ν_k})` is tight in `SkorokhodD01 × SkorokhodD01`. -/
theorem lemma_tightness :
    IsTightMeasureSet (Set.range fun k ↦ (P k).map (S k).schemeLambdaD01) ∧
      (∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {μ : ProbabilityMeasure SkorokhodD01},
        Tendsto (fun j ↦ (S (φ j)).schemeLambdaD01Law) atTop (𝓝 μ) →
          ∀ᵐ (f : SkorokhodD01) ∂(μ : Measure SkorokhodD01), Continuous (f : I → ℝ)) ∧
      IsTightMeasureSet (Set.range fun k ↦ (P k).map (S k).schemeZD01) ∧
      IsTightMeasureSet (Set.range fun k ↦ (P k).map (S k).schemeCountD01) ∧
      IsTightMeasureSet
        (Set.range fun k ↦ (P k).map fun ω ↦ ((S k).schemeLambdaD01 ω, (S k).schemeCountD01 ω)) :=
  ⟨isTightMeasureSet_schemeLambdaD01 hν S,
    fun {_} hφ {_} hμ ↦ ae_continuous_of_tendsto_schemeLambdaD01 hν S hφ hμ,
    isTightMeasureSet_schemeZD01 hν S,
    isTightMeasureSet_schemeCountD01 hν S,
    isTightMeasureSet_schemePairD01 hν S⟩

end SequenceTightness

end Papers.arxiv_2511_13554
