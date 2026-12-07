module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry D. Pfister, Oscar Sprumont, Gilles
   Zémor, "From Bit to Block: Decoding on Erasure Channels", arXiv:2501.05748 (v2),
   https://arxiv.org/abs/2501.05748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GeneralizedHammingWeight.ErasureBoundary
public import PaperLib.InformationTheory.Coding.ReedMuller.GeneralizedHammingWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shared Definitions for Binary Erasure Channel Bit-to-Block Thresholds

This module defines the paper-level objects and shared API for *From Bit to Block: Decoding on
Erasure Channels* (`arXiv:2501.05748v2`) over canonical `TauCeti` and `PaperLib` carriers under
standard Lean axioms:

* `coveredSubcode`: the subcode of codewords covered by an erasure pattern `ω`.
* `blockErasureEvent`: the event that an erasure pattern covers a nonzero codeword.
* `erasureDimIndicator` and `erasureDimProb`: the indicator and probability that the covered
  subcode has dimension at least `r`.
* `invThreshold`: the inverse threshold map `α ↦ (erasureThresholdEquiv ...).symm α`.
* `IsIntrinsicBitHalfThreshold` and `IsExtrinsicBitHalfThreshold`: the intrinsic and extrinsic
  bit-erasure half-threshold predicates.
* `minGhwRatio`: the minimum ratio `d_r(C) / r` over `1 ≤ r ≤ M`.
* `shiftUnitInterval`: clamped downward shift `max 0 (p - s)` inside `unitInterval`.
-/

public section

namespace Papers.arxiv_2501_05748

section ErasureSubcodeAndBlock

/-- The subcode of `C` covered by an erasure pattern `ω`, consisting of codewords whose nonzero
coordinates are all erased. -/
def coveredSubcode {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (ω : ι → Bool) :
    TauCeti.LinearCode (ZMod 2) ι :=
  C.erasureSubcode ω

/-- Definitional expansion of `coveredSubcode`. -/
theorem coveredSubcode_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (ω : ι → Bool) :
    coveredSubcode C ω = C.erasureSubcode ω := by
  rfl

/-- Membership characterization for `coveredSubcode`. -/
@[simp]
theorem mem_coveredSubcode {ι : Type*} {C : TauCeti.LinearCode (ZMod 2) ι} {ω : ι → Bool}
    {c : ι → ZMod 2} :
    c ∈ coveredSubcode C ω ↔ c ∈ C ∧ ∀ i, c i ≠ 0 → ω i = true := by
  rw [coveredSubcode_def, TauCeti.LinearCode.mem_erasureSubcode]

/-- The block-erasure event of `C`: erasure patterns `ω` covering at least one nonzero codeword
of `C`. -/
def blockErasureEvent {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) : Set (ι → Bool) :=
  {ω | ∃ c ∈ C, c ≠ 0 ∧ ∀ i, c i ≠ 0 → ω i = true}

/-- Definitional expansion of `blockErasureEvent`. -/
theorem blockErasureEvent_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) :
    blockErasureEvent C = {ω | ∃ c ∈ C, c ≠ 0 ∧ ∀ i, c i ≠ 0 → ω i = true} := by
  rfl

/-- Membership characterization for `blockErasureEvent`. -/
@[simp]
theorem mem_blockErasureEvent {ι : Type*} {C : TauCeti.LinearCode (ZMod 2) ι} {ω : ι → Bool} :
    ω ∈ blockErasureEvent C ↔ ∃ c ∈ C, c ≠ 0 ∧ ∀ i, c i ≠ 0 → ω i = true := by
  rw [blockErasureEvent_def]
  rfl

/-- An erasure pattern lies in `blockErasureEvent C` if and only if its covered subcode is
nontrivial. -/
theorem mem_blockErasureEvent_iff_coveredSubcode_ne_bot {ι : Type*}
    {C : TauCeti.LinearCode (ZMod 2) ι} {ω : ι → Bool} :
    ω ∈ blockErasureEvent C ↔ coveredSubcode C ω ≠ ⊥ := by
  rw [mem_blockErasureEvent, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨c, hc, hc0, hsupp⟩
    exact ⟨c, mem_coveredSubcode.mpr ⟨hc, hsupp⟩, hc0⟩
  · rintro ⟨c, hc, hc0⟩
    rcases mem_coveredSubcode.mp hc with ⟨hcC, hsupp⟩
    exact ⟨c, hcC, hc0, hsupp⟩

/-- Block erasure implies bit erasure at some coordinate of `ι`. -/
theorem blockErasureEvent_subset_iUnion_bitErasureEvent {ι : Type*}
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    blockErasureEvent C ⊆ ⋃ i : ι, C.bitErasureEvent i := by
  intro ω hω
  rcases mem_blockErasureEvent.mp hω with ⟨c, hc, hc0, hsupp⟩
  obtain ⟨i, hci⟩ := Function.ne_iff.mp hc0
  refine Set.mem_iUnion.mpr ⟨i, TauCeti.LinearCode.mem_bitErasureEvent.mpr ?_⟩
  exact TauCeti.mem_subcodeSupport.mpr
    ⟨c, TauCeti.LinearCode.mem_erasureSubcode.mpr ⟨hc, hsupp⟩, hci⟩

/-- Over a finite index type `ι`, `blockErasureEvent C` coincides with the dimension-one erasure
event `C.erasureDimEvent 1`. -/
theorem blockErasureEvent_eq_erasureDimEvent_one {ι : Type*} [Finite ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    blockErasureEvent C = C.erasureDimEvent 1 := by
  ext ω
  rw [mem_blockErasureEvent_iff_coveredSubcode_ne_bot, coveredSubcode_def,
    TauCeti.LinearCode.mem_erasureDimEvent]
  have : Finite (C.erasureSubcode ω) := Subtype.finite
  have : Module.Finite (ZMod 2) (C.erasureSubcode ω) := Module.Finite.of_finite
  exact (Submodule.one_le_finrank_iff (R := ZMod 2)).symm

end ErasureSubcodeAndBlock

section ErasureDimIndicatorAndProb

/-- Indicator of the event that the covered subcode has dimension at least `r`. -/
noncomputable def erasureDimIndicator {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (ω : ι → Bool) : ℝ :=
  if r ≤ Module.finrank (ZMod 2) (C.erasureSubcode ω) then 1 else 0

/-- Definitional expansion of `erasureDimIndicator`. -/
theorem erasureDimIndicator_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (ω : ι → Bool) :
    erasureDimIndicator C r ω =
      if r ≤ Module.finrank (ZMod 2) (C.erasureSubcode ω) then 1 else 0 := by
  rfl

/-- Evaluation of `erasureDimIndicator` on `C.erasureDimEvent r`. -/
@[simp]
theorem erasureDimIndicator_of_mem {ι : Type*}
    {C : TauCeti.LinearCode (ZMod 2) ι} {r : ℕ} {ω : ι → Bool}
    (hω : ω ∈ C.erasureDimEvent r) :
    erasureDimIndicator C r ω = 1 := by
  rw [erasureDimIndicator_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (TauCeti.LinearCode.mem_erasureDimEvent.mp hω))

/-- Evaluation of `erasureDimIndicator` outside `C.erasureDimEvent r`. -/
@[simp]
theorem erasureDimIndicator_of_notMem {ι : Type*}
    {C : TauCeti.LinearCode (ZMod 2) ι} {r : ℕ} {ω : ι → Bool}
    (hω : ω ∉ C.erasureDimEvent r) :
    erasureDimIndicator C r ω = 0 := by
  rw [erasureDimIndicator_def]
  split_ifs with h
  · exact False.elim (hω (TauCeti.LinearCode.mem_erasureDimEvent.mpr h))
  · rfl

/-- The expectation of `erasureDimIndicator C r` under homogeneous `p`-erasures equals the
probability of `C.erasureDimEvent r`. -/
theorem integral_erasureDimIndicator_eq {ι : Type*} [Finite ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ) (p : unitInterval) :
    ∫ ω, erasureDimIndicator C r ω ∂(ProbabilityTheory.bernoulliHomMeasure ι p) =
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r) := by
  have hind : (fun ω ↦ erasureDimIndicator C r ω) =
      (C.erasureDimEvent r).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ C.erasureDimEvent r
    · simp [hω]
    · simp [hω]
  have hm : MeasurableSet (C.erasureDimEvent r) := by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  rw [hind, MeasureTheory.integral_indicator hm, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one]

/-- Probability under homogeneous `p`-erasures that the covered subcode of `C` has dimension at
least `r`. -/
noncomputable def erasureDimProb {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ)
    (p : unitInterval) : ℝ :=
  (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r)

/-- Definitional expansion of `erasureDimProb`. -/
theorem erasureDimProb_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ)
    (p : unitInterval) :
    erasureDimProb C r p =
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (C.erasureDimEvent r) := by
  rfl

/-- Expectation formula for `erasureDimProb`. -/
theorem erasureDimProb_eq_integral {ι : Type*} [Finite ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (p : unitInterval) :
    erasureDimProb C r p =
      ∫ ω, erasureDimIndicator C r ω ∂(ProbabilityTheory.bernoulliHomMeasure ι p) := by
  rw [erasureDimProb_def, integral_erasureDimIndicator_eq]

/-- Nonnegativity of `erasureDimProb`. -/
theorem erasureDimProb_nonneg {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ)
    (p : unitInterval) :
    0 ≤ erasureDimProb C r p := by
  rw [erasureDimProb_def]
  exact MeasureTheory.measureReal_nonneg

/-- Upper bound `1` on `erasureDimProb`. -/
theorem erasureDimProb_le_one {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ)
    (p : unitInterval) :
    erasureDimProb C r p ≤ 1 := by
  rw [erasureDimProb_def]
  exact MeasureTheory.measureReal_le_one

/-- Monotonicity of `erasureDimProb` in the erasure probability `p`. -/
theorem erasureDimProb_mono {ι : Type*} [Finite ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    erasureDimProb C r p ≤ erasureDimProb C r q := by
  let _ := Fintype.ofFinite ι
  rw [erasureDimProb_def, erasureDimProb_def]
  have hsub := ProbabilityTheory.bernoulliHomMeasure_real_sub_eq_integral_pivotalSet
    (C.isUpperSet_erasureDimEvent r) p q
  have hnonneg : 0 ≤ ∫ t in (p : ℝ)..(q : ℝ), ∑ i : ι,
      (ProbabilityTheory.bernoulliHomMeasure ι (Set.projIcc 0 1 zero_le_one t)).real
        (ProbabilityTheory.pivotalSet (C.erasureDimEvent r) i) := by
    refine intervalIntegral.integral_nonneg hpq fun t _ ↦ ?_
    exact Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
  linarith

/-- Antitonicity of `erasureDimProb` in the dimension threshold `r`. -/
theorem erasureDimProb_antitone_r {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p : unitInterval) :
    erasureDimProb C r₂ p ≤ erasureDimProb C r₁ p := by
  rw [erasureDimProb_def, erasureDimProb_def]
  exact MeasureTheory.measureReal_mono (C.erasureDimEvent_antitone hr)

/-- At `r = 1`, `erasureDimProb` equals the block-erasure probability of `C`. -/
theorem erasureDimProb_one_eq_blockErasure {ι : Type*} [Finite ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (p : unitInterval) :
    erasureDimProb C 1 p =
      (ProbabilityTheory.bernoulliHomMeasure ι p).real (blockErasureEvent C) := by
  rw [erasureDimProb_def, blockErasureEvent_eq_erasureDimEvent_one]

/-- At erasure probability `0`, the block-erasure probability is `0`. -/
theorem prob_blockErasureEvent_zero {ι : Type*} [Finite ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    (ProbabilityTheory.bernoulliHomMeasure ι 0).real (blockErasureEvent C) = 0 := by
  have hnot : (fun _ : ι ↦ false) ∉ blockErasureEvent C := by
    rw [mem_blockErasureEvent]
    rintro ⟨c, _, hc0, hsupp⟩
    obtain ⟨i, hci⟩ := Function.ne_iff.mp hc0
    exact Bool.false_ne_true (hsupp i hci)
  have hm : MeasurableSet (blockErasureEvent C) := by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]
    trivial
  rw [ProbabilityTheory.bernoulliHomMeasure_zero, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply' _ hm]
  simp [hnot]

/-- Monotonicity of the block-erasure probability in the erasure probability. -/
theorem prob_blockErasureEvent_mono {ι : Type*} [Finite ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) {p q : unitInterval} (hpq : p ≤ q) :
    (ProbabilityTheory.bernoulliHomMeasure ι p).real (blockErasureEvent C) ≤
      (ProbabilityTheory.bernoulliHomMeasure ι q).real (blockErasureEvent C) := by
  rw [← erasureDimProb_one_eq_blockErasure, ← erasureDimProb_one_eq_blockErasure]
  exact erasureDimProb_mono C 1 hpq

end ErasureDimIndicatorAndProb

section InverseThreshold

/-- The inverse threshold function sending `α : unitInterval` to the unique erasure probability
`p` at which `erasureDimProb C r p = α`. -/
noncomputable def invThreshold {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank (ZMod 2) C) (α : unitInterval) :
    unitInterval :=
  (C.erasureThresholdEquiv r hr1 hr).symm α

/-- Definitional expansion of `invThreshold`. -/
theorem invThreshold_def {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank (ZMod 2) C) (α : unitInterval) :
    invThreshold C r hr1 hr α = (C.erasureThresholdEquiv r hr1 hr).symm α := by
  rfl

/-- Monotonicity of `invThreshold` in the quantile `α`. -/
theorem invThreshold_mono {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank (ZMod 2) C) :
    Monotone (invThreshold C r hr1 hr) := by
  intro α₁ α₂ hα
  rw [invThreshold_def, invThreshold_def]
  exact (C.erasureThresholdEquiv r hr1 hr).symm.monotone hα

/-- Equivalence `invThreshold C r hr1 hr α ≤ p ↔ (α : ℝ) ≤ erasureDimProb C r p`. -/
theorem invThreshold_le_iff {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank (ZMod 2) C) (α p : unitInterval) :
    invThreshold C r hr1 hr α ≤ p ↔ (α : ℝ) ≤ erasureDimProb C r p := by
  rw [invThreshold_def, TauCeti.LinearCode.erasureThresholdEquiv_symm_le_iff,
    ← Subtype.coe_le_coe, TauCeti.LinearCode.erasureThresholdEquiv_apply, erasureDimProb_def]

/-- Equivalence `p ≤ invThreshold C r hr1 hr α ↔ erasureDimProb C r p ≤ (α : ℝ)`. -/
theorem le_invThreshold_iff {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank (ZMod 2) C) (p α : unitInterval) :
    p ≤ invThreshold C r hr1 hr α ↔ erasureDimProb C r p ≤ (α : ℝ) := by
  rw [invThreshold_def, TauCeti.LinearCode.le_erasureThresholdEquiv_symm_iff,
    ← Subtype.coe_le_coe, TauCeti.LinearCode.erasureThresholdEquiv_apply, erasureDimProb_def]

/-- Right-inverse property of `invThreshold` for `erasureDimProb`. -/
theorem erasureDimProb_invThreshold {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : r ≤ Module.finrank (ZMod 2) C) (α : unitInterval) :
    erasureDimProb C r (invThreshold C r hr1 hr α) = (α : ℝ) := by
  rw [invThreshold_def, erasureDimProb_def,
    ← TauCeti.LinearCode.erasureThresholdEquiv_apply C r hr1 hr, OrderIso.apply_symm_apply]

/-- Left-inverse property of `invThreshold` for `erasureDimProb`. -/
theorem invThreshold_erasureDimProb {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : r ≤ Module.finrank (ZMod 2) C) (p : unitInterval) :
    invThreshold C r hr1 hr
        ⟨erasureDimProb C r p, erasureDimProb_nonneg C r p, erasureDimProb_le_one C r p⟩ =
      p := by
  have hmem :
      (⟨erasureDimProb C r p, erasureDimProb_nonneg C r p, erasureDimProb_le_one C r p⟩ :
        unitInterval) = C.erasureThresholdEquiv r hr1 hr p := by
    apply Subtype.ext
    change erasureDimProb C r p = ((C.erasureThresholdEquiv r hr1 hr p : unitInterval) : ℝ)
    rw [erasureDimProb_def, TauCeti.LinearCode.erasureThresholdEquiv_apply]
  rw [invThreshold_def, hmem, OrderIso.symm_apply_apply]

/-- Monotonicity of `invThreshold` in the dimension threshold `r`. -/
theorem invThreshold_mono_r {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hr₁1 : 1 ≤ r₁) (hr₂ : r₂ ≤ Module.finrank (ZMod 2) C)
    (α : unitInterval) :
    invThreshold C r₁ hr₁1 (hr.trans hr₂) α ≤ invThreshold C r₂ (hr₁1.trans hr) hr₂ α := by
  rw [invThreshold_le_iff, ← erasureDimProb_invThreshold C r₂ (hr₁1.trans hr) hr₂ α]
  exact erasureDimProb_antitone_r C hr _

end InverseThreshold

section BitHalfThresholds

/-- Intrinsic bit-erasure half-threshold predicate at coordinate `i₀`: the probability that `i₀`
lies in `subcodeSupport (C.erasureSubcode ω)` under `pStar`-erasures equals `1 / 2`. -/
def IsIntrinsicBitHalfThreshold {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (i₀ : ι)
    (pStar : unitInterval) : Prop :=
  (ProbabilityTheory.bernoulliHomMeasure ι pStar).real (C.bitErasureEvent i₀) = 1 / 2

/-- Definitional characterization of `IsIntrinsicBitHalfThreshold`. -/
theorem isIntrinsicBitHalfThreshold_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    (i₀ : ι) (pStar : unitInterval) :
    IsIntrinsicBitHalfThreshold C i₀ pStar ↔
      (ProbabilityTheory.bernoulliHomMeasure ι pStar).real (C.bitErasureEvent i₀) = 1 / 2 := by
  rw [IsIntrinsicBitHalfThreshold]

/-- Any intrinsic bit-erasure half-threshold satisfies `1 / 2 ≤ pStar`. -/
theorem half_le_of_isIntrinsicBitHalfThreshold {ι : Type*} [Finite ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {i₀ : ι} {pStar : unitInterval}
    (h : IsIntrinsicBitHalfThreshold C i₀ pStar) :
    (1 / 2 : ℝ) ≤ (pStar : ℝ) := by
  rw [isIntrinsicBitHalfThreshold_def,
    TauCeti.LinearCode.bernoulliHomMeasure_real_bitErasureEvent] at h
  have hle :
      (ProbabilityTheory.bernoulliHomMeasure ({i₀}ᶜ : Set ι) pStar).real
        (C.extrinsicBitErasureEvent i₀) ≤ 1 :=
    MeasureTheory.measureReal_le_one
  have hmul := mul_le_of_le_one_right (unitInterval.nonneg pStar) hle
  linarith

/-- Extrinsic bit-erasure half-threshold predicate at coordinate `i₀`: the probability that `i₀`
lies in `subcodeSupport (C.erasureSubcode (setCoord ω i₀ true))` under `pStar`-erasures equals
`1 / 2`. -/
def IsExtrinsicBitHalfThreshold {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (i₀ : ι)
    (pStar : unitInterval) : Prop :=
  (ProbabilityTheory.bernoulliHomMeasure ι pStar).real
    {ω | i₀ ∈ TauCeti.subcodeSupport
      (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} = 1 / 2

/-- Definitional characterization of `IsExtrinsicBitHalfThreshold`. -/
theorem isExtrinsicBitHalfThreshold_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    (i₀ : ι) (pStar : unitInterval) :
    IsExtrinsicBitHalfThreshold C i₀ pStar ↔
      (ProbabilityTheory.bernoulliHomMeasure ι pStar).real
        {ω | i₀ ∈ TauCeti.subcodeSupport
          (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} = 1 / 2 := by
  rw [IsExtrinsicBitHalfThreshold]

/-- Existence of an extrinsic bit-erasure half-threshold forces at least two coordinates. -/
theorem two_le_card_of_isExtrinsicBitHalfThreshold {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {i₀ : ι} {pStar : unitInterval}
    (h : IsExtrinsicBitHalfThreshold C i₀ pStar) :
    2 ≤ Fintype.card ι := by
  by_contra hlt
  have hcard : Fintype.card ι ≤ 1 := by omega
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hset_eq :
      ∀ ω : ι → Bool, ProbabilityTheory.setCoord ω i₀ true = fun _ ↦ true := by
    intro ω
    ext j
    rw [Subsingleton.elim j i₀, ProbabilityTheory.setCoord_same]
  rw [isExtrinsicBitHalfThreshold_def] at h
  have hconst :
      {ω : ι → Bool |
          i₀ ∈ TauCeti.subcodeSupport
            (C.erasureSubcode (ProbabilityTheory.setCoord ω i₀ true))} =
        {ω : ι → Bool | i₀ ∈ TauCeti.subcodeSupport C} := by
    ext ω
    simp [hset_eq ω]
  rw [hconst] at h
  by_cases hi₀ : i₀ ∈ TauCeti.subcodeSupport C
  · have huniv : {ω : ι → Bool | i₀ ∈ TauCeti.subcodeSupport C} = Set.univ := by
      ext ω; simp [hi₀]
    rw [huniv, MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one] at h
    norm_num at h
  · have hempty : {ω : ι → Bool | i₀ ∈ TauCeti.subcodeSupport C} = ∅ := by
      ext ω; simp [hi₀]
    rw [hempty, MeasureTheory.measureReal_empty] at h
    norm_num at h

end BitHalfThresholds

section MinGhwRatio

/-- Minimum ratio `d_r(C) / r` over `1 ≤ r ≤ M`. -/
noncomputable def minGhwRatio {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (M : ℕ)
    (hM : 1 ≤ M) : ℝ :=
  (Finset.Icc 1 M).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    fun r ↦ (TauCeti.generalizedHammingWeight C r : ℝ) / r

/-- Definitional expansion of `minGhwRatio`. -/
theorem minGhwRatio_def {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) (M : ℕ)
    (hM : 1 ≤ M) :
    minGhwRatio C M hM =
      (Finset.Icc 1 M).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
        fun r ↦ (TauCeti.generalizedHammingWeight C r : ℝ) / r := by
  rfl

/-- `minGhwRatio C M hM` is at most `(d_r(C) : ℝ) / r` for each `1 ≤ r ≤ M`. -/
theorem minGhwRatio_le_div {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) {M : ℕ}
    (hM : 1 ≤ M) {r : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ M) :
    minGhwRatio C M hM ≤ (TauCeti.generalizedHammingWeight C r : ℝ) / r := by
  rw [minGhwRatio_def]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hr1, hrM⟩)

/-- Lower-bound characterization of `minGhwRatio`. -/
theorem le_minGhwRatio_iff {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι) {M : ℕ}
    (hM : 1 ≤ M) {x : ℝ} :
    x ≤ minGhwRatio C M hM ↔
      ∀ r, 1 ≤ r → r ≤ M → x ≤ (TauCeti.generalizedHammingWeight C r : ℝ) / r := by
  rw [minGhwRatio_def]
  refine (Finset.le_inf'_iff _ _).trans ?_
  simp [Finset.mem_Icc]

/-- Whenever `1 ≤ M ≤ Module.finrank (ZMod 2) C`, `minGhwRatio C M hM` is at least `1`. -/
theorem one_le_minGhwRatio {ι : Type*} [Finite ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    {M : ℕ} (hM : 1 ≤ M) (hM_le : M ≤ Module.finrank (ZMod 2) C) :
    1 ≤ minGhwRatio C M hM := by
  rw [le_minGhwRatio_iff]
  intro r hr1 hrM
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  refine (one_le_div hr_pos).mpr ?_
  exact Nat.cast_le.mpr (TauCeti.le_generalizedHammingWeight_self C (hrM.trans hM_le))

/-- Whenever `1 ≤ M ≤ Module.finrank (ZMod 2) C`, `minGhwRatio C M hM` is strictly positive. -/
theorem minGhwRatio_pos {ι : Type*} [Finite ι] (C : TauCeti.LinearCode (ZMod 2) ι)
    {M : ℕ} (hM : 1 ≤ M) (hM_le : M ≤ Module.finrank (ZMod 2) C) :
    0 < minGhwRatio C M hM :=
  lt_of_lt_of_le zero_lt_one (one_le_minGhwRatio C hM hM_le)

end MinGhwRatio

section ShiftUnitInterval

/-- Clamped downward shift `max 0 (p - s)` inside `unitInterval` for `0 ≤ s`. -/
def shiftUnitInterval (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) : unitInterval :=
  ⟨max 0 ((p : ℝ) - s), le_max_left _ _, max_le zero_le_one ((sub_le_self _ hs).trans p.2.2)⟩

/-- Definitional expansion of `shiftUnitInterval`. -/
theorem shiftUnitInterval_def (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    shiftUnitInterval p hs =
      ⟨max 0 ((p : ℝ) - s), le_max_left _ _,
        max_le zero_le_one ((sub_le_self _ hs).trans p.2.2)⟩ := by
  rfl

/-- Real coercion of `shiftUnitInterval`. -/
@[simp]
theorem coe_shiftUnitInterval (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    ((shiftUnitInterval p hs : unitInterval) : ℝ) = max 0 ((p : ℝ) - s) := by
  rfl

/-- `shiftUnitInterval p hs` is at most `p`. -/
theorem shiftUnitInterval_le (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    shiftUnitInterval p hs ≤ p := by
  rw [← Subtype.coe_le_coe, coe_shiftUnitInterval]
  exact max_le (unitInterval.nonneg p) (sub_le_self _ hs)

/-- Unclamped formula for `shiftUnitInterval` when `s ≤ (p : ℝ)`. -/
theorem coe_shiftUnitInterval_of_le (p : unitInterval) {s : ℝ} (hs : 0 ≤ s)
    (hsp : s ≤ (p : ℝ)) :
    ((shiftUnitInterval p hs : unitInterval) : ℝ) = (p : ℝ) - s := by
  rw [coe_shiftUnitInterval, max_eq_right (sub_nonneg.mpr hsp)]

/-- Clamped formula for `shiftUnitInterval` when `(p : ℝ) < s`. -/
theorem coe_shiftUnitInterval_of_lt (p : unitInterval) {s : ℝ} (hs : 0 ≤ s)
    (hps : (p : ℝ) < s) :
    ((shiftUnitInterval p hs : unitInterval) : ℝ) = 0 := by
  rw [coe_shiftUnitInterval, max_eq_left (sub_nonpos.mpr hps.le)]

/-- `shiftUnitInterval` is antitone in the shift amount `s`. -/
theorem shiftUnitInterval_antitone (p : unitInterval) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (h : s₁ ≤ s₂) :
    shiftUnitInterval p hs₂ ≤ shiftUnitInterval p hs₁ := by
  rw [← Subtype.coe_le_coe, coe_shiftUnitInterval, coe_shiftUnitInterval]
  exact max_le_max_left 0 (sub_le_sub_left h (p : ℝ))

end ShiftUnitInterval

end Papers.arxiv_2501_05748
