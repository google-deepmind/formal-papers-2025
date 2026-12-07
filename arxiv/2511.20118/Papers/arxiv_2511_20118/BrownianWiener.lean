module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Papers.arxiv_2511_20118.BrownianProperties
public import Papers.arxiv_2511_20118.KolmogorovChentsov

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Construction of Standard Real Brownian Motion, Time Inversion, and Wiener Measure

This module wires together `gaussianLimit`, internal covering bounds on `[0, k + 1) ⊆ ℝ≥0`,
double-factorial Gaussian Kolmogorov moment identities, and the localized Kolmogorov–Chentsov
continuity theorem to construct standard real Brownian motion with everywhere locally `γ`-Hölder
paths for all `γ ∈ (0, 1 / 2)`, establish time-inversion invariance `t ↦ t * B (1 / t)` and the
almost-sure strong law `B t / t → 0` at infinity, specialize the fourth-moment Kolmogorov–Chentsov
bound on `[0, 1]`, and construct Wiener measure on `C(ℝ≥0, ℝ)` (identifying it with
`canonicalWienerMeasure`) from Sections 1, 2.3–2.4, and 5 of Rémy Degenne, David Ledvinka, Etienne
Marion, and Peter Pfaffelhuber, *"Formalization of Brownian motion in Lean"* (`arXiv:2511.20118v2`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2511.20118».exists_modification_isPreBrownianReal`, `preBrownianMk`,
  `isModification_preBrownianMk`, `ae_eq_preBrownianMk`, `measurable_preBrownianMk`,
  `continuous_preBrownianMk`, `memHolderLocally_preBrownianMk`, `isBrownianReal_preBrownianMk`,
  `ae_memHolderLocally_of_isBrownianReal`: Measurable, everywhere continuous, locally `γ`-Hölder
  (`0 < γ < 1 / 2`) Brownian modification of any pre-Brownian motion.
* `Papers.«arxiv-2511.20118».constructedBrownian`, `continuous_constructedBrownian`,
  `measurable_constructedBrownian`, `constructedBrownian_zero_ae_eq_zero`,
  `memHolderLocally_constructedBrownian`, `isBrownianReal_constructedBrownian`,
  `hasLaw_tuple_constructedBrownian`, `exists_brownianMotion_real`,
  `exists_holder_modification_canonicalProcess_Icc_one`: Construction of standard real Brownian
  motion on `(ℝ≥0 → ℝ, gaussianLimit)`, probability-space inhabitation, and fourth-moment
  Kolmogorov–Chentsov Hölder modification on `[0, 1]`.
* `Papers.«arxiv-2511.20118».isPreBrownianReal_timeInversion`, `isBrownianReal_timeInversion`,
  `tendsto_brownian_div_atTop`, `tendsto_brownian_div_atTop_real`,
  `brownian_invariance_properties`: Time-inversion Brownian motion `t * B (1 / t)`, almost-sure
  decay `B t / t → 0` as `t → ∞`, and the four-part Brownian invariance proposition.
* `Papers.«arxiv-2511.20118».borel_continuousMap_eq_iSup_comap_eval`,
  `borel_continuousMap_eq_comap_coe`, `measurable_toContinuousMap_iff_eval`,
  `constructedBrownianPath`, `measurable_constructedBrownianPath`, `wienerMeasureReal`,
  `isProbabilityMeasure_wienerMeasureReal`, `isBrownianReal_wienerCoord`,
  `wienerMeasureReal_eq_canonicalWienerMeasure`: Compact-open Borel `σ`-algebra characterization on
  `C(X, Y)`, Wiener measure on `C(ℝ≥0, ℝ)`, and its equality with `canonicalWienerMeasure`.

## Source correspondence

* Section 1 (`main.tex` L107–L113) & Section 5 (`\label{S:BM}`, `main.tex` L1021–L1039,
  L1080–L1083): `exists_modification_isPreBrownianReal`, `preBrownianMk`,
  `isModification_preBrownianMk`, `ae_eq_preBrownianMk`, `measurable_preBrownianMk`,
  `continuous_preBrownianMk`, `memHolderLocally_preBrownianMk`, `isBrownianReal_preBrownianMk`,
  `ae_memHolderLocally_of_isBrownianReal`, `constructedBrownian`, `ae_eq_constructedBrownian`,
  `continuous_constructedBrownian`, `measurable_constructedBrownian`,
  `constructedBrownian_zero_ae_eq_zero`, `memHolderLocally_constructedBrownian`,
  `isBrownianReal_constructedBrownian`, `hasLaw_tuple_constructedBrownian`,
  `exists_brownianMotion_real`.
* Section 2.3–2.4 (`main.tex` L218–L224, L245):
  `exists_holder_modification_canonicalProcess_Icc_one`.
* Section 5 (`main.tex` L1059–L1083): `isPreBrownianReal_timeInversion`,
  `isBrownianReal_timeInversion`, `tendsto_brownian_div_atTop`,
  `tendsto_brownian_div_atTop_real`, `brownian_invariance_properties`.
* Section 5 (`main.tex` L1112–L1123): `borel_continuousMap_eq_iSup_comap_eval`,
  `borel_continuousMap_eq_comap_coe`, `measurable_toContinuousMap_iff_eval`,
  `constructedBrownianPath`, `measurable_constructedBrownianPath`, `wienerMeasureReal`,
  `isProbabilityMeasure_wienerMeasureReal`, `isBrownianReal_wienerCoord`,
  `wienerCoord_zero_ae_eq_zero`, `ae_memHolderLocally_wienerCoord`,
  `wienerMeasureReal_eq_canonicalWienerMeasure`.
-/

public section

namespace Papers.arxiv_2511_20118

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open scoped ENNReal NNReal Nat Real Topology

/-! ### `preBrownianMk` and construction of standard real Brownian motion -/

section PreBrownianMk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma iSup_kolmogorov_ratio_eq_half :
    (⨆ m : ℕ, (((((m + 2 : ℕ) : ℝ) - 1) / (2 * ((m + 2 : ℕ) : ℝ)) : ℝ) : EReal)) =
      ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun m ↦ EReal.coe_le_coe_iff.mpr
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)))
    (le_of_forall_lt fun z hz ↦ ?_)
  induction z using EReal.rec with
  | bot =>
    exact (EReal.bot_lt_coe _).trans_le
      (le_iSup (fun m : ℕ ↦ (((((m + 2 : ℕ) : ℝ) - 1) / (2 * ((m + 2 : ℕ) : ℝ)) : ℝ) : EReal)) 0)
  | coe r =>
    have hgap : 0 < 1 - 2 * r := by linarith [EReal.coe_lt_coe_iff.mp hz]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - 2 * r))
    have hmul : 1 < ((m + 2 : ℕ) : ℝ) * (1 - 2 * r) :=
      (div_lt_iff₀ hgap).mp (hm.trans (by exact_mod_cast (by omega : m < m + 2)))
    have hlt : r < (((m + 2 : ℕ) : ℝ) - 1) / (2 * ((m + 2 : ℕ) : ℝ)) :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    exact (EReal.coe_lt_coe_iff.mpr hlt).trans_le
      (le_iSup (fun k : ℕ ↦ (((((k + 2 : ℕ) : ℝ) - 1) / (2 * ((k + 2 : ℕ) : ℝ)) : ℝ) : EReal)) m)
  | top => exact absurd hz (not_lt_of_gt (EReal.coe_lt_top _))

/-- Every real pre-Brownian motion `X` admits a measurable modification `Y` whose sample paths
are everywhere continuous and locally `γ`-Hölder on `ℝ≥0` for every `0 < γ < 1 / 2`. -/
theorem exists_modification_isPreBrownianReal (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsModification P X Y ∧ (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous (Y · ω)) ∧
      ∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (Y · ω) := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  let U : ℕ → Set ℝ≥0 := fun k ↦ Set.Ico (0 : ℝ≥0) (k + 1 : ℕ)
  have hU_mono : Monotone U := fun _ _ hjk ↦
    Set.Ico_subset_Ico_right (Nat.cast_le.mpr (Nat.add_le_add_right hjk 1))
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    (show U k = Set.Iio ((k + 1 : ℕ) : ℝ≥0) by ext t; simp [U]) ▸ isOpen_Iio
  have hU_cov : (⋃ k, U k) = Set.univ := Set.eq_univ_of_forall fun t ↦
    let ⟨k, hk⟩ := exists_nat_gt t
    Set.mem_iUnion.mpr ⟨k, zero_le, hk.trans_le (by exact_mod_cast Nat.le_succ k)⟩
  obtain ⟨Y, hmod, hmeas, hcont, hloc⟩ := exists_measurable_modification_holder_iSup
    hU_mono hU_open hU_cov (c := fun k ↦ (k + 1 : ℕ)) (d := 1) (fun _ ↦ by positivity) zero_lt_one
    (fun k ↦ hasBoundedInternalCoveringNumber_Ico_nnreal (k + 1))
    (p := fun m ↦ 2 * ((m + 2 : ℕ) : ℝ)) (q := fun m ↦ ((m + 2 : ℕ) : ℝ))
    (fun _ ↦ by positivity) (fun m ↦ by exact_mod_cast (by omega : 1 < m + 2))
    (fun m ↦ ⟨((2 * (m + 2) - 1)‼ : ℝ≥0),
      isAEKolmogorovProcess_of_isPreBrownianReal hX (n := m + 2) (by omega)⟩)
  exact ⟨Y, hmod, hmeas, hcont, fun ω γ hγ₀ hγ ↦
    hloc ω γ hγ₀ (iSup_kolmogorov_ratio_eq_half.symm ▸ EReal.coe_lt_coe_iff.mpr hγ)⟩

/-- Canonical measurable, everywhere continuous, locally Hölder Brownian modification associated
with `hX : IsPreBrownianReal X P`. -/
noncomputable def preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  (exists_modification_isPreBrownianReal X hX).choose

/-- Definitional unfolding of `preBrownianMk` via `exists_modification_isPreBrownianReal`. -/
theorem preBrownianMk_def (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) :
    preBrownianMk X hX = (exists_modification_isPreBrownianReal X hX).choose := by rfl

/-- `preBrownianMk X hX` is a `P`-modification of `X`. -/
theorem isModification_preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) :
    IsModification P X (preBrownianMk X hX) :=
  (exists_modification_isPreBrownianReal X hX).choose_spec.1

/-- Coordinatewise `P`-almost-everywhere equality `X t =ᵐ[P] preBrownianMk X hX t`. -/
theorem ae_eq_preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) (t : ℝ≥0) :
    X t =ᵐ[P] preBrownianMk X hX t :=
  ProbabilityTheory.isModification_iff.mp (isModification_preBrownianMk X hX) t

/-- Every marginal `preBrownianMk X hX t` is measurable. -/
theorem measurable_preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) (t : ℝ≥0) :
    Measurable (preBrownianMk X hX t) :=
  (exists_modification_isPreBrownianReal X hX).choose_spec.2.1 t

/-- Every sample path `t ↦ preBrownianMk X hX t ω` is continuous on `ℝ≥0`. -/
theorem continuous_preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) (ω : Ω) :
    Continuous (preBrownianMk X hX · ω) :=
  (exists_modification_isPreBrownianReal X hX).choose_spec.2.2.1 ω

/-- Every sample path of `preBrownianMk X hX` is locally `γ`-Hölder on `ℝ≥0` for `0 < γ < 1 / 2`. -/
theorem memHolderLocally_preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) (ω : Ω)
    (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) :
    MemHolderLocally γ (preBrownianMk X hX · ω) :=
  (exists_modification_isPreBrownianReal X hX).choose_spec.2.2.2 ω γ hγ₀ hγ

/-- `preBrownianMk X hX` is a standard real Brownian motion under `P`. -/
theorem isBrownianReal_preBrownianMk (X : ℝ≥0 → Ω → ℝ) (hX : IsPreBrownianReal X P) :
    IsBrownianReal (preBrownianMk X hX) P where
  toIsPreBrownianReal := hX.congr (ae_eq_preBrownianMk X hX)
  cont := Filter.Eventually.of_forall (continuous_preBrownianMk X hX)

/-- Any standard real Brownian motion `B` has `P`-almost surely locally `γ`-Hölder sample paths
simultaneously for all exponents `γ ∈ (0, 1 / 2)`. -/
theorem ae_memHolderLocally_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (B · ω) := by
  let W : ℝ≥0 → Ω → ℝ := preBrownianMk B hB.toIsPreBrownianReal
  have hind : Indistinguishable P B W :=
    indistinguishable_of_isModification_of_continuous hB.cont
      (Filter.Eventually.of_forall (continuous_preBrownianMk B hB.toIsPreBrownianReal))
      (isModification_preBrownianMk B hB.toIsPreBrownianReal)
  filter_upwards [hind] with ω hω γ hγ₀ hγ
  rw [show (B · ω) = (W · ω) from funext hω]
  exact memHolderLocally_preBrownianMk B hB.toIsPreBrownianReal ω γ hγ₀ hγ

end PreBrownianMk

section ConstructedBrownian

/-- Standard real Brownian motion constructed on `(ℝ≥0 → ℝ, gaussianLimit)` via `preBrownianMk`. -/
noncomputable def constructedBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  preBrownianMk canonicalProcess isPreBrownianReal_canonicalProcess

/-- Definitional unfolding of `constructedBrownian`. -/
theorem constructedBrownian_def :
    constructedBrownian = preBrownianMk canonicalProcess isPreBrownianReal_canonicalProcess := by
  rfl

/-- `constructedBrownian` is a modification of `canonicalProcess` under `gaussianLimit`. -/
theorem isModification_constructedBrownian :
    IsModification gaussianLimit canonicalProcess constructedBrownian :=
  constructedBrownian_def ▸
    isModification_preBrownianMk canonicalProcess isPreBrownianReal_canonicalProcess

/-- Coordinatewise `gaussianLimit`-almost-everywhere equality with `canonicalProcess`. -/
theorem ae_eq_constructedBrownian (t : ℝ≥0) :
    canonicalProcess t =ᵐ[gaussianLimit] constructedBrownian t :=
  ProbabilityTheory.isModification_iff.mp isModification_constructedBrownian t

/-- Every marginal `constructedBrownian t` is measurable on `ℝ≥0 → ℝ`. -/
theorem measurable_constructedBrownian (t : ℝ≥0) : Measurable (constructedBrownian t) :=
  constructedBrownian_def ▸
    measurable_preBrownianMk canonicalProcess isPreBrownianReal_canonicalProcess t

/-- Every sample path `t ↦ constructedBrownian t ω` is everywhere continuous on `ℝ≥0`. -/
theorem continuous_constructedBrownian (ω : ℝ≥0 → ℝ) : Continuous (constructedBrownian · ω) :=
  constructedBrownian_def ▸
    continuous_preBrownianMk canonicalProcess isPreBrownianReal_canonicalProcess ω

/-- Every sample path of `constructedBrownian` is locally `γ`-Hölder for `0 < γ < 1 / 2`. -/
theorem memHolderLocally_constructedBrownian (ω : ℝ≥0 → ℝ) (γ : ℝ≥0)
    (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) :
    MemHolderLocally γ (constructedBrownian · ω) :=
  constructedBrownian_def ▸ memHolderLocally_preBrownianMk canonicalProcess
    isPreBrownianReal_canonicalProcess ω γ hγ₀ hγ

/-- `constructedBrownian` is a standard real Brownian motion under `gaussianLimit`. -/
theorem isBrownianReal_constructedBrownian :
    IsBrownianReal constructedBrownian gaussianLimit :=
  constructedBrownian_def ▸
    isBrownianReal_preBrownianMk canonicalProcess isPreBrownianReal_canonicalProcess

/-- At time `0`, `constructedBrownian 0 = 0` `gaussianLimit`-almost surely. -/
theorem constructedBrownian_zero_ae_eq_zero :
    ∀ᵐ ω ∂gaussianLimit, constructedBrownian 0 ω = 0 :=
  isBrownianReal_constructedBrownian.eval_zero_ae_eq_zero

/-- Finite-dimensional tuple laws of `constructedBrownian`: `(B (t 0), …, B (t (n - 1)))` has
centered multivariate normal distribution with covariance `min (t i) (t j)`. -/
theorem hasLaw_tuple_constructedBrownian (n : ℕ) (t : Fin n → ℝ≥0) :
    HasLaw (fun ω ↦ toLp 2 (fun i ↦ constructedBrownian (t i) ω))
      (multivariateGaussian 0 (Matrix.of fun i j ↦ min (t i : ℝ) (t j : ℝ))) gaussianLimit :=
  (isBrownianReal_iff_multivariateGaussian.mp isBrownianReal_constructedBrownian).2 n t

/-- Existence of a probability space `(Ω, P)` and measurable process `B : ℝ≥0 → Ω → ℝ` with
everywhere continuous and locally `γ`-Hölder (`0 < γ < 1 / 2`) paths, `B 0 = 0` almost surely,
and standard Brownian law `IsBrownianReal B P`. -/
theorem exists_brownianMotion_real :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (B · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (B · ω)) ∧
      (∀ᵐ ω ∂P, B 0 ω = 0) ∧ IsBrownianReal B P :=
  ⟨ℝ≥0 → ℝ, inferInstance, gaussianLimit, inferInstance, constructedBrownian,
    measurable_constructedBrownian, continuous_constructedBrownian,
    memHolderLocally_constructedBrownian, constructedBrownian_zero_ae_eq_zero,
    isBrownianReal_constructedBrownian⟩

/-- Fourth-moment Kolmogorov–Chentsov specialization on `[0, 1]`: the restriction of
`canonicalProcess` to `[0, 1] ⊆ ℝ≥0` satisfies the `(4, 2, 3)` Kolmogorov moment condition under
`gaussianLimit` and admits an everywhere continuous modification `Y` with `β`-Hölder sample paths
for every `0 < β < 1 / 4`. -/
theorem exists_holder_modification_canonicalProcess_Icc_one :
    IsKolmogorovProcess (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ canonicalProcess t.1) gaussianLimit 4 2 3 ∧
    ∃ Y : Set.Icc (0 : ℝ≥0) 1 → (ℝ≥0 → ℝ) → ℝ,
      IsModification gaussianLimit (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ canonicalProcess t.1) Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      ∀ (ω : ℝ≥0 → ℝ) (β : ℝ≥0), 0 < (β : ℝ) → (β : ℝ) < 1 / 4 →
        ∃ C : ℝ≥0, HolderWith C β (Y · ω) := by
  have hK : IsKolmogorovProcess (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ canonicalProcess t.1)
      gaussianLimit 4 2 3 := by
    have h42 := (isKolmogorovProcess_canonicalProcess (n := 2) (by decide)).restrict
      (Set.Icc (0 : ℝ≥0) 1)
    have hp : (2 * (2 : ℕ) : ℝ) = 4 := by norm_num
    have hq : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hM : (((2 * 2 - 1)‼ : ℕ) : ℝ≥0) = 3 := by
      have h3 : (2 * 2 - 1)‼ = 3 := by decide
      rw [h3]; norm_num
    rwa [hp, hq, hM] at h42
  have hcov : HasBoundedInternalCoveringNumber (Set.univ : Set (Set.Icc (0 : ℝ≥0) 1)) 1 1 := by
    have hA := hasBoundedInternalCoveringNumber_Icc_nnreal 1
    rw [hasBoundedInternalCoveringNumber_iff] at hA ⊢
    intro ε hε hdiam
    have himg : ((↑) '' (Set.univ : Set (Set.Icc (0 : ℝ≥0) 1)) : Set ℝ≥0) = Set.Icc 0 1 :=
      Set.image_univ.trans Subtype.range_coe
    rw [(isometry_subtype_coe.coveringNumber_image' Subtype.val_injective.injOn).symm.trans
      (congrArg (Metric.coveringNumber ε) himg)]
    exact hA ε hε (((isometry_subtype_coe.ediam_image
      (Set.univ : Set (Set.Icc (0 : ℝ≥0) 1))).symm.trans
      (congrArg Metric.ediam himg)) ▸ hdiam)
  refine ⟨hK, ?_⟩
  obtain ⟨Y, hmod, hcont, hhold⟩ := exists_modification_holder hcov zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) < 2) hK.IsAEKolmogorovProcess
  exact ⟨Y, hmod, hcont, fun ω β hβ₀ hβ ↦ hhold ω β hβ₀ (by norm_num; exact hβ)⟩

end ConstructedBrownian

/-! ### Time-inversion Brownian motion and almost-sure strong law at infinity -/

section TimeInversion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Time inversion preserves pre-Brownian finite-dimensional laws: if `B` is a pre-Brownian
motion under `P`, then `(t, ω) ↦ (t : ℝ) * B (1 / t) ω` is a pre-Brownian motion under `P`. -/
theorem isPreBrownianReal_timeInversion {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsPreBrownianReal (fun t ω ↦ (t : ℝ) * B (1 / t) ω) P := by
  have _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hgauss : IsGaussianProcess (fun (t : ℝ≥0) ω ↦ (t : ℝ) * B (1 / t) ω) P :=
    isGaussianProcess_of_clm hB.isGaussianProcess fun t ↦
      ⟨{1 / t}, { toFun := fun x ↦ (t : ℝ) * x ⟨1 / t, Finset.mem_singleton_self _⟩
                  map_add' := fun x y ↦ by simp [mul_add]
                  map_smul' := fun c x ↦ by simp; ring
                  cont := by fun_prop }, fun _ ↦ rfl⟩
  refine isPreBrownianReal_of_covariance hgauss (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · rw [integral_const_mul, hB.integral_eval, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval]
    rcases eq_or_ne s 0 with rfl | hs; · simp
    have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs
    have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (hs_pos.trans_le hst)
    rw [min_eq_right (one_div_le_one_div_of_le hs_pos hst)]; push_cast; field_simp [ht_pos.ne']

/-- **Time-inversion invariance of Brownian motion**: if `B` is a standard real Brownian motion
under `P`, then `(t, ω) ↦ (t : ℝ) * B (1 / t) ω` is a standard real Brownian motion under `P`. -/
theorem isBrownianReal_timeInversion {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t ω ↦ (t : ℝ) * B (1 / t) ω) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (t : ℝ) * B (1 / t) ω
  have hY : IsPreBrownianReal Y P := isPreBrownianReal_timeInversion hB.toIsPreBrownianReal
  let W : ℝ≥0 → Ω → ℝ := preBrownianMk Y hY
  let Tpos := {t : ℝ≥0 // 0 < t}
  have hinv_cont : Continuous (fun t : Tpos ↦ (1 / t.1 : ℝ≥0)) := by
    have heq : (fun t : Tpos ↦ (1 / t.1 : ℝ≥0)) =
        fun t : Tpos ↦ ⟨1 / (t.1 : ℝ), by positivity⟩ := by ext t; simp; rfl
    exact heq ▸ Continuous.subtype_mk
      (continuous_const.div (NNReal.continuous_coe.comp continuous_subtype_val)
        fun t ↦ NNReal.coe_ne_zero.mpr t.2.ne') _
  have hY_pos_cont : ∀ᵐ ω ∂P, Continuous (fun t : Tpos ↦ Y t.1 ω) := by
    filter_upwards [hB.cont] with ω hω
    exact (NNReal.continuous_coe.comp continuous_subtype_val).mul (hω.comp hinv_cont)
  have hind_pos : Indistinguishable P (fun t : Tpos ↦ Y t.1) (fun t : Tpos ↦ W t.1) :=
    indistinguishable_of_isModification_of_continuous hY_pos_cont
      (Filter.Eventually.of_forall fun ω ↦
        (continuous_preBrownianMk Y hY ω).comp continuous_subtype_val)
      (ProbabilityTheory.isModification_iff.mpr fun t ↦ ae_eq_preBrownianMk Y hY t.1)
  refine { toIsPreBrownianReal := hY, cont := ?_ }
  filter_upwards [hind_pos, (isBrownianReal_preBrownianMk Y hY).eval_zero_ae_eq_zero] with ω hω h0
  have heq : (Y · ω) = (W · ω) := funext fun t ↦ by
    rcases eq_zero_or_pos t with rfl | ht; · simp [Y, W, h0]
    · exact hω ⟨t, ht⟩
  rw [heq]; exact continuous_preBrownianMk Y hY ω

/-- **Almost-sure strong law for Brownian motion at infinity** (indexed by `ℝ≥0`): for any
standard real Brownian motion `B`, `B t ω / (t : ℝ) → 0` as `t → ∞` for `P`-almost every `ω`. -/
theorem tendsto_brownian_div_atTop {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ B t ω / (t : ℝ)) atTop (𝓝 0) := by
  have hinv_lim : Tendsto (fun t : ℝ≥0 ↦ (1 / t : ℝ≥0)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hcoe_top : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b.toNNReal, fun t ht ↦ (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
    simpa only [Function.comp_def, one_div, NNReal.coe_inv, NNReal.coe_zero]
      using tendsto_inv_atTop_zero.comp hcoe_top
  filter_upwards [(isBrownianReal_timeInversion hB).tendsto_nhds_zero] with ω hω
  refine (hω.comp hinv_lim).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t _
  simp only [Function.comp_def, one_div, inv_inv, NNReal.coe_inv, inv_mul_eq_div]

/-- Real-time formulation of the almost-sure strong law at infinity: for any standard real
Brownian motion `B`, `B t.toNNReal ω / t → 0` as `t → ∞` in `ℝ` for `P`-almost every `ω`. -/
theorem tendsto_brownian_div_atTop_real {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ B t.toNNReal ω / t) atTop (𝓝 0) := by
  have htoNNReal : Tendsto Real.toNNReal atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun a ↦
      ⟨(a : ℝ), fun t ht ↦ (Real.toNNReal_coe (r := a)).symm.trans_le (Real.toNNReal_mono ht)⟩
  filter_upwards [tendsto_brownian_div_atTop hB] with ω hω
  refine (hω.comp htoNNReal).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]; rw [Real.coe_toNNReal t ht]

/-- **Basic invariance and asymptotic properties of Brownian motion**: diffusive scaling
invariance, the weak Markov property, time inversion, and `P`-almost-sure sublinear growth at
infinity. -/
theorem brownian_invariance_properties {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    (∀ ⦃c : ℝ≥0⦄, 0 < c → IsBrownianReal (fun t ω ↦ B (c * t) ω / √(c : ℝ)) P) ∧
    (∀ t₀ : ℝ≥0, IsBrownianReal (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) P ∧
      IndepFun (fun ω t ↦ B (t₀ + t) ω - B t₀ ω) (fun ω (t : Set.Iic t₀) ↦ B t ω) P) ∧
    IsBrownianReal (fun t ω ↦ (t : ℝ) * B (1 / t) ω) P ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ B t ω / (t : ℝ)) atTop (𝓝 0)) :=
  ⟨fun _ hc ↦ isBrownianReal_scaling hB hc, isBrownianReal_shift_and_indep hB,
    isBrownianReal_timeInversion hB, tendsto_brownian_div_atTop hB⟩

end TimeInversion

/-! ### Compact-open Borel `σ`-algebra and Wiener measure on `C(ℝ≥0, ℝ)` -/

section ContinuousMapBorel

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]

/-- On `C(X, Y)` for a second-countable locally compact space `X` and a second-countable regular
space `Y`, the Borel `σ`-algebra generated by the compact-open topology equals the `σ`-algebra
generated by all point evaluations `f ↦ f x`. -/
theorem borel_continuousMap_eq_iSup_comap_eval :
    borel C(X, Y) = ⨆ x : X, (borel Y).comap fun f : C(X, Y) ↦ f x := by
  refine le_antisymm ?_ ContinuousMap.iSup_comap_le_borel
  rw [borel_eq_generateFrom_of_subbasis ContinuousMap.compactOpen_eq]
  refine generateFrom_le ?_
  rintro - ⟨K, hK, U, hU, rfl⟩; dsimp only
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩; · simp
  let V : Set (Set Y) := Set.sUnion '' {F : Set (Set Y) | F.Finite ∧ F ⊆ countableBasis Y}
  have hV_basis : IsTopologicalBasis V := (isBasis_countableBasis Y).finite_sUnion
  have hV_count : V.Countable :=
    (Set.countable_ofPred_finite_subset (countable_countableBasis Y)).image _
  have hcover_step : ∀ (f : C(X, Y)), K.MapsTo f U →
      ∃ v ∈ V, closure v ⊆ U ∧ K.MapsTo f (closure v) := fun f hf ↦ by
    simp_rw [Set.mapsTo_iff_image_subset] at hf ⊢
    rw [hV_basis.open_eq_sUnion_of_closure_subset hU] at hf
    obtain ⟨b, ⟨hbV, hbU⟩, hfb⟩ :=
      (hK.image f.continuous).elim_directedOn_cover {v | v ∈ V ∧ closure v ⊆ U}
        (fun v hv ↦ hV_basis.isOpen hv.1) hf
        (by
          rintro - ⟨⟨F₁, ⟨hF₁, hsub₁⟩, rfl⟩, hcl₁⟩ - ⟨⟨F₂, ⟨hF₂, hsub₂⟩, rfl⟩, hcl₂⟩
          exact ⟨⋃₀ (F₁ ∪ F₂), ⟨⟨F₁ ∪ F₂, ⟨hF₁.union hF₂, Set.union_subset hsub₁ hsub₂⟩, rfl⟩,
            by rw [Set.sUnion_union, closure_union]; exact Set.union_subset hcl₁ hcl₂⟩,
            Set.sUnion_mono Set.subset_union_left, Set.sUnion_mono Set.subset_union_right⟩)
        (let ⟨v, ⟨_, hvV⟩, hvU⟩ := (hV_basis.nhds_basis_closure y₀).mem_iff.mp (hU.mem_nhds hy₀);
          ⟨v, ⟨hvV, hvU⟩⟩)
    exact ⟨b, hbV, hbU, hfb.trans subset_closure⟩
  have hMKU : {f : C(X, Y) | K.MapsTo f U} =
      ⋃ v ∈ V, ⋃ (_ : closure v ⊆ U), {f : C(X, Y) | K.MapsTo f (closure v)} := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨hcover_step f, fun ⟨_, _, hvU, hfv⟩ ↦ hfv.mono_right hvU⟩
  rw [hMKU]
  refine MeasurableSet.biUnion hV_count fun v _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  obtain ⟨Q, hQ_count, hQK, hQ_dense⟩ := exists_countable_dense_subset K
  have hKQ : {f : C(X, Y) | K.MapsTo f (closure v)} =
      ⋂ q ∈ Q, (fun f : C(X, Y) ↦ f q) ⁻¹' closure v := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun hf q hq ↦ hf (hQK hq), fun hf ↦ ?_⟩
    have hmapsQ : Q.MapsTo f (closure v) := fun q hq ↦ hf q hq
    simpa only [closure_closure] using (hmapsQ.closure f.continuous).mono_left hQ_dense
  rw [hKQ]; borelize Y
  refine MeasurableSet.biInter hQ_count fun q _ ↦
    MeasurableSet.preimage measurableSet_closure (Measurable.mono ?_ (le_iSup _ q) le_rfl)
  rw [BorelSpace.measurable_eq (α := Y)]; exact comap_measurable _

/-- Equality between the compact-open Borel `σ`-algebra on `C(X, Y)` and the subspace `σ`-algebra
induced from the product `σ`-algebra on `X → Y` via `{g : X → Y // Continuous g}`. -/
theorem borel_continuousMap_eq_comap_coe [mY : MeasurableSpace Y] [BorelSpace Y] :
    (inferInstance : MeasurableSpace C(X, Y)) =
      MeasurableSpace.comap (fun f : C(X, Y) ↦ (⟨f, f.continuous⟩ : {g : X → Y // Continuous g}))
        inferInstance := by
  change borel C(X, Y) =
    ((⨆ x : X, mY.comap fun g : X → Y ↦ g x).comap Subtype.val).comap
      (fun f : C(X, Y) ↦ (⟨f, f.continuous⟩ : {g : X → Y // Continuous g}))
  rw [borel_continuousMap_eq_iSup_comap_eval, ← BorelSpace.measurable_eq (α := Y),
    MeasurableSpace.comap_comp, MeasurableSpace.comap_iSup]
  exact iSup_congr fun _ ↦ by rw [MeasurableSpace.comap_comp]; rfl

/-- Pointwise evaluation criterion for Borel measurability into `C(X, Y)`. -/
theorem measurable_toContinuousMap_iff_eval {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] [BorelSpace Y] {g : Z → C(X, Y)} :
    Measurable g ↔ ∀ x : X, Measurable fun z ↦ g z x := by
  change Measurable[_, borel C(X, Y)] g ↔ _
  rw [borel_continuousMap_eq_iSup_comap_eval, ← BorelSpace.measurable_eq (α := Y)]
  simp_rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup, iSup_le_iff,
    MeasurableSpace.comap_comp, Function.comp_def]

end ContinuousMapBorel

section WienerMeasure

/-- Path-valued random variable `ω ↦ (t ↦ constructedBrownian t ω)` in `C(ℝ≥0, ℝ)`. -/
noncomputable def constructedBrownianPath (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ constructedBrownian t ω, continuous_constructedBrownian ω⟩

/-- Unapplied definitional unfolding of `constructedBrownianPath`. -/
theorem constructedBrownianPath_def :
    constructedBrownianPath =
      fun ω ↦ ⟨fun t ↦ constructedBrownian t ω, continuous_constructedBrownian ω⟩ := by rfl

/-- Pointwise evaluation of `constructedBrownianPath`. -/
@[simp, grind =]
theorem constructedBrownianPath_apply (ω : ℝ≥0 → ℝ) (t : ℝ≥0) :
    constructedBrownianPath ω t = constructedBrownian t ω := by rfl

/-- `constructedBrownianPath` is Borel measurable from `ℝ≥0 → ℝ` to `C(ℝ≥0, ℝ)`. -/
theorem measurable_constructedBrownianPath : Measurable constructedBrownianPath :=
  measurable_toContinuousMap_iff_eval.mpr fun t ↦ by
    simpa only [constructedBrownianPath_apply] using measurable_constructedBrownian t

/-- **Wiener measure** on `C(ℝ≥0, ℝ)`: the pushforward law of `constructedBrownianPath` under
`gaussianLimit`. -/
noncomputable def wienerMeasureReal : Measure C(ℝ≥0, ℝ) :=
  gaussianLimit.map constructedBrownianPath

/-- Definitional unfolding of `wienerMeasureReal`. -/
theorem wienerMeasureReal_def :
    wienerMeasureReal = gaussianLimit.map constructedBrownianPath := by rfl

/-- Evaluation of `wienerMeasureReal` on any Borel measurable subset of `C(ℝ≥0, ℝ)`. -/
@[simp, grind =]
theorem wienerMeasureReal_apply {S : Set C(ℝ≥0, ℝ)} (hS : MeasurableSet S) :
    wienerMeasureReal S = gaussianLimit (constructedBrownianPath ⁻¹' S) := by
  rw [wienerMeasureReal_def, Measure.map_apply measurable_constructedBrownianPath hS]

/-- `constructedBrownianPath` has law `wienerMeasureReal` under `gaussianLimit`. -/
theorem hasLaw_constructedBrownianPath :
    HasLaw constructedBrownianPath wienerMeasureReal gaussianLimit :=
  ⟨measurable_constructedBrownianPath.aemeasurable, wienerMeasureReal_def.symm⟩

/-- `wienerMeasureReal` is a probability measure on `C(ℝ≥0, ℝ)`. -/
instance isProbabilityMeasure_wienerMeasureReal : IsProbabilityMeasure wienerMeasureReal := by
  rw [wienerMeasureReal_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_constructedBrownianPath.aemeasurable).mpr
    inferInstance

/-- Under `wienerMeasureReal`, the canonical evaluation process `(t, f) ↦ f t` on `C(ℝ≥0, ℝ)` is
a standard real Brownian motion. -/
theorem isBrownianReal_wienerCoord :
    IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) ↦ f t) wienerMeasureReal where
  toIsPreBrownianReal := ⟨fun I ↦ by
    have hmeas : Measurable (fun f : C(ℝ≥0, ℝ) ↦ I.restrict f) :=
      measurable_pi_iff.mpr fun s ↦ ContinuousMap.measurable_eval s.1
    refine ⟨hmeas.aemeasurable, ?_⟩
    rw [wienerMeasureReal_def, Measure.map_map hmeas measurable_constructedBrownianPath]
    have hcomp : ((fun f : C(ℝ≥0, ℝ) ↦ I.restrict f) ∘ constructedBrownianPath) =
        fun ω ↦ I.restrict (constructedBrownian · ω) := by ext ω s; simp
    rw [hcomp]; exact (isBrownianReal_constructedBrownian.hasLaw I).map_eq⟩
  cont := Filter.Eventually.of_forall fun f ↦ f.continuous

/-- Under `wienerMeasureReal`, almost every continuous path starts at `0`. -/
theorem wienerCoord_zero_ae_eq_zero : ∀ᵐ f ∂wienerMeasureReal, f 0 = 0 :=
  isBrownianReal_wienerCoord.eval_zero_ae_eq_zero

/-- Under `wienerMeasureReal`, almost every path in `C(ℝ≥0, ℝ)` is locally `γ`-Hölder
simultaneously for all `0 < γ < 1 / 2`. -/
theorem ae_memHolderLocally_wienerCoord :
    ∀ᵐ (f : C(ℝ≥0, ℝ)) ∂wienerMeasureReal, ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
      MemHolderLocally γ (f : ℝ≥0 → ℝ) :=
  ae_memHolderLocally_of_isBrownianReal isBrownianReal_wienerCoord

/-- Uniqueness of Wiener measure on `C(ℝ≥0, ℝ)`: `wienerMeasureReal` coincides with the canonical
Wiener measure `canonicalWienerMeasure` constructed by gluing unit-interval Brownian paths. -/
theorem wienerMeasureReal_eq_canonicalWienerMeasure :
    wienerMeasureReal = canonicalWienerMeasure := by
  let C : Set (Set C(ℝ≥0, ℝ)) :=
    {A | ∃ (I : Finset ℝ≥0) (S : Set (I → ℝ)),
      MeasurableSet S ∧ A = (fun f : C(ℝ≥0, ℝ) ↦ I.restrict f) ⁻¹' S}
  have hgen : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · change borel C(ℝ≥0, ℝ) ≤ MeasurableSpace.generateFrom C
      rw [borel_continuousMap_eq_iSup_comap_eval, ← BorelSpace.measurable_eq (α := ℝ)]
      refine iSup_le fun t ↦ ?_
      rintro _ ⟨U, hU, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{t}, (fun x : ({t} : Finset ℝ≥0) → ℝ ↦ x ⟨t, Finset.mem_singleton_self t⟩) ⁻¹' U,
          (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ≥0))) hU, ?_⟩
      ext f; simp
    · rintro _ ⟨I, S, hS, rfl⟩
      exact (measurable_pi_iff.mpr fun s ↦ ContinuousMap.measurable_eval s.1) hS
  have hpi : IsPiSystem C := by
    classical
    rintro _ ⟨I₁, S₁, hS₁, rfl⟩ _ ⟨I₂, S₂, hS₂, rfl⟩ _
    let I := I₁ ∪ I₂
    let p₁ : (I → ℝ) → (I₁ → ℝ) := fun x s ↦ x ⟨s.1, Finset.subset_union_left s.2⟩
    let p₂ : (I → ℝ) → (I₂ → ℝ) := fun x s ↦ x ⟨s.1, Finset.subset_union_right s.2⟩
    have hp₁ : Measurable p₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hp₂ : Measurable p₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    refine ⟨I, p₁ ⁻¹' S₁ ∩ p₂ ⁻¹' S₂, (hp₁ hS₁).inter (hp₂ hS₂), ?_⟩
    ext f; rfl
  refine ext_of_generate_finite C hgen hpi (fun A hA ↦ ?_) (by simp)
  rcases hA with ⟨I, S, hS, rfl⟩
  have hmeas : Measurable (fun f : C(ℝ≥0, ℝ) ↦ I.restrict f) :=
    measurable_pi_iff.mpr fun s ↦ ContinuousMap.measurable_eval s.1
  rw [← Measure.map_apply hmeas hS, ← Measure.map_apply hmeas hS,
    (isBrownianReal_wienerCoord.hasLaw I).map_eq,
    (isBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq]

end WienerMeasure

end Papers.arxiv_2511_20118
