module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzGrid
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Multi-Operator Learning: Standing Assumptions and Network Architectures

This module formalizes the standing assumptions, function spaces, seminorms, and multi-operator
neural network architectures of Adrien Weihs, Jingmin Sun, Zecheng Zhang, and Hayden Schaeffer,
*"A Deep Learning Framework for Multi-Operator Learning: Architectures and Approximation Theory"*
(`arXiv:2510.25379v1`), under standard Lean axioms.

## Main declarations

- **Activation assumptions (`A.1`, `A.2`)**:
  `IsStrictTauberWiener`, `isStrictTauberWiener_iff_isTauberWiener`,
  `IsContOrBoundedActivation`, `isContOrBoundedActivation_relu`,
  `isContOrBoundedActivation_tanh`, `isContOrBoundedActivation_heavisideStep`.
- **Function spaces, measures, and operator families (`S.1`–`S.4`, `M.1`–`M.2`, `O.1`–`O.3`)**:
  `lebesgueOn`, `isFiniteMeasure_lebesgueOn`, `lebesgueOn_univ`, `isCompact_hypercube`,
  `nonempty_hypercube`, `volume_hypercube_eq`, `IsLipschitzBoundedSet`, `BoundedCubeBall`,
  `subset_boundedCubeBall_of_isLipschitzBoundedSet`, `supCubeDist`, `lpCubeDist`,
  `lpCubeDist_le_meas_mul_supCubeDist`, `IsMeasurableL2OperatorFamily`.
- **Single- and multi-operator network architectures**:
  `ChenChenNet`, `MONet`, `ScalarClippedMONet`, `MONetVect`, `ShallowMNO`, `DeepMNO`,
  `MONet.toScalarClippedMONet`, `ScalarClippedMONet.toShallowMNO`, `MONet.toShallowMNO`,
  `InLinearCombReluClass`, `inScalarReluClass_mono`, `inReluClass_mono`, `inScalarReluClass_zero`.

## Source correspondence

From `A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex`
(`arXiv:2510.25379v1`):

- Definition 2.1 (L379–384) & Assumption `\label{assumption:Main:assumptions:A1}` (L562):
  `Real.IsTauberWiener`, `IsStrictTauberWiener`, `isStrictTauberWiener_iff_isTauberWiener`.
- Assumption `\label{assumption:Main:assumptions:A2}` (L563): `IsContOrBoundedActivation`.
- Definition 2.2 `\label{eq:chenchen}` (L398–404): `ChenChenNet`, `ChenChenNet.eval`.
- Definition 2.6 `\label{def:networkClass}` (L491–517): `NeuralNetwork.InReluClass`,
  `NeuralNetwork.InScalarReluClass`.
- Assumptions `\label{assumption:Main:assumptions:S1}`–`\label{assumption:Main:assumptions:S4}`
  (L569–586), `\label{assumption:Main:assumptions:M1}`–`\label{assumption:Main:assumptions:M2}`
  (L589–597), `\label{assumption:Main:assumptions:O1}`–`\label{assumption:Main:assumptions:O3}`
  (L601–609): `lebesgueOn`, `IsLipschitzBoundedSet`, `BoundedCubeBall`,
  `IsMeasurableL2OperatorFamily`.
- Definition 3.1 `\label{def:uapNetwork}` / `\label{eq:mole1}` (L619–625): `MONet`,
  `ScalarClippedMONet`.
- Remark 3.2 `\label{eq:mole2}` (L630–638): `MONetVect`.
- Definition 3.3 `\label{def:scalingNetwork}` (L643–648) & Proof L1491–1500: `ShallowMNO`,
  `DeepMNO`, `MONet.toShallowMNO`, `MONet.eval_toShallowMNO`.
- Remark 3.11 `\label{rem:alternative}` (L919–924): `InLinearCombReluClass`.
-/

public section

namespace Papers.arxiv_2510_25379

open MeasureTheory NeuralNetwork PaperLib

/-! ### Section 1: Activation Assumptions (`A.1` and `A.2`) -/

/-- Strict-interval formulation `a < b` of the Tauber–Wiener property from the background section
of `arXiv:2510.25379v1`. -/
def IsStrictTauberWiener (σ : ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (f : C(Set.Icc a b, ℝ)) {ε : ℝ}, 0 < ε →
    ∃ (N : ℕ) (c lam θ : Fin N → ℝ),
      ∀ x : Set.Icc a b, |f x - Real.ridgeComb σ c lam θ (x : ℝ)| < ε

lemma isStrictTauberWiener_def (σ : ℝ → ℝ) :
    IsStrictTauberWiener σ ↔
      ∀ (a b : ℝ), a < b → ∀ (f : C(Set.Icc a b, ℝ)) {ε : ℝ}, 0 < ε →
        ∃ (N : ℕ) (c lam θ : Fin N → ℝ),
          ∀ x : Set.Icc a b, |f x - Real.ridgeComb σ c lam θ (x : ℝ)| < ε := by rfl

/-- Equivalence between the strict-interval (`a < b`) Tauber–Wiener predicate and the canonical
`Real.IsTauberWiener` (`a ≤ b`) predicate. -/
theorem isStrictTauberWiener_iff_isTauberWiener {σ : ℝ → ℝ} :
    IsStrictTauberWiener σ ↔ Real.IsTauberWiener σ := by
  rw [isStrictTauberWiener_def, Real.isTauberWiener_iff]
  refine ⟨fun h a b hab f ε hε ↦ ?_, fun h a b hlt ↦ h a b hlt.le⟩
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact h a b hlt f hε
  · let a0 : Set.Icc a a := ⟨a, le_rfl, le_rfl⟩
    obtain ⟨N, c, lam, θ, happr⟩ := h a (a + 1) (by linarith) (ContinuousMap.const _ (f a0)) hε
    refine ⟨N, c, lam, θ, fun x ↦ ?_⟩
    have hx : x = a0 := Subtype.ext (le_antisymm x.2.2 x.2.1)
    subst hx; simpa using happr ⟨a, le_rfl, by linarith⟩

/-- Standing Assumption `A.2`: the scalar activation `σ : ℝ → ℝ` is either continuous on `ℝ` or
Borel measurable and globally bounded on `ℝ`. -/
def IsContOrBoundedActivation (σ : ℝ → ℝ) : Prop :=
  Continuous σ ∨ (Measurable σ ∧ ∃ B : ℝ, ∀ t : ℝ, |σ t| ≤ B)

@[simp, grind =]
lemma isContOrBoundedActivation_iff {σ : ℝ → ℝ} :
    IsContOrBoundedActivation σ ↔
      Continuous σ ∨ (Measurable σ ∧ ∃ B : ℝ, ∀ t : ℝ, |σ t| ≤ B) := by rfl

/-- Every continuous activation satisfies Standing Assumption `A.2`. -/
theorem IsContOrBoundedActivation.of_continuous {σ : ℝ → ℝ} (hσ : Continuous σ) :
    IsContOrBoundedActivation σ := Or.inl hσ

/-- Every activation satisfying Standing Assumption `A.2` is Borel measurable. -/
theorem IsContOrBoundedActivation.measurable {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ) :
    Measurable σ := hσ.elim Continuous.measurable And.left

/-- On any compact space `X`, composing an `A.2` activation `σ` with a continuous real-valued map
`φ : X → ℝ` yields a uniformly bounded Borel measurable function. -/
theorem IsContOrBoundedActivation.bdd_comp_continuous {σ : ℝ → ℝ}
    (hσ : IsContOrBoundedActivation σ) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {φ : X → ℝ} (hφ : Continuous φ) :
    Measurable (fun x ↦ σ (φ x)) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |σ (φ x)| ≤ M := by
  refine ⟨hσ.measurable.comp hφ.measurable, ?_⟩
  rcases hσ with hc | ⟨_, B, hB⟩
  · obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_abs.comp (hc.comp hφ)).continuousOn
    exact ⟨max 0 M, le_max_left 0 M, fun x ↦
      le_trans (hM ⟨x, Set.mem_univ x, rfl⟩) (le_max_right 0 M)⟩
  · exact ⟨max 0 B, le_max_left 0 B, fun x ↦ le_trans (hB (φ x)) (le_max_right 0 B)⟩

/-- ReLU satisfies Standing Assumption `A.2`. -/
theorem isContOrBoundedActivation_relu : IsContOrBoundedActivation relu :=
  .of_continuous continuous_relu

/-- Hyperbolic tangent satisfies Standing Assumption `A.2`. -/
theorem isContOrBoundedActivation_tanh : IsContOrBoundedActivation Real.tanh :=
  .of_continuous Real.continuous_tanh

/-- The discontinuous Heaviside step activation satisfies Standing Assumption `A.2`. -/
theorem isContOrBoundedActivation_heavisideStep :
    IsContOrBoundedActivation Real.heavisideStep := by
  refine Or.inr ⟨by rw [Real.heavisideStep_def]; exact measurable_const.indicator measurableSet_Ici,
    1, fun t ↦ ?_⟩
  rw [abs_of_nonneg (Real.heavisideStep_nonneg t)]; exact Real.heavisideStep_le_one t

/-! ### Section 2: Spaces, Measures, and Operator Assumptions (`S.1`–`S.4`, `M.1`–`M.2`, `O.3`) -/

/-- Canonical subspace Lebesgue measure on `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lebesgueOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Measure Ω :=
  Measure.comap Subtype.val volume

lemma lebesgueOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    lebesgueOn Ω = Measure.comap Subtype.val volume := by rfl

/-- Total mass of `lebesgueOn Ω` on a compact set `Ω` equals `volume Ω`. -/
theorem lebesgueOn_univ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) :
    lebesgueOn Ω Set.univ = volume Ω := by
  rw [lebesgueOn_def, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ hΩ.isClosed.measurableSet.subtype_image hs) _ MeasurableSet.univ,
    Subtype.coe_image_univ]

/-- On any compact subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`, `lebesgueOn Ω` is a finite measure. -/
theorem isFiniteMeasure_lebesgueOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) : IsFiniteMeasure (lebesgueOn Ω) :=
  ⟨by rw [lebesgueOn_univ hΩ]; exact hΩ.measure_lt_top⟩

/-- Every coordinate hypercube `[-γ, γ]^d ⊆ EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_hypercube (d : ℕ) (γ : ℝ) : IsCompact (hypercube d γ) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have heq : hypercube d γ = e.symm '' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-γ) γ) := by
    ext x; refine ⟨fun hx ↦ ⟨e x, fun i _ ↦ mem_hypercube_iff.mp hx i, e.symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩; exact mem_hypercube_iff.mpr fun i ↦ hy i (Set.mem_univ i)
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

/-- For `0 ≤ γ`, the hypercube `[-γ, γ]^d` contains `0` and is nonempty. -/
theorem nonempty_hypercube (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) : (hypercube d γ).Nonempty :=
  ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by simp [hγ], by simp [hγ]⟩⟩

/-- Standing Assumption `S.4`: `L_U`-Lipschitz, `β_U`-bounded functions on `[-γ, γ]^d`. -/
def IsLipschitzBoundedSet (d : ℕ) (γ L_U β_U : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  (∀ u ∈ U, ∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_U * ‖x - y‖) ∧
    ∀ u ∈ U, ∀ x ∈ hypercube d γ, |u x| ≤ β_U

@[simp, grind =]
lemma isLipschitzBoundedSet_iff {d : ℕ} {γ L_U β_U : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d) → ℝ)} :
    IsLipschitzBoundedSet d γ L_U β_U U ↔
      (∀ u ∈ U, ∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_U * ‖x - y‖) ∧
        ∀ u ∈ U, ∀ x ∈ hypercube d γ, |u x| ≤ β_U := by rfl

/-- Canonical `L^∞`-ball `{u | ‖u‖_{L^∞(Ω)} ≤ β}` of Lebesgue-measurable functions on `Ω`. -/
def BoundedCubeBall (d : ℕ) (γ β : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | AEStronglyMeasurable u (Measure.restrict volume (hypercube d γ)) ∧
    ∀ x ∈ hypercube d γ, |u x| ≤ β}

@[simp, grind =]
lemma mem_boundedCubeBall_iff {d : ℕ} {γ β : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ BoundedCubeBall d γ β ↔
      AEStronglyMeasurable u (Measure.restrict volume (hypercube d γ)) ∧
        ∀ x ∈ hypercube d γ, |u x| ≤ β := by rfl

/-- Any set `U` satisfying Assumption `S.4` (`0 ≤ L_U`) lies in `BoundedCubeBall d γ β_U`. -/
theorem subset_boundedCubeBall_of_isLipschitzBoundedSet {d : ℕ} {γ L_U β_U : ℝ}
    (hL : 0 ≤ L_U) {U : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hU : IsLipschitzBoundedSet d γ L_U β_U U) :
    U ⊆ BoundedCubeBall d γ β_U := fun u hu ↦ by
  refine ⟨?_, hU.2 u hu⟩
  have hlip : LipschitzOnWith (Real.toNNReal L_U) u (hypercube d γ) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_U hL]; exact hU.1 u hu x hx y hy
  exact hlip.continuousOn.aestronglyMeasurable (isCompact_hypercube d γ).isClosed.measurableSet

/-- Uniform supremum distance `sup_{x ∈ [-γ, γ]^d} |u₁ x - u₂ x|` on `hypercube d γ`. -/
noncomputable def supCubeDist (d : ℕ) (γ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun x ↦ |u₁ x - u₂ x|) '' hypercube d γ)

lemma supCubeDist_def (d : ℕ) (γ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    supCubeDist d γ u₁ u₂ = sSup ((fun x ↦ |u₁ x - u₂ x|) '' hypercube d γ) := by rfl

lemma le_supCubeDist {d : ℕ} {γ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hbdd : ∀ x ∈ hypercube d γ, |u₁ x - u₂ x| ≤ B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ hypercube d γ) : |u₁ x - u₂ x| ≤ supCubeDist d γ u₁ u₂ :=
  le_csSup ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hbdd y hy⟩ ⟨x, hx, rfl⟩

lemma supCubeDist_le {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ} (h : ∀ x ∈ hypercube d γ, |u₁ x - u₂ x| ≤ B) : supCubeDist d γ u₁ u₂ ≤ B :=
  csSup_le ((nonempty_hypercube d hγ).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma supCubeDist_nonneg {d : ℕ} {γ : ℝ} (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ supCubeDist d γ u₁ u₂ :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

/-- `L^r([-γ, γ]^d)` seminorm distance `‖u₁ - u₂‖_{L^r([-γ, γ]^d)}` via `MeasureTheory.eLpNorm`. -/
noncomputable def lpCubeDist (d : ℕ) (γ r : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (eLpNorm (fun x ↦ u₁ x - u₂ x) (ENNReal.ofReal r)
    (Measure.restrict volume (hypercube d γ))).toReal

lemma lpCubeDist_def (d : ℕ) (γ r : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    lpCubeDist d γ r u₁ u₂ =
      (eLpNorm (fun x ↦ u₁ x - u₂ x) (ENNReal.ofReal r)
        (Measure.restrict volume (hypercube d γ))).toReal := by rfl

/-- Exact Lebesgue volume `(2 * γ)^d` of `hypercube d γ` for `0 ≤ γ`. -/
theorem volume_hypercube_eq (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume (hypercube d γ) = ENNReal.ofReal ((2 * γ) ^ d) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpres : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : hypercube d γ = e ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-γ) γ) := by
    ext x; simp only [mem_hypercube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, hpres.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show γ - -γ = 2 * γ by ring, ENNReal.ofReal_pow (by positivity)]

/-- Embedding bound `‖u₁ - u₂‖_{L^r(Ω)} ≤ |Ω|^{1/r} sup_{x ∈ Ω} |u₁ x - u₂ x|` on
`BoundedCubeBall d γ β` for `1 ≤ r` and `0 ≤ γ`, where `|Ω| = (2 * γ)^d`. -/
theorem lpCubeDist_le_meas_mul_supCubeDist {d : ℕ} {γ β r : ℝ} (hγ : 0 ≤ γ)
    (hr : 1 ≤ r) {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : u₁ ∈ BoundedCubeBall d γ β) (hu₂ : u₂ ∈ BoundedCubeBall d γ β) :
    lpCubeDist d γ r u₁ u₂ ≤ ((2 * γ) ^ d) ^ (1 / r) * supCubeDist d γ u₁ u₂ := by
  set μ := Measure.restrict volume (hypercube d γ)
  set M := supCubeDist d γ u₁ u₂
  have hbdd2 : ∀ x ∈ hypercube d γ, |u₁ x - u₂ x| ≤ 2 * β := fun x hx ↦ by
    linarith [abs_sub (u₁ x) (u₂ x), hu₁.2 x hx, hu₂.2 x hx]
  have hM0 : 0 ≤ M := supCubeDist_nonneg u₁ u₂
  have hae : ∀ᵐ x ∂μ, ‖u₁ x - u₂ x‖ ≤ M := by
    rw [ae_restrict_iff' (isCompact_hypercube d γ).isClosed.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact le_supCubeDist hbdd2 hx
  have heLp : eLpNorm (fun x ↦ u₁ x - u₂ x) (ENNReal.ofReal r) μ ≤
      μ Set.univ ^ (ENNReal.ofReal r).toReal⁻¹ * ENNReal.ofReal M :=
    eLpNorm_le_of_ae_bound (hu₁.1.sub hu₂.1) hae
  have hμ_univ : μ Set.univ = ENNReal.ofReal ((2 * γ) ^ d) := by
    rw [Measure.restrict_apply_univ, volume_hypercube_eq d hγ]
  rw [hμ_univ, ENNReal.toReal_ofReal (by linarith : 0 ≤ r), ← one_div] at heLp
  have hfin : ENNReal.ofReal ((2 * γ) ^ d) ^ (1 / r) * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hfin heLp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM0,
    ENNReal.toReal_ofReal (by positivity)] at hto
  simpa [lpCubeDist, μ, M] using hto

/-- Standing Assumption `O.3`: the operator family `G : W → C(U, C(Ω_V, ℝ))` is Borel measurable
and `(α, u, x) ↦ G α u x` is square-integrable with respect to `ν × μ × lam`. -/
def IsMeasurableL2OperatorFamily {W U Ω_V : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [TopologicalSpace U] [MeasurableSpace U] [TopologicalSpace Ω_V] [MeasurableSpace Ω_V]
    (ν : Measure W) (μ : Measure U) (lam : Measure Ω_V) (G : W → C(U, C(Ω_V, ℝ))) : Prop :=
  BorelSpace W ∧ BorelSpace U ∧ BorelSpace Ω_V ∧
    Measurable G ∧ MemLp (fun p : W × U × Ω_V ↦ G p.1 p.2.1 p.2.2) 2 (ν.prod (μ.prod lam))

@[simp, grind =]
lemma isMeasurableL2OperatorFamily_iff {W U Ω_V : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [TopologicalSpace U] [MeasurableSpace U] [TopologicalSpace Ω_V] [MeasurableSpace Ω_V]
    {ν : Measure W} {μ : Measure U} {lam : Measure Ω_V} {G : W → C(U, C(Ω_V, ℝ))} :
    IsMeasurableL2OperatorFamily ν μ lam G ↔
      BorelSpace W ∧ BorelSpace U ∧ BorelSpace Ω_V ∧
        Measurable G ∧
        MemLp (fun p : W × U × Ω_V ↦ G p.1 p.2.1 p.2.2) 2 (ν.prod (μ.prod lam)) := by rfl

/-! ### Section 3: Single- and Multi-Operator Network Architectures -/

/-- Single-operator Chen–Chen network (`\mathrm{Net}` in Equation `(1)` of `arXiv:2510.25379v1`). -/
@[ext]
structure ChenChenNet (Ω_U : Type*) (d : ℕ) where
  /-- Number of input sensor points `m`. -/
  m : ℕ
  /-- Branch hidden width `n`. -/
  nWidth : ℕ
  /-- Trunk width `p`. -/
  pTrunk : ℕ
  /-- Branch linear readout weights `c_{ki}`. -/
  c : Fin pTrunk → Fin nWidth → ℝ
  /-- Trunk scalar biases `ζ_k`. -/
  ζ : Fin pTrunk → ℝ
  /-- Branch hidden biases `θ_{ki}`. -/
  θ : Fin pTrunk → Fin nWidth → ℝ
  /-- Branch sensor weights `ξ_{kij}`. -/
  ξ : Fin pTrunk → Fin nWidth → Fin m → ℝ
  /-- Trunk spatial frequency vectors `ω_k ∈ ℝ^d`. -/
  ω : Fin pTrunk → EuclideanSpace ℝ (Fin d)
  /-- Discretization sensor points `x_j ∈ Ω_U`. -/
  sensorU : Fin m → Ω_U

namespace ChenChenNet

/-- Evaluation `\mathrm{Net}[u](x)` of a `ChenChenNet` with scalar activation `σ : ℝ → ℝ`. -/
noncomputable def eval {Ω_U : Type*} {d : ℕ} (net : ChenChenNet Ω_U d)
    (σ : ℝ → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin net.pTrunk, ∑ i : Fin net.nWidth,
    net.c k i * σ (∑ j : Fin net.m, net.ξ k i j * u (net.sensorU j) + net.θ k i) *
      σ (inner ℝ (net.ω k) x + net.ζ k)

@[simp, grind =]
lemma eval_apply {Ω_U : Type*} {d : ℕ} (net : ChenChenNet Ω_U d)
    (σ : ℝ → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval σ u x =
      ∑ k : Fin net.pTrunk, ∑ i : Fin net.nWidth,
        net.c k i * σ (∑ j : Fin net.m, net.ξ k i j * u (net.sensorU j) + net.θ k i) *
          σ (inner ℝ (net.ω k) x + net.ζ k) := by rfl

end ChenChenNet

/-- Multiple Operator Network (`\mathrm{MONet}`, Definition 3.1 / Equation `(2)` of
`arXiv:2510.25379v1`). -/
@[ext]
structure MONet (Ω_W Ω_U : Type*) (d : ℕ) where
  /-- Branch multiplicity `M`. -/
  M : ℕ
  /-- Trunk width `N`. -/
  N : ℕ
  /-- Parameter subnetwork width `P`. -/
  P : ℕ
  /-- Number of input-function sensors `m`. -/
  m : ℕ
  /-- Number of parameter-function sensors `p`. -/
  p : ℕ
  /-- Parameter linear output weights `c_{kij}`. -/
  c : Fin N → Fin M → Fin P → ℝ
  /-- Trunk biases `ζ_k`. -/
  ζ : Fin N → ℝ
  /-- Branch sensor weights `ξ_{kil}`. -/
  ξ : Fin N → Fin M → Fin m → ℝ
  /-- Parameter sensor weights `φ_{kijh}`. -/
  φ : Fin N → Fin M → Fin P → Fin p → ℝ
  /-- Parameter hidden biases `ρ_{kij}`. -/
  ρ : Fin N → Fin M → Fin P → ℝ
  /-- Branch hidden biases `θ_{ki}`. -/
  θ : Fin N → Fin M → ℝ
  /-- Trunk spatial weights `ω_k ∈ ℝ^d`. -/
  ω : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Input-function sensor locations `x_l ∈ Ω_U`. -/
  sensorU : Fin m → Ω_U
  /-- Parameter-function sensor locations `z_h ∈ Ω_W`. -/
  sensorW : Fin p → Ω_W

namespace MONet

/-- Trunk component `τ_k(x) = σ(ω_k · x + ζ_k)` of a `MONet`. -/
noncomputable def trunkEval {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (k : Fin net.N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ (inner ℝ (net.ω k) x + net.ζ k)

/-- Branch component `b_{ki}(u) = σ(∑_l ξ_{kil} u(x_l) + θ_{ki})` of a `MONet`. -/
noncomputable def branchEval {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (k : Fin net.N) (i : Fin net.M) (u : Ω_U → ℝ) : ℝ :=
  σ (∑ l : Fin net.m, net.ξ k i l * u (net.sensorU l) + net.θ k i)

/-- Parameter component `L_{ki}(α) = ∑_j c_{kij} σ(∑_h φ_{kijh} α(z_h) + ρ_{kij})` of a `MONet`. -/
noncomputable def paramEval {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (k : Fin net.N) (i : Fin net.M) (α : Ω_W → ℝ) : ℝ :=
  ∑ j : Fin net.P,
    net.c k i j * σ (∑ h : Fin net.p, net.φ k i j h * α (net.sensorW h) + net.ρ k i j)

/-- Evaluation `\mathrm{MONet}[α][u](x) = ∑_k ∑_i τ_k(x) b_{ki}(u) L_{ki}(α)`. -/
noncomputable def eval {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin net.N, ∑ i : Fin net.M,
    net.trunkEval σ k x * net.branchEval σ k i u * net.paramEval σ k i α

@[simp, grind =]
lemma trunkEval_apply {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (k : Fin net.N) (x : EuclideanSpace ℝ (Fin d)) :
    net.trunkEval σ k x = σ (inner ℝ (net.ω k) x + net.ζ k) := by rfl

@[simp, grind =]
lemma branchEval_apply {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (k : Fin net.N) (i : Fin net.M) (u : Ω_U → ℝ) :
    net.branchEval σ k i u = σ (∑ l : Fin net.m, net.ξ k i l * u (net.sensorU l) + net.θ k i) := by
  rfl

@[simp, grind =]
lemma paramEval_apply {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (k : Fin net.N) (i : Fin net.M) (α : Ω_W → ℝ) :
    net.paramEval σ k i α =
      ∑ j : Fin net.P,
        net.c k i j *
          σ (∑ h : Fin net.p, net.φ k i j h * α (net.sensorW h) + net.ρ k i j) := by rfl

@[simp, grind =]
lemma eval_apply {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval σ α u x =
      ∑ k : Fin net.N, ∑ i : Fin net.M,
        net.trunkEval σ k x * net.branchEval σ k i u * net.paramEval σ k i α := by rfl

end MONet

/-- `MONet` architecture equipped with univariate feedforward ReLU post-processing networks
`γ_{ki} : ℝ → ℝ` on each parameter branch `L_{ki}(α)`, as stated in the `L^2` universal
approximation theorem of `arXiv:2510.25379v1`. -/
structure ScalarClippedMONet (Ω_W Ω_U : Type*) (d : ℕ) where
  /-- Underlying `MONet` architecture. -/
  base : MONet Ω_W Ω_U d
  /-- Univariate ReLU networks `γ_{ki}` (`1 → 1`). -/
  γNet : Fin base.N → Fin base.M → ANN
  /-- Input dimension compatibility `γ_{ki}.inDim = 1`. -/
  hin : ∀ k i, (γNet k i).inDim = 1
  /-- Output dimension compatibility `γ_{ki}.outDim = 1`. -/
  hout : ∀ k i, (γNet k i).outDim = 1

namespace ScalarClippedMONet

/-- Evaluation of a `ScalarClippedMONet` applying `(γNet k i).realizeAt relu` to `paramEval`. -/
noncomputable def eval {Ω_W Ω_U : Type*} {d : ℕ} (net : ScalarClippedMONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin net.base.N, ∑ i : Fin net.base.M,
    net.base.trunkEval σ k x * net.base.branchEval σ k i u *
      ((net.γNet k i).realizeAt relu (net.hin k i) (net.hout k i) ![net.base.paramEval σ k i α] 0)

@[grind =]
lemma eval_apply {Ω_W Ω_U : Type*} {d : ℕ} (net : ScalarClippedMONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval σ α u x =
      ∑ k : Fin net.base.N, ∑ i : Fin net.base.M,
        net.base.trunkEval σ k x * net.base.branchEval σ k i u *
          ((net.γNet k i).realizeAt relu (net.hin k i) (net.hout k i)
            ![net.base.paramEval σ k i α] 0) := by rfl

end ScalarClippedMONet

/-- Embed any `MONet` into `ScalarClippedMONet` via the exact 1D ReLU identity network
`ANN.idRelu₁`. -/
def MONet.toScalarClippedMONet {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d) :
    ScalarClippedMONet Ω_W Ω_U d where
  base := net
  γNet _ _ := ANN.idRelu₁
  hin _ _ := ANN.inDim_idRelu₁
  hout _ _ := ANN.outDim_idRelu₁

@[simp, grind =]
theorem MONet.eval_toScalarClippedMONet {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.toScalarClippedMONet.eval σ α u x = net.eval σ α u x := by
  rw [ScalarClippedMONet.eval_apply, MONet.eval_apply]
  unfold MONet.toScalarClippedMONet; dsimp only
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [ANN.realizeAt_apply]
  exact congrFun (ANN.realize_idRelu₁
    (castVec ANN.inDim_idRelu₁ ![net.paramEval σ k i α])) (Fin.cast ANN.outDim_idRelu₁.symm 0)

/-- Finite-dimensional parameter variant `\mathrm{MONet_{vect}}` (`\label{eq:mole2}`) taking vector
parameters `α ∈ EuclideanSpace ℝ (Fin p)`. -/
@[ext]
structure MONetVect (Ω_U : Type*) (p d : ℕ) where
  /-- Branch multiplicity `M`. -/
  M : ℕ
  /-- Trunk width `N`. -/
  N : ℕ
  /-- Parameter subnetwork width `P`. -/
  P : ℕ
  /-- Number of input-function sensors `m`. -/
  m : ℕ
  /-- Output weights `c_{kij}`. -/
  c : Fin N → Fin M → Fin P → ℝ
  /-- Trunk biases `ζ_k`. -/
  ζ : Fin N → ℝ
  /-- Branch sensor weights `ξ_{kil}`. -/
  ξ : Fin N → Fin M → Fin m → ℝ
  /-- Parameter coordinate weights `φ_{kijh}`. -/
  φ : Fin N → Fin M → Fin P → Fin p → ℝ
  /-- Parameter biases `ρ_{kij}`. -/
  ρ : Fin N → Fin M → Fin P → ℝ
  /-- Branch biases `θ_{ki}`. -/
  θ : Fin N → Fin M → ℝ
  /-- Trunk spatial weights `ω_k ∈ ℝ^d`. -/
  ω : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Input-function sensor locations `x_l ∈ Ω_U`. -/
  sensorU : Fin m → Ω_U

namespace MONetVect

/-- Evaluation `\mathrm{MONet_{vect}}[α][u](x)` for vector parameter `α ∈ ℝ^p`. -/
noncomputable def eval {Ω_U : Type*} {p d : ℕ} (net : MONetVect Ω_U p d)
    (σ : ℝ → ℝ) (α : EuclideanSpace ℝ (Fin p)) (u : Ω_U → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin net.N, ∑ i : Fin net.M, ∑ j : Fin net.P,
    net.c k i j * σ (∑ h : Fin p, net.φ k i j h * α h + net.ρ k i j) *
      σ (∑ l : Fin net.m, net.ξ k i l * u (net.sensorU l) + net.θ k i) *
      σ (inner ℝ (net.ω k) x + net.ζ k)

@[simp, grind =]
lemma eval_apply {Ω_U : Type*} {p d : ℕ} (net : MONetVect Ω_U p d)
    (σ : ℝ → ℝ) (α : EuclideanSpace ℝ (Fin p)) (u : Ω_U → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.eval σ α u x =
      ∑ k : Fin net.N, ∑ i : Fin net.M, ∑ j : Fin net.P,
        net.c k i j * σ (∑ h : Fin p, net.φ k i j h * α h + net.ρ k i j) *
          σ (∑ l : Fin net.m, net.ξ k i l * u (net.sensorU l) + net.θ k i) *
          σ (inner ℝ (net.ω k) x + net.ζ k) := by rfl

end MONetVect

/-- Multiple Nonlinear Operator (`\mathrm{MNO}`, Definition 3.3) instantiated with shallow
Tauber–Wiener subnetworks `(l_p, b_{pk}, τ_{pk})`. -/
structure ShallowMNO (Ω_W Ω_U : Type*) (d : ℕ) where
  /-- Outer parameter summation count `P`. -/
  P : ℕ
  /-- Inner branch-trunk summation counts `H^{(p)}`. -/
  H : Fin P → ℕ
  /-- Number of input-function sensors `m`. -/
  m : ℕ
  /-- Number of parameter-function sensors `pSens`. -/
  pSens : ℕ
  /-- Parameter subnetwork widths `q_p`. -/
  qWidth : Fin P → ℕ
  /-- Parameter linear weights `c_{pj}`. -/
  c : (p : Fin P) → Fin (qWidth p) → ℝ
  /-- Parameter sensor weights `φ_{pjh}`. -/
  φ : (p : Fin P) → Fin (qWidth p) → Fin pSens → ℝ
  /-- Parameter biases `ρ_{pj}`. -/
  ρ : (p : Fin P) → Fin (qWidth p) → ℝ
  /-- Univariate ReLU post-processors `γ_p` on `l_p(α)` (`1 → 1`). -/
  γNet : Fin P → ANN
  /-- Input dimension proof `(γNet p).inDim = 1`. -/
  hin : ∀ p, (γNet p).inDim = 1
  /-- Output dimension proof `(γNet p).outDim = 1`. -/
  hout : ∀ p, (γNet p).outDim = 1
  /-- Branch sensor weights `ξ_{pkl}`. -/
  ξ : (p : Fin P) → Fin (H p) → Fin m → ℝ
  /-- Branch biases `θ_{pk}`. -/
  θ : (p : Fin P) → Fin (H p) → ℝ
  /-- Trunk spatial weights `ω_{pk} ∈ ℝ^d`. -/
  ω : (p : Fin P) → Fin (H p) → EuclideanSpace ℝ (Fin d)
  /-- Trunk biases `ζ_{pk}`. -/
  ζ : (p : Fin P) → Fin (H p) → ℝ
  /-- Input-function sensor locations `x_l ∈ Ω_U`. -/
  sensorU : Fin m → Ω_U
  /-- Parameter-function sensor locations `z_h ∈ Ω_W`. -/
  sensorW : Fin pSens → Ω_W

namespace ShallowMNO

/-- Evaluation `\mathrm{MNO}[α][u](x) = ∑_{p=1}^P l_p(α) ∑_{k=1}^{H^{(p)}} b_{pk}(u) τ_{pk}(x)`. -/
noncomputable def eval {Ω_W Ω_U : Type*} {d : ℕ} (net : ShallowMNO Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : Fin net.P,
    let rawL := ∑ j : Fin (net.qWidth p),
      net.c p j * σ (∑ h : Fin net.pSens, net.φ p j h * α (net.sensorW h) + net.ρ p j)
    let lp := (net.γNet p).realizeAt relu (net.hin p) (net.hout p) ![rawL] 0
    ∑ k : Fin (net.H p),
      lp * σ (∑ l : Fin net.m, net.ξ p k l * u (net.sensorU l) + net.θ p k) *
        σ (inner ℝ (net.ω p k) x + net.ζ p k)

@[grind =]
lemma eval_apply {Ω_W Ω_U : Type*} {d : ℕ} (net : ShallowMNO Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.eval σ α u x =
      ∑ p : Fin net.P,
        let rawL := ∑ j : Fin (net.qWidth p),
          net.c p j * σ (∑ h : Fin net.pSens, net.φ p j h * α (net.sensorW h) + net.ρ p j)
        let lp := (net.γNet p).realizeAt relu (net.hin p) (net.hout p) ![rawL] 0
        ∑ k : Fin (net.H p),
          lp * σ (∑ l : Fin net.m, net.ξ p k l * u (net.sensorU l) + net.θ p k) *
            σ (inner ℝ (net.ω p k) x + net.ζ p k) := by rfl

end ShallowMNO

/-- Re-index a `ScalarClippedMONet` as an algebraically identical `ShallowMNO` with
`P = N * M` and `H^{(p)} = 1` (formalizing the re-indexing identity in Section 4.1). -/
def ScalarClippedMONet.toShallowMNO {Ω_W Ω_U : Type*} {d : ℕ}
    (net : ScalarClippedMONet Ω_W Ω_U d) : ShallowMNO Ω_W Ω_U d where
  P := net.base.N * net.base.M
  H _ := 1
  m := net.base.m
  pSens := net.base.p
  qWidth _ := net.base.P
  c p := net.base.c (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  φ p := net.base.φ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  ρ p := net.base.ρ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  γNet p := net.γNet (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  hin p := net.hin (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  hout p := net.hout (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  ξ p _ := net.base.ξ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  θ p _ := net.base.θ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  ω p _ := net.base.ω (finProdFinEquiv.symm p).1
  ζ p _ := net.base.ζ (finProdFinEquiv.symm p).1
  sensorU := net.base.sensorU
  sensorW := net.base.sensorW

/-- Exact pointwise equality between a `ScalarClippedMONet` and its re-indexed `ShallowMNO`. -/
@[simp, grind =]
theorem ScalarClippedMONet.eval_toShallowMNO {Ω_W Ω_U : Type*} {d : ℕ}
    (net : ScalarClippedMONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.toShallowMNO.eval σ α u x = net.eval σ α u x := by
  rw [ShallowMNO.eval_apply, ScalarClippedMONet.eval_apply]
  unfold ScalarClippedMONet.toShallowMNO; dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_one]
  simp only [Equiv.symm_apply_apply, MONet.trunkEval_apply, MONet.branchEval_apply,
    MONet.paramEval_apply]
  ring

/-- Re-index an unclipped `MONet` as an algebraically identical `ShallowMNO`. -/
def MONet.toShallowMNO {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d) :
    ShallowMNO Ω_W Ω_U d :=
  net.toScalarClippedMONet.toShallowMNO

@[simp, grind =]
theorem MONet.eval_toShallowMNO {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (σ : ℝ → ℝ) (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    net.toShallowMNO.eval σ α u x = net.eval σ α u x := by
  rw [MONet.toShallowMNO, ScalarClippedMONet.eval_toShallowMNO, MONet.eval_toScalarClippedMONet]

/-- Deep ReLU Multiple Nonlinear Operator (`\mathrm{MNO}`, Definition 3.3) evaluating deep
feedforward subnetworks `l_p`, `b_{pk}`, and `τ_{pk}` on discretized inputs. -/
structure DeepMNO (nW nU dV : ℕ) where
  /-- Outer parameter summation count `P`. -/
  P : ℕ
  /-- Inner branch-trunk summation counts `H^{(p)}`. -/
  H : Fin P → ℕ
  /-- Parameter subnetworks `l_p : ℝ^{n_W} → ℝ`. -/
  l : Fin P → (EuclideanSpace ℝ (Fin nW) → ℝ)
  /-- Branch subnetworks `b_{pk} : ℝ^{n_U} → ℝ`. -/
  b : (p : Fin P) → Fin (H p) → (EuclideanSpace ℝ (Fin nU) → ℝ)
  /-- Trunk subnetworks `τ_{pk} : ℝ^{d_V} → ℝ`. -/
  τ : (p : Fin P) → Fin (H p) → (EuclideanSpace ℝ (Fin dV) → ℝ)

namespace DeepMNO

/-- Evaluation `\mathrm{MNO}[\bm{α}][\bm{u}](x) = ∑_p ∑_k l_p(\bm{α}) b_{pk}(\bm{u}) τ_{pk}(x)`. -/
noncomputable def eval {nW nU dV : ℕ} (net : DeepMNO nW nU dV)
    (αVec : EuclideanSpace ℝ (Fin nW)) (uVec : EuclideanSpace ℝ (Fin nU))
    (x : EuclideanSpace ℝ (Fin dV)) : ℝ :=
  ∑ p : Fin net.P, ∑ k : Fin (net.H p), net.l p αVec * net.b p k uVec * net.τ p k x

@[simp, grind =]
lemma eval_apply {nW nU dV : ℕ} (net : DeepMNO nW nU dV)
    (αVec : EuclideanSpace ℝ (Fin nW)) (uVec : EuclideanSpace ℝ (Fin nU))
    (x : EuclideanSpace ℝ (Fin dV)) :
    net.eval αVec uVec x =
      ∑ p : Fin net.P, ∑ k : Fin (net.H p), net.l p αVec * net.b p k uVec * net.τ p k x := by rfl

end DeepMNO

/-- Class `\mathcal{S}_j \mathcal{F}` (Remark 3.11) consisting of linear combinations of `j`
functions in `InScalarReluClass Ω L p K κ R`. -/
def InLinearCombReluClass {d : ℕ} (j : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (L p K : ℕ) (κ R : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (a : Fin j → ℝ) (q : Fin j → (EuclideanSpace ℝ (Fin d) → ℝ)),
    (∀ r : Fin j, InScalarReluClass Ω L p K κ R (q r)) ∧
    ∀ x, g x = ∑ r : Fin j, a r * q r x

@[simp, grind =]
lemma inLinearCombReluClass_iff {d : ℕ} {j : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {L p K : ℕ} {κ R : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    InLinearCombReluClass j Ω L p K κ R g ↔
      ∃ (a : Fin j → ℝ) (q : Fin j → (EuclideanSpace ℝ (Fin d) → ℝ)),
        (∀ r : Fin j, InScalarReluClass Ω L p K κ R (q r)) ∧
        ∀ x, g x = ∑ r : Fin j, a r * q r x := by rfl

/-- Parameter-monotonicity and domain-antitonicity for `InScalarReluClass`. -/
theorem inScalarReluClass_mono {d : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω' ⊆ Ω) {L p p' K K' : ℕ} (hp : p ≤ p') (hK : K ≤ K')
    {κ κ' R R' : ℝ} (hκ : κ ≤ κ') (hR : R ≤ R') {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : InScalarReluClass Ω L p K κ R q) :
    InScalarReluClass Ω' L p' K' κ' R' q := by
  rw [inScalarReluClass_def] at hq ⊢
  obtain ⟨Φ, hin, hout, heval, hlen, hw, hnz, hmax, hbdd⟩ := hq
  exact ⟨Φ, hin, hout, heval, hlen, le_trans hw hp, le_trans hnz hK, le_trans hmax hκ,
    fun x hx ↦ le_trans (hbdd x (hΩ hx)) hR⟩

/-- Parameter-monotonicity and domain-antitonicity for `InReluClass`. -/
theorem inReluClass_mono {d₁ d₂ : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d₁))}
    (hΩ : Ω' ⊆ Ω) {L p p' K K' : ℕ} (hp : p ≤ p') (hK : K ≤ K')
    {κ κ' R R' : ℝ} (hκ : κ ≤ κ') (hR : R ≤ R')
    {q : Fin d₂ → (EuclideanSpace ℝ (Fin d₁) → ℝ)}
    (hq : InReluClass Ω L p K κ R q) :
    InReluClass Ω' L p' K' κ' R' q := by
  rw [inReluClass_iff] at hq ⊢
  exact fun r ↦ inScalarReluClass_mono hΩ hp hK hκ hR (hq r)

private noncomputable def zeroScalarChain : (d k : ℕ) → ANNChain d 1
  | _, 0 => ANNChain.single ⟨0, 0⟩
  | d, k + 1 => ANNChain.cons (⟨0, 0⟩ : AffineLayer d 1) (zeroScalarChain 1 k)

private lemma length_zeroScalarChain : ∀ d k, (zeroScalarChain d k).length = k + 1
  | _, 0 => rfl
  | _, k + 1 => by simp [zeroScalarChain, length_zeroScalarChain 1 k]

private lemma dimAt_zeroScalarChain_le : ∀ d k j, 1 ≤ j → (zeroScalarChain d k).dimAt j ≤ 1
  | _, 0, j + 1, _ => by
    simp only [zeroScalarChain, ANNChain.dimAt_eq_getD, ANNChain.dims_single]
    rcases j with _ | j <;> simp
  | _, _ + 1, 1, _ => by simp [zeroScalarChain]
  | _, k + 1, j + 2, _ => by
    simpa [zeroScalarChain] using dimAt_zeroScalarChain_le 1 k (j + 1) (by omega)

private lemma nonzeroParamCount_zeroScalarChain :
    ∀ d k, (zeroScalarChain d k).nonzeroParamCount = 0
  | d, 0 => by simp [zeroScalarChain, AffineLayer.nonzeroParamCount_def]
  | d, k + 1 => by
    simp [zeroScalarChain, AffineLayer.nonzeroParamCount_def, nonzeroParamCount_zeroScalarChain 1 k]

private lemma maxAbsParam_zeroScalarChain_le :
    ∀ d k, (zeroScalarChain d k).maxAbsParam ≤ 0
  | d, 0 => by
    simpa [zeroScalarChain] using ((⟨0, 0⟩ : AffineLayer d 1).maxAbsEntry_le_iff 0).mpr
      ⟨le_rfl, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  | d, k + 1 => by
    rw [zeroScalarChain, ANNChain.maxAbsParam_cons, max_le_iff]
    exact ⟨((⟨0, 0⟩ : AffineLayer d 1).maxAbsEntry_le_iff 0).mpr
      ⟨le_rfl, fun _ _ ↦ by simp, fun _ ↦ by simp⟩, maxAbsParam_zeroScalarChain_le 1 k⟩

private lemma realize_zeroScalarChain :
    ∀ (d k : ℕ) (x : Fin d → ℝ), (zeroScalarChain d k).realize relu x = 0
  | _, 0, _ => by ext i; fin_cases i; simp [zeroScalarChain]
  | _, k + 1, _ => by
    simpa only [zeroScalarChain, ANNChain.realize_cons] using realize_zeroScalarChain 1 k _

/-- The identically zero scalar function belongs to `InScalarReluClass Ω L p K κ R` whenever
`1 ≤ L`, `1 ≤ p`, `0 ≤ κ`, and `0 ≤ R` (realized by an `L`-layer all-zero network of width `1`). -/
theorem inScalarReluClass_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {L p K : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) :
    InScalarReluClass Ω L p K κ R (fun _ ↦ 0) := by
  rw [inScalarReluClass_def]
  let Φ : ANN := ⟨d, 1, zeroScalarChain d (L - 1)⟩
  refine ⟨Φ, rfl, rfl, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ by simpa using hR⟩
  · intro x; rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl]
    exact (congrFun (realize_zeroScalarChain d (L - 1) x.ofLp) 0).symm
  · dsimp only [Φ]; rw [ANN.length_mk, length_zeroScalarChain]; omega
  · rw [ANN.maxHiddenWidth_le_iff]
    exact fun j hj1 _ ↦ le_trans (dimAt_zeroScalarChain_le d (L - 1) j hj1) hp
  · dsimp only [Φ]; rw [ANN.nonzeroParamCount_mk, nonzeroParamCount_zeroScalarChain]
    exact Nat.zero_le K
  · dsimp only [Φ]; rw [ANN.maxAbsParam_mk]
    exact le_trans (maxAbsParam_zeroScalarChain_le d (L - 1)) hκ

end Papers.arxiv_2510_25379
