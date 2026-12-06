module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
public import PaperLib.MeasureTheory.OptimalTransport.SignedWasserstein
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Core Definitions for `arXiv:2510.01015`

Defines the cyclic $n \times n$ pixel grid `Papers.arxiv_2510_01015.TorusGrid n` inside the flat
unit 2-torus `Papers.arxiv_2510_01015.UnitTorus2`, discrete nonnegative and Mainini
signed-split measures, rescaled split measures, and the i.i.d. Gaussian pixel-noise law for Lager,
Mordant, and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The flat unit 2-torus $(\mathbb{R}/\mathbb{Z})^2$ endowed with the $L^2$ product metric. -/
@[nolint defsWithUnderscore]
abbrev UnitTorus2 : Type := PiLp 2 (fun _ : Fin 2 ↦ UnitAddCircle)

/-- The `i`-th evenly spaced coordinate `(i : ℝ) / n mod 1` on `UnitAddCircle`. -/
@[expose, nolint defsWithUnderscore]
def torusGridCoord (n : ℕ) (i : Fin n) : UnitAddCircle :=
  ((i.1 : ℝ) / (n : ℝ) : UnitAddCircle)

/-- Definitional equation for `torusGridCoord`. -/
theorem torusGridCoord_def (n : ℕ) (i : Fin n) :
    torusGridCoord n i = ((i.1 : ℝ) / (n : ℝ) : UnitAddCircle) := rfl

/-- Injectivity of `torusGridCoord n`. -/
theorem torusGridCoord_injective (n : ℕ) : Function.Injective (torusGridCoord n) := by
  intro i j hij
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hmem (k : Fin n) : (k.1 : ℝ) / (n : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by simpa only [zero_add, div_lt_one hn, Nat.cast_lt] using k.isLt⟩
  rw [torusGridCoord_def, torusGridCoord_def,
    AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem i) (hmem j), div_left_inj₀ hn.ne', Nat.cast_inj]
    at hij
  exact Fin.ext hij

/-- The `(i, j)` grid point in `UnitTorus2`. -/
@[expose, nolint defsWithUnderscore]
def torusGridPoint (n : ℕ) (x : Fin n × Fin n) : UnitTorus2 :=
  WithLp.toLp 2 ![torusGridCoord n x.1, torusGridCoord n x.2]

/-- Definitional equation for `torusGridPoint`. -/
theorem torusGridPoint_def (n : ℕ) (x : Fin n × Fin n) :
    torusGridPoint n x = WithLp.toLp 2 ![torusGridCoord n x.1, torusGridCoord n x.2] := rfl

/-- First coordinate of `torusGridPoint`. -/
@[simp, grind =]
theorem torusGridPoint_apply_zero (n : ℕ) (x : Fin n × Fin n) :
    torusGridPoint n x 0 = torusGridCoord n x.1 := rfl

/-- Second coordinate of `torusGridPoint`. -/
@[simp, grind =]
theorem torusGridPoint_apply_one (n : ℕ) (x : Fin n × Fin n) :
    torusGridPoint n x 1 = torusGridCoord n x.2 := rfl

/-- Injectivity of `torusGridPoint n`. -/
theorem torusGridPoint_injective (n : ℕ) : Function.Injective (torusGridPoint n) := by
  intro x y hxy
  have h0 : torusGridCoord n x.1 = torusGridCoord n y.1 := by
    simpa using congrArg (fun p : UnitTorus2 ↦ p 0) hxy
  have h1 : torusGridCoord n x.2 = torusGridCoord n y.2 := by
    simpa using congrArg (fun p : UnitTorus2 ↦ p 1) hxy
  exact Prod.ext (torusGridCoord_injective n h0) (torusGridCoord_injective n h1)

/-- The cyclic `n × n` unit pixel grid $G_n \subset (\mathbb{R}/\mathbb{Z})^2$. -/
@[ext]
structure TorusGrid (n : ℕ) where
  /-- Underlying point on the flat unit 2-torus `UnitTorus2`. -/
  toTorus : UnitTorus2
  /-- Witness that `toTorus` lies in the image of `torusGridPoint n`. -/
  mem_range : toTorus ∈ Set.range (torusGridPoint n)

attribute [nolint defsWithUnderscore] TorusGrid.toTorus

/-- Injectivity of `TorusGrid.toTorus`. -/
theorem toTorus_injective (n : ℕ) :
    Function.Injective (TorusGrid.toTorus : TorusGrid n → UnitTorus2) :=
  fun _ _ h ↦ TorusGrid.ext h

/-- Injectivity equivalence for `TorusGrid.toTorus`. -/
@[simp, grind =]
theorem toTorus_inj {n : ℕ} {x y : TorusGrid n} : x.toTorus = y.toTorus ↔ x = y :=
  (toTorus_injective n).eq_iff

/-- Canonical equivalence `(Fin n × Fin n) ≃ TorusGrid n`. -/
@[expose, nolint defsWithUnderscore]
def torusGridEquiv (n : ℕ) : (Fin n × Fin n) ≃ TorusGrid n where
  toFun x := ⟨torusGridPoint n x, ⟨x, rfl⟩⟩
  invFun p := Classical.choose p.mem_range
  left_inv x := torusGridPoint_injective n
    (Classical.choose_spec (⟨x, rfl⟩ : torusGridPoint n x ∈ Set.range (torusGridPoint n)))
  right_inv p := TorusGrid.ext (Classical.choose_spec p.mem_range)

/-- Applying `TorusGrid.toTorus` to `torusGridEquiv n x` gives `torusGridPoint n x`. -/
@[simp, grind =]
theorem toTorus_torusGridEquiv (n : ℕ) (x : Fin n × Fin n) :
    (torusGridEquiv n x).toTorus = torusGridPoint n x := rfl

/-- Applying `torusGridPoint n` after `(torusGridEquiv n).symm` recovers `p.toTorus`. -/
@[simp, grind =]
theorem torusGridPoint_symm_torusGridEquiv (n : ℕ) (p : TorusGrid n) :
    torusGridPoint n ((torusGridEquiv n).symm p) = p.toTorus :=
  congrArg TorusGrid.toTorus ((torusGridEquiv n).apply_symm_apply p)

/-- Simplification of `(torusGridEquiv n).symm` on a grid-point constructor. -/
@[simp, grind =]
theorem torusGridEquiv_symm_mk (n : ℕ) (x : Fin n × Fin n)
    (hx : torusGridPoint n x ∈ Set.range (torusGridPoint n)) :
    (torusGridEquiv n).symm ⟨torusGridPoint n x, hx⟩ = x :=
  (torusGridEquiv n).symm_apply_apply x

/-- Metric space structure on `TorusGrid n` induced from `UnitTorus2`. -/
@[nolint defsWithUnderscore]
instance instMetricSpaceTorusGrid (n : ℕ) : MetricSpace (TorusGrid n) :=
  MetricSpace.induced TorusGrid.toTorus (toTorus_injective n) inferInstance

/-- Distance on `TorusGrid n` agrees with distance on `UnitTorus2`. -/
@[simp, grind =]
theorem torusGrid_dist_eq (n : ℕ) (x y : TorusGrid n) : dist x y = dist x.toTorus y.toTorus := rfl

/-- Extended distance on `TorusGrid n` agrees with extended distance on `UnitTorus2`. -/
@[simp, grind =]
theorem torusGrid_edist_eq (n : ℕ) (x y : TorusGrid n) :
    edist x y = edist x.toTorus y.toTorus := rfl

/-- Borel measurable space on `TorusGrid n`. -/
@[nolint defsWithUnderscore]
instance instMeasurableSpaceTorusGrid (n : ℕ) : MeasurableSpace (TorusGrid n) :=
  borel (TorusGrid n)
/-- `TorusGrid n` is a Borel space. -/
instance instBorelSpaceTorusGrid (n : ℕ) : BorelSpace (TorusGrid n) := ⟨rfl⟩
/-- `TorusGrid n` has second-countable topology. -/
instance instSecondCountableTopologyTorusGrid (n : ℕ) :
    SecondCountableTopology (TorusGrid n) :=
  (Topology.IsInducing.mk rfl).secondCountableTopology (f := TorusGrid.toTorus)
/-- Decidable equality on `TorusGrid n` transported across `torusGridEquiv n`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqTorusGrid (n : ℕ) : DecidableEq (TorusGrid n) :=
  Equiv.decidableEq (torusGridEquiv n).symm
/-- Finiteness instance on `TorusGrid n` via `torusGridEquiv n`. -/
@[nolint defsWithUnderscore]
instance instFintypeTorusGrid (n : ℕ) : Fintype (TorusGrid n) :=
  Fintype.ofEquiv (Fin n × Fin n) (torusGridEquiv n)
/-- `TorusGrid n` is a standard Borel space. -/
instance instStandardBorelSpaceTorusGrid (n : ℕ) :
    StandardBorelSpace (TorusGrid n) := inferInstance
/-- Singletons are measurable in `TorusGrid n`. -/
instance instMeasurableSingletonClassTorusGrid (n : ℕ) :
    MeasurableSingletonClass (TorusGrid n) := inferInstance

/-- The cyclic `n × n` torus pixel grid has cardinality `n ^ 2`. -/
@[simp]
theorem fintype_card_torusGrid (n : ℕ) : Fintype.card (TorusGrid n) = n ^ 2 := by
  rw [Fintype.card_congr (torusGridEquiv n).symm, Fintype.card_prod, Fintype.card_fin, sq]

/-- Nonnegative discrete measure on `TorusGrid n` placing mass `ENNReal.ofReal (μ x)` at `x`. -/
@[expose, nolint defsWithUnderscore]
def gridMeasure {n : ℕ} (μ : TorusGrid n → ℝ) : Measure (TorusGrid n) :=
  ∑ x : TorusGrid n, ENNReal.ofReal (μ x) • Measure.dirac x
/-- Definitional equation for `gridMeasure`. -/
theorem gridMeasure_def {n : ℕ} (μ : TorusGrid n → ℝ) :
    gridMeasure μ = ∑ x : TorusGrid n, ENNReal.ofReal (μ x) • Measure.dirac x := rfl
/-- Evaluation of `gridMeasure` on a set `s : Set (TorusGrid n)`. -/
@[simp, grind =]
theorem gridMeasure_apply {n : ℕ} (μ : TorusGrid n → ℝ) (s : Set (TorusGrid n)) :
    gridMeasure μ s = ∑ x : TorusGrid n, s.indicator (fun y ↦ ENNReal.ofReal (μ y)) x := by
  classical
  rw [gridMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
    Pi.one_apply, mul_ite, mul_one, mul_zero]

/-- Mainini positive split measure `S_{μ, ν} = μ_+ + ν_-` on `TorusGrid n`. -/
@[expose, nolint defsWithUnderscore]
def splitPosPartMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) : Measure (TorusGrid n) :=
  gridMeasure μ + gridMeasure (-ν)
/-- Mainini negative split measure `T_{μ, ν} = ν_+ + μ_-` on `TorusGrid n`. -/
@[expose, nolint defsWithUnderscore]
def splitNegPartMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) : Measure (TorusGrid n) :=
  gridMeasure ν + gridMeasure (-μ)
/-- Total mass `C_S` of `splitPosPartMeasure μ ν`. -/
@[expose, nolint defsWithUnderscore]
def splitPosMass {n : ℕ} (μ ν : TorusGrid n → ℝ) : ℝ :=
  ∑ x : TorusGrid n, (max (μ x) 0 + max (-ν x) 0)
/-- Total mass `C_T` of `splitNegPartMeasure μ ν`. -/
@[expose, nolint defsWithUnderscore]
def splitNegMass {n : ℕ} (μ ν : TorusGrid n → ℝ) : ℝ :=
  ∑ x : TorusGrid n, (max (ν x) 0 + max (-μ x) 0)
/-- Definitional equation for `splitPosPartMeasure`. -/
theorem splitPosPartMeasure_def {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosPartMeasure μ ν = gridMeasure μ + gridMeasure (-ν) := rfl
/-- Definitional equation for `splitNegPartMeasure`. -/
theorem splitNegPartMeasure_def {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitNegPartMeasure μ ν = gridMeasure ν + gridMeasure (-μ) := rfl
/-- Definitional equation for `splitPosMass`. -/
theorem splitPosMass_def {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosMass μ ν = ∑ x : TorusGrid n, (max (μ x) 0 + max (-ν x) 0) := rfl
/-- Definitional equation for `splitNegMass`. -/
theorem splitNegMass_def {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitNegMass μ ν = ∑ x : TorusGrid n, (max (ν x) 0 + max (-μ x) 0) := rfl
/-- Evaluation of `splitPosPartMeasure μ ν` on a set `s`. -/
@[simp, grind =]
theorem splitPosPartMeasure_apply {n : ℕ} (μ ν : TorusGrid n → ℝ) (s : Set (TorusGrid n)) :
    splitPosPartMeasure μ ν s = gridMeasure μ s + gridMeasure (-ν) s := rfl
/-- Evaluation of `splitNegPartMeasure μ ν` on a set `s`. -/
@[simp, grind =]
theorem splitNegPartMeasure_apply {n : ℕ} (μ ν : TorusGrid n → ℝ) (s : Set (TorusGrid n)) :
    splitNegPartMeasure μ ν s = gridMeasure ν s + gridMeasure (-μ) s := rfl

/-- Rescaled positive Mainini split measure `\bar{S}_{\mu,\nu} = S_{\mu,\nu} / C_S`. -/
@[expose, nolint defsWithUnderscore]
def rescaledSplitPosMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) : Measure (TorusGrid n) :=
  (ENNReal.ofReal (splitPosMass μ ν))⁻¹ • splitPosPartMeasure μ ν
/-- Rescaled negative Mainini split measure `\bar{T}_{\mu,\nu} = T_{\mu,\nu} / C_T`. -/
@[expose, nolint defsWithUnderscore]
def rescaledSplitNegMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) : Measure (TorusGrid n) :=
  (ENNReal.ofReal (splitNegMass μ ν))⁻¹ • splitNegPartMeasure μ ν
/-- Definitional equation for `rescaledSplitPosMeasure`. -/
theorem rescaledSplitPosMeasure_def {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    rescaledSplitPosMeasure μ ν =
      (ENNReal.ofReal (splitPosMass μ ν))⁻¹ • splitPosPartMeasure μ ν := rfl
/-- Definitional equation for `rescaledSplitNegMeasure`. -/
theorem rescaledSplitNegMeasure_def {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    rescaledSplitNegMeasure μ ν =
      (ENNReal.ofReal (splitNegMass μ ν))⁻¹ • splitNegPartMeasure μ ν := rfl
/-- Evaluation of `rescaledSplitPosMeasure` on a set `s`. -/
@[simp, grind =]
theorem rescaledSplitPosMeasure_apply {n : ℕ} (μ ν : TorusGrid n → ℝ) (s : Set (TorusGrid n)) :
    rescaledSplitPosMeasure μ ν s =
      (ENNReal.ofReal (splitPosMass μ ν))⁻¹ * splitPosPartMeasure μ ν s := rfl
/-- Evaluation of `rescaledSplitNegMeasure` on a set `s`. -/
@[simp, grind =]
theorem rescaledSplitNegMeasure_apply {n : ℕ} (μ ν : TorusGrid n → ℝ) (s : Set (TorusGrid n)) :
    rescaledSplitNegMeasure μ ν s =
      (ENNReal.ofReal (splitNegMass μ ν))⁻¹ * splitNegPartMeasure μ ν s := rfl

/-- Centered isotropic Gaussian grid noise distribution `\mathcal{N}(0_{n^2}, \sigma^2 I_{n^2})`. -/
@[expose, nolint defsWithUnderscore]
def iidGaussianGrid (n : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (TorusGrid n)) :=
  ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)
/-- Definitional equation for `iidGaussianGrid`. -/
theorem iidGaussianGrid_def (n : ℕ) (σ : ℝ) :
    iidGaussianGrid n σ = ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1) := rfl

end Papers.arxiv_2510_01015
