module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.Hyperspace
public import Papers.arxiv_2503_10815.GeneralizedMetrics
public import PaperLib.Topology.MetricSpace.FiniteSubset
public import PaperLib.Topology.EMetricSpace.RectifiableCurve
public import TauCeti.Topology.Path.Variation
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Set-Valued Metrics, Postmeasures, and Decompositions of $d_H$

Formalizes Section 2 (`Definition PartAlgDfn`, `Definition SVmetdfn`, `Definition SvOpenSetDfn`,
`Example IntSvMetEx`, `Definition svMetrizDfn`, `Definition PostMeasDfn`, `Theorem dHausCompThm`,
`Definition PostMeasFam`, `Example PractSvMetEx1`, `Remark PracSvMetRmk`),
the measure-theoretical family in `Question A`, and the $T_1$ separation answer to
`Question GHDQuestion3(i)` from Earnest Akofor, *Set-valued metrics and generalized Hausdorff
distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `PartialAlgebra`: partial algebras $(\Sigma, \preceq, \uplus)$ with minimum element $0_\Sigma$,
  nonzero common lower bounds (`PartAlgAx1(ii)`), half-elements (`PartAlgAx1(iii)` and its
  nonzero refinement), commutativity (`PartAlgAx3`), weak monotonicity (`PartAlgAx4`), and strict
  monotonicity (`PartAlgAx5`), with instances on `ℝ≥0`, `ℝ≥0∞`, `ULift V`, `HausdorffInterval`,
  union-closed `⊆`-chains (`ChainSetAlgebra`), and positive-or-zero function spaces
  `PosPiNNReal ι`.
- `IsSVDistance`, `IsSVPseudometric`, `IsSVQuasimetric`, `IsSVSemimetric`, `IsSVMetric`,
  `IsNontrivialSVMetric`: set-valued metric hierarchy, order-embedding nontriviality, and a
  canonical nontrivial witness into `PosPiNNReal ℝ`.
- `svBall`, `svMetricTopology`, `svMetricTopology_isOpen_iff`, `isOpen_svBall`,
  `svMetricTopology_isTopologicalBasis`, `interior_svMetricTopology`, `mem_interior_svBall`,
  `svBall_mem_nhds`, `t1Space_svMetricTopology`: open $(\varepsilon, d)$-balls, the open-ball
  neighborhood topology (`Definition SvOpenSetDfn`), openness and basis criteria for balls,
  interior characterization, and unconditional $T_1$ separation (`Question GHDQuestion3(i)`).
- `symmDiffBall_singleton`, `symmDiffBall_pair_subset`, `symmDiffBall_subset_diff_union`,
  `isChain_iff_partAlgAx5_union`: symmetric-difference ball formulas (`Example IntSvMetEx`) and
  exact chain characterization for `(⊆, ∪)`.
- `IsSVMetrizable`, `isSVMetrizable_of_metrizableSpace`: sv-metrizable spaces and embedding of
  metrizable spaces.
- `IsPostmeasure`, `IsStrictlyMonotonePostmeasure`, `IsSVMetric.isMetricDist_comp_postmeasure`,
  `svMetricTopology_le_metricSpace_comp_postmeasure`, `InPostmeasureFamily`,
  `measureSymmDiffDist_inPostmeasureFamily`: postmeasures, the composition metric and
  topology-comparison lemma (`Theorem dHausCompThm`(i)-(ii)), the postmeasure family, and
  membership of the measure-theoretic symmetric-difference distance (`Question A`).
- `HausdorffInterval`, `hausdorffSVMetric`, `hausdorffDist_eq_sSup_svMetric`,
  `hausdorffDist_inPostmeasureFamily`: genuine interval partial algebra on
  $\mathbb{R}_+ = [0, \infty)$ realizing $d_H = \sup \circ d^{sv}$ (`Theorem dHausCompThm`(iii)).
- `gridY`, `discreteGridSubset`, `minPathLength`, `multipathEDist`,
  `multipathEDist_eq_edist_of_isLengthSpace`: discrete grid approximation into
  `Metric.FiniteSubset X ((k + 1) ^ n)`, path-length additivity over concatenation via
  `Path.eVariationOn_trans`, and length-space recovery (`Example PractSvMetEx1`,
  `Remark PracSvMetRmk`).

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 1.3, lines 175–191; Section 2, lines 237–433;
  Section 4, line 711):
  - `Question A` (`InPostmeasureFamily`, `measureSymmDiffDist_inPostmeasureFamily`,
    `hausdorffDist_inPostmeasureFamily`)
  - `PartAlgDfn` (`PartialAlgebra`, `PartialAlgebra.zero_unique`,
    `PartialAlgebra.uplus_le_uplus_iff`)
  - `SVmetdfn` (`IsSVDistance`, `IsSVPseudometric`, `IsSVQuasimetric`, `IsSVSemimetric`,
    `IsSVMetric`, `IsNontrivialSVMetric`)
  - `SvOpenSetDfn`, `SvBallEqn` (`svBall`, `svMetricTopology`, `svMetricTopology_isOpen_iff`,
    `isOpen_svBall`, `svMetricTopology_isTopologicalBasis`, `interior_svMetricTopology`,
    `mem_interior_svBall`)
  - `IntSvMetEx` (`symmDiffBall_singleton`, `symmDiffBall_pair_subset`,
    `symmDiffBall_subset_diff_union`, `isChain_iff_partAlgAx5_union`)
  - `svMetrizDfn` (`IsSVMetrizable`, `isSVMetrizable_of_metrizableSpace`)
  - `PostMeasDfn` (`IsPostmeasure`, `IsStrictlyMonotonePostmeasure`)
  - `dHausCompThm` (`IsSVMetric.isMetricDist_comp_postmeasure`,
    `svMetricTopology_le_metricSpace_comp_postmeasure`, `HausdorffInterval`, `hausdorffSVMetric`,
    `hausdorffDist_eq_sSup_svMetric`, `hausdorffDist_inPostmeasureFamily`)
  - `PostMeasFam` (`InPostmeasureFamily`)
  - `PractSvMetEx1`, `PracSvMetRmk` (`gridY`, `discreteGridSubset`,
    `minPathLength`, `multipathEDist`, `multipathEDist_eq_edist_of_isLengthSpace`)
  - `GHDQuestion3` (partial $T_1$ answer `t1Space_svMetricTopology`)
-/

public section

namespace Papers.arxiv_2503_10815

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal unitInterval

/-! ### Partial Algebras (`Definition PartAlgDfn`) -/

/-- A partial algebra $(\Sigma, \preceq, \uplus)$ (`Definition PartAlgDfn`): a poset with a
minimum element `zero` (`PartAlgAx1(i)`), nonzero common lower bounds (`PartAlgAx1(ii)`),
half-elements (`PartAlgAx1(iii)` and its nonzero refinement for `Definition SvOpenSetDfn`), and a
commutative binary operation `uplus` respecting `≤` (`PartAlgAx4`) and `<` (`PartAlgAx5`). -/
class PartialAlgebra (V : Type*) extends PartialOrder V where
  /-- The unique minimum element $0_\Sigma = \min(\Sigma)$. -/
  zero : V
  /-- The binary addition-like operation $\uplus : \Sigma \times \Sigma \to \Sigma$. -/
  uplus : V → V → V
  /-- `PartAlgAx1(i)`: $0_\Sigma \preceq E$ for every $E \in \Sigma$. -/
  zero_le : ∀ E : V, zero ≤ E
  /-- `PartAlgAx1(ii)`: any two nonzero elements have a nonzero common lower bound. -/
  exists_clb : ∀ {ε ε' : V}, zero < ε → zero < ε' → ∃ δ : V, zero < δ ∧ δ ≤ ε ∧ δ ≤ ε'
  /-- `PartAlgAx1(iii)`: every element $\varepsilon$ has a half-element $\varepsilon'$ with
  $\varepsilon' \uplus \varepsilon' \preceq \varepsilon$. -/
  exists_half : ∀ ε : V, ∃ ε' : V, uplus ε' ε' ≤ ε
  /-- Nonzero half-element refinement of `PartAlgAx1(iii)` used in `Definition SvOpenSetDfn`:
  every nonzero $\varepsilon$ has a nonzero $\varepsilon'$ with
  $\varepsilon' \uplus \varepsilon' \preceq \varepsilon$. -/
  exists_half_pos : ∀ {ε : V}, zero < ε → ∃ ε' : V, zero < ε' ∧ uplus ε' ε' ≤ ε
  /-- `PartAlgAx3`: commutativity $R \uplus S = S \uplus R$. -/
  uplus_comm : ∀ R S : V, uplus R S = uplus S R
  /-- `PartAlgAx4`: monotonicity $R \preceq S \implies R \uplus T \preceq S \uplus T$. -/
  uplus_le_uplus_left : ∀ R S T : V, R ≤ S → uplus R T ≤ uplus S T
  /-- `PartAlgAx5`: strict monotonicity in both arguments. -/
  uplus_lt_uplus : ∀ R S R' S' : V, R < S → R' < S' → uplus R R' < uplus S S'

section PartialAlgebraLemmas

variable {V : Type*} [PartialAlgebra V]

/-- Uniqueness of the minimum element (`Definition PartAlgDfn` footnote 1). -/
theorem PartialAlgebra.zero_unique {E₀ : V} (hE₀ : ∀ E : V, E₀ ≤ E) :
    E₀ = PartialAlgebra.zero :=
  le_antisymm (hE₀ PartialAlgebra.zero) (PartialAlgebra.zero_le E₀)

/-- Right monotonicity of `PartialAlgebra.uplus`. -/
theorem PartialAlgebra.uplus_le_uplus_right (R S T : V) (hST : S ≤ T) :
    PartialAlgebra.uplus R S ≤ PartialAlgebra.uplus R T := by
  rw [PartialAlgebra.uplus_comm R S, PartialAlgebra.uplus_comm R T]
  exact PartialAlgebra.uplus_le_uplus_left S T R hST

/-- Simultaneous weak monotonicity of `PartialAlgebra.uplus`. -/
theorem PartialAlgebra.uplus_le_uplus {R S R' S' : V} (h1 : R ≤ S) (h2 : R' ≤ S') :
    PartialAlgebra.uplus R R' ≤ PartialAlgebra.uplus S S' :=
  (PartialAlgebra.uplus_le_uplus_left R S R' h1).trans
    (PartialAlgebra.uplus_le_uplus_right S R' S' h2)

/-- `0 ⊎ 0 = 0` follows from `exists_half zero` and `zero_le`. -/
theorem PartialAlgebra.uplus_zero_zero :
    PartialAlgebra.uplus (PartialAlgebra.zero : V) PartialAlgebra.zero = PartialAlgebra.zero := by
  obtain ⟨ε', hε'⟩ := PartialAlgebra.exists_half (PartialAlgebra.zero : V)
  exact le_antisymm ((PartialAlgebra.uplus_le_uplus (PartialAlgebra.zero_le ε')
    (PartialAlgebra.zero_le ε')).trans hε') (PartialAlgebra.zero_le _)

/-- Equivalence in the remark after `Definition PartAlgDfn` (`lines 252–254`):
single-variable monotonicity (`PartAlgAx4`) is equivalent to two-variable monotonicity for any
commutative binary operation on a poset. -/
theorem PartialAlgebra.uplus_le_uplus_iff {P : Type*} [PartialOrder P] (u : P → P → P)
    (hcomm : ∀ R S : P, u R S = u S R) :
    (∀ R S T : P, R ≤ S → u R T ≤ u S T) ↔
      (∀ R S R' S' : P, R ≤ S → R' ≤ S' → u R R' ≤ u S S') := by
  refine ⟨fun h R S R' S' h1 h2 ↦ ?_, fun h R S T h1 ↦ h R S T T h1 le_rfl⟩
  calc
    u R R' ≤ u S R' := h R S R' h1
    _ = u R' S := hcomm S R'
    _ ≤ u S' S := h R' S' S h2
    _ = u S S' := hcomm S' S

end PartialAlgebraLemmas

/-- `ℝ≥0` is a canonical partial algebra under `≤` and `+`. -/
noncomputable instance instPartialAlgebraNNReal : PartialAlgebra ℝ≥0 where
  zero := 0
  uplus := (· + ·)
  zero_le _ := zero_le
  exists_clb {ε ε'} h1 h2 := ⟨min ε ε', lt_min h1 h2, min_le_left _ _, min_le_right _ _⟩
  exists_half ε := ⟨ε / 2, (add_halves ε).le⟩
  exists_half_pos {ε} hε := ⟨ε / 2, half_pos hε, (add_halves ε).le⟩
  uplus_comm := add_comm
  uplus_le_uplus_left _ _ _ h := add_le_add_left h _
  uplus_lt_uplus _ _ _ _ h1 h2 := add_lt_add h1 h2

/-- `ℝ≥0∞` is a canonical partial algebra under `≤` and `+`. -/
noncomputable instance instPartialAlgebraENNReal : PartialAlgebra ℝ≥0∞ where
  zero := 0
  uplus := (· + ·)
  zero_le _ := zero_le
  exists_clb {ε ε'} h1 h2 := ⟨min ε ε', lt_min h1 h2, min_le_left _ _, min_le_right _ _⟩
  exists_half ε := if h : ε = ⊤ then ⟨1, by simp [h]⟩ else ⟨ε / 2, (ENNReal.add_halves ε).le⟩
  exists_half_pos {ε} hε :=
    if h : ε = ⊤ then ⟨1, one_pos, by simp [h]⟩
    else ⟨ε / 2, ENNReal.half_pos hε.ne', (ENNReal.add_halves ε).le⟩
  uplus_comm := add_comm
  uplus_le_uplus_left _ _ _ h := add_le_add_left h _
  uplus_lt_uplus _ _ _ _ h1 h2 := ENNReal.add_lt_add h1 h2

/-- Universe lift of a `PartialAlgebra`. -/
instance instPartialAlgebraULift.{u} (V : Type*) [PartialAlgebra V] :
    PartialAlgebra (ULift.{u} V) :=
  { PartialOrder.lift (ULift.down : ULift.{u} V → V) ULift.down_injective with
    zero := ⟨PartialAlgebra.zero⟩
    uplus := fun R S ↦ ⟨PartialAlgebra.uplus R.down S.down⟩
    zero_le := fun E ↦ PartialAlgebra.zero_le E.down
    exists_clb := fun h1 h2 ↦
      let ⟨δ, h0, hle1, hle2⟩ := PartialAlgebra.exists_clb h1 h2
      ⟨⟨δ⟩, h0, hle1, hle2⟩
    exists_half := fun ε ↦
      let ⟨δ, h⟩ := PartialAlgebra.exists_half ε.down
      ⟨⟨δ⟩, h⟩
    exists_half_pos := fun hε ↦
      let ⟨δ, h0, h⟩ := PartialAlgebra.exists_half_pos hε
      ⟨⟨δ⟩, h0, h⟩
    uplus_comm := fun R S ↦ congrArg ULift.up (PartialAlgebra.uplus_comm R.down S.down)
    uplus_le_uplus_left := fun R S T h ↦ PartialAlgebra.uplus_le_uplus_left R.down S.down T.down h
    uplus_lt_uplus := fun R S R' S' h1 h2 ↦
      PartialAlgebra.uplus_lt_uplus R.down S.down R'.down S'.down h1 h2 }

/-- Subalgebra of functions `ι → ℝ≥0` that are either identically `0` or everywhere strictly
positive. Unlike the full function space `ι → ℝ≥0`, this subalgebra satisfies `PartAlgAx1(ii)`
(nonzero common lower bound) and `PartAlgAx1(iii)` (nonzero half-element), while yielding a
nontrivial partial algebra whenever `#ι ≥ #ℝ`. -/
@[ext]
structure PosPiNNReal (ι : Type*) where
  /-- The underlying nonnegative function. -/
  toFun : ι → ℝ≥0
  /-- Either `toFun = 0` or `0 < toFun i` for every `i`. -/
  zero_or_pos' : toFun = 0 ∨ ∀ i, 0 < toFun i

namespace PosPiNNReal

instance instPartialOrder (ι : Type*) : PartialOrder (PosPiNNReal ι) :=
  PartialOrder.lift PosPiNNReal.toFun (fun _ _ h ↦ PosPiNNReal.ext h)

theorem pos_of_pos {ι : Type*} {R : PosPiNNReal ι}
    (hR : (⟨0, Or.inl rfl⟩ : PosPiNNReal ι) < R) (i : ι) : 0 < R.toFun i :=
  R.zero_or_pos'.elim (fun h0 ↦ absurd (PosPiNNReal.ext h0) hR.ne') (· i)

theorem zero_lt_of_pos {ι : Type*} {R S : PosPiNNReal ι}
    (hR : (⟨0, Or.inl rfl⟩ : PosPiNNReal ι) < R) (hS : ∀ i, 0 < S.toFun i) :
    (⟨0, Or.inl rfl⟩ : PosPiNNReal ι) < S :=
  lt_of_le_of_ne (fun _ ↦ zero_le) fun heq ↦ (isEmpty_or_nonempty ι).elim
    (fun hE ↦ hR.ne' (PosPiNNReal.ext (funext fun i ↦ hE.elim i)))
    fun ⟨i₀⟩ ↦ (hS i₀).ne (congrFun (congrArg PosPiNNReal.toFun heq) i₀)

noncomputable instance instPartialAlgebra (ι : Type*) : PartialAlgebra (PosPiNNReal ι) where
  zero := ⟨0, Or.inl rfl⟩
  uplus R S := ⟨R.toFun + S.toFun, by
    rcases R.zero_or_pos' with hR | hR
    · rcases S.zero_or_pos' with hS | hS
      · exact Or.inl (by simp [hR, hS])
      · exact Or.inr fun i ↦ add_pos_of_nonneg_of_pos zero_le (hS i)
    · exact Or.inr fun i ↦ add_pos_of_pos_of_nonneg (hR i) zero_le⟩
  zero_le E _ := zero_le
  exists_clb {R S} hR hS :=
    ⟨⟨fun i ↦ min (R.toFun i) (S.toFun i),
      Or.inr fun i ↦ lt_min (pos_of_pos hR i) (pos_of_pos hS i)⟩,
      zero_lt_of_pos hR fun i ↦ lt_min (pos_of_pos hR i) (pos_of_pos hS i),
      fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _⟩
  exists_half R :=
    ⟨⟨R.toFun / 2, R.zero_or_pos'.elim (fun h0 ↦ Or.inl (by ext i; simp [h0]))
      fun hpos ↦ Or.inr fun i ↦ half_pos (hpos i)⟩,
      fun i ↦ (add_halves (R.toFun i)).le⟩
  exists_half_pos {R} hR :=
    ⟨⟨R.toFun / 2, Or.inr fun i ↦ half_pos (pos_of_pos hR i)⟩,
      zero_lt_of_pos hR fun i ↦ half_pos (pos_of_pos hR i),
      fun i ↦ (add_halves (R.toFun i)).le⟩
  uplus_comm R S := PosPiNNReal.ext (add_comm R.toFun S.toFun)
  uplus_le_uplus_left _ _ _ h i := add_le_add_left (h i) _
  uplus_lt_uplus R S R' S' h1 h2 := by
    refine lt_of_le_of_ne (fun i ↦ add_le_add (h1.le i) (h2.le i)) fun heq ↦ ?_
    obtain ⟨i₀, hi₀⟩ := (Pi.lt_def.mp h1).2
    exact (add_lt_add_of_lt_of_le hi₀ (h2.le i₀)).ne (congrFun (congrArg PosPiNNReal.toFun heq) i₀)

end PosPiNNReal

/-! ### Set-Valued Metric Hierarchy (`Definition SVmetdfn`) -/

section SVMetricHierarchy

variable {M V : Type*} [PartialAlgebra V]

/-- A map `d : M → M → V` is a *set-valued distance* (`sv-distance`) if it is symmetric and
vanishes on the diagonal (`Definition SVmetdfn`). -/
@[expose] def IsSVDistance (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧ ∀ a, d a a = PartialAlgebra.zero

/-- Definitional unfolding of `IsSVDistance`. -/
theorem isSVDistance_def (d : M → M → V) :
    IsSVDistance d = ((∀ a b, d a b = d b a) ∧ ∀ a, d a a = PartialAlgebra.zero) := rfl

@[simp, grind =]
theorem isSVDistance_iff {d : M → M → V} :
    IsSVDistance d ↔ (∀ a b, d a b = d b a) ∧ ∀ a, d a a = PartialAlgebra.zero := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued pseudometric* (`sv-pseudometric`) if it is symmetric,
satisfies the triangle inequality `d a b ≤ d a c ⊎ d c b`, and vanishes on the diagonal. -/
@[expose] def IsSVPseudometric (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧
    (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
    ∀ a, d a a = PartialAlgebra.zero

/-- Definitional unfolding of `Metric.IsSVPseudometric`. -/
theorem isSVPseudometric_def (d : M → M → V) :
    IsSVPseudometric d =
      ((∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a, d a a = PartialAlgebra.zero) := rfl

@[simp, grind =]
theorem isSVPseudometric_iff {d : M → M → V} :
    IsSVPseudometric d ↔
      (∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a, d a a = PartialAlgebra.zero := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued quasimetric* (`sv-quasimetric`) if it satisfies the
triangle inequality and faithfulness (`d a b = 0 ↔ a = b`). -/
@[expose] def IsSVQuasimetric (d : M → M → V) : Prop :=
  (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
    ∀ a b, d a b = PartialAlgebra.zero ↔ a = b

/-- Definitional unfolding of `Metric.IsSVQuasimetric`. -/
theorem isSVQuasimetric_def (d : M → M → V) :
    IsSVQuasimetric d =
      ((∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b) := rfl

@[simp, grind =]
theorem isSVQuasimetric_iff {d : M → M → V} :
    IsSVQuasimetric d ↔
      (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued semimetric* (`sv-semimetric`) if it is symmetric and
faithful (`d a b = 0 ↔ a = b`). -/
@[expose] def IsSVSemimetric (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧ ∀ a b, d a b = PartialAlgebra.zero ↔ a = b

/-- Definitional unfolding of `Metric.IsSVSemimetric`. -/
theorem isSVSemimetric_def (d : M → M → V) :
    IsSVSemimetric d =
      ((∀ a b, d a b = d b a) ∧ ∀ a b, d a b = PartialAlgebra.zero ↔ a = b) := rfl

@[simp, grind =]
theorem isSVSemimetric_iff {d : M → M → V} :
    IsSVSemimetric d ↔
      (∀ a b, d a b = d b a) ∧ ∀ a b, d a b = PartialAlgebra.zero ↔ a = b := Iff.rfl

/-- A map `d : M → M → V` is a *set-valued metric* (`sv-metric`) if it is symmetric, satisfies
the triangle inequality, and is faithful (`Definition SVmetdfn`). -/
@[expose] def IsSVMetric (d : M → M → V) : Prop :=
  (∀ a b, d a b = d b a) ∧
    (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
    ∀ a b, d a b = PartialAlgebra.zero ↔ a = b

/-- Definitional unfolding of `Metric.IsSVMetric`. -/
theorem isSVMetric_def (d : M → M → V) :
    IsSVMetric d =
      ((∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b) := rfl

@[simp, grind =]
theorem isSVMetric_iff {d : M → M → V} :
    IsSVMetric d ↔
      (∀ a b, d a b = d b a) ∧
        (∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) ∧
        ∀ a b, d a b = PartialAlgebra.zero ↔ a = b := Iff.rfl

theorem IsSVMetric.isSVPseudometric {d : M → M → V} (hd : IsSVMetric d) : IsSVPseudometric d :=
  ⟨hd.1, hd.2.1, fun a ↦ (hd.2.2 a a).mpr rfl⟩

theorem IsSVMetric.isSVQuasimetric {d : M → M → V} (hd : IsSVMetric d) : IsSVQuasimetric d :=
  ⟨hd.2.1, hd.2.2⟩

theorem IsSVMetric.isSVSemimetric {d : M → M → V} (hd : IsSVMetric d) : IsSVSemimetric d :=
  ⟨hd.1, hd.2.2⟩

theorem IsSVPseudometric.isSVDistance {d : M → M → V} (hd : IsSVPseudometric d) :
    IsSVDistance d :=
  ⟨hd.1, hd.2.2⟩

theorem IsSVSemimetric.isSVDistance {d : M → M → V} (hd : IsSVSemimetric d) : IsSVDistance d :=
  ⟨hd.1, fun a ↦ (hd.2 a a).mpr rfl⟩

/-- Any ordinary `MetricSpace M` defines an `sv-metric` valued in `ℝ≥0` via `nndist`. -/
theorem isSVMetric_nndist [MetricSpace M] : IsSVMetric (nndist : M → M → ℝ≥0) :=
  ⟨nndist_comm, fun a b c ↦ nndist_triangle a c b, fun _ _ ↦ nndist_eq_zero⟩

/-- Any `EMetricSpace M` defines an `sv-metric` valued in `ℝ≥0∞` via `edist`. -/
theorem isSVMetric_edist [EMetricSpace M] : IsSVMetric (edist : M → M → ℝ≥0∞) :=
  ⟨edist_comm, fun a b c ↦ edist_triangle a c b, fun _ _ ↦ edist_eq_zero⟩

/-- An order embedding `f : V → ℝ` in the sense of `Definition SVmetdfn` (`line 252`):
injective and strictly monotone. -/
@[expose] def IsRealOrderEmbedding (f : V → ℝ) : Prop :=
  Function.Injective f ∧ ∀ a b : V, a < b → f a < f b

/-- Definitional unfolding of `Metric.IsRealOrderEmbedding`. -/
theorem isRealOrderEmbedding_def (f : V → ℝ) :
    IsRealOrderEmbedding f = (Function.Injective f ∧ ∀ a b : V, a < b → f a < f b) := rfl

@[simp, grind =]
theorem isRealOrderEmbedding_iff {f : V → ℝ} :
    IsRealOrderEmbedding f ↔ Function.Injective f ∧ ∀ a b : V, a < b → f a < f b := Iff.rfl

/-- An `sv-metric` `d : M → M → V` is *nontrivial* (`Definition SVmetdfn`, `line 252`) if there
exists no order embedding `V → ℝ`. -/
@[expose] def IsNontrivialSVMetric (d : M → M → V) : Prop :=
  IsSVMetric d ∧ ¬ ∃ f : V → ℝ, IsRealOrderEmbedding f

/-- Definitional unfolding of `Metric.IsNontrivialSVMetric`. -/
theorem isNontrivialSVMetric_def (d : M → M → V) :
    IsNontrivialSVMetric d = (IsSVMetric d ∧ ¬ ∃ f : V → ℝ, IsRealOrderEmbedding f) := rfl

@[simp, grind =]
theorem isNontrivialSVMetric_iff {d : M → M → V} :
    IsNontrivialSVMetric d ↔ IsSVMetric d ∧ ¬ ∃ f : V → ℝ, IsRealOrderEmbedding f := Iff.rfl

end SVMetricHierarchy

/-- Positive-or-zero function distance `(f, g) ↦ if f = g then 0 else nndist (f ·) (g ·) + 1`
on `ℝ → ℝ` is a nontrivial `sv-metric` (`Definition SVmetdfn`) valued in `PosPiNNReal ℝ`. -/
@[expose] noncomputable def pointwiseRealSVDist (f g : ℝ → ℝ) : PosPiNNReal ℝ := by
  classical
  exact if f = g then PartialAlgebra.zero
    else ⟨fun x ↦ nndist (f x) (g x) + 1, Or.inr fun _ ↦ add_pos_of_nonneg_of_pos zero_le one_pos⟩

theorem isSVMetric_pointwiseRealSVDist : IsSVMetric pointwiseRealSVDist := by
  classical
  refine ⟨fun f g ↦ ?_, fun f g h x ↦ ?_,
    fun f g ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [h, pointwiseRealSVDist]⟩⟩
  · by_cases hfg : f = g
    · subst hfg; simp [pointwiseRealSVDist]
    · simp only [pointwiseRealSVDist, hfg, Ne.symm hfg, ↓reduceIte]
      exact PosPiNNReal.ext (funext fun x ↦ congrArg (· + 1) (nndist_comm (f x) (g x)))
  · by_cases hfg : f = g
    · subst hfg; simp only [pointwiseRealSVDist, ↓reduceIte]; exact (zero_le : (0 : ℝ≥0) ≤ _)
    · by_cases hfh : f = h
      · subst hfh; simp only [pointwiseRealSVDist, hfg, ↓reduceIte]
        exact le_add_of_nonneg_of_le zero_le le_rfl
      · by_cases hhg : h = g
        · subst hhg; simp only [pointwiseRealSVDist, hfg, ↓reduceIte]
          exact le_add_of_le_of_nonneg le_rfl zero_le
        · simp only [pointwiseRealSVDist, hfg, hfh, hhg, ↓reduceIte]
          change nndist (f x) (g x) + 1 ≤ (nndist (f x) (h x) + 1) + (nndist (h x) (g x) + 1)
          have htri : nndist (f x) (g x) ≤ nndist (f x) (h x) + nndist (h x) (g x) :=
            nndist_triangle (f x) (h x) (g x)
          have h1 : (1 : ℝ≥0) ≤ 1 + 1 := le_self_add
          exact (add_le_add htri h1).trans_eq (by ring)
  · by_contra hne
    have h0 := congrFun (congrArg PosPiNNReal.toFun h) 0
    simp only [pointwiseRealSVDist, hne, ↓reduceIte] at h0
    exact (add_pos_of_nonneg_of_pos zero_le one_pos).ne' h0

/-- There is no injective map `(ℝ → ℝ≥0) → ℝ` (Cantor diagonal argument). -/
theorem not_injective_pi_nnreal : ¬ ∃ φ : (ℝ → ℝ≥0) → ℝ, Function.Injective φ := by
  classical
  rintro ⟨φ, hφ⟩
  let S : ℝ → Prop := fun x ↦ ∃ f : ℝ → ℝ≥0, φ f = x ∧ f x = 0
  let g : ℝ → ℝ≥0 := fun x ↦ if S x then 1 else 0
  by_cases hg : S (φ g)
  · have hsg : S (φ g) := hg
    obtain ⟨f, hfeq, hf0⟩ := hg
    have h1 : f (φ g) = 1 := by rw [hφ hfeq]; simp only [g, hsg, ↓reduceIte]
    exact one_ne_zero (h1 ▸ hf0)
  · have h0 : g (φ g) = 0 := by simp only [g, hg, ↓reduceIte]
    exact hg ⟨g, rfl, h0⟩

theorem not_injective_pos_pi_nnreal : ¬ ∃ φ : PosPiNNReal ℝ → ℝ, Function.Injective φ := by
  classical
  rintro ⟨φ, hφ⟩
  let S : ℝ → Prop := fun x ↦ ∃ f : PosPiNNReal ℝ, φ f = x ∧ f.toFun x = 1
  let g : PosPiNNReal ℝ :=
    ⟨fun x ↦ if S x then 2 else 1, Or.inr fun x ↦ by split_ifs <;> norm_num⟩
  by_cases hg : S (φ g)
  · have hsg : S (φ g) := hg
    obtain ⟨f, hfeq, hf1⟩ := hg
    have h2 : f.toFun (φ g) = 2 := by rw [hφ hfeq]; simp only [g, hsg, ↓reduceIte]
    exact absurd (hf1 ▸ h2) (by norm_num)
  · exact hg ⟨g, rfl, by simp only [g, hg, ↓reduceIte]⟩

/-- Witness of a genuine nontrivial `sv-metric` (`Definition SVmetdfn`). -/
theorem isNontrivialSVMetric_pointwiseRealSVDist :
    IsNontrivialSVMetric pointwiseRealSVDist :=
  ⟨isSVMetric_pointwiseRealSVDist, fun ⟨f, hf, _⟩ ↦ not_injective_pos_pi_nnreal ⟨f, hf⟩⟩

/-! ### Open $(\varepsilon, d)$-Balls and `sv-metric` Topology (`Definition SvOpenSetDfn`) -/

section SVMetricTopology

variable {M V : Type*} [PartialAlgebra V]

/-- Open $(\varepsilon, d)$-neighborhood (`Eq. (SvBallEqn)` in `Definition SvOpenSetDfn`):
$B_\varepsilon(m) := \{m' \in M \mid d(m, m') \prec \varepsilon\}$. -/
@[expose] def svBall (d : M → M → V) (ε : V) (m : M) : Set M :=
  {m' : M | d m m' < ε}

/-- Definitional unfolding of `svBall`. -/
theorem svBall_def (d : M → M → V) (ε : V) (m : M) :
    svBall d ε m = {m' : M | d m m' < ε} := rfl

@[simp, grind =]
theorem mem_svBall {d : M → M → V} {ε : V} {m m' : M} :
    m' ∈ svBall d ε m ↔ d m m' < ε := Iff.rfl

theorem mem_svBall_self {d : M → M → V} (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    {ε : V} (hε : PartialAlgebra.zero < ε) (m : M) : m ∈ svBall d ε m := by
  simpa [svBall, hd0 m] using hε

/-- The $d$-topology (sv-metric topology, `Definition SvOpenSetDfn`): a subset $O \subseteq M$ is
open iff every $m \in O$ admits some $0 \prec \varepsilon \in V$ with $B_\varepsilon(m) \subseteq O$
(together with `O = Set.univ` when `V` is trivial so `svMetricTopology` is always a valid
`TopologicalSpace`). -/
@[expose, instance_reducible]
def svMetricTopology (d : M → M → V) : TopologicalSpace M where
  IsOpen O :=
    O = Set.univ ∨ ∀ m ∈ O, ∃ ε : V, PartialAlgebra.zero < ε ∧ svBall d ε m ⊆ O
  isOpen_univ := Or.inl rfl
  isOpen_inter A B hA hB := by
    rcases hA with rfl | hA
    · simpa using hB
    rcases hB with rfl | hB
    · simpa using Or.inr hA
    right
    intro m ⟨hmA, hmB⟩
    obtain ⟨ε, hε, hsubA⟩ := hA m hmA
    obtain ⟨ε', hε', hsubB⟩ := hB m hmB
    obtain ⟨δ, hδ, hδε, hδε'⟩ := PartialAlgebra.exists_clb hε hε'
    exact ⟨δ, hδ, fun x hx ↦
      ⟨hsubA (lt_of_lt_of_le hx hδε), hsubB (lt_of_lt_of_le hx hδε')⟩⟩
  isOpen_sUnion S hS := by
    by_cases hu : Set.univ ∈ S
    · left
      exact Set.sUnion_eq_univ_iff.mpr fun m ↦ ⟨Set.univ, hu, trivial⟩
    · right
      intro m ⟨O, hOS, hmO⟩
      rcases hS O hOS with rfl | hO
      · exact absurd hOS hu
      · obtain ⟨ε, hε, hsub⟩ := hO m hmO
        exact ⟨ε, hε, hsub.trans (Set.subset_sUnion_of_mem hOS)⟩

theorem svMetricTopology_isOpen_of_forall (d : M → M → V) {O : Set M}
    (hO : ∀ m ∈ O, ∃ ε : V, PartialAlgebra.zero < ε ∧ svBall d ε m ⊆ O) :
    @IsOpen M (svMetricTopology d) O :=
  Or.inr hO

/-- Exact open-set characterization of `Definition SvOpenSetDfn` whenever `V` has a nonzero
element (`[Nontrivial V]`). -/
theorem svMetricTopology_isOpen_iff [Nontrivial V] (d : M → M → V) (O : Set M) :
    @IsOpen M (svMetricTopology d) O ↔
      ∀ m ∈ O, ∃ ε : V, PartialAlgebra.zero < ε ∧ svBall d ε m ⊆ O := by
  refine ⟨?_, Or.inr⟩
  rintro (rfl | hO)
  · intro _ _
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    by_contra! hnot
    exact hxy ((eq_of_le_of_not_lt (PartialAlgebra.zero_le x) fun hx ↦
        hnot x hx (Set.subset_univ _)).symm.trans
      (eq_of_le_of_not_lt (PartialAlgebra.zero_le y) fun hy ↦ hnot y hy (Set.subset_univ _)))
  · exact hO

/-- An open $(\varepsilon, d)$-ball `svBall d ε m` is open in `svMetricTopology d` whenever `d`
satisfies the triangle inequality and every `r < ε` admits an interior slack `r < a` and `0 < δ`
with `a ⊎ δ ≤ ε`. -/
theorem isOpen_svBall (d : M → M → V)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b))
    {ε : V}
    (hslack : ∀ r : V, r < ε → ∃ a δ : V, r < a ∧ PartialAlgebra.zero < δ ∧
      PartialAlgebra.uplus a δ ≤ ε)
    (m : M) :
    @IsOpen M (svMetricTopology d) (svBall d ε m) := by
  refine svMetricTopology_isOpen_of_forall d fun m' hm' ↦ ?_
  obtain ⟨a, δ, hma, hδ, haδ⟩ := hslack (d m m') (mem_svBall.mp hm')
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [mem_svBall] at hz ⊢
  exact (htri m z m').trans_lt
    ((PartialAlgebra.uplus_lt_uplus (d m m') a (d m' z) δ hma hz).trans_le haδ)

/-- Finite intersections of open $(\varepsilon, d)$-balls form a topological basis for
`svMetricTopology d` (`Definition SvOpenSetDfn`) whenever `d` vanishes on the diagonal, satisfies
the triangle inequality, and `V` satisfies the ball-slack condition `hslack`. -/
theorem svMetricTopology_isTopologicalBasis (d : M → M → V)
    (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b))
    (hslack : ∀ {ε r : V}, r < ε → ∃ a δ : V, r < a ∧ PartialAlgebra.zero < δ ∧
      PartialAlgebra.uplus a δ ≤ ε) :
    @TopologicalSpace.IsTopologicalBasis M (svMetricTopology d)
      {U : Set M | ∃ (n : ℕ) (ε : Fin n → V) (m : Fin n → M),
        (∀ i, PartialAlgebra.zero < ε i) ∧ U = ⋂ i, svBall d (ε i) (m i)} := by
  let _ : TopologicalSpace M := svMetricTopology d
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨n, ε, m, _, rfl⟩
    exact isOpen_iInter_of_finite fun i ↦ isOpen_svBall d htri (fun r hr ↦ hslack hr) (m i)
  · rintro a u ha (rfl | hu)
    · exact ⟨Set.univ, ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, trivial,
        Set.Subset.rfl⟩
    · obtain ⟨ε, hε, hsub⟩ := hu a ha
      exact ⟨svBall d ε a, ⟨1, fun _ ↦ ε, fun _ ↦ a, fun _ ↦ hε, (Set.iInter_const _).symm⟩,
        mem_svBall_self hd0 hε a, hsub⟩

example (X : Type*) [MetricSpace X] :
    @TopologicalSpace.IsTopologicalBasis X (svMetricTopology (nndist : X → X → ℝ≥0))
      {U : Set X | ∃ (n : ℕ) (ε : Fin n → ℝ≥0) (m : Fin n → X),
        (∀ i, PartialAlgebra.zero < ε i) ∧ U = ⋂ i, svBall nndist (ε i) (m i)} :=
  svMetricTopology_isTopologicalBasis nndist nndist_self (fun a b c ↦ nndist_triangle a c b)
    fun {ε r} hr ↦ ⟨(r + ε) / 2, (ε - r) / 2,
      NNReal.coe_lt_coe.mp (by push_cast; linarith [NNReal.coe_lt_coe.mpr hr]),
      half_pos (tsub_pos_of_lt hr), by
        change (r + ε) / 2 + (ε - r) / 2 ≤ ε
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_div, NNReal.coe_div,
          NNReal.coe_add, NNReal.coe_sub hr.le]
        push_cast; linarith⟩

private lemma svOpenSet_isOpen {d : M → M → V}
    (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) (A : Set M) :
    @IsOpen M (svMetricTopology d)
      {m ∈ A | ∃ ε : V, PartialAlgebra.zero < ε ∧ svBall d ε m ⊆ A} := by
  refine svMetricTopology_isOpen_of_forall d fun x ⟨_, ε, hε, hsub⟩ ↦ ?_
  obtain ⟨ε', hε'pos, hε'le⟩ := PartialAlgebra.exists_half_pos hε
  refine ⟨ε', hε'pos, fun y hy ↦ ?_⟩
  have hball : svBall d ε' y ⊆ svBall d ε x := fun z hz ↦ (htri x z y).trans_lt
    ((PartialAlgebra.uplus_lt_uplus _ _ _ _ hy hz).trans_le hε'le)
  exact ⟨hsub (hball (mem_svBall_self hd0 hε'pos y)), ε', hε'pos, hball.trans hsub⟩

/-- Interior characterization in `Definition SvOpenSetDfn` (`line 282`):
$A^o = \{m \in A \mid \exists \varepsilon \succ 0, B_\varepsilon(m) \subseteq A\}$. -/
theorem interior_svMetricTopology [Nontrivial V] {d : M → M → V}
    (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b)) (A : Set M) :
    @interior M (svMetricTopology d) A =
      {m ∈ A | ∃ ε : V, PartialAlgebra.zero < ε ∧ svBall d ε m ⊆ A} := by
  let _ : TopologicalSpace M := svMetricTopology d
  refine Set.Subset.antisymm (fun m hm ↦ ?_)
    (interior_maximal (fun _ hx ↦ hx.1) (svOpenSet_isOpen hd0 htri A))
  obtain ⟨U, hUA, hUopen, hmU⟩ := mem_interior.mp hm
  obtain ⟨ε, hε, hsub⟩ := (svMetricTopology_isOpen_iff d U).mp hUopen m hmU
  exact ⟨hUA hmU, ε, hε, hsub.trans hUA⟩

/-- Every ball `svBall d ε m` (`0 < ε`) contains `m` in its interior (`Definition SvOpenSetDfn`,
`line 290`: $m \in B_\varepsilon(m)^o$). -/
theorem mem_interior_svBall {d : M → M → V}
    (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b))
    {ε : V} (hε : PartialAlgebra.zero < ε) (m : M) :
    m ∈ @interior M (svMetricTopology d) (svBall d ε m) := by
  have : Nontrivial V := ⟨⟨PartialAlgebra.zero, ε, hε.ne⟩⟩
  rw [interior_svMetricTopology hd0 htri]
  exact ⟨mem_svBall_self hd0 hε m, ε, hε, Subset.rfl⟩

/-- Every open $(\varepsilon, d)$-ball `svBall d ε m` (`0 < ε`) is a neighborhood of `m` in
`svMetricTopology d`. -/
theorem svBall_mem_nhds {d : M → M → V}
    (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b))
    {ε : V} (hε : PartialAlgebra.zero < ε) (m : M) :
    svBall d ε m ∈ @nhds M (svMetricTopology d) m :=
  let _ : TopologicalSpace M := svMetricTopology d
  mem_interior_iff_mem_nhds.mp (mem_interior_svBall hd0 htri hε m)

/-- The balls `svBall d ε m` (`0 < ε`) form a neighborhood basis at `m` in `svMetricTopology d`. -/
theorem mem_nhds_svMetricTopology_iff [Nontrivial V] {d : M → M → V}
    (hd0 : ∀ a, d a a = PartialAlgebra.zero)
    (htri : ∀ a b c, d a b ≤ PartialAlgebra.uplus (d a c) (d c b))
    {U : Set M} {m : M} :
    U ∈ @nhds M (svMetricTopology d) m ↔
      ∃ ε : V, PartialAlgebra.zero < ε ∧ svBall d ε m ⊆ U := by
  let _ : TopologicalSpace M := svMetricTopology d
  refine ⟨fun hU ↦ ?_,
    fun ⟨ε, hε, hsub⟩ ↦ Filter.mem_of_superset (svBall_mem_nhds hd0 htri hε m) hsub⟩
  obtain ⟨O, hOU, hOopen, hmO⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hsub⟩ := (svMetricTopology_isOpen_iff d O).mp hOopen m hmO
  exact ⟨ε, hε, hsub.trans hOU⟩

/-- Every `sv-semimetric` (and hence every `sv-metric`) generates a $T_1$ topology
(`Question GHDQuestion3(i)` partial answer). -/
theorem t1Space_svMetricTopology {d : M → M → V} (hd : IsSVSemimetric d) :
    @T1Space M (svMetricTopology d) := by
  let _ : TopologicalSpace M := svMetricTopology d
  refine @T1Space.mk M (svMetricTopology d) fun x ↦
    (@isOpen_compl_iff M {x} (svMetricTopology d)).mp
      (svMetricTopology_isOpen_of_forall d fun y hy ↦ ?_)
  have hpos : PartialAlgebra.zero < d y x :=
    lt_of_le_of_ne (PartialAlgebra.zero_le _) fun h0 ↦ hy ((hd.2 y x).mp h0.symm)
  exact ⟨d y x, hpos, fun z hz hzx ↦ lt_irrefl _ (hzx ▸ mem_svBall.mp hz)⟩

end SVMetricTopology

/-! ### Internal `sv-metric` and Chain Characterization (`Example IntSvMetEx`) -/

section InternalSVMetric

/-- Four equivalent formulas for symmetric set difference (`Example IntSvMetEx`, `line 271`). -/
theorem symmDiff_eq_forms {Z : Type*} (A B : Set Z) :
    symmDiff A B = (A ∪ B) \ (A ∩ B) ∧
      (A ∪ B) \ (A ∩ B) = (A ∪ B) ∩ (A ∩ B)ᶜ ∧
      (A ∪ B) ∩ (A ∩ B)ᶜ = (A ∩ Bᶜ) ∪ (B ∩ Aᶜ) ∧
      (A ∩ Bᶜ) ∪ (B ∩ Aᶜ) = (A \ B) ∪ (B \ A) := by
  refine ⟨?_, Set.sdiff_eq _ _, ?_, by simp only [Set.sdiff_eq]⟩
  · ext x; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  · ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto

/-- A union-closed family `S_Z ⊆ Set Z` equipped with `(⊆, ∪)` satisfies strict monotonicity
`PartAlgAx5` (`R ⊂ S ∧ R' ⊂ S' → R ∪ R' ⊂ S ∪ S'`) if and only if `S_Z` is totally ordered by `⊆`.
When `|Z| ≥ 2` and `S_Z` contains incomparable sets (as in `Set Z`), `PartAlgAx5` fails
(`Example IntSvMetEx`). -/
theorem isChain_iff_partAlgAx5_union {Z : Type*} (S_Z : Set (Set Z))
    (hunion : ∀ R ∈ S_Z, ∀ S ∈ S_Z, R ∪ S ∈ S_Z) :
    IsChain (· ⊆ ·) S_Z ↔
      ∀ R ∈ S_Z, ∀ S ∈ S_Z, ∀ R' ∈ S_Z, ∀ S' ∈ S_Z,
        R ⊂ S → R' ⊂ S' → R ∪ R' ⊂ S ∪ S' := by
  refine ⟨fun hch R hR S hS R' hR' S' hS' hRS hR'S' ↦ ssubset_iff_subset_ne.mpr
      ⟨Set.union_subset_union hRS.1 hR'S'.1, fun heq ↦ ?_⟩, fun hax U hU V hV _ ↦ ?_⟩
  · rcases hch.total hS hS' with hSS' | hS'S <;> rcases hch.total hR hR' with h1 | h1
    · rw [Set.union_eq_right.mpr hSS', Set.union_eq_right.mpr h1] at heq; exact hR'S'.ne heq
    · rw [Set.union_eq_right.mpr hSS', Set.union_eq_left.mpr h1] at heq
      exact (hRS.trans_le hSS').ne heq
    · rw [Set.union_eq_left.mpr hS'S, Set.union_eq_right.mpr h1] at heq
      exact (hR'S'.trans_le hS'S).ne heq
    · rw [Set.union_eq_left.mpr hS'S, Set.union_eq_left.mpr h1] at heq; exact hRS.ne heq
  · by_contra hnc
    have hUUV : U ⊂ U ∪ V := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_union_left, fun heq ↦ hnc (Or.inr (heq ▸ Set.subset_union_right))⟩
    have hVUV : V ⊂ U ∪ V := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_union_right, fun heq ↦ hnc (Or.inl (heq ▸ Set.subset_union_left))⟩
    have hsub := hax U hU (U ∪ V) (hunion U hU V hV) V hV (U ∪ V) (hunion U hU V hV) hUUV hVUV
    exact lt_irrefl _ (by simpa only [Set.union_self] using hsub)

/-- Any union-closed `⊆`-chain containing `∅` forms a genuine `PartialAlgebra` under `(⊆, ∪)`. -/
@[ext]
structure ChainSetAlgebra {Z : Type*} (S_Z : Set (Set Z)) where
  /-- The underlying subset of `Z`. -/
  carrier : Set Z
  /-- Membership in the chain family `S_Z`. -/
  mem' : carrier ∈ S_Z

namespace ChainSetAlgebra

variable {Z : Type*} {S_Z : Set (Set Z)}

instance instSetLike : SetLike (ChainSetAlgebra S_Z) Z where
  coe s := s.carrier
  coe_injective s t h := by cases s; cases t; congr

instance instPartialOrder : PartialOrder (ChainSetAlgebra S_Z) :=
  fast_instance% .ofSetLike (ChainSetAlgebra S_Z)

/-- Any union-closed `⊆`-chain containing `∅` gives a `PartialAlgebra` on `ChainSetAlgebra S_Z`. -/
@[expose, instance_reducible]
def instPartialAlgebra (h0 : (∅ : Set Z) ∈ S_Z)
    (hunion : ∀ R ∈ S_Z, ∀ S ∈ S_Z, R ∪ S ∈ S_Z) (hch : IsChain (· ⊆ ·) S_Z) :
    PartialAlgebra (ChainSetAlgebra S_Z) where
  zero := ⟨∅, h0⟩
  uplus R S := ⟨(R : Set Z) ∪ S, hunion R.1 R.2 S.1 S.2⟩
  zero_le _ := Set.empty_subset _
  exists_clb {R S} hR hS :=
    (hch.total R.2 S.2).elim (fun h ↦ ⟨R, hR, le_rfl, h⟩) (fun h ↦ ⟨S, hS, h, le_rfl⟩)
  exists_half R := ⟨R, by change (R : Set Z) ∪ R ⊆ R; simp⟩
  exists_half_pos {R} hR := ⟨R, hR, by change (R : Set Z) ∪ R ⊆ R; simp⟩
  uplus_comm R S := SetLike.coe_injective (Set.union_comm (R : Set Z) S)
  uplus_le_uplus_left _ _ _ h := Set.union_subset_union_left _ h
  uplus_lt_uplus R S R' S' hRS hR'S' :=
    (isChain_iff_partAlgAx5_union S_Z hunion).mp hch R.1 R.2 S.1 S.2 R'.1 R'.2 S'.1 S'.2 hRS hR'S'

end ChainSetAlgebra

/-- Open symmetric-difference ball `{B ∈ M | symmDiff A B ⊂ ε}` (`Example IntSvMetEx`). -/
@[expose] def symmDiffBall {Z : Type*} (M : Set (Set Z)) (ε A : Set Z) : Set (Set Z) :=
  {B ∈ M | symmDiff A B ⊂ ε}

/-- Definitional unfolding of `symmDiffBall`. -/
theorem symmDiffBall_def {Z : Type*} (M : Set (Set Z)) (ε A : Set Z) :
    symmDiffBall M ε A = {B ∈ M | symmDiff A B ⊂ ε} := rfl

@[simp, grind =]
theorem mem_symmDiffBall {Z : Type*} {M : Set (Set Z)} {ε A B : Set Z} :
    B ∈ symmDiffBall M ε A ↔ B ∈ M ∧ symmDiff A B ⊂ ε := Iff.rfl

/-- Singleton ball in `Example IntSvMetEx` (`line 298`): `B_{{x}}(A) = {A}` when `A ∈ M`. -/
theorem symmDiffBall_singleton {Z : Type*} {M : Set (Set Z)} {A : Set Z} (hA : A ∈ M) (x : Z) :
    symmDiffBall M {x} A = {A} := by
  ext B; simp only [mem_symmDiffBall, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hss⟩ ↦ (Set.subset_singleton_iff_eq.mp hss.1).elim
      (fun h0 ↦ (symmDiff_eq_bot.mp h0).symm) (fun h0 ↦ absurd h0 hss.ne),
    fun h ↦ by subst h; exact ⟨hA, by simp [symmDiff_self]⟩⟩

private lemma symmDiff_singleton_of_mem {Z : Type*} {A : Set Z} {x : Z} (hx : x ∈ A) :
    symmDiff A {x} = A \ {x} := by
  ext z; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨by rintro (h | ⟨rfl, hnot⟩); exacts [h, absurd hx hnot], Or.inl⟩

private lemma symmDiff_singleton_of_notMem {Z : Type*} {A : Set Z} {x : Z} (hx : x ∉ A) :
    symmDiff A {x} = A ∪ {x} := by
  ext z; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨by rintro (⟨hz, _⟩ | ⟨rfl, _⟩); exacts [Or.inl hz, Or.inr rfl],
    by rintro (hz | rfl); exacts [Or.inl ⟨hz, fun hzx ↦ hx (hzx ▸ hz)⟩, Or.inr ⟨rfl, hx⟩]⟩

/-- Pair ball inclusion in `Example IntSvMetEx` (`lines 298–307`), covering all membership cases of
`x, y` with respect to `A`. -/
theorem symmDiffBall_pair_subset {Z : Type*} {M : Set (Set Z)} (A : Set Z) (x y : Z) :
    symmDiffBall M {x, y} A ⊆
      {A, symmDiff A {x}, symmDiff A {y}} ∧
    (x ∈ A → y ∈ A → symmDiffBall M {x, y} A ⊆ {A, A \ {x}, A \ {y}}) ∧
    (x ∈ A → y ∉ A → symmDiffBall M {x, y} A ⊆ {A, A \ {x}, A ∪ {y}}) ∧
    (x ∉ A → y ∉ A → symmDiffBall M {x, y} A ⊆ {A, A ∪ {x}, A ∪ {y}}) := by
  have hmain : symmDiffBall M {x, y} A ⊆ {A, symmDiff A {x}, symmDiff A {y}} := by
    intro B ⟨_, hss⟩
    have hmem : ∀ z ∈ symmDiff A B, z = x ∨ z = y := fun z hz ↦ by simpa using hss.1 hz
    by_cases h0 : symmDiff A B = ∅
    · left; exact (symmDiff_eq_bot.mp h0).symm
    · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr h0
      have hne_pair : ∃ w ∈ ({x, y} : Set Z), w ∉ symmDiff A B := by
        by_contra hall; push Not at hall; exact hss.ne (Set.Subset.antisymm hss.1 hall)
      obtain ⟨w, hw, hwnot⟩ := hne_pair
      have hsd : symmDiff A B = {z₀} := by
        ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ by simpa [Set.mem_singleton_iff.mp hu] using hz₀⟩
        rcases hmem z₀ hz₀ with rfl | rfl <;> rcases hmem u hu with rfl | rfl
        · rfl
        · rcases hw with rfl | rfl <;> [exact absurd hz₀ hwnot; exact absurd hu hwnot]
        · rcases hw with rfl | rfl <;> [exact absurd hu hwnot; exact absurd hz₀ hwnot]
        · rfl
      have hB : B = symmDiff A {z₀} := by
        calc B = symmDiff A (symmDiff A B) := by simp [symmDiff_symmDiff_cancel_left]
        _ = symmDiff A {z₀} := by rw [hsd]
      rcases hmem z₀ hz₀ with rfl | rfl <;> simp [hB]
  refine ⟨hmain, fun hx hy B hB ↦ ?_, fun hx hy B hB ↦ ?_, fun hx hy B hB ↦ ?_⟩
  · simpa [symmDiff_singleton_of_mem hx, symmDiff_singleton_of_mem hy] using hmain hB
  · simpa [symmDiff_singleton_of_mem hx, symmDiff_singleton_of_notMem hy] using hmain hB
  · simpa [symmDiff_singleton_of_notMem hx, symmDiff_singleton_of_notMem hy] using hmain hB

/-- General ball inclusion in `Example IntSvMetEx` (`lines 283–286`). -/
theorem symmDiffBall_subset_diff_union {Z : Type*} {M : Set (Set Z)} (ε A : Set Z) :
    symmDiffBall M ε A ⊆
      {S : Set Z | ∃ α β : Set Z, α ⊆ ε ∩ A ∧ β ⊆ ε ∩ Aᶜ ∧ α ∪ β ⊂ ε ∧ S = (A \ α) ∪ β} :=
  fun B ⟨_, hss⟩ ↦ ⟨A \ B, B \ A,
    fun _ hx ↦ ⟨hss.1 (Set.mem_symmDiff.mpr (Or.inl hx)), hx.1⟩,
    fun _ hx ↦ ⟨hss.1 (Set.mem_symmDiff.mpr (Or.inr hx)), hx.2⟩,
    by simpa only [symmDiff_def] using hss,
    by ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto⟩

end InternalSVMetric

/-! ### `sv-metrizable` Spaces, Postmeasures, and `Lemma dHausCompLmm` -/

section SVMetrizableAndPostmeasure

/-- A topological space $X$ is *sv-metrizable* (`Definition svMetrizDfn`, `line 289`) if it is
homeomorphic to `(M, svMetricTopology d)` for some partial algebra `V` and `sv-metric` `d`. -/
@[expose] def IsSVMetrizable.{u} (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (V : Type u) (_ : PartialAlgebra V) (M : Type u) (d : M → M → V),
    IsSVMetric d ∧ Nonempty (@Homeomorph X M _ (svMetricTopology d))

/-- Definitional unfolding of `IsSVMetrizable`. -/
theorem isSVMetrizable_def.{u} (X : Type u) [TopologicalSpace X] :
    IsSVMetrizable X =
      ∃ (V : Type u) (_ : PartialAlgebra V) (M : Type u) (d : M → M → V),
        IsSVMetric d ∧ Nonempty (@Homeomorph X M _ (svMetricTopology d)) := rfl

/-- For any `MetricSpace X`, `svMetricTopology (nndist : X → X → ℝ≥0)` equals the metric
topology (`line 318`). -/
theorem svMetricTopology_nndist_eq (X : Type*) [m : MetricSpace X] :
    svMetricTopology (nndist : X → X → ℝ≥0) = m.toUniformSpace.toTopologicalSpace := by
  ext U
  rw [@isOpen_iff_mem_nhds _ (svMetricTopology _),
    @isOpen_iff_mem_nhds _ m.toUniformSpace.toTopologicalSpace]
  refine forall₂_congr fun x _ ↦ ?_
  rw [mem_nhds_svMetricTopology_iff nndist_self (fun a b c ↦ nndist_triangle a c b),
    Metric.mem_nhds_iff]
  exact ⟨fun ⟨ε, hε, hsub⟩ ↦ ⟨(ε : ℝ), NNReal.coe_pos.mpr hε,
      fun z hz ↦ hsub (by simpa [svBall, Metric.mem_ball', nndist_comm] using hz)⟩,
    fun ⟨r, hr, hsub⟩ ↦ ⟨⟨r, hr.le⟩, NNReal.coe_lt_coe.mp hr,
      fun z hz ↦ hsub (by rw [Metric.mem_ball, dist_comm, ← coe_nndist]; exact hz)⟩⟩

/-- Every metrizable space is `sv-metrizable` (`line 318`). -/
theorem isSVMetrizable_of_metrizableSpace.{u} (X : Type u)
    [t : TopologicalSpace X] [MetrizableSpace X] :
    IsSVMetrizable X := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm : (TopologicalSpace.metrizableSpaceMetric X).toUniformSpace.toTopologicalSpace = t := rfl
  let d' : X → X → ULift.{u} ℝ≥0 := fun x y ↦ ⟨nndist x y⟩
  have hd' : IsSVMetric d' :=
    ⟨fun x y ↦ congrArg ULift.up (nndist_comm x y), fun x y z ↦ nndist_triangle x z y,
     fun x y ↦ ⟨fun h ↦ nndist_eq_zero.mp (congrArg ULift.down h),
       fun h ↦ congrArg ULift.up (nndist_eq_zero.mpr h)⟩⟩
  have htop : svMetricTopology d' = svMetricTopology (nndist : X → X → ℝ≥0) := by
    ext O
    exact or_congr_right (forall₂_congr fun m _ ↦
      ⟨fun ⟨ε, hε, hsub⟩ ↦ ⟨ε.down, hε, hsub⟩, fun ⟨ε, hε, hsub⟩ ↦ ⟨⟨ε⟩, hε, hsub⟩⟩)
  refine ⟨ULift.{u} ℝ≥0, instPartialAlgebraULift ℝ≥0, X, d', hd',
    ⟨@Homeomorph.mk X X t (svMetricTopology d') (Equiv.refl X) ?_ ?_⟩⟩
  all_goals
    rw [htop, ← hm, svMetricTopology_nndist_eq]
    exact @continuous_id X
      (TopologicalSpace.metrizableSpaceMetric X).toUniformSpace.toTopologicalSpace

section Postmeasures

variable {V K : Type*} [PartialAlgebra V] [AddCommGroup K] [PartialOrder K]

/-- A *postmeasure* $\mu : (\Sigma, \preceq, \uplus) \to (K, \leq, +)$ (`Definition PostMeasDfn`)
satisfies faithfulness, monotonicity, and subadditivity. -/
@[expose] def IsPostmeasure (μ : V → K) : Prop :=
  (∀ R : V, μ R = 0 ↔ R = PartialAlgebra.zero) ∧
    (∀ R S : V, R < S → μ R ≤ μ S) ∧
    ∀ R S : V, μ (PartialAlgebra.uplus R S) ≤ μ R + μ S

/-- Definitional unfolding of `IsPostmeasure`. -/
theorem isPostmeasure_def (μ : V → K) :
    IsPostmeasure μ =
      ((∀ R : V, μ R = 0 ↔ R = PartialAlgebra.zero) ∧
        (∀ R S : V, R < S → μ R ≤ μ S) ∧
        ∀ R S : V, μ (PartialAlgebra.uplus R S) ≤ μ R + μ S) := rfl

@[simp, grind =]
theorem isPostmeasure_iff {μ : V → K} :
    IsPostmeasure μ ↔
      (∀ R : V, μ R = 0 ↔ R = PartialAlgebra.zero) ∧
        (∀ R S : V, R < S → μ R ≤ μ S) ∧
        ∀ R S : V, μ (PartialAlgebra.uplus R S) ≤ μ R + μ S := Iff.rfl

theorem IsPostmeasure.nonneg {μ : V → K} (hμ : IsPostmeasure μ) (R : V) : 0 ≤ μ R := by
  rcases eq_or_lt_of_le (PartialAlgebra.zero_le R) with h0 | hpos
  · rw [← h0, (hμ.1 PartialAlgebra.zero).mpr rfl]
  · simpa only [(hμ.1 PartialAlgebra.zero).mpr rfl] using hμ.2.1 _ _ hpos

theorem IsPostmeasure.mono {μ : V → K} (hμ : IsPostmeasure μ) {R S : V} (hRS : R ≤ S) :
    μ R ≤ μ S :=
  hRS.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (hμ.2.1 R S)

/-- A *strictly monotone postmeasure* satisfies $R \prec S \implies \mu(R) < \mu(S)$
(`Theorem dHausCompThm`(ii)). -/
@[expose] def IsStrictlyMonotonePostmeasure (μ : V → K) : Prop :=
  IsPostmeasure μ ∧ ∀ R S : V, R < S → μ R < μ S

/-- Definitional unfolding of `IsStrictlyMonotonePostmeasure`. -/
theorem isStrictlyMonotonePostmeasure_def (μ : V → K) :
    IsStrictlyMonotonePostmeasure μ = (IsPostmeasure μ ∧ ∀ R S : V, R < S → μ R < μ S) := rfl

@[simp, grind =]
theorem isStrictlyMonotonePostmeasure_iff {μ : V → K} :
    IsStrictlyMonotonePostmeasure μ ↔ IsPostmeasure μ ∧ ∀ R S : V, R < S → μ R < μ S := Iff.rfl

/-- First part of `Theorem dHausCompThm` (`lines 344–345`): composing an `sv-metric` with a
real-valued postmeasure yields a real-valued metric. -/
theorem IsSVMetric.isMetricDist_comp_postmeasure {M : Type*} {d : M → M → V}
    (hd : IsSVMetric d) {μ : V → ℝ} (hμ : IsPostmeasure μ) :
    QuasiUniformity.IsMetricDist (fun x y ↦ μ (d x y)) := by
  refine ⟨⟨⟨⟨fun x y ↦ hμ.nonneg (d x y), fun x ↦ ?_⟩,
    fun x y z ↦ (hμ.mono (hd.2.1 x z y)).trans (hμ.2.2 _ _)⟩,
    fun x y ↦ by dsimp only; rw [hd.1 x y]⟩,
    fun {x y} h ↦ (hd.2.2 x y).mp ((hμ.1 (d x y)).mp h)⟩
  dsimp only
  rw [(hd.2.2 x x).mpr rfl, (hμ.1 PartialAlgebra.zero).mpr rfl]

/-- Canonical `MetricSpace` structure on `M` induced by `μ ∘ d` (`Theorem dHausCompThm`(i)). -/
@[expose, instance_reducible]
noncomputable def IsSVMetric.metricSpaceCompPostmeasure {M : Type*} {d : M → M → V}
    (hd : IsSVMetric d) {μ : V → ℝ} (hμ : IsPostmeasure μ) : MetricSpace M where
  dist x y := μ (d x y)
  dist_self x :=
    (hd.isMetricDist_comp_postmeasure hμ).isPseudometric.isQuasiPseudometric.isPremetric.self x
  dist_comm x y := (hd.isMetricDist_comp_postmeasure hμ).isPseudometric.symm x y
  dist_triangle x y z :=
    (hd.isMetricDist_comp_postmeasure hμ).isPseudometric.isQuasiPseudometric.triangle x y z
  eq_of_dist_eq_zero := (hd.isMetricDist_comp_postmeasure hμ).eq_of_eq_zero

/-- Ball inclusion, topology comparison, and Hausdorffness in `Theorem dHausCompThm`(ii)
(`lines 346–357`): if `μ` is strictly monotone and `∀ r > 0, ∃ ε > 0, μ ε = r`, then
`B_ε^{d_sv}(m) ⊆ B_r^{μ ∘ d_sv}(m)`, `τ_{μ ∘ d_sv} ⊆ τ_{d_sv}`, and `(M, τ_{d_sv})` is Hausdorff. -/
theorem svMetricTopology_le_metricSpace_comp_postmeasure {M : Type*} {d : M → M → V}
    (hd : IsSVMetric d) {μ : V → ℝ} (hμ : IsStrictlyMonotonePostmeasure μ)
    (hsurj : ∀ r : ℝ, 0 < r → ∃ ε : V, PartialAlgebra.zero < ε ∧ μ ε = r) :
    (∀ (r : ℝ) (ε : V) (m : M), PartialAlgebra.zero < ε → μ ε = r →
      svBall d ε m ⊆ {m' : M | μ (d m m') < r}) ∧
    svMetricTopology d ≤ (hd.metricSpaceCompPostmeasure hμ.1).toUniformSpace.toTopologicalSpace ∧
    @T2Space M (svMetricTopology d) := by
  have hsub : ∀ (r : ℝ) (ε : V) (m : M), PartialAlgebra.zero < ε → μ ε = r →
      svBall d ε m ⊆ {m' : M | μ (d m m') < r} := fun r ε m _ hε _ hm' ↦ hε ▸ hμ.2 _ _ hm'
  have hle : svMetricTopology d ≤
      (hd.metricSpaceCompPostmeasure hμ.1).toUniformSpace.toTopologicalSpace := by
    rw [@TopologicalSpace.le_def]; intro U hU
    rw [@Metric.isOpen_iff _ (hd.metricSpaceCompPostmeasure hμ.1).toPseudoMetricSpace] at hU
    refine svMetricTopology_isOpen_of_forall d fun x hx ↦ ?_
    obtain ⟨r, hr, hball⟩ := hU x hx; obtain ⟨ε, hεpos, hεeq⟩ := hsurj r hr
    refine ⟨ε, hεpos, (hsub r ε x hεpos hεeq).trans fun y hy ↦ hball ?_⟩
    rw [@Metric.mem_ball _ (hd.metricSpaceCompPostmeasure hμ.1).toPseudoMetricSpace]
    change μ (d y x) < r; rwa [hd.1 y x]
  let _ := hd.metricSpaceCompPostmeasure hμ.1
  exact ⟨hsub, hle, t2Space_antitone hle inferInstance⟩

end Postmeasures

/-- Postmeasure family (`Definition PostMeasFam`, `lines 325–327`): a distance `d` on `Cl(X)`
(or a hyperspace `H`) belongs to the postmeasure family if it factors as `μ ∘ d_sv` for a real
postmeasure `μ` and an `sv-distance` `d_sv`. -/
@[expose] def InPostmeasureFamily.{u} {H : Type u} (d : H → H → ℝ) : Prop :=
  ∃ (V : Type u) (_ : PartialAlgebra V) (d_sv : H → H → V) (μ : V → ℝ),
    IsSVDistance d_sv ∧ IsPostmeasure μ ∧ ∀ A B : H, d A B = μ (d_sv A B)

/-- Definitional unfolding of `InPostmeasureFamily`. -/
theorem inPostmeasureFamily_def.{u} {H : Type u} (d : H → H → ℝ) :
    InPostmeasureFamily d =
      (∃ (V : Type u) (_ : PartialAlgebra V) (d_sv : H → H → V) (μ : V → ℝ),
        IsSVDistance d_sv ∧ IsPostmeasure μ ∧ ∀ A B : H, d A B = μ (d_sv A B)) := rfl

end SVMetrizableAndPostmeasure

/-! ### Decomposition of Hausdorff Distance (`Theorem HausDistDec`) -/

section HausdorffDecomposition

/-- Canonical interval subsets of $\mathbb{R}_+ = [0, \infty)$: either `{0}` or `[0, δ)` for some
`δ > 0`. This repairs the preorder `≤_sup` on `𝒫*(ℝ_+)` in the proof of `Theorem HausDistDec`
(`lines 348–351`) into a genuine partial algebra under `(⊆, +_{cpwise})`. -/
@[ext]
structure HausdorffInterval where
  /-- The underlying subset of `[0, ∞)`. -/
  carrier : Set ℝ
  /-- Either `{0}` or `[0, δ)` for some `δ > 0`. -/
  spec' : carrier = {(0 : ℝ)} ∨ ∃ δ : ℝ, 0 < δ ∧ carrier = Set.Ico 0 δ

namespace HausdorffInterval

instance instSetLike : SetLike HausdorffInterval ℝ where
  coe R := R.carrier
  coe_injective R S h := by cases R; cases S; congr

instance instPartialOrder : PartialOrder HausdorffInterval :=
  fast_instance% .ofSetLike HausdorffInterval

/-- Construct the `HausdorffInterval` `{0}` if `r ≤ 0`, or `[0, r)` if `0 < r`. -/
@[expose] noncomputable def ofReal (r : ℝ) : HausdorffInterval :=
  if h : 0 < r then ⟨Set.Ico 0 r, Or.inr ⟨r, h, rfl⟩⟩ else ⟨{0}, Or.inl rfl⟩

@[simp, grind =]
theorem coe_ofReal_nonpos {r : ℝ} (hr : r ≤ 0) : (ofReal r : Set ℝ) = {0} := by
  simp [ofReal, not_lt.mpr hr]
  rfl

@[simp, grind =]
theorem coe_ofReal_pos {r : ℝ} (hr : 0 < r) : (ofReal r : Set ℝ) = Set.Ico 0 r := by
  simp [ofReal, hr]
  rfl

private lemma spec (R : HausdorffInterval) :
    (R : Set ℝ) = {0} ∨ ∃ δ : ℝ, 0 < δ ∧ (R : Set ℝ) = Set.Ico 0 δ := R.spec'

private lemma sSup_Ico_zero {δ : ℝ} (hδ : 0 < δ) : sSup (Set.Ico (0 : ℝ) δ) = δ := by
  refine le_antisymm (csSup_le ⟨0, Set.left_mem_Ico.mpr hδ⟩ fun _ hx ↦ hx.2.le)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rcases le_or_gt δ ε with h | h
  · linarith [le_csSup (s := Set.Ico (0 : ℝ) δ) bddAbove_Ico (Set.left_mem_Ico.mpr hδ)]
  · have hmem : δ - ε ∈ Set.Ico (0 : ℝ) δ := ⟨sub_nonneg.mpr h.le, sub_lt_self δ hε⟩
    linarith [le_csSup (s := Set.Ico (0 : ℝ) δ) bddAbove_Ico hmem]

/-- Radius `sSup (R : Set ℝ)` of a `HausdorffInterval`. -/
@[expose] noncomputable def radius (R : HausdorffInterval) : ℝ := sSup (R : Set ℝ)

theorem radius_nonneg (R : HausdorffInterval) : 0 ≤ R.radius := by
  rcases R.spec with h | ⟨δ, hδ, h⟩
  · simp [radius, h]
  · simp [radius, h, sSup_Ico_zero hδ, hδ.le]

@[simp]
theorem radius_ofReal {r : ℝ} (hr : 0 ≤ r) : (ofReal r).radius = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [radius]
  · simp [radius, coe_ofReal_pos hpos, sSup_Ico_zero hpos]

theorem ofReal_radius (R : HausdorffInterval) : ofReal R.radius = R := by
  refine SetLike.coe_injective ?_
  rcases R.spec with h | ⟨δ, hδ, h⟩
  · rw [show R.radius = 0 by simp [radius, h], coe_ofReal_nonpos le_rfl, h]
  · rw [show R.radius = δ by simp [radius, h, sSup_Ico_zero hδ], coe_ofReal_pos hδ, h]

theorem le_iff_radius_le (R S : HausdorffInterval) : R ≤ S ↔ R.radius ≤ S.radius := by
  change (R : Set ℝ) ⊆ S ↔ R.radius ≤ S.radius
  rcases R.spec with hR | ⟨δR, hδR, hR⟩ <;> rcases S.spec with hS | ⟨δS, hδS, hS⟩
  · simp [radius, hR, hS]
  · simp [radius, hR, hS, sSup_Ico_zero hδS, hδS.le, Set.left_mem_Ico.mpr hδS]
  · simp only [radius, hR, hS, sSup_Ico_zero hδR, csSup_singleton]
    refine ⟨fun hsub ↦ False.elim ?_, fun hle ↦ absurd hle (not_le.mpr hδR)⟩
    have := hsub (show δR / 2 ∈ Set.Ico 0 δR from ⟨by linarith, by linarith⟩)
    simp only [Set.mem_singleton_iff] at this; linarith
  · simp only [radius, hR, hS, sSup_Ico_zero hδR, sSup_Ico_zero hδS]
    exact ⟨fun hsub ↦ by_contra fun hlt ↦ (hsub ⟨hδS.le, not_le.mp hlt⟩).2.ne rfl,
      fun hle x hx ↦ ⟨hx.1, hx.2.trans_le hle⟩⟩

theorem lt_iff_radius_lt (R S : HausdorffInterval) : R < S ↔ R.radius < S.radius := by
  rw [lt_iff_le_and_ne, lt_iff_le_not_ge]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(le_iff_radius_le R S).mp h1, fun h3 ↦ h2 ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(le_iff_radius_le R S).mpr h1, fun heq ↦ h2 (heq ▸ le_rfl)⟩⟩
  rw [← R.ofReal_radius, ← S.ofReal_radius, le_antisymm ((le_iff_radius_le R S).mp h1) h3]

private lemma image2_add_Ico {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.image2 (· + ·) (Set.Ico 0 a) (Set.Ico 0 b) = Set.Ico 0 (a + b) := by
  ext x; simp only [Set.mem_image2, Set.mem_Ico]
  refine ⟨fun ⟨r, hr, s, hs, hrs⟩ ↦ hrs ▸ ⟨add_nonneg hr.1 hs.1, add_lt_add hr.2 hs.2⟩,
    fun ⟨hx0, hx1⟩ ↦ ?_⟩
  have hsum : 0 < a + b := add_pos ha hb
  refine ⟨(a / (a + b)) * x, ⟨mul_nonneg (div_nonneg ha.le hsum.le) hx0,
    (mul_lt_mul_of_pos_left hx1 (div_pos ha hsum)).trans_eq (div_mul_cancel₀ _ hsum.ne')⟩,
    (b / (a + b)) * x, ⟨mul_nonneg (div_nonneg hb.le hsum.le) hx0,
    (mul_lt_mul_of_pos_left hx1 (div_pos hb hsum)).trans_eq (div_mul_cancel₀ _ hsum.ne')⟩,
    by field_simp⟩

/-- Componentwise addition $R +_{\mathrm{cpwise}} S = \{r + s \mid r \in R, s \in S\}$. -/
@[expose] noncomputable def cpwiseAdd (R S : HausdorffInterval) : HausdorffInterval :=
  ⟨Set.image2 (· + ·) (R : Set ℝ) (S : Set ℝ), by
    rcases R.spec with hR | ⟨δR, hδR, hR⟩ <;> rcases S.spec with hS | ⟨δS, hδS, hS⟩
    · left; ext x; simp [hR, hS]
    · right; exact ⟨δS, hδS, by ext x; simp [hR, hS]⟩
    · right; exact ⟨δR, hδR, by ext x; simp [hR, hS]⟩
    · right; exact ⟨δR + δS, add_pos hδR hδS, by simpa only [hR, hS] using image2_add_Ico hδR hδS⟩⟩

@[simp]
theorem coe_cpwiseAdd (R S : HausdorffInterval) :
    (cpwiseAdd R S : Set ℝ) = Set.image2 (· + ·) R S := rfl

@[simp]
theorem radius_cpwiseAdd (R S : HausdorffInterval) :
    (cpwiseAdd R S).radius = R.radius + S.radius := by
  rcases R.spec with hR | ⟨δR, hδR, hR⟩ <;> rcases S.spec with hS | ⟨δS, hδS, hS⟩
  · have h : (cpwiseAdd R S : Set ℝ) = {0} := by ext x; simp [hR, hS]
    simp [radius, h, hR, hS]
  · have h : (cpwiseAdd R S : Set ℝ) = Set.Ico 0 δS := by ext x; simp [hR, hS]
    simp [radius, h, hR, hS, sSup_Ico_zero hδS]
  · have h : (cpwiseAdd R S : Set ℝ) = Set.Ico 0 δR := by ext x; simp [hR, hS]
    simp [radius, h, hR, hS, sSup_Ico_zero hδR]
  · have h : (cpwiseAdd R S : Set ℝ) = Set.Ico 0 (δR + δS) := by
      simpa only [coe_cpwiseAdd, hR, hS] using image2_add_Ico hδR hδS
    simp [radius, h, hR, hS, sSup_Ico_zero hδR, sSup_Ico_zero hδS,
      sSup_Ico_zero (add_pos hδR hδS)]

/-- `HausdorffInterval` forms a genuine partial algebra on $\mathbb{R}_+$ (`Theorem HausDistDec`,
`lines 348–351`). -/
noncomputable instance instPartialAlgebra : PartialAlgebra HausdorffInterval where
  zero := ⟨{0}, Or.inl rfl⟩
  uplus := cpwiseAdd
  zero_le R := by
    change ({0} : Set ℝ) ⊆ R
    rcases R.spec with hR | ⟨δ, hδ, hR⟩
    · simp [hR]
    · simpa [hR] using hδ
  exists_clb {R S} hR hS := by
    rw [lt_iff_radius_lt] at hR hS
    have hz : (⟨{0}, Or.inl rfl⟩ : HausdorffInterval).radius = 0 := by
      change sSup ({0} : Set ℝ) = 0; simp
    rw [hz] at hR hS
    have hmin : 0 < min R.radius S.radius := lt_min hR hS
    refine ⟨ofReal (min R.radius S.radius), ?_, ?_, ?_⟩
    · rw [lt_iff_radius_lt, hz, radius_ofReal hmin.le]; exact hmin
    · rw [le_iff_radius_le, radius_ofReal hmin.le]; exact min_le_left _ _
    · rw [le_iff_radius_le, radius_ofReal hmin.le]; exact min_le_right _ _
  exists_half R := by
    refine ⟨ofReal (R.radius / 2), ?_⟩
    rw [le_iff_radius_le]
    rw [radius_cpwiseAdd, radius_ofReal (div_nonneg R.radius_nonneg (by norm_num))]; linarith
  exists_half_pos {R} hR := by
    rw [lt_iff_radius_lt] at hR
    have hz : (⟨{0}, Or.inl rfl⟩ : HausdorffInterval).radius = 0 := by
      change sSup ({0} : Set ℝ) = 0; simp
    rw [hz] at hR
    refine ⟨ofReal (R.radius / 2), ?_, ?_⟩
    · rw [lt_iff_radius_lt, hz, radius_ofReal (half_pos hR).le]; exact half_pos hR
    · rw [le_iff_radius_le]
      rw [radius_cpwiseAdd, radius_ofReal (half_pos hR).le]; linarith
  uplus_comm R S := SetLike.coe_injective (Set.image2_comm add_comm)
  uplus_le_uplus_left R S T h := Set.image2_subset h Subset.rfl
  uplus_lt_uplus R S R' S' hRS hR'S' := by
    rw [lt_iff_radius_lt] at hRS hR'S' ⊢
    rw [radius_cpwiseAdd, radius_cpwiseAdd]; exact add_lt_add hRS hR'S'

/-- `sSup` (`HausdorffInterval.radius`) is a strictly monotone real-valued postmeasure on
`HausdorffInterval` (`Theorem HausDistDec`). -/
theorem isStrictlyMonotonePostmeasure_radius :
    IsStrictlyMonotonePostmeasure HausdorffInterval.radius := by
  refine ⟨⟨fun R ↦ ?_, fun R S hRS ↦ (lt_iff_radius_lt R S).mp hRS |>.le,
    fun R S ↦ (radius_cpwiseAdd R S).le⟩, fun R S hRS ↦ (lt_iff_radius_lt R S).mp hRS⟩
  change R.radius = 0 ↔ R = ⟨{0}, Or.inl rfl⟩
  refine ⟨fun hr ↦ ?_, fun h ↦ by subst h; change sSup ({0} : Set ℝ) = 0; simp⟩
  rw [← R.ofReal_radius, hr]; exact SetLike.coe_injective (coe_ofReal_nonpos le_rfl)

end HausdorffInterval

/-- Any nonnegative, symmetric, diagonal-vanishing distance `d : H → H → ℝ` belongs to
`InPostmeasureFamily` via `HausdorffInterval.ofReal`. -/
theorem inPostmeasureFamily_of_nonneg_symm_self.{u} {H : Type u} {d : H → H → ℝ}
    (hnn : ∀ A B, 0 ≤ d A B) (hcomm : ∀ A B, d A B = d B A) (hself : ∀ A, d A A = 0) :
    InPostmeasureFamily d :=
  ⟨ULift.{u} HausdorffInterval, instPartialAlgebraULift HausdorffInterval,
    fun A B ↦ ⟨HausdorffInterval.ofReal (d A B)⟩,
    fun R ↦ HausdorffInterval.radius R.down,
    ⟨fun A B ↦ congrArg (ULift.up ∘ HausdorffInterval.ofReal) (hcomm A B),
     fun A ↦ by
       dsimp only
       rw [hself A]
       exact congrArg ULift.up
         (SetLike.coe_injective (HausdorffInterval.coe_ofReal_nonpos le_rfl))⟩,
    ⟨fun R ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.1 R.down |>.trans
        ⟨fun h ↦ congrArg ULift.up h, fun h ↦ congrArg ULift.down h⟩,
     fun R S hRS ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.1 R.down S.down hRS,
     fun R S ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.2 R.down S.down⟩,
    fun A B ↦ (HausdorffInterval.radius_ofReal (hnn A B)).symm⟩

section HausdorffSVMetric

variable {X : Type*} [MetricSpace X]

private lemma hausdorffSVSet_eq_ofReal (A B : BoundedCloseds X) :
    {r : ℝ | 0 ≤ r ∧ (r = 0 ∨
        ¬ ((A : Set X) ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B))} =
      (HausdorffInterval.ofReal (dist A B) : Set ℝ) := by
  ext r; rw [Set.mem_ofPred_eq]
  by_cases h : A = B
  · subst h; rw [dist_self, HausdorffInterval.coe_ofReal_nonpos le_rfl, Set.mem_singleton_iff]
    refine ⟨fun ⟨hr0, h'⟩ ↦ h'.elim id fun h ↦ absurd ?_ h, fun hr ↦ ⟨hr.ge, Or.inl hr⟩⟩
    exact fun x hx ↦ by rcases hx with h | h <;> exact ⟨(infDist_zero_of_mem h).trans_le hr0,
      (infDist_zero_of_mem h).trans_le hr0⟩
  · have hpos : 0 < dist A B := dist_pos.mpr h
    rw [HausdorffInterval.coe_ofReal_pos hpos, Set.mem_Ico]
    refine ⟨fun ⟨hr0, h'⟩ ↦ ?_, fun ⟨hr0, hrlt⟩ ↦ ⟨hr0, ?_⟩⟩
    · rcases h' with rfl | hnot
      · exact ⟨le_rfl, hpos⟩
      · refine ⟨hr0, not_le.mp fun hle ↦ hnot fun x hx ↦ ?_⟩
        have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := BoundedCloseds.hausdorffEDist_ne_top A B
        have hfin' : hausdorffEDist (B : Set X) A ≠ ⊤ := by rwa [hausdorffEDist_comm]
        rw [BoundedCloseds.dist_eq] at hle
        rcases hx with hxA | hxB
        · exact ⟨(infDist_zero_of_mem hxA).trans_le hr0,
            (infDist_le_hausdorffDist_of_mem hxA hfin).trans hle⟩
        · exact ⟨(infDist_le_hausdorffDist_of_mem hxB hfin').trans
            (by rw [hausdorffDist_comm]; exact hle), (infDist_zero_of_mem hxB).trans_le hr0⟩
    · rcases hr0.eq_or_lt with rfl | _
      · exact Or.inl rfl
      · right; intro hsub; apply hrlt.not_ge; rw [BoundedCloseds.dist_eq]
        exact hausdorffDist_le_of_infDist hr0
          (fun a ha ↦ (hsub (Set.subset_union_left ha)).2)
          (fun b hb ↦ (hsub (Set.subset_union_right hb)).1)

/-- The set-valued Hausdorff metric $d^{sv}(A, B) \subset \mathbb{R}_+$ (`Theorem dHausCompThm`,
`lines 368–375`): `{0} ∪ {r > 0 | ¬ (A ∪ B ⊆ A_r ∩ B_r)}`, realized inside `HausdorffInterval`. -/
@[expose] noncomputable def hausdorffSVMetric (A B : BoundedCloseds X) : HausdorffInterval :=
  ⟨{r : ℝ | 0 ≤ r ∧ (r = 0 ∨
      ¬ ((A : Set X) ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B))},
    by rw [hausdorffSVSet_eq_ofReal A B]; exact (HausdorffInterval.ofReal (dist A B)).spec'⟩

@[simp, grind =]
theorem hausdorffSVMetric_eq_ofReal (A B : BoundedCloseds X) :
    hausdorffSVMetric A B = HausdorffInterval.ofReal (dist A B) :=
  SetLike.coe_injective (hausdorffSVSet_eq_ofReal A B)

theorem hausdorffSVMetric_radius (A B : BoundedCloseds X) :
    (hausdorffSVMetric A B).radius = dist A B := by
  rw [hausdorffSVMetric_eq_ofReal, HausdorffInterval.radius_ofReal dist_nonneg]

/-- `hausdorffSVMetric` is a genuine `sv-metric` on `BoundedCloseds X` (`Theorem dHausCompThm`). -/
theorem isSVMetric_hausdorffSVMetric : IsSVMetric (hausdorffSVMetric (X := X)) := by
  refine ⟨fun A B ↦ ?_, fun A B C ↦ ?_, fun A B ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · simp [hausdorffSVMetric_eq_ofReal, dist_comm]
  · simp only [hausdorffSVMetric_eq_ofReal]
    change HausdorffInterval.ofReal (dist A B) ≤
      HausdorffInterval.cpwiseAdd (HausdorffInterval.ofReal (dist A C))
        (HausdorffInterval.ofReal (dist C B))
    rw [HausdorffInterval.le_iff_radius_le, HausdorffInterval.radius_cpwiseAdd,
      HausdorffInterval.radius_ofReal dist_nonneg, HausdorffInterval.radius_ofReal dist_nonneg,
      HausdorffInterval.radius_ofReal dist_nonneg]
    exact dist_triangle A C B
  · have hr := congrArg HausdorffInterval.radius h
    have hz : (PartialAlgebra.zero : HausdorffInterval).radius = 0 := by
      change sSup ({0} : Set ℝ) = 0; simp
    rw [hausdorffSVMetric_radius, hz] at hr
    exact eq_of_dist_eq_zero hr
  · rintro rfl; apply SetLike.coe_injective
    change (hausdorffSVMetric A A : Set ℝ) = {0}
    rw [hausdorffSVMetric_eq_ofReal, dist_self, HausdorffInterval.coe_ofReal_nonpos le_rfl]

/-- Decomposition of the Hausdorff distance (`Theorem dHausCompThm`, `lines 348–376`):
$d_H = \sup \circ d^{sv}$ as a real-valued postmeasure composed with an `sv-metric`. -/
theorem hausdorffDist_eq_sSup_svMetric (A B : BoundedCloseds X) :
    hausdorffDist (A : Set X) B = HausdorffInterval.radius (hausdorffSVMetric A B) := by
  rw [hausdorffSVMetric_radius, BoundedCloseds.dist_eq]

/-- `hausdorffDist` on `BoundedCloseds X` belongs to the postmeasure family
(`Theorem dHausCompThm`, `line 350`). -/
theorem hausdorffDist_inPostmeasureFamily :
    InPostmeasureFamily (fun A B : BoundedCloseds X ↦ hausdorffDist (A : Set X) B) :=
  ⟨ULift HausdorffInterval, inferInstance, fun A B ↦ ⟨hausdorffSVMetric A B⟩,
    fun R ↦ HausdorffInterval.radius R.down,
    ⟨fun A B ↦ congrArg ULift.up (isSVMetric_hausdorffSVMetric.1 A B),
     fun A ↦ congrArg ULift.up (isSVMetric_hausdorffSVMetric.isSVPseudometric.isSVDistance.2 A)⟩,
    ⟨fun R ↦ (HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.1 R.down).trans
        ⟨fun h ↦ congrArg ULift.up h, fun h ↦ congrArg ULift.down h⟩,
     fun R S hRS ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.1 R.down S.down hRS,
     fun R S ↦ HausdorffInterval.isStrictlyMonotonePostmeasure_radius.1.2.2 R.down S.down⟩,
    fun A B ↦ hausdorffDist_eq_sSup_svMetric A B⟩

/-- First set-valued distance expression in `Theorem dHausCompThm` (`line 362`):
its supremum equals `hausdorffDist A B`. -/
theorem sSup_hausdorffPointwiseSet_eq (A B : BoundedCloseds X) :
    sSup ((fun a : X ↦ infDist a B) '' (A : Set X) ∪
      (fun b : X ↦ infDist b A) '' (B : Set X)) = hausdorffDist (A : Set X) B := by
  have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := BoundedCloseds.hausdorffEDist_ne_top A B
  have hfin' : hausdorffEDist (B : Set X) A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hle : ∀ r ∈ (fun a : X ↦ infDist a B) '' (A : Set X) ∪
      (fun b : X ↦ infDist b A) '' (B : Set X), r ≤ hausdorffDist (A : Set X) B := by
    rintro r (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact infDist_le_hausdorffDist_of_mem ha hfin
    · rw [hausdorffDist_comm]; exact infDist_le_hausdorffDist_of_mem hb hfin'
  have hbdd : BddAbove ((fun a : X ↦ infDist a B) '' (A : Set X) ∪
      (fun b : X ↦ infDist b A) '' (B : Set X)) := ⟨hausdorffDist (A : Set X) B, hle⟩
  exact le_antisymm
    (csSup_le ⟨_, Or.inl ⟨A.nonempty.some, A.nonempty.some_mem, rfl⟩⟩ hle)
    (hausdorffDist_le_of_infDist
      (le_trans infDist_nonneg (le_csSup hbdd (Or.inl ⟨A.nonempty.some, A.nonempty.some_mem, rfl⟩)))
      (fun a ha ↦ le_csSup hbdd (Or.inl ⟨a, ha, rfl⟩))
      (fun b hb ↦ le_csSup hbdd (Or.inr ⟨b, hb, rfl⟩)))

end HausdorffSVMetric

end HausdorffDecomposition

/-! ### Multipath-Valued Metric and Length Spaces (`Example PractSvMetEx1`, `Remark PracSvMetRmk`)
-/

section MultipathMetric

/-- The discrete grid $Y_m = \{0/k, 1/k, \dots, k/k\}^n \subset [0, 1]^n$ (`Example PractSvMetEx1`,
`line 360`). Note that `Y_m` has `(k + 1)^n` points rather than `k^n`. -/
@[expose] def gridY (n k : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, ∃ j : Fin (k + 1), y i = (j : ℝ) / k}

/-- Definitional unfolding of `Metric.gridY`. -/
theorem gridY_def (n k : ℕ) :
    gridY n k = {y | ∀ i : Fin n, ∃ j : Fin (k + 1), y i = (j : ℝ) / k} := rfl

theorem gridY_subset_unitCube {n k : ℕ} (hk : 1 ≤ k) :
    gridY n k ⊆ {y : Fin n → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := fun y hy i ↦ by
  obtain ⟨j, hj⟩ := hy i
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact hj ▸ ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le,
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.isLt) hkpos.le⟩

theorem gridY_finite (n k : ℕ) : (gridY n k).Finite := by
  have heq : gridY n k =
      Set.range (fun f : Fin n → Fin (k + 1) ↦ fun i ↦ ((f i : ℕ) : ℝ) / k) := by
    ext y; simp only [gridY, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hy ↦ let ⟨f, hf⟩ := Classical.axiomOfChoice hy; ⟨f, funext fun i ↦ (hf i).symm⟩,
      fun ⟨f, hf⟩ i ↦ ⟨f i, hf ▸ rfl⟩⟩
  exact heq ▸ Set.finite_range _

theorem gridY_nonempty (n k : ℕ) : (gridY n k).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨0, by simp⟩⟩

/-- Discrete grid approximation $f(Y_m)$ inside `Metric.FiniteSubset X ((k + 1) ^ n)`
(`Example PractSvMetEx1`, `line 362`–`364`). -/
@[expose] noncomputable def discreteGridSubset {X : Type*} {n k : ℕ} (f : (Fin n → ℝ) → X) :
    Metric.FiniteSubset X ((k + 1) ^ n) := by
  classical
  refine ⟨Finset.univ.image (fun g : Fin n → Fin (k + 1) ↦ f fun i ↦ (g i : ℝ) / k),
    Finset.image_nonempty.mpr Finset.univ_nonempty, Finset.card_image_le.trans (by simp)⟩

@[simp]
theorem mem_discreteGridSubset_iff {X : Type*} {n k : ℕ} {f : (Fin n → ℝ) → X} {x : X} :
    x ∈ (discreteGridSubset (k := k) f).val ↔ ∃ y ∈ gridY n k, f y = x := by
  classical
  simp only [discreteGridSubset, Finset.mem_image, Finset.mem_univ, true_and, gridY,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨fun i ↦ (g i : ℝ) / k, fun i ↦ ⟨g i, rfl⟩, hg⟩,
    fun ⟨y, hy, hfy⟩ ↦ let ⟨g, hg⟩ := Classical.axiomOfChoice hy
      ⟨g, (congrArg f (funext fun i ↦ (hg i).symm)).trans hfy⟩⟩

section PathLengthAlgebra

variable {X : Type*} [MetricSpace X] {m : ℕ}

/-- Extended path length of a continuous path `γ : Path A B` in `Metric.FiniteSubset X m` using
`curveLength` from `PaperLib.Topology.EMetricSpace.RectifiableCurve`. -/
@[expose] noncomputable def pathLength {A B : Metric.FiniteSubset X m} (γ : Path A B) : ℝ≥0∞ :=
  curveLength (γ : unitInterval → Metric.FiniteSubset X m)

/-- Definitional unfolding of `Metric.pathLength`. -/
theorem pathLength_def {A B : Metric.FiniteSubset X m} (γ : Path A B) :
    pathLength γ = curveLength (γ : unitInterval → Metric.FiniteSubset X m) := rfl

@[simp]
theorem pathLength_refl (A : Metric.FiniteSubset X m) : pathLength (Path.refl A) = 0 := by
  rw [pathLength_def, curveLength_def]; exact Path.eVariationOn_refl A

/-- Additivity of path length under path concatenation (`Remark PracSvMetRmk`, `line 398`),
proved via `TauCeti`'s `Path.eVariationOn_trans`. -/
@[simp]
theorem pathLength_trans {A B C : Metric.FiniteSubset X m} (γ : Path A B) (η : Path B C) :
    pathLength (γ.trans η) = pathLength γ + pathLength η := by
  rw [pathLength_def, curveLength_def, Path.eVariationOn_trans]; rfl

/-- Lower bound: the Hausdorff edistance between endpoints is at most `pathLength γ`. -/
theorem edist_le_pathLength {A B : Metric.FiniteSubset X m} (γ : Path A B) :
    edist A B ≤ pathLength γ := by
  rw [pathLength_def, curveLength_def]
  simpa only [γ.source, γ.target] using
    eVariationOn.edist_le (γ : unitInterval → Metric.FiniteSubset X m)
      (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))

/-- A family of paths between objects in `Metric.FiniteSubset X m`, evaluated by minimum path
length $l_{\min}(\Gamma) := \inf_{\gamma \in \Gamma} \mathrm{length}(\gamma)$
(`Example PractSvMetEx1`, `lines 375–389`). -/
@[expose]
noncomputable def minPathLength (Γ : Set (Σ A B : Metric.FiniteSubset X m, Path A B)) : ℝ≥0∞ :=
  ⨅ γ ∈ Γ, pathLength γ.2.2

/-- Pointwise concatenation of two path families (`Example PractSvMetEx1`, `line 381`). -/
@[expose] def pathConcat (Γ Γ' : Set (Σ A B : Metric.FiniteSubset X m, Path A B)) :
    Set (Σ A B : Metric.FiniteSubset X m, Path A B) :=
  {p | ∃ (A B C : Metric.FiniteSubset X m) (γ : Path A B) (η : Path B C),
    ⟨A, B, γ⟩ ∈ Γ ∧ ⟨B, C, η⟩ ∈ Γ' ∧ p = ⟨A, C, γ.trans η⟩}

/-- Minimum path length turns pointwise concatenation into addition when endpoints match
(`Remark PracSvMetRmk`, `line 398`). -/
theorem minPathLength_pathConcat_eq_add
    {Γ Γ' : Set (Σ A B : Metric.FiniteSubset X m, Path A B)}
    (hmatch : ∀ p ∈ Γ, ∀ q ∈ Γ', p.2.1 = q.1) :
    minPathLength (pathConcat Γ Γ') = minPathLength Γ + minPathLength Γ' := by
  refine le_antisymm ?_ ?_
  · rw [minPathLength, minPathLength, minPathLength, ENNReal.iInf_add]
    refine le_iInf fun ⟨A, B, γ⟩ ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hp ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun ⟨B', C, η⟩ ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hq ↦ ?_
    obtain rfl : B = B' := hmatch ⟨A, B, γ⟩ hp ⟨B', C, η⟩ hq
    exact (iInf₂_le (f := fun r (_ : r ∈ pathConcat Γ Γ') ↦ pathLength r.2.2)
      ⟨A, C, γ.trans η⟩ ⟨A, B, C, γ, η, hp, hq, rfl⟩).trans_eq (pathLength_trans γ η)
  · simp only [minPathLength]
    refine le_iInf₂ fun p ⟨A, B, C, γ, η, hγ, hη, hp⟩ ↦ ?_
    rw [hp, pathLength_trans]
    exact add_le_add (iInf₂_le (f := fun q (_ : q ∈ Γ) ↦ pathLength q.2.2) ⟨A, B, γ⟩ hγ)
      (iInf₂_le (f := fun q (_ : q ∈ Γ') ↦ pathLength q.2.2) ⟨B, C, η⟩ hη)

/-- The extended multipath distance $d_m(f, g) := l_{\min}(\mathrm{Paths}_{A_m, B_m}(FS_m(X)))$
(`Remark PracSvMetRmk`, `line 396`) defined on parameterizations `f, g : (Fin n → ℝ) → X`. -/
@[expose] noncomputable def multipathEDist {n k : ℕ} (f g : (Fin n → ℝ) → X) : ℝ≥0∞ :=
  ⨅ γ : Path (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g), pathLength γ

/-- Definitional unfolding of `Metric.multipathEDist`. -/
theorem multipathEDist_def {n k : ℕ} (f g : (Fin n → ℝ) → X) :
    multipathEDist (k := k) f g =
      ⨅ γ : Path (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g), pathLength γ :=
  rfl

/-- `multipathEDist` is an extended pseudometric on parameterizations `(Fin n → ℝ) → X`
(`Remark PracSvMetRmk`). -/
theorem isEPseudometricFun_multipathEDist (n k : ℕ) :
    IsEPseudometricFun (fun f g : (Fin n → ℝ) → X ↦ multipathEDist (k := k) f g) := by
  refine ⟨fun f g ↦ le_antisymm ?_ ?_, fun f g h ↦ ?_,
    fun f ↦ le_antisymm ((iInf_le _ (Path.refl _)).trans_eq (pathLength_refl _)) zero_le⟩
  · exact le_iInf fun γ ↦ (iInf_le _ γ.symm).trans_eq (by simp [pathLength_def, curveLength_def])
  · exact le_iInf fun γ ↦ (iInf_le _ γ.symm).trans_eq (by simp [pathLength_def, curveLength_def])
  · dsimp only
    rw [multipathEDist_def f h, ENNReal.iInf_add, multipathEDist_def h g]
    refine le_iInf fun γ ↦ ?_
    rw [ENNReal.add_iInf]
    exact le_iInf fun η ↦ (iInf_le _ (γ.trans η)).trans_eq (pathLength_trans γ η)

/-- Hausdorff distance lower bound: $d_H(A_m, B_m) \le d_m(f, g)$ (`Remark PracSvMetRmk`). -/
theorem edist_discreteGridSubset_le_multipathEDist {n k : ℕ} (f g : (Fin n → ℝ) → X) :
    edist (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g) ≤
      multipathEDist (k := k) f g :=
  le_iInf fun γ ↦ edist_le_pathLength γ

/-- Exact coincidence $d_m(f, g) = d_H(A_m, B_m)$ whenever `Metric.FiniteSubset X ((k + 1) ^ n)`
is a length space (`Remark PracSvMetRmk`, `line 400`). -/
theorem multipathEDist_eq_edist_of_isLengthSpace {n k : ℕ}
    [TauCeti.IsLengthSpace (Metric.FiniteSubset X ((k + 1) ^ n))] (f g : (Fin n → ℝ) → X) :
    multipathEDist (k := k) f g =
      edist (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g) := by
  refine le_antisymm ?_ (edist_discreteGridSubset_le_multipathEDist f g)
  rw [TauCeti.IsLengthSpace.edist_eq_iInf]
  refine le_iInf₂ fun η hη ↦ ?_
  let γ : Path (discreteGridSubset (k := k) f) (discreteGridSubset (k := k) g) :=
    { toFun := (Set.Icc (0 : ℝ) 1).domRestrict η, continuous_toFun := hη.continuousOn.domRestrict,
      source' := hη.source, target' := hη.target }
  have hlen : pathLength γ = eVariationOn η (Set.Icc 0 1) := by
    rw [pathLength_def, curveLength_def, ← Path.eVariationOn_extend]
    exact eVariationOn.eq_of_eqOn fun t ht ↦ γ.extend_apply ht
  exact (iInf_le _ γ).trans_eq hlen

end PathLengthAlgebra

end MultipathMetric

end Papers.arxiv_2503_10815

end
