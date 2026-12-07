module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2505_21484.RandomSets
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Obstruction to Countably Additive Random-Walk Constructions

Formalization of Appendix A (`\label{sec:explicit}`, lines 713--755) of Tom Hutchcroft, Nicolas
Monod, and Omer Tamuz, *A fixed-point theorem for face maps, or deletion-tolerant random finite
sets*, `arXiv:2505.21484v2` (`arXiv:2505.21484`; compiled source
`sums.tex`).

Starting from a countably additive probability measure `ν` on `ℕ+`, we construct the recursive
random-walk distributions `randomWalkMeasure ν n` on `IncrSeq (n + 1)` (`sums.tex`, line 717),
prove their increment-cylinder product formula and exact agreement with the joint law of partial
sums of independent `ν`-distributed steps (`sums.tex`, line 752), establish Scheffé's identity
identifying event-supremum total variation distance `measureTVDist` with half the `ℓ¹`-distance
(`sums.tex`, lines 285 and 736), and prove Proposition A.1 (`\label{prop:no_random_walk}`,
`sums.tex`, lines 719--748) showing that `(randomWalkMeasure ν (n + 1)).map (alphaSeq 0)` has
total variation distance strictly greater than `1 / 4` from `randomWalkMeasure ν n`. We also
formalize the uniform positive lower bound for non-diffuse discrete means (`sums.tex`, line 750),
the unconditional deletion obstruction (`> 1 / 6` across `alphaSeq 0` and `alphaSeq 1`) for
partial products of independent, not necessarily identically distributed steps under strictly
monotone binary operations (`sums.tex`, line 754) together with the sharper `> 1 / 4`
single-deletion bound when `μ 0 = μ 1`, single-deletion sharpness (`= 1 / 5 ≤ 1 / 4`) when
`μ 0 ≠ μ 1`, and concrete non-Dirac and non-identically-distributed witnesses. All results in
this module are proved under standard Lean axioms.

## Main declarations and source correspondence

- Event-supremum total variation & Scheffé's identity (`sums.tex`, lines 285, 736):
  `measureTVDist`, `abs_measureReal_sub_le_measureTVDist`, `measureTVDist_eq_half_tvDist`,
  `measureTVDist_eq_half_tsum`.
- Countably additive random-walk measures & partial sums (`sums.tex`, lines 717, 752):
  `randomWalkMeasure`, `randomWalkMeasure_incrCylinder`, `pnatPartialSum`,
  `map_pnatPartialSum_pi_eq_randomWalkMeasure`.
- Proposition A.1 (`\label{prop:no_random_walk}`, `sums.tex`, lines 719--748):
  `medianThreshold`, `one_fourth_lt_measureTVDist_randomWalkMeasure`,
  `no_random_walk_obstruction`, `one_fourth_lt_measureTVDist_iid_partialSum`.
- Non-diffuse discrete mean lower bound (`sums.tex`, line 750):
  `setMeasure_diff_gt_quarter_of_singleton_pos`, `exists_pos_lower_bound_of_not_isDiffuse`,
  `isDiffuse_of_map_alphaSeq_zero_arensWalkMean_eq`.
- Strictly monotone partial-product obstruction (`sums.tex`, line 754):
  `partialOpSeq`, `partialOpMeasure`, `add_le_of_strictMono_op`, `strictMono_op_right`,
  `op_le_op_iff_right`, `one_sixth_lt_max_measureTVDist_partialOpMeasure`,
  `exists_one_sixth_lt_measureTVDist_partialOpMeasure`, `no_partialOp_obstruction`,
  `one_fourth_lt_measureTVDist_partialOpMeasure`,
  `one_fourth_lt_measureTVDist_iid_partialOpMeasure`.
- Concrete witnesses & single-deletion sharpness:
  `twoPointStepMeasure`, `mulSuccOp`, `twoPointStepMeasure_obstruction_witness`,
  `unifFiveStepMeasure`, `fiveDriftStepMeasures`, `fiveDriftStepMeasures_zero_ne_one`,
  `measureTVDist_alphaSeq_zero_fiveDriftStepMeasures`,
  `measureTVDist_alphaSeq_zero_fiveDriftStepMeasures_le_one_fourth`,
  `twoPointDriftStepMeasures`, `nonIID_partialOp_obstruction_witness`.

## Formalization Notes

- `arXiv:2505.21484v2` (`sums.tex`, line 754): The text remarks that "the same proof implies"
  that partial products `x_1 * ⋯ * x_i` of independent (not necessarily identically distributed)
  `ℕ+`-valued random variables cannot be almost invariant to deletions. The stated conclusion
  holds unconditionally with universal lower bound `1 / 6` across the first two deletions
  `alphaSeq 0`, `alphaSeq 1` (`one_sixth_lt_max_measureTVDist_partialOpMeasure`). However,
  Proposition A.1's single-deletion `alphaSeq 0` test alone yields `> 1 / 4` only when
  `μ 0 = μ 1` (`one_fourth_lt_measureTVDist_partialOpMeasure`): for `μ 0 = Uniform{1, …, 5}` and
  `μ (i + 1) = δ_1` under `(· + ·)`, deleting the smallest entry has total variation distance
  exactly `1 / 5 ≤ 1 / 4` (`measureTVDist_alphaSeq_zero_fiveDriftStepMeasures`), and `1 / N` for
  `Uniform{1, …, N}`.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Finset Function MeasureTheory Topology
open scoped lp ENNReal NNReal

/-! ## Event-Supremum Total Variation Distance and Scheffé's Identity -/

/-- Event-supremum total variation distance `sup_E |P(E) - Q(E)|` over measurable sets `E`. -/
noncomputable def measureTVDist {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  sSup ((fun E : Set α ↦ |P.real E - Q.real E|) '' {E : Set α | MeasurableSet E})
/-- Definitional equation for `measureTVDist`. -/
theorem measureTVDist_def {α : Type*} [MeasurableSpace α] (P Q : Measure α) : measureTVDist P Q =
    sSup ((fun E : Set α ↦ |P.real E - Q.real E|) '' {E : Set α | MeasurableSet E}) := by rfl
/-- Nonemptiness of the image set defining `measureTVDist`, witnessed by `∅`. -/
theorem nonempty_measurableSet_image_abs_measureReal_sub {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) :
    ((fun E : Set α ↦ |P.real E - Q.real E|) '' {E : Set α | MeasurableSet E}).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩
/-- Boundedness above of the image set defining `measureTVDist` for finite measures. -/
theorem bddAbove_measurableSet_image_abs_measureReal_sub {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    BddAbove ((fun E : Set α ↦ |P.real E - Q.real E|) '' {E : Set α | MeasurableSet E}) :=
  ⟨MeasureTheory.tvDist P Q, fun _ ⟨_, hE, heq⟩ ↦
    heq ▸ MeasureTheory.abs_measureReal_sub_le_tvDist hE⟩
/-- The event-supremum total variation distance from any measure to itself is zero. -/
@[simp, grind =] theorem measureTVDist_self {α : Type*} [MeasurableSpace α] (P : Measure α) :
    measureTVDist P P = 0 := by
  have himg : ((fun E : Set α ↦ |P.real E - P.real E|) '' {E : Set α | MeasurableSet E}) = {0} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hx ↦ ⟨∅, MeasurableSet.empty, hx.symm⟩⟩
  rw [measureTVDist_def, himg, csSup_singleton]
/-- Symmetry of `measureTVDist`. -/
theorem measureTVDist_comm {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    measureTVDist P Q = measureTVDist Q P := by
  rw [measureTVDist_def, measureTVDist_def]; congr 1; ext x; simp [abs_sub_comm]
/-- Eventwise upper bound `|P.real E - Q.real E| ≤ measureTVDist P Q` for finite measures. -/
theorem abs_measureReal_sub_le_measureTVDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] {E : Set α} (hE : MeasurableSet E) :
    |P.real E - Q.real E| ≤ measureTVDist P Q :=
  le_csSup (bddAbove_measurableSet_image_abs_measureReal_sub P Q) ⟨E, hE, rfl⟩
/-- Nonnegativity of `measureTVDist` for finite measures. -/
theorem measureTVDist_nonneg {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] : 0 ≤ measureTVDist P Q := by
  simpa using abs_measureReal_sub_le_measureTVDist P Q MeasurableSet.empty
/-- Upper-bound characterization of `measureTVDist` for finite measures. -/
theorem measureTVDist_le_iff {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] {c : ℝ} :
    measureTVDist P Q ≤ c ↔ ∀ E : Set α, MeasurableSet E → |P.real E - Q.real E| ≤ c := by
  rw [measureTVDist_def, csSup_le_iff (bddAbove_measurableSet_image_abs_measureReal_sub P Q)
    (nonempty_measurableSet_image_abs_measureReal_sub P Q)]
  exact ⟨fun h E hE ↦ h _ ⟨E, hE, rfl⟩, fun h _ ⟨E, hE, heq⟩ ↦ heq ▸ h E hE⟩
/-- For probability measures `P` and `Q`, the event-supremum distance `measureTVDist P Q` equals
half of Mathlib's signed-measure total variation `MeasureTheory.tvDist P Q`. -/
theorem measureTVDist_eq_half_tvDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    measureTVDist P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P Q := by
  apply le_antisymm
  · rw [measureTVDist_le_iff P Q]; intro E hE
    have hsumP : P.real E + P.real Eᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := P) hE
    have hsumQ : Q.real E + Q.real Eᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := Q) hE
    have hcompl : |P.real Eᶜ - Q.real Eᶜ| = |P.real E - Q.real E| := by
      rw [show P.real Eᶜ - Q.real Eᶜ = -(P.real E - Q.real E) by linarith, abs_neg]
    have h1 : |P.real E - Q.real E| ≤ MeasureTheory.tvDist (P.restrict E) (Q.restrict E) := by
      simpa [measureReal_restrict_apply_univ] using MeasureTheory.abs_measureReal_sub_le_tvDist
        (μ := P.restrict E) (ν := Q.restrict E) MeasurableSet.univ
    have h2 : |P.real Eᶜ - Q.real Eᶜ| ≤ MeasureTheory.tvDist (P.restrict Eᶜ) (Q.restrict Eᶜ) := by
      simpa [measureReal_restrict_apply_univ] using MeasureTheory.abs_measureReal_sub_le_tvDist
        (μ := P.restrict Eᶜ) (ν := Q.restrict Eᶜ) MeasurableSet.univ
    linarith [MeasureTheory.tvDist_restrict_add_compl (μ := P) (ν := Q) hE]
  · obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition P Q
    have hsumP : P.real s + P.real sᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := P) hs.measurableSet
    have hsumQ : Q.real s + Q.real sᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := Q) hs.measurableSet
    have hle : Q.real s - P.real s ≤ |P.real s - Q.real s| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [hs.tvDist_eq, abs_measureReal_sub_le_measureTVDist P Q hs.measurableSet]
/-- For probability measures `P` and `Q`, `measureTVDist P Q ≤ 1`. -/
theorem measureTVDist_le_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    measureTVDist P Q ≤ 1 := by
  have h : MeasureTheory.tvDist P Q ≤ 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using MeasureTheory.tvDist_le_add (μ := P) (ν := Q)
  rw [measureTVDist_eq_half_tvDist]; linarith
/-- Triangle inequality for `measureTVDist` on probability measures. -/
theorem measureTVDist_triangle {α : Type*} [MeasurableSpace α] (P Q R : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    measureTVDist P R ≤ measureTVDist P Q + measureTVDist Q R := by
  simp only [measureTVDist_eq_half_tvDist]; linarith [MeasureTheory.tvDist_triangle P Q R]
/-- Scheffé's identity on countable measurable spaces with measurable singletons: the
event-supremum total variation distance equals half the `ℓ¹`-distance between point masses. -/
theorem measureTVDist_eq_half_tsum {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    measureTVDist P Q = (1 / 2 : ℝ) * ∑' x : α, |P.real {x} - Q.real {x}| := by
  rw [measureTVDist_eq_half_tvDist, MeasureTheory.tvDist_eq_tsum_abs_singleton]

/-! ## Countably Additive Random-Walk Measures and Partial Sums -/

/-- Measurable-space structure on `ℕ+` induced as a subtype of `ℕ`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := Subtype.instMeasurableSpace
/-- Measurable singletons on `ℕ+` inherited from `ℕ`. -/
scoped instance instMeasurableSingletonClassPNat : MeasurableSingletonClass ℕ+ :=
  Subtype.instMeasurableSingletonClass

private theorem measurableSet_of_countable_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (S : Set α) : MeasurableSet S := S.to_countable.measurableSet
private theorem measurable_of_countable_domain {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ measurableSet_of_countable_singleton _

/-- Recursive countably additive random-walk distributions on `IncrSeq (n + 1)` generated by a
step measure `ν` on `ℕ+`. -/
noncomputable def randomWalkMeasure (ν : Measure ℕ+) : (n : ℕ) → Measure (IncrSeq (n + 1))
  | 0 => ν.map incrSeqOneEquiv.symm
  | n + 1 => ((randomWalkMeasure ν n).prod ν).map (fun p ↦ incrAppendStep p.2 p.1)
/-- Base-case equation for `randomWalkMeasure ν 0`. -/
@[simp, grind =] theorem randomWalkMeasure_zero (ν : Measure ℕ+) :
    randomWalkMeasure ν 0 = ν.map incrSeqOneEquiv.symm := by rfl
/-- Recursive step equation for `randomWalkMeasure ν (n + 1)`. -/
@[simp, grind =] theorem randomWalkMeasure_succ (ν : Measure ℕ+) (n : ℕ) : randomWalkMeasure ν
    (n + 1) = ((randomWalkMeasure ν n).prod ν).map (fun p ↦ incrAppendStep p.2 p.1) := by rfl
/-- `randomWalkMeasure ν n` is finite whenever `ν` is finite. -/
instance instIsFiniteMeasureRandomWalkMeasure (ν : Measure ℕ+) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (randomWalkMeasure ν n) := by
  induction n <;> simp only [randomWalkMeasure_zero, randomWalkMeasure_succ] <;> infer_instance
/-- `randomWalkMeasure ν n` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureRandomWalkMeasure (ν : Measure ℕ+) [IsProbabilityMeasure ν]
    (n : ℕ) : IsProbabilityMeasure (randomWalkMeasure ν n) := by
  induction n with
  | zero => exact ⟨by rw [randomWalkMeasure_zero,
      Measure.map_apply (measurable_of_countable_domain _) MeasurableSet.univ]; simp⟩
  | succ n _ => exact ⟨by rw [randomWalkMeasure_succ,
      Measure.map_apply (measurable_of_countable_domain _) MeasurableSet.univ]; simp⟩
/-- Product formula for `randomWalkMeasure ν n` on increment cylinders `incrCylinder A`. -/
theorem randomWalkMeasure_incrCylinder (ν : Measure ℕ+) (n : ℕ) (A : Fin (n + 1) → Set ℕ+) :
    randomWalkMeasure ν n (incrCylinder A) = ∏ j : Fin (n + 1), ν (A j) := by
  induction n with
  | zero =>
    rw [randomWalkMeasure_zero, Measure.map_apply (measurable_of_countable_domain _)
      (measurableSet_of_countable_singleton _), Fin.prod_univ_one]
    congr 1; ext x; simp only [Set.mem_preimage]; rw [mem_incrCylinder_iff, Fin.forall_fin_one]
    simp
  | succ n ih =>
    rw [randomWalkMeasure_succ, Measure.map_apply (measurable_of_countable_domain _)
      (measurableSet_of_countable_singleton _),
      show (fun p : IncrSeq (n + 1) × ℕ+ ↦ incrAppendStep p.2 p.1) ⁻¹' incrCylinder A =
        incrCylinder (A ∘ Fin.castSucc) ×ˢ A (Fin.last (n + 1)) by ext ⟨y, x⟩; simp,
      Measure.prod_prod, ih (A ∘ Fin.castSucc)]
    exact (Fin.prod_univ_castSucc fun j ↦ ν (A j)).symm
/-- Real-valued product formula for `randomWalkMeasure ν n` on increment cylinders. -/
theorem measureReal_randomWalkMeasure_incrCylinder (ν : Measure ℕ+) (n : ℕ)
    (A : Fin (n + 1) → Set ℕ+) :
    (randomWalkMeasure ν n).real (incrCylinder A) = ∏ j : Fin (n + 1), ν.real (A j) := by
  simp only [Measure.real, randomWalkMeasure_incrCylinder]; exact ENNReal.toReal_prod _ _
/-- Partial-sum trajectory map sending step increments `x : Fin (n + 1) → ℕ+` to the strictly
increasing sequence of partial sums `y_i = x_0 + ⋯ + x_i`. -/
def pnatPartialSum : {n : ℕ} → (Fin (n + 1) → ℕ+) → IncrSeq (n + 1)
  | 0, x => incrSeqOneEquiv.symm (x 0)
  | _ + 1, x => incrAppendStep (x (Fin.last _)) (pnatPartialSum (x ∘ Fin.castSucc))
/-- Base-case equation for `pnatPartialSum` on length `1`. -/
@[simp, grind =] theorem pnatPartialSum_zero (x : Fin 1 → ℕ+) :
    pnatPartialSum x = incrSeqOneEquiv.symm (x 0) := by rfl
/-- Recursive step equation for `pnatPartialSum`. -/
@[simp, grind =] theorem pnatPartialSum_succ {n : ℕ} (x : Fin (n + 2) → ℕ+) : pnatPartialSum x =
    incrAppendStep (x (Fin.last (n + 1))) (pnatPartialSum (x ∘ Fin.castSucc)) := by rfl
/-- Taking successive differences of `pnatPartialSum x` recovers `x`. -/
@[simp, grind =] theorem incrDiff_pnatPartialSum {n : ℕ} (x : Fin (n + 1) → ℕ+) :
    incrDiff (pnatPartialSum x) = x := by
  induction n with
  | zero => funext j; fin_cases j; simp
  | succ n ih => funext j; refine Fin.lastCases (by simp) (fun m ↦ by simp [ih]) j
/-- Injectivity of the increment-difference map `incrDiff`. -/
theorem incrDiff_injective (n : ℕ) : Function.Injective (incrDiff (k := n)) := by
  intro y z h; ext i; refine Fin.induction (by simpa using congrFun h 0) (fun m hm ↦ ?_) i
  rw [← add_incrDiff_succ y m, ← add_incrDiff_succ z m, hm, congrFun h m.succ]
/-- Taking partial sums of `incrDiff y` recovers `y`. -/
@[simp, grind =] theorem pnatPartialSum_incrDiff {n : ℕ} (y : IncrSeq (n + 1)) :
    pnatPartialSum (incrDiff y) = y :=
  incrDiff_injective n (incrDiff_pnatPartialSum (incrDiff y))
/-- Coordinatewise formula `((pnatPartialSum x).1 i : ℕ) = ∑ j ≤ i, (x j : ℕ)`. -/
@[simp, grind =] theorem coe_pnatPartialSum_apply {n : ℕ} (x : Fin (n + 1) → ℕ+)
    (i : Fin (n + 1)) : ((pnatPartialSum x).1 i : ℕ) = ∑ j ∈ Finset.Iic i, (x j : ℕ) := by
  induction n with
  | zero =>
    rw [show i = 0 from Fin.ext (by omega), show (Finset.Iic (0 : Fin 1)) = {0} from rfl]; simp
  | succ n ih =>
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · have hih := ih (x ∘ Fin.castSucc) (Fin.last n)
      rw [show Finset.Iic (Fin.last n) = Finset.univ by ext j; simp [Fin.le_last]] at hih
      rw [pnatPartialSum_succ, incrAppendStep_last, PNat.add_coe, hih,
        show Finset.Iic (Fin.last (n + 1)) = Finset.univ by ext j; simp [Fin.le_last]]
      exact (Fin.sum_univ_castSucc (fun j ↦ (x j : ℕ))).symm
    · rw [pnatPartialSum_succ, incrAppendStep_castSucc, ih (x ∘ Fin.castSucc) m]
      have hmap : Finset.Iic m.castSucc =
          (Finset.Iic m).map ⟨Fin.castSucc, Fin.castSucc_injective (n + 1)⟩ := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_map, Function.Embedding.coeFn_mk]
        refine ⟨fun hj ↦ ?_, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ Fin.castSucc_le_castSucc_iff.2 hk⟩
        obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (hj.trans_lt (Fin.castSucc_lt_last m)).ne
        exact ⟨k, Fin.castSucc_le_castSucc_iff.1 hj, rfl⟩
      rw [hmap, Finset.sum_map]; rfl
/-- `randomWalkMeasure ν n` coincides with the law of the partial sums `pnatPartialSum` under the
product measure `Measure.pi (fun _ ↦ ν)` of `n + 1` independent `ν`-distributed steps. -/
theorem map_pnatPartialSum_pi_eq_randomWalkMeasure (ν : Measure ℕ+) [IsProbabilityMeasure ν]
    (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ ν)).map pnatPartialSum = randomWalkMeasure ν n := by
  rw [MeasureTheory.ext_iff_measureReal_singleton]; intro y
  have hpre : pnatPartialSum ⁻¹' ({y} : Set (IncrSeq (n + 1))) =
      Set.univ.pi (fun j : Fin (n + 1) ↦ ({incrDiff y j} : Set ℕ+)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      true_implies]
    exact ⟨fun h j ↦ by rw [← h, incrDiff_pnatPartialSum],
      fun h ↦ by rw [funext h, pnatPartialSum_incrDiff]⟩
  have hcyl : ({y} : Set (IncrSeq (n + 1))) = incrCylinder (fun j ↦ {incrDiff y j}) := by
    ext z; rw [Set.mem_singleton_iff, mem_incrCylinder_iff]
    exact ⟨fun h j ↦ by rw [h]; rfl, fun h ↦ incrDiff_injective n (funext h)⟩
  simp only [Measure.real, Measure.map_apply (measurable_of_countable_domain _)
    (measurableSet_of_countable_singleton _), hpre, Measure.pi_pi]
  rw [hcyl, randomWalkMeasure_incrCylinder]

/-! ## Total-Variation Obstruction for Countably Additive Random Walks -/

private theorem setOf_coe_pnat_le_zero : {x : ℕ+ | (x : ℕ) ≤ 0} = ∅ :=
  Set.eq_empty_of_forall_notMem fun (x : ℕ+) hx ↦ Nat.not_le_of_gt x.pos hx

/-- Every probability measure `ν` on `ℕ+` assigns mass strictly greater than `1 / 2` to some
initial interval `Set.Iic y = {1, …, y}`. -/
theorem exists_one_half_lt_measureReal_Iic (ν : Measure ℕ+) [IsProbabilityMeasure ν] :
    ∃ y : ℕ+, (1 / 2 : ℝ) < ν.real (Set.Iic y) := by
  let S : ℕ → Set ℕ+ := fun m ↦ {x : ℕ+ | (x : ℕ) ≤ m}
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop
    (fun a b hab _ hx ↦ le_trans hx hab : Monotone S) (μ := ν)
  have huniv : (⋃ n, S n) = Set.univ :=
    Set.eq_univ_of_forall fun x : ℕ+ ↦ Set.mem_iUnion.2 ⟨(x : ℕ), show (x : ℕ) ≤ x from le_rfl⟩
  rw [huniv, measure_univ] at htend
  obtain ⟨m, hm⟩ := ((tendsto_order.1 htend).1 _
    (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) < (1 : ℝ≥0∞))).exists
  have hm_real : (1 / 2 : ℝ) < ν.real (S m) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top ν _)).1 hm
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, show S 0 = {x : ℕ+ | (x : ℕ) ≤ 0} from rfl,
      setOf_coe_pnat_le_zero, measureReal_empty] at hm_real; linarith
  exact ⟨⟨m, hm_pos⟩, hm_real⟩

private theorem exists_nat_one_half_lt_measureReal (ν : Measure ℕ+) [IsProbabilityMeasure ν] :
    ∃ m : ℕ, (1 / 2 : ℝ) < ν.real {x : ℕ+ | (x : ℕ) ≤ m} := by
  obtain ⟨y, hy⟩ := exists_one_half_lt_measureReal_Iic ν; exact ⟨(y : ℕ), hy⟩

/-- Median threshold `M = min {y ∈ ℕ+ : ν {1, …, y} > 1 / 2}` of a probability measure `ν` on
`ℕ+`. -/
noncomputable def medianThreshold (ν : Measure ℕ+) [IsProbabilityMeasure ν] : ℕ+ := by
  classical
  refine ⟨Nat.find (exists_nat_one_half_lt_measureReal ν), ?_⟩
  by_contra hnot
  have hspec := Nat.find_spec (exists_nat_one_half_lt_measureReal ν)
  rw [Nat.eq_zero_of_not_pos hnot, setOf_coe_pnat_le_zero, measureReal_empty] at hspec; linarith
/-- `ν` assigns mass strictly greater than `1 / 2` to `Set.Iic (medianThreshold ν)`. -/
theorem one_half_lt_measureReal_Iic_medianThreshold (ν : Measure ℕ+) [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) < ν.real (Set.Iic (medianThreshold ν)) := by
  classical exact Nat.find_spec (exists_nat_one_half_lt_measureReal ν)
/-- `ν` assigns mass at most `1 / 2` to `{x : ℕ+ | (x : ℕ) ≤ (medianThreshold ν : ℕ) - 1}`. -/
theorem measureReal_lt_medianThreshold_le_one_half (ν : Measure ℕ+) [IsProbabilityMeasure ν] :
    ν.real {x : ℕ+ | (x : ℕ) ≤ (medianThreshold ν : ℕ) - 1} ≤ 1 / 2 := by
  classical exact not_lt.1 (Nat.find_min (exists_nat_one_half_lt_measureReal ν)
    (Nat.sub_one_lt_of_le (medianThreshold ν).pos le_rfl))
/-- Minimality of `medianThreshold ν`: if `1 / 2 < ν.real (Set.Iic y)`, then
`medianThreshold ν ≤ y`. -/
theorem medianThreshold_le_of_one_half_lt (ν : Measure ℕ+) [IsProbabilityMeasure ν] {y : ℕ+}
    (hy : (1 / 2 : ℝ) < ν.real (Set.Iic y)) : medianThreshold ν ≤ y := by
  classical exact Nat.find_min' (exists_nat_one_half_lt_measureReal ν) hy
/-- Total-variation obstruction for countably additive random walks: for every probability measure
`ν` on `ℕ+` and every `n : ℕ`, deleting the smallest element from `randomWalkMeasure ν (n + 1)`
has event-supremum total variation distance strictly greater than `1 / 4` from
`randomWalkMeasure ν n`. -/
theorem one_fourth_lt_measureTVDist_randomWalkMeasure (ν : Measure ℕ+) [IsProbabilityMeasure ν]
    (n : ℕ) : (1 / 4 : ℝ) <
      measureTVDist ((randomWalkMeasure ν (n + 1)).map (alphaSeq 0)) (randomWalkMeasure ν n) := by
  let M : ℕ+ := medianThreshold ν
  let A : Set (IncrSeq (n + 1)) := {y | y.1 0 ≤ M}
  let B : Set (IncrSeq (n + 2)) := {y | y.1 1 ≤ M}
  let Iprev : Set ℕ+ := {x : ℕ+ | (x : ℕ) ≤ (M : ℕ) - 1}
  let B₁ : Set (IncrSeq (n + 2)) := {y | (y.1 0 : ℕ) ≤ (M : ℕ) - 1}
  let B₂ : Set (IncrSeq (n + 2)) := {y | (y.1 1 : ℕ) - (y.1 0 : ℕ) ≤ (M : ℕ) - 1}
  have hBA : alphaSeq 0 ⁻¹' A = B := by
    ext y; simp only [Set.mem_preimage, A, B, Set.mem_ofPred_eq, alphaSeq_apply,
      Fin.succAbove_zero, Fin.succ_zero_eq_one]
  have hA_gt : (1 / 2 : ℝ) < (randomWalkMeasure ν n).real A := by
    rw [show A = incrCylinder (Fin.cases (Set.Iic M) (fun _ ↦ Set.univ)) by
      ext y; rw [mem_incrCylinder_iff, Fin.forall_fin_succ]; simp [A, Set.mem_Iic],
      measureReal_randomWalkMeasure_incrCylinder, Fin.prod_univ_succ]
    simpa using one_half_lt_measureReal_Iic_medianThreshold ν
  have hBsub : B ⊆ B₁ ∩ B₂ := fun y hy ↦ by
    have h01 : (y.1 0 : ℕ) < (y.1 1 : ℕ) := y.2 Fin.zero_lt_one
    have hyM : (y.1 1 : ℕ) ≤ (M : ℕ) := hy; have hy0pos := (y.1 0).pos
    exact ⟨by change (y.1 0 : ℕ) ≤ (M : ℕ) - 1; omega,
      by change (y.1 1 : ℕ) - (y.1 0 : ℕ) ≤ (M : ℕ) - 1; omega⟩
  have hB12cyl : B₁ ∩ B₂ =
      incrCylinder (Fin.cases Iprev (Fin.cases Iprev (fun _ ↦ Set.univ))) := by
    ext y; rw [Set.mem_inter_iff, mem_incrCylinder_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.cases_zero, Fin.cases_succ, Fin.cases_zero]
    simp only [Fin.cases_succ, Set.mem_univ, implies_true, and_true, incrDiff_zero, Iprev, B₁, B₂,
      Set.mem_ofPred_eq]; rw [coe_incrDiff_succ, Fin.succ_zero_eq_one, Fin.castSucc_zero]
  have hB_le : (randomWalkMeasure ν (n + 1)).real B ≤ 1 / 4 := by
    have hI0 : 0 ≤ ν.real Iprev := measureReal_nonneg
    have hIle : ν.real Iprev ≤ 1 / 2 := measureReal_lt_medianThreshold_le_one_half ν
    calc (randomWalkMeasure ν (n + 1)).real B
        ≤ (randomWalkMeasure ν (n + 1)).real (B₁ ∩ B₂) := measureReal_mono hBsub
      _ = (ν.real Iprev) ^ 2 := by
          rw [hB12cyl, measureReal_randomWalkMeasure_incrCylinder, Fin.prod_univ_succ,
            Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]; simp [sq]
      _ ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      _ = 1 / 4 := by norm_num
  have hpushA : ((randomWalkMeasure ν (n + 1)).map (alphaSeq 0)).real A =
      (randomWalkMeasure ν (n + 1)).real B := by
    simp only [Measure.real, Measure.map_apply (measurable_of_countable_domain _)
      (measurableSet_of_countable_singleton _), hBA]
  have hdiff : (1 / 4 : ℝ) <
      |((randomWalkMeasure ν (n + 1)).map (alphaSeq 0)).real A -
        (randomWalkMeasure ν n).real A| := by
    rw [hpushA, abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  exact hdiff.trans_le (abs_measureReal_sub_le_measureTVDist _ _
    (measurableSet_of_countable_singleton A))
/-- If `(randomWalkMeasure ν (n + 1)).map (alphaSeq 0)` is within `ε` of `randomWalkMeasure ν n`
in total variation distance for some `n ≥ 1` (corresponding to `k = n + 1 ≥ 2`), then
`1 / 4 < ε`. -/
theorem no_random_walk_obstruction (ν : Measure ℕ+) [IsProbabilityMeasure ν] {ε : ℝ}
    (hε : ∃ n : ℕ, 1 ≤ n ∧ measureTVDist ((randomWalkMeasure ν (n + 1)).map (alphaSeq 0))
      (randomWalkMeasure ν n) ≤ ε) : (1 / 4 : ℝ) < ε := by
  obtain ⟨n, -, hnε⟩ := hε; exact (one_fourth_lt_measureTVDist_randomWalkMeasure ν n).trans_le hnε
/-- Pointwise version of `no_random_walk_obstruction` at any step `n : ℕ`. -/
theorem no_random_walk_obstruction_of_le (ν : Measure ℕ+) [IsProbabilityMeasure ν] {n : ℕ} {ε : ℝ}
    (hε : measureTVDist ((randomWalkMeasure ν (n + 1)).map (alphaSeq 0))
      (randomWalkMeasure ν n) ≤ ε) : (1 / 4 : ℝ) < ε :=
  (one_fourth_lt_measureTVDist_randomWalkMeasure ν n).trans_le hε
/-- Probabilistic partial-sum reformulation: for `n + 2` independent `ν`-distributed random
variables in `ℕ+`, deleting the first partial sum shifts the joint partial-sum law by more than
`1 / 4` in total variation distance. -/
theorem one_fourth_lt_measureTVDist_iid_partialSum (ν : Measure ℕ+) [IsProbabilityMeasure ν]
    (n : ℕ) : (1 / 4 : ℝ) < measureTVDist
      (((Measure.pi (fun _ : Fin (n + 2) ↦ ν)).map pnatPartialSum).map (alphaSeq 0))
      ((Measure.pi (fun _ : Fin (n + 1) ↦ ν)).map pnatPartialSum) := by
  rw [map_pnatPartialSum_pi_eq_randomWalkMeasure ν (n + 1),
    map_pnatPartialSum_pi_eq_randomWalkMeasure ν n]
  exact one_fourth_lt_measureTVDist_randomWalkMeasure ν n

/-! ## Uniform Positive Lower Bound for Non-Diffuse Discrete Means -/

/-- Quantitative obstruction for a discrete mean `ν` on `ℕ+` having an atom `x₀` of positive mass:
for every `n : ℕ`, there is an event `A ⊆ IncrSeq (n + 1)` on which `(arensWalkMean ν (n + 1)).map
(alphaSeq 0)` and `arensWalkMean ν n` differ by strictly more than `ν.setMeasure {x₀} / 4`. -/
theorem setMeasure_diff_gt_quarter_of_singleton_pos {ν : lp.DiscreteMean ℕ+} {x₀ : ℕ+}
    (hx₀ : 0 < ν.setMeasure {x₀}) (n : ℕ) :
    ∃ A : Set (IncrSeq (n + 1)), ν.setMeasure {x₀} / 4 <
      |((arensWalkMean ν (n + 1)).map (alphaSeq 0)).setMeasure A -
        (arensWalkMean ν n).setMeasure A| := by
  classical
  let p : ℝ := ν.setMeasure {x₀}
  let F : ℕ → ℝ := fun m ↦ ν.setMeasure {x : ℕ+ | (x : ℕ) ≤ m}
  have hF_bdd : BddAbove (Set.range F) := ⟨1, by rintro _ ⟨m, rfl⟩; exact ν.setMeasure_le_one _⟩
  have hF_ne : (Set.range F).Nonempty := ⟨F 0, 0, rfl⟩
  let q : ℝ := sSup (Set.range F)
  have hp_le_q : p ≤ q :=
    (ν.setMeasure_mono (B := {x : ℕ+ | (x : ℕ) ≤ (x₀ : ℕ)}) fun x hx ↦ by
      change (x : ℕ) ≤ (x₀ : ℕ); rw [Set.mem_singleton_iff.1 hx]).trans
      (le_csSup hF_bdd ⟨(x₀ : ℕ), rfl⟩)
  have hq_pos : 0 < q := hx₀.trans_le hp_le_q
  have hq_le_one : q ≤ 1 := csSup_le hF_ne (by rintro _ ⟨m, rfl⟩; exact ν.setMeasure_le_one _)
  have hex : ∃ m : ℕ, q / 2 < F m := by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup hF_ne (by linarith : q / 2 < q)
    exact ⟨m, hm⟩
  let m₁ : ℕ := Nat.find hex
  have hm₁_spec : q / 2 < F m₁ := Nat.find_spec hex
  have hm₁_pos : 0 < m₁ := by
    by_contra hm0
    have hF0 : F m₁ = 0 := by
      change ν.setMeasure {x : ℕ+ | (x : ℕ) ≤ m₁} = 0
      rw [Nat.eq_zero_of_not_pos hm0, setOf_coe_pnat_le_zero, ν.setMeasure_empty]
    linarith
  let M : ℕ+ := ⟨m₁, hm₁_pos⟩
  have hprev_le : F (m₁ - 1) ≤ q / 2 :=
    not_lt.1 (Nat.find_min hex (Nat.sub_one_lt_of_le hm₁_pos le_rfl))
  let A : Set (IncrSeq (n + 1)) := {y | y.1 0 ≤ M}
  let Iprev : Set ℕ+ := {x : ℕ+ | (x : ℕ) ≤ m₁ - 1}
  have hA_val : (arensWalkMean ν n).setMeasure A = F m₁ := by
    rw [show A = incrCylinder (Fin.cases (Set.Iic M) (fun _ ↦ Set.univ)) by
      ext y; rw [mem_incrCylinder_iff, Fin.forall_fin_succ]; simp [A, Set.mem_Iic],
      setMeasure_arensWalkMean_incrCylinder, Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, lp.DiscreteMean.setMeasure_univ, prod_const_one,
      mul_one]; rfl
  let C : Set (IncrSeq (n + 2)) :=
    incrCylinder (Fin.cases Iprev (Fin.cases Iprev (fun _ ↦ Set.univ)))
  have hBC : alphaSeq 0 ⁻¹' A ⊆ C := fun y hy ↦ by
    have hyA : (alphaSeq 0 y).1 0 ≤ M := hy
    rw [alphaSeq_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one] at hyA
    have hy1 : (y.1 1 : ℕ) ≤ m₁ := hyA
    have h01 : (y.1 0 : ℕ) < (y.1 1 : ℕ) := y.2 Fin.zero_lt_one; have hy0pos := (y.1 0).pos
    rw [mem_incrCylinder_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.cases_zero,
      Fin.cases_succ]
    refine ⟨by rw [incrDiff_zero]; change (y.1 0 : ℕ) ≤ m₁ - 1; omega, ?_, fun _ ↦ by simp⟩
    change (incrDiff y (Fin.succ 0) : ℕ) ≤ m₁ - 1
    rw [coe_incrDiff_succ, Fin.succ_zero_eq_one, Fin.castSucc_zero]; omega
  have hB_le : ((arensWalkMean ν (n + 1)).map (alphaSeq 0)).setMeasure A ≤ q ^ 2 / 4 := by
    rw [lp.DiscreteMean.setMeasure_map]
    have h0 : 0 ≤ F (m₁ - 1) := ν.setMeasure_nonneg _
    calc (arensWalkMean ν (n + 1)).setMeasure (alphaSeq 0 ⁻¹' A)
        ≤ (arensWalkMean ν (n + 1)).setMeasure C := (arensWalkMean ν (n + 1)).setMeasure_mono hBC
      _ = (F (m₁ - 1)) ^ 2 := by
          rw [setMeasure_arensWalkMean_incrCylinder, Fin.prod_univ_succ, Fin.prod_univ_succ,
            Fin.cases_zero, Fin.cases_succ]; simp [Iprev, F, sq]
      _ ≤ (q / 2) ^ 2 := by nlinarith
      _ = q ^ 2 / 4 := by ring
  have hgap : p / 4 ≤ q / 2 - q ^ 2 / 4 := by
    have hident : q / 2 - q ^ 2 / 4 - p / 4 = (q - p) / 4 + q * (1 - q) / 4 := by ring
    have hnonneg : 0 ≤ (q - p) / 4 + q * (1 - q) / 4 :=
      add_nonneg (by linarith) (div_nonneg (mul_nonneg hq_pos.le (by linarith)) (by norm_num))
    linarith
  exact ⟨A, by rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
/-- Whenever a discrete mean `ν : lp.DiscreteMean ℕ+` is not diffuse, there exists a uniform
positive lower bound `δ > 0` separating `(arensWalkMean ν (n + 1)).map (alphaSeq 0)` from
`arensWalkMean ν n` on some subset `A ⊆ IncrSeq (n + 1)` for every `n : ℕ`. -/
theorem exists_pos_lower_bound_of_not_isDiffuse {ν : lp.DiscreteMean ℕ+} (hν : ¬ ν.IsDiffuse) :
    ∃ δ > 0, ∀ n : ℕ, ∃ A : Set (IncrSeq (n + 1)),
      δ < |((arensWalkMean ν (n + 1)).map (alphaSeq 0)).setMeasure A -
        (arensWalkMean ν n).setMeasure A| := by
  rw [lp.DiscreteMean.isDiffuse_iff_forall_singleton] at hν; push Not at hν; obtain ⟨x₀, hx₀⟩ := hν
  have hpos : 0 < ν.setMeasure {x₀} := lt_of_le_of_ne (ν.setMeasure_nonneg {x₀}) (Ne.symm hx₀)
  exact ⟨ν.setMeasure {x₀} / 4, by linarith,
    fun n ↦ setMeasure_diff_gt_quarter_of_singleton_pos hpos n⟩
/-- Converse to deletion invariance of `arensWalkMean`: if deleting the smallest element leaves
`arensWalkMean ν` invariant at any single level `n`, then `ν` must be diffuse. -/
theorem isDiffuse_of_map_alphaSeq_zero_arensWalkMean_eq {ν : lp.DiscreteMean ℕ+} {n : ℕ}
    (h : (arensWalkMean ν (n + 1)).map (alphaSeq 0) = arensWalkMean ν n) : ν.IsDiffuse := by
  by_contra hnot
  obtain ⟨δ, hδ, hA⟩ := exists_pos_lower_bound_of_not_isDiffuse hnot; obtain ⟨A, hAδ⟩ := hA n
  rw [h, sub_self, abs_zero] at hAδ; linarith

/-! ## Generalization to Strictly Monotone Partial Products -/

/-- Strictly monotone binary operations `op` on `ℕ+` satisfying `x < op x y` and
`x' ≤ x → y' < y → op x' y' < op x y` satisfy `x + y ≤ op x y`. -/
theorem add_le_of_strictMono_op {op : ℕ+ → ℕ+ → ℕ+} (hop₁ : ∀ x y : ℕ+, x < op x y)
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y) (x y : ℕ+) :
    x + y ≤ op x y := by
  refine PNat.recOn y ?_ (fun k ih ↦ ?_)
  · have h1 : (x : ℕ) < (op x 1 : ℕ) := hop₁ x 1; change (x : ℕ) + 1 ≤ (op x 1 : ℕ); omega
  · have hlt : (op x k : ℕ) < (op x (k + 1) : ℕ) :=
      hop₂ x x (k + 1) k le_rfl (PNat.lt_add_right k 1)
    have hih : (x : ℕ) + (k : ℕ) ≤ (op x k : ℕ) := ih
    change (x : ℕ) + ((k : ℕ) + 1) ≤ (op x (k + 1) : ℕ); omega
/-- Strict monotonicity of `op a` in its second argument when
`x' ≤ x → y' < y → op x' y' < op x y`. -/
theorem strictMono_op_right {op : ℕ+ → ℕ+ → ℕ+}
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y) (a : ℕ+) : StrictMono (op a) :=
  fun u v huv ↦ hop₂ a a v u le_rfl huv
/-- Order-embedding inequality `op a u ≤ op a v ↔ u ≤ v` in the second argument of `op`. -/
theorem op_le_op_iff_right {op : ℕ+ → ℕ+ → ℕ+}
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y) (a u v : ℕ+) :
    op a u ≤ op a v ↔ u ≤ v := (strictMono_op_right hop₂ a).le_iff_le
/-- Appending a step `x : ℕ+` to `y : IncrSeq (n + 1)` using a binary operation `op` satisfying
`∀ a b, a < op a b`. -/
def incrAppendOp (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ}
    (x : ℕ+) (y : IncrSeq (n + 1)) : IncrSeq (n + 2) :=
  ⟨Fin.snoc y.1 (op (y.1 (Fin.last n)) x), fun i j hij ↦ by
    refine Fin.lastCases (fun hi ↦ ?_) (fun j' hi ↦ ?_) j hij
    · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (y.2.monotone (Fin.le_last i')).trans_lt (hop₁ _ _)
    · obtain ⟨i₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (hi.trans_le (Fin.le_last _)).ne
      simp only [Fin.snoc_castSucc]; exact y.2 (Fin.castSucc_lt_castSucc_iff.1 hi)⟩
/-- Unapplied definitional equation for `incrAppendOp`. -/
theorem incrAppendOp_def (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ}
    (x : ℕ+) (y : IncrSeq (n + 1)) :
    (incrAppendOp op hop₁ x y).1 = Fin.snoc y.1 (op (y.1 (Fin.last n)) x) := by rfl
/-- Value of `incrAppendOp` on `m.castSucc`. -/
@[simp, grind =] theorem incrAppendOp_castSucc (op : ℕ+ → ℕ+ → ℕ+)
    (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ} (x : ℕ+) (y : IncrSeq (n + 1)) (m : Fin (n + 1)) :
    (incrAppendOp op hop₁ x y).1 m.castSucc = y.1 m := by rw [incrAppendOp_def, Fin.snoc_castSucc]
/-- Value of `incrAppendOp` at `Fin.last (n + 1)`. -/
@[simp, grind =] theorem incrAppendOp_last (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b)
    {n : ℕ} (x : ℕ+) (y : IncrSeq (n + 1)) :
    (incrAppendOp op hop₁ x y).1 (Fin.last (n + 1)) = op (y.1 (Fin.last n)) x := by
  rw [incrAppendOp_def, Fin.snoc_last]
/-- Trajectory of left-iterated partial products `x_0, op x_0 x_1, op (op x_0 x_1) x_2, …` in
`IncrSeq (n + 1)`. -/
def partialOpSeq (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) :
    {n : ℕ} → (Fin (n + 1) → ℕ+) → IncrSeq (n + 1)
  | 0, x => incrSeqOneEquiv.symm (x 0)
  | _ + 1, x => incrAppendOp op hop₁ (x (Fin.last _)) (partialOpSeq op hop₁ (x ∘ Fin.castSucc))
/-- Base-case equation for `partialOpSeq`. -/
theorem partialOpSeq_zero (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) (x : Fin 1 → ℕ+) :
    partialOpSeq op hop₁ x = incrSeqOneEquiv.symm (x 0) := by rfl
/-- Recursive step equation for `partialOpSeq`. -/
theorem partialOpSeq_succ (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ}
    (x : Fin (n + 2) → ℕ+) : partialOpSeq op hop₁ x = incrAppendOp op hop₁ (x (Fin.last (n + 1)))
      (partialOpSeq op hop₁ (x ∘ Fin.castSucc)) := by rfl
/-- Initial entry `(partialOpSeq op hop₁ x).1 0 = x 0`. -/
@[simp, grind =] theorem partialOpSeq_apply_zero (op : ℕ+ → ℕ+ → ℕ+)
    (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ} (x : Fin (n + 1) → ℕ+) :
    (partialOpSeq op hop₁ x).1 0 = x 0 := by
  induction n with
  | zero => rw [partialOpSeq_zero]; simp
  | succ n ih =>
    change (incrAppendOp op hop₁ _ _).1 (0 : Fin (n + 1)).castSucc = x 0
    rw [incrAppendOp_castSucc, ih]; rfl
/-- Successor entry `(partialOpSeq op hop₁ x).1 i.succ` equals `op` applied to the preceding
partial product and `x i.succ`. -/
@[simp, grind =] theorem partialOpSeq_apply_succ (op : ℕ+ → ℕ+ → ℕ+)
    (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ} (x : Fin (n + 2) → ℕ+) (i : Fin (n + 1)) :
    (partialOpSeq op hop₁ x).1 i.succ =
      op ((partialOpSeq op hop₁ x).1 i.castSucc) (x i.succ) := by
  induction n with
  | zero =>
    fin_cases i
    change (incrAppendOp op hop₁ (x (Fin.last 1)) _).1 (Fin.last 1) =
      op ((incrAppendOp op hop₁ (x (Fin.last 1)) _).1 (0 : Fin 1).castSucc) (x 1)
    rw [incrAppendOp_last, incrAppendOp_castSucc]; rfl
  | succ n ih =>
    refine Fin.lastCases
      (by rw [Fin.succ_last (n + 1), partialOpSeq_succ, incrAppendOp_last, incrAppendOp_castSucc])
      (fun m ↦ ?_) i
    rw [← Fin.castSucc_succ, partialOpSeq_succ, incrAppendOp_castSucc, incrAppendOp_castSucc,
      ih (x ∘ Fin.castSucc) m]; rfl
/-- Second entry `(partialOpSeq op hop₁ x).1 1 = op (x 0) (x 1)`. -/
theorem partialOpSeq_apply_one (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ}
    (x : Fin (n + 2) → ℕ+) : (partialOpSeq op hop₁ x).1 1 = op (x 0) (x 1) := by
  have h := partialOpSeq_apply_succ op hop₁ x (0 : Fin (n + 1))
  rwa [Fin.succ_zero_eq_one, Fin.castSucc_zero, partialOpSeq_apply_zero] at h
/-- Third entry `(partialOpSeq op hop₁ x).1 2 = op (op (x 0) (x 1)) (x 2)`. -/
theorem partialOpSeq_apply_two (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b) {n : ℕ}
    (x : Fin (n + 3) → ℕ+) : (partialOpSeq op hop₁ x).1 2 = op (op (x 0) (x 1)) (x 2) := by
  have h := partialOpSeq_apply_succ op hop₁ x (1 : Fin (n + 2))
  rwa [show ((1 : Fin (n + 2)).succ : Fin (n + 3)) = 2 from Fin.ext (by simp),
    show ((1 : Fin (n + 2)).castSucc : Fin (n + 3)) = 1 from Fin.ext (by simp),
    partialOpSeq_apply_one] at h
/-- For `op = (· + ·)`, `partialOpSeq` coincides with `pnatPartialSum`. -/
@[simp, grind =] theorem partialOpSeq_add_eq_pnatPartialSum {n : ℕ} (x : Fin (n + 1) → ℕ+) :
    partialOpSeq (· + ·) PNat.lt_add_right x = pnatPartialSum x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext j; refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · rw [partialOpSeq_succ, pnatPartialSum_succ, incrAppendOp_last, incrAppendStep_last, ih]
    · rw [partialOpSeq_succ, pnatPartialSum_succ, incrAppendOp_castSucc, incrAppendStep_castSucc,
        ih]
/-- Joint distribution of the first `n + 1` partial products of independent random variables in
`ℕ+` with step laws `μ : ℕ → Measure ℕ+`. -/
noncomputable def partialOpMeasure (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b)
    (μ : ℕ → Measure ℕ+) (n : ℕ) : Measure (IncrSeq (n + 1)) :=
  (Measure.pi (fun j : Fin (n + 1) ↦ μ j.1)).map (partialOpSeq op hop₁)
/-- Definitional equation for `partialOpMeasure`. -/
theorem partialOpMeasure_def (op : ℕ+ → ℕ+ → ℕ+) (hop₁ : ∀ a b : ℕ+, a < op a b)
    (μ : ℕ → Measure ℕ+) (n : ℕ) : partialOpMeasure op hop₁ μ n =
      (Measure.pi (fun j : Fin (n + 1) ↦ μ j.1)).map (partialOpSeq op hop₁) := by rfl
/-- `partialOpMeasure` is a probability measure when every step distribution `μ i` is a
probability measure. -/
instance instIsProbabilityMeasurePartialOpMeasure (op : ℕ+ → ℕ+ → ℕ+)
    (hop₁ : ∀ a b : ℕ+, a < op a b) (μ : ℕ → Measure ℕ+) [∀ i, IsProbabilityMeasure (μ i)]
    (n : ℕ) : IsProbabilityMeasure (partialOpMeasure op hop₁ μ n) := by
  rw [partialOpMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_countable_domain _) MeasurableSet.univ]; simp⟩
/-- For addition on `ℕ+` and identically distributed steps `fun _ ↦ ν`, `partialOpMeasure` agrees
with `randomWalkMeasure ν n`. -/
theorem partialOpMeasure_add_eq_randomWalkMeasure (ν : Measure ℕ+) [IsProbabilityMeasure ν]
    (n : ℕ) : partialOpMeasure (· + ·) PNat.lt_add_right (fun _ ↦ ν) n = randomWalkMeasure ν n := by
  rw [partialOpMeasure_def, ← map_pnatPartialSum_pi_eq_randomWalkMeasure ν n]
  congr 1; funext x; exact partialOpSeq_add_eq_pnatPartialSum x

private theorem measureReal_map_countable {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (μ : Measure α) (f : α → β) (S : Set β) : (μ.map f).real S = μ.real (f ⁻¹' S) := by
  simp only [Measure.real, Measure.map_apply (measurable_of_countable_domain _)
    (measurableSet_of_countable_singleton _)]

private theorem measureReal_pi_coord_one (μ : ℕ → Measure ℕ+) [∀ i, IsProbabilityMeasure (μ i)]
    (n : ℕ) (S₁ : Set ℕ+) :
    (Measure.pi (fun j : Fin (n + 2) ↦ μ j.1)).real {x | x 1 ∈ S₁} = (μ 1).real S₁ := by
  have heq : {x : Fin (n + 2) → ℕ+ | x 1 ∈ S₁} =
      Set.univ.pi (Fin.cases Set.univ (Fin.cases S₁ (fun _ : Fin n ↦ Set.univ))) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one, implies_true,
      and_true, true_and]
  rw [heq, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, Fin.cases_zero, Fin.cases_succ, measure_univ,
    ENNReal.toReal_one, prod_const_one, mul_one, one_mul]; rfl

private theorem measureReal_pi_coord_one_two (μ : ℕ → Measure ℕ+)
    [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) (S₁ S₂ : Set ℕ+) :
    (Measure.pi (fun j : Fin (n + 3) ↦ μ j.1)).real {x | x 1 ∈ S₁ ∧ x 2 ∈ S₂} =
      (μ 1).real S₁ * (μ 2).real S₂ := by
  have h2 : ((1 : Fin (n + 2)).succ : Fin (n + 3)) = 2 := Fin.ext (by simp)
  have heq : {x : Fin (n + 3) → ℕ+ | x 1 ∈ S₁ ∧ x 2 ∈ S₂} = Set.univ.pi
      (Fin.cases Set.univ (Fin.cases S₁ (Fin.cases S₂ (fun _ : Fin n ↦ Set.univ)))) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ, Fin.succ_zero_eq_one, h2, implies_true,
      and_true, true_and]
  rw [heq, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, zero_add, Fin.cases_zero, Fin.cases_succ, measure_univ,
    ENNReal.toReal_one, prod_const_one, mul_one, one_mul]; rfl

/-- Unconditional total-variation obstruction for partial products of independent (not necessarily
identically distributed) `ℕ+`-valued random variables `μ : ℕ → Measure ℕ+` under any binary
operation `op` satisfying `x < op x y` and `x' ≤ x → y' < y → op x' y' < op x y`: for every
`n : ℕ` (length `k = n + 2 ≥ 2`), at least one of the first two deletions `alphaSeq 0`,
`alphaSeq 1` moves `partialOpMeasure op hop₁ μ (n + 2)` away from `partialOpMeasure op hop₁ μ
(n + 1)` by more than `1 / 6` in total variation distance. -/
theorem one_sixth_lt_max_measureTVDist_partialOpMeasure {op : ℕ+ → ℕ+ → ℕ+}
    (hop₁ : ∀ x y : ℕ+, x < op x y)
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y)
    (μ : ℕ → Measure ℕ+) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :
    (1 / 6 : ℝ) <
      max
        (measureTVDist ((partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 0))
          (partialOpMeasure op hop₁ μ (n + 1)))
        (measureTVDist ((partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 1))
          (partialOpMeasure op hop₁ μ (n + 1))) := by
  let M₂ : ℕ+ := medianThreshold (μ 1); let Iprev : Set ℕ+ := {u : ℕ+ | (u : ℕ) ≤ (M₂ : ℕ) - 1}
  let E : Set (IncrSeq (n + 2)) := {z | z.1 1 ≤ op (z.1 0) M₂}
  let Q : Measure (IncrSeq (n + 2)) := partialOpMeasure op hop₁ μ (n + 1)
  let P₀ : Measure (IncrSeq (n + 2)) := (partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 0)
  let P₁ : Measure (IncrSeq (n + 2)) := (partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 1)
  let p : ℝ := (μ 1).real (Set.Iic M₂); let r : ℝ := (μ 2).real (Set.Iic M₂)
  have hp : (1 / 2 : ℝ) < p := one_half_lt_measureReal_Iic_medianThreshold (μ 1)
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hQ_eq : Q.real E = p := by
    have hpreQ : partialOpSeq op hop₁ ⁻¹' E = {x : Fin (n + 2) → ℕ+ | x 1 ∈ Set.Iic M₂} := by
      ext x; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, partialOpSeq_apply_zero,
        partialOpSeq_apply_one, op_le_op_iff_right hop₂, Set.mem_Iic]
    rw [show Q = (Measure.pi (fun j : Fin (n + 2) ↦ μ j.1)).map (partialOpSeq op hop₁) from rfl,
      measureReal_map_countable, hpreQ, measureReal_pi_coord_one]
  have hs00 : ((0 : Fin (n + 3)).succAbove (0 : Fin (n + 2))) = 1 := Fin.ext (by simp)
  have hs01 : ((0 : Fin (n + 3)).succAbove (1 : Fin (n + 2))) = 2 := Fin.ext (by simp)
  have hs10 : ((1 : Fin (n + 3)).succAbove (0 : Fin (n + 2))) = 0 := Fin.ext (by simp)
  have hs11 : ((1 : Fin (n + 3)).succAbove (1 : Fin (n + 2))) = 2 := Fin.ext (by simp)
  have hP₀_eq : P₀.real E = r := by
    have hpreP₀ : (alphaSeq 0 ∘ partialOpSeq op hop₁) ⁻¹' E =
        {x : Fin (n + 3) → ℕ+ | x 1 ∈ Set.univ ∧ x 2 ∈ Set.Iic M₂} := by
      ext x; simp only [Set.mem_preimage, Function.comp_apply, E, Set.mem_ofPred_eq, alphaSeq_apply,
        hs00, hs01, partialOpSeq_apply_one, partialOpSeq_apply_two, op_le_op_iff_right hop₂,
        Set.mem_univ, Set.mem_Iic, true_and]
    rw [show P₀ = (partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 0) from rfl,
      partialOpMeasure_def, Measure.map_map (measurable_of_countable_domain _)
      (measurable_of_countable_domain _), measureReal_map_countable, hpreP₀,
      measureReal_pi_coord_one_two]; simp [r]
  have hpreP₁_sub : (alphaSeq 1 ∘ partialOpSeq op hop₁) ⁻¹' E ⊆
      {x : Fin (n + 3) → ℕ+ | x 1 ∈ Iprev ∧ x 2 ∈ Set.Iic M₂} := fun x hx ↦ by
    have hop_le : op (op (x 0) (x 1)) (x 2) ≤ op (x 0) M₂ := by
      simpa only [Set.mem_preimage, Function.comp_apply, E, Set.mem_ofPred_eq, alphaSeq_apply,
        hs10, hs11, partialOpSeq_apply_zero, partialOpSeq_apply_two] using hx
    have hx1_lt : (x 1 : ℕ) < (M₂ : ℕ) :=
      (strictMono_op_right hop₂ (x 0)).lt_iff_lt.1 ((hop₁ _ _).trans_le hop_le)
    refine ⟨by change (x 1 : ℕ) ≤ (M₂ : ℕ) - 1; omega, ?_⟩
    by_contra hnot; exact not_lt_of_ge hop_le
      (hop₂ (op (x 0) (x 1)) (x 0) (x 2) M₂ (hop₁ (x 0) (x 1)).le (not_le.1 hnot))
  have hP₁_le : P₁.real E ≤ (1 / 2 : ℝ) * r := by
    have hIle : (μ 1).real Iprev ≤ 1 / 2 := measureReal_lt_medianThreshold_le_one_half (μ 1)
    calc P₁.real E
        ≤ (Measure.pi (fun j : Fin (n + 3) ↦ μ j.1)).real
            {x : Fin (n + 3) → ℕ+ | x 1 ∈ Iprev ∧ x 2 ∈ Set.Iic M₂} := by
          rw [show P₁ = (partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 1) from rfl,
            partialOpMeasure_def, Measure.map_map (measurable_of_countable_domain _)
            (measurable_of_countable_domain _), measureReal_map_countable]
          exact measureReal_mono hpreP₁_sub
      _ = (μ 1).real Iprev * r := measureReal_pi_coord_one_two μ n Iprev (Set.Iic M₂)
      _ ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_right hIle hr0
  have hd₀ : r - p ≤ measureTVDist P₀ Q := by
    refine le_trans ?_ (abs_measureReal_sub_le_measureTVDist P₀ Q
      (measurableSet_of_countable_singleton E)); rw [hP₀_eq, hQ_eq]; exact le_abs_self _
  have hd₁ : p - (1 / 2 : ℝ) * r ≤ measureTVDist P₁ Q := by
    refine le_trans ?_ (abs_measureReal_sub_le_measureTVDist P₁ Q
      (measurableSet_of_countable_singleton E))
    rw [abs_sub_comm, hQ_eq]; exact le_trans (by linarith) (le_abs_self _)
  linarith [le_max_left (measureTVDist P₀ Q) (measureTVDist P₁ Q),
    le_max_right (measureTVDist P₀ Q) (measureTVDist P₁ Q)]
/-- Existential form of `one_sixth_lt_max_measureTVDist_partialOpMeasure`: for every `n : ℕ`, at
least one of the first two deletion face maps `alphaSeq i` (`(i : ℕ) < 2`) moves
`partialOpMeasure op hop₁ μ (n + 2)` away from `partialOpMeasure op hop₁ μ (n + 1)` by more than
`1 / 6` in total variation distance. -/
theorem exists_one_sixth_lt_measureTVDist_partialOpMeasure {op : ℕ+ → ℕ+ → ℕ+}
    (hop₁ : ∀ x y : ℕ+, x < op x y)
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y)
    (μ : ℕ → Measure ℕ+) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :
    ∃ i : Fin (n + 3), (i : ℕ) < 2 ∧ (1 / 6 : ℝ) <
      measureTVDist ((partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq i))
        (partialOpMeasure op hop₁ μ (n + 1)) := by
  rcases lt_max_iff.1 (one_sixth_lt_max_measureTVDist_partialOpMeasure hop₁ hop₂ μ n) with h0 | h1
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩
/-- Unconditional deletion-invariance obstruction for partial products of independent (not
necessarily identically distributed) `ℕ+`-valued random variables: if at some level `n : ℕ` both
`alphaSeq 0` and `alphaSeq 1` move `partialOpMeasure op hop₁ μ (n + 2)` within `ε` of
`partialOpMeasure op hop₁ μ (n + 1)` in total variation distance, then `1 / 6 < ε`. -/
theorem no_partialOp_obstruction {op : ℕ+ → ℕ+ → ℕ+}
    (hop₁ : ∀ x y : ℕ+, x < op x y)
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y)
    (μ : ℕ → Measure ℕ+) [∀ i, IsProbabilityMeasure (μ i)] {ε : ℝ}
    (hε : ∃ n : ℕ,
      measureTVDist ((partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 0))
        (partialOpMeasure op hop₁ μ (n + 1)) ≤ ε ∧
      measureTVDist ((partialOpMeasure op hop₁ μ (n + 2)).map (alphaSeq 1))
        (partialOpMeasure op hop₁ μ (n + 1)) ≤ ε) : (1 / 6 : ℝ) < ε := by
  obtain ⟨n, h0, h1⟩ := hε
  exact (one_sixth_lt_max_measureTVDist_partialOpMeasure hop₁ hop₂ μ n).trans_le (max_le h0 h1)
/-- Sharper `> 1 / 4` single-deletion `alphaSeq 0` total-variation obstruction for partial
products of independent steps `μ : ℕ → Measure ℕ+` under any binary operation `op` satisfying
`x < op x y` and `x' ≤ x → y' < y → op x' y' < op x y` when the first two steps share the same
distribution `μ 0 = μ 1` (contrast with the unconditional two-deletion bound `> 1 / 6` in
`one_sixth_lt_max_measureTVDist_partialOpMeasure`). -/
theorem one_fourth_lt_measureTVDist_partialOpMeasure {op : ℕ+ → ℕ+ → ℕ+}
    (hop₁ : ∀ x y : ℕ+, x < op x y)
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y)
    (μ : ℕ → Measure ℕ+) [∀ i, IsProbabilityMeasure (μ i)] (h01 : μ 0 = μ 1) (n : ℕ) :
    (1 / 4 : ℝ) <
      measureTVDist ((partialOpMeasure op hop₁ μ (n + 1)).map (alphaSeq 0))
        (partialOpMeasure op hop₁ μ n) := by
  let M : ℕ+ := medianThreshold (μ 0); let A : Set (IncrSeq (n + 1)) := {y | y.1 0 ≤ M}
  let Iprev : Set ℕ+ := {x : ℕ+ | (x : ℕ) ≤ (M : ℕ) - 1}
  have hpreA : partialOpSeq op hop₁ ⁻¹' A =
      Set.univ.pi (Fin.cases (Set.Iic M) (fun _ : Fin n ↦ Set.univ)) := by
    ext x; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, partialOpSeq_apply_zero, Set.mem_pi,
      Set.mem_univ, true_implies, Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ,
      Set.mem_Iic, implies_true, and_true]
  have hA_gt : (1 / 2 : ℝ) < (partialOpMeasure op hop₁ μ n).real A := by
    rw [partialOpMeasure_def, measureReal_map_countable, hpreA, Measure.real, Measure.pi_pi,
      ENNReal.toReal_prod, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.cases_zero, Fin.cases_succ, measure_univ, ENNReal.toReal_one,
      prod_const_one, mul_one]
    exact one_half_lt_measureReal_Iic_medianThreshold (μ 0)
  let P₁₂ : Set (Fin (n + 2) → ℕ+) :=
    Set.univ.pi (Fin.cases Iprev (Fin.cases Iprev (fun _ : Fin n ↦ Set.univ)))
  have hpreB_sub : (alphaSeq 0 ∘ partialOpSeq op hop₁) ⁻¹' A ⊆ P₁₂ := fun x hx ↦ by
    have hop_le : op (x 0) (x 1) ≤ M := by
      simpa only [Set.mem_preimage, Function.comp_apply, A, Set.mem_ofPred_eq, alphaSeq_apply,
        Fin.succAbove_zero, Fin.succ_zero_eq_one, partialOpSeq_apply_one] using hx
    have hadd : (x 0 : ℕ) + (x 1 : ℕ) ≤ (M : ℕ) :=
      (add_le_of_strictMono_op hop₁ hop₂ (x 0) (x 1)).trans hop_le
    have hx0 := (x 0).pos; have hx1 := (x 1).pos
    rw [Set.mem_pi]; intro j _; refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [Fin.cases_zero]; change (x 0 : ℕ) ≤ (M : ℕ) - 1; omega
    · rw [Fin.cases_succ]; refine Fin.cases ?_ (fun _ ↦ by simp) i
      rw [Fin.cases_zero, Fin.succ_zero_eq_one]; change (x 1 : ℕ) ≤ (M : ℕ) - 1; omega
  have hP12_meas : (Measure.pi (fun j : Fin (n + 2) ↦ μ j.1)).real P₁₂ =
      ((μ 0).real Iprev) ^ 2 := by
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.cases_zero, Fin.cases_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.cases_succ, measure_univ, ENNReal.toReal_one,
      prod_const_one, mul_one]
    change (μ 0).real Iprev * (μ 1).real Iprev = ((μ 0).real Iprev) ^ 2; rw [← h01, sq]
  have hpushA_le : ((partialOpMeasure op hop₁ μ (n + 1)).map (alphaSeq 0)).real A ≤ 1 / 4 := by
    have hI0 : 0 ≤ (μ 0).real Iprev := measureReal_nonneg
    have hIle : (μ 0).real Iprev ≤ 1 / 2 := measureReal_lt_medianThreshold_le_one_half (μ 0)
    calc ((partialOpMeasure op hop₁ μ (n + 1)).map (alphaSeq 0)).real A
        ≤ (Measure.pi (fun j : Fin (n + 2) ↦ μ j.1)).real P₁₂ := by
          rw [partialOpMeasure_def, Measure.map_map (measurable_of_countable_domain _)
            (measurable_of_countable_domain _), measureReal_map_countable]
          exact measureReal_mono hpreB_sub
      _ = ((μ 0).real Iprev) ^ 2 := hP12_meas
      _ ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      _ = 1 / 4 := by norm_num
  exact (lt_of_lt_of_le (by linarith)
    (by rw [abs_sub_comm]; exact le_abs_self _ :
      (partialOpMeasure op hop₁ μ n).real A -
        ((partialOpMeasure op hop₁ μ (n + 1)).map (alphaSeq 0)).real A ≤ _)).trans_le
    (abs_measureReal_sub_le_measureTVDist _ _ (measurableSet_of_countable_singleton A))
/-- Specialization of `one_fourth_lt_measureTVDist_partialOpMeasure` to IID step distributions
`fun _ ↦ ν`. -/
theorem one_fourth_lt_measureTVDist_iid_partialOpMeasure {op : ℕ+ → ℕ+ → ℕ+}
    (hop₁ : ∀ x y : ℕ+, x < op x y)
    (hop₂ : ∀ x x' y y' : ℕ+, x' ≤ x → y' < y → op x' y' < op x y)
    (ν : Measure ℕ+) [IsProbabilityMeasure ν] (n : ℕ) :
    (1 / 4 : ℝ) <
      measureTVDist ((partialOpMeasure op hop₁ (fun _ ↦ ν) (n + 1)).map (alphaSeq 0))
        (partialOpMeasure op hop₁ (fun _ ↦ ν) n) :=
  one_fourth_lt_measureTVDist_partialOpMeasure hop₁ hop₂ (fun _ ↦ ν) rfl n

/-! ## Concrete Non-Dirac Witnesses -/

/-- Non-Dirac probability measure on `ℕ+` assigning equal mass `1 / 2` to `1` and `2`. -/
noncomputable def twoPointStepMeasure : Measure ℕ+ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
/-- Definitional equation for `twoPointStepMeasure`. -/
theorem twoPointStepMeasure_def : twoPointStepMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 := by rfl
/-- `twoPointStepMeasure` is a countably additive probability measure on `ℕ+`. -/
instance instIsProbabilityMeasureTwoPointStepMeasure :
    IsProbabilityMeasure twoPointStepMeasure := ⟨by
  rw [twoPointStepMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simpa using ENNReal.inv_two_add_inv_two⟩
/-- The median threshold of `twoPointStepMeasure` equals `2` (since mass at `{1}` is `1 / 2` and
mass on `{1, 2}` is `1`). -/
@[simp, grind =] theorem medianThreshold_twoPointStepMeasure :
    medianThreshold twoPointStepMeasure = 2 := by
  apply le_antisymm
  · refine medianThreshold_le_of_one_half_lt twoPointStepMeasure ?_
    have hmeas : twoPointStepMeasure (Set.Iic 2) = 1 := by
      rw [twoPointStepMeasure_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply_of_mem (by decide : (1 : ℕ+) ∈ Set.Iic 2),
        Measure.dirac_apply_of_mem (by decide : (2 : ℕ+) ∈ Set.Iic 2)]
      simpa using ENNReal.inv_two_add_inv_two
    rw [Measure.real, hmeas, ENNReal.toReal_one]; norm_num
  · by_contra hlt
    have heq1 : medianThreshold twoPointStepMeasure = 1 := PNat.eq <| by
      have hle1 : (medianThreshold twoPointStepMeasure : ℕ) < 2 := not_le.1 hlt
      have hpos := (medianThreshold twoPointStepMeasure).pos
      change (medianThreshold twoPointStepMeasure : ℕ) = 1; omega
    have hgt := one_half_lt_measureReal_Iic_medianThreshold twoPointStepMeasure
    have hiic1 : Set.Iic (1 : ℕ+) = {1} := by
      ext x; simp only [Set.mem_Iic, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ PNat.eq ?_, fun hx ↦ by rw [hx]⟩
      have hxpos := x.pos; have hx1 : (x : ℕ) ≤ 1 := hx; change (x : ℕ) = 1; omega
    have hmeas1 : twoPointStepMeasure {1} = 1 / 2 := by
      rw [twoPointStepMeasure_def, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton 1),
        Measure.dirac_apply' 2 (measurableSet_singleton 1)]
      simp [show (2 : ℕ+) ≠ 1 by decide]
    rw [heq1, hiic1, Measure.real, hmeas1] at hgt; norm_num at hgt
/-- Non-additive, non-associative binary operation `mulSuccOp x y = x * y + 1` on `ℕ+`. -/
def mulSuccOp (x y : ℕ+) : ℕ+ := x * y + 1
/-- Evaluation of `mulSuccOp`. -/
@[simp, grind =] theorem mulSuccOp_apply (x y : ℕ+) : mulSuccOp x y = x * y + 1 := by rfl
/-- `mulSuccOp` strictly dominates its first argument: `x < mulSuccOp x y`. -/
theorem lt_mulSuccOp (x y : ℕ+) : x < mulSuccOp x y := by
  change (x : ℕ) < (x : ℕ) * (y : ℕ) + 1; nlinarith [x.pos, y.pos]
/-- `mulSuccOp` is monotone in its first argument and strictly monotone in its second argument. -/
theorem mulSuccOp_lt_mulSuccOp {x x' y y' : ℕ+} (hx : x' ≤ x) (hy : y' < y) :
    mulSuccOp x' y' < mulSuccOp x y := by
  change (x' : ℕ) * (y' : ℕ) + 1 < (x : ℕ) * (y : ℕ) + 1
  have hx' : (x' : ℕ) ≤ (x : ℕ) := hx; have hy' : (y' : ℕ) < (y : ℕ) := hy
  nlinarith [x.pos, x'.pos, y.pos, y'.pos]
/-- Concrete non-vacuity check: both the additive random walk and the non-additive partial-product
process driven by `twoPointStepMeasure` satisfy the `> 1 / 4` total-variation lower bound, and the
two-point discrete mean `midpoint (eval 1) (eval 2)` exhibits the non-diffuse gap `> 1 / 8`. -/
theorem twoPointStepMeasure_obstruction_witness (n : ℕ) :
    (1 / 4 : ℝ) <
      measureTVDist ((randomWalkMeasure twoPointStepMeasure (n + 1)).map (alphaSeq 0))
        (randomWalkMeasure twoPointStepMeasure n) ∧
    (1 / 4 : ℝ) <
      measureTVDist
        ((partialOpMeasure mulSuccOp lt_mulSuccOp (fun _ ↦ twoPointStepMeasure) (n + 1)).map
          (alphaSeq 0))
        (partialOpMeasure mulSuccOp lt_mulSuccOp (fun _ ↦ twoPointStepMeasure) n) ∧
    ∃ A : Set (IncrSeq (n + 1)),
      (1 / 8 : ℝ) <
        |((arensWalkMean (lp.DiscreteMean.midpoint (lp.DiscreteMean.eval 1)
            (lp.DiscreteMean.eval 2)) (n + 1)).map (alphaSeq 0)).setMeasure A -
          (arensWalkMean (lp.DiscreteMean.midpoint (lp.DiscreteMean.eval 1)
            (lp.DiscreteMean.eval 2)) n).setMeasure A| := by
  refine ⟨one_fourth_lt_measureTVDist_randomWalkMeasure twoPointStepMeasure n,
    one_fourth_lt_measureTVDist_iid_partialOpMeasure lt_mulSuccOp
      (fun _ _ _ _ ↦ mulSuccOp_lt_mulSuccOp) twoPointStepMeasure n, ?_⟩
  let m := lp.DiscreteMean.midpoint (lp.DiscreteMean.eval (1 : ℕ+)) (lp.DiscreteMean.eval 2)
  have hm1 : m.setMeasure {1} = 1 / 2 := by
    rw [lp.DiscreteMean.setMeasure_def, lp.DiscreteMean.midpoint_apply,
      lp.DiscreteMean.eval_apply, lp.DiscreteMean.eval_apply,
      lp.DiscreteMean.indicatorInfty_apply, lp.DiscreteMean.indicatorInfty_apply]
    simp [show (2 : ℕ+) ≠ 1 by decide]
  obtain ⟨A, hA⟩ :=
    setMeasure_diff_gt_quarter_of_singleton_pos (by linarith : 0 < m.setMeasure {1}) n
  exact ⟨A, by linarith⟩
/-- Uniform probability measure on `{1, 2, 3, 4, 5} ⊆ ℕ+`. -/
noncomputable def unifFiveStepMeasure : Measure ℕ+ :=
  ∑ j : Fin 5, (1 / 5 : ℝ≥0∞) • Measure.dirac ⟨j.1 + 1, Nat.succ_pos _⟩
/-- Definitional equation for `unifFiveStepMeasure`. -/
theorem unifFiveStepMeasure_def : unifFiveStepMeasure =
    ∑ j : Fin 5, (1 / 5 : ℝ≥0∞) • Measure.dirac ⟨j.1 + 1, Nat.succ_pos _⟩ := by rfl
/-- `unifFiveStepMeasure` is a countably additive probability measure on `ℕ+`. -/
instance instIsProbabilityMeasureUnifFiveStepMeasure :
    IsProbabilityMeasure unifFiveStepMeasure := ⟨by
  change (∑ j : Fin 5, (1 / 5 : ℝ≥0∞) • Measure.dirac j.1.succPNat) Set.univ = 1
  rw [Fin.sum_univ_five, add_apply, add_apply, add_apply, add_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, one_div]
  rw [show (5 : ℝ≥0∞)⁻¹ + 5⁻¹ + 5⁻¹ + 5⁻¹ + 5⁻¹ = 5 * (5 : ℝ≥0∞)⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
private theorem measureReal_unifFiveStepMeasure (S : Set ℕ+) : unifFiveStepMeasure.real S =
    (1 / 5 : ℝ) * ∑ j : Fin 5, S.indicator (1 : ℕ+ → ℝ) j.1.succPNat := by
  have hd (a : ℕ+) : ((1 / 5 : ℝ≥0∞) • Measure.dirac a) S =
      ENNReal.ofReal ((1 / 5 : ℝ) * S.indicator (1 : ℕ+ → ℝ) a) := by
    classical
    rw [smul_apply, Measure.dirac_apply' a (measurableSet_of_countable_singleton S),
      Set.indicator_apply, Set.indicator_apply, smul_eq_mul]
    split_ifs
    · simp only [Pi.one_apply, mul_one]; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    · norm_num
  have hnn (a : ℕ+) : 0 ≤ (1 / 5 : ℝ) * S.indicator (1 : ℕ+ → ℝ) a :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) a)
  change ((∑ j : Fin 5, (1 / 5 : ℝ≥0∞) • Measure.dirac j.1.succPNat) S).toReal = _
  rw [Fin.sum_univ_five, add_apply, add_apply, add_apply, add_apply, hd, hd, hd, hd, hd,
    ← ENNReal.ofReal_add (hnn _) (hnn _),
    ← ENNReal.ofReal_add (add_nonneg (hnn _) (hnn _)) (hnn _),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _),
    ← ENNReal.ofReal_add
      (add_nonneg (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)) (hnn _),
    ENNReal.toReal_ofReal
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)) (hnn _)),
    Fin.sum_univ_five]; ring
/-- Non-identically-distributed step sequence on `ℕ+` with uniform `{1, …, 5}` initial law and
deterministic unit steps `Measure.dirac 1` thereafter. -/
noncomputable def fiveDriftStepMeasures : ℕ → Measure ℕ+
  | 0 => unifFiveStepMeasure | _ + 1 => Measure.dirac 1
/-- Initial step distribution of `fiveDriftStepMeasures`. -/
@[simp, grind =] theorem fiveDriftStepMeasures_zero :
    fiveDriftStepMeasures 0 = unifFiveStepMeasure := by rfl
/-- Subsequent step distributions of `fiveDriftStepMeasures`. -/
@[simp, grind =] theorem fiveDriftStepMeasures_succ (i : ℕ) :
    fiveDriftStepMeasures (i + 1) = Measure.dirac 1 := by rfl
/-- Every step distribution in `fiveDriftStepMeasures` is a probability measure. -/
instance instIsProbabilityMeasureFiveDriftStepMeasures (i : ℕ) :
    IsProbabilityMeasure (fiveDriftStepMeasures i) := by
  cases i <;> simp only [fiveDriftStepMeasures_zero, fiveDriftStepMeasures_succ] <;> infer_instance
/-- The first two step distributions of `fiveDriftStepMeasures` are distinct. -/
theorem fiveDriftStepMeasures_zero_ne_one :
    fiveDriftStepMeasures 0 ≠ fiveDriftStepMeasures 1 := by
  intro h; have hreal := congrArg (fun μ : Measure ℕ+ ↦ μ.real {1}) h
  rw [fiveDriftStepMeasures_zero, fiveDriftStepMeasures_succ, measureReal_unifFiveStepMeasure,
    Fin.sum_univ_five, show (Measure.dirac (1 : ℕ+)).real {1} = 1 by simp [Measure.real]] at hreal
  classical
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
    show (0 : Fin 5).1.succPNat = 1 by decide, show (1 : Fin 5).1.succPNat ≠ 1 by decide,
    show (2 : Fin 5).1.succPNat ≠ 1 by decide, show (3 : Fin 5).1.succPNat ≠ 1 by decide,
    show (4 : Fin 5).1.succPNat ≠ 1 by decide, ↓reduceIte] at hreal; norm_num at hreal
private theorem pi_fiveDriftStepMeasures_apply {m : ℕ} (T : Set (Fin (m + 1) → ℕ+)) :
    Measure.pi (fun k : Fin (m + 1) ↦ fiveDriftStepMeasures k.1) T =
      unifFiveStepMeasure {u : ℕ+ | Fin.cases u (fun _ : Fin m ↦ 1) ∈ T} := by
  classical
  let μ : Fin (m + 1) → Measure ℕ+ := fun k ↦ fiveDriftStepMeasures k.1
  let T₀ : Set ℕ+ := {u | Fin.cases u (fun _ : Fin m ↦ 1) ∈ T}
  let C₁ : Set (Fin (m + 1) → ℕ+) := Set.univ.pi (Fin.cases T₀ (fun _ : Fin m ↦ ({1} : Set ℕ+)))
  have hC₁_meas : Measure.pi μ C₁ = unifFiveStepMeasure T₀ := by
    rw [Measure.pi_pi, Fin.prod_univ_succ]; simp [μ]
  have hC₁_sub : C₁ ⊆ T := fun x hx ↦ by
    have hx0 : x 0 ∈ T₀ := by simpa [C₁] using hx 0 (Set.mem_univ 0)
    have hxs (i : Fin m) : x i.succ = 1 := by simpa [C₁] using hx i.succ (Set.mem_univ _)
    exact (by ext k; exact Fin.cases rfl (fun i ↦ (hxs i).symm) k :
      Fin.cases (x 0) (fun _ : Fin m ↦ 1) = x) ▸ hx0
  let N : Fin m → Set (Fin (m + 1) → ℕ+) :=
    fun i ↦ Set.univ.pi (Function.update (fun _ ↦ Set.univ) i.succ ({1}ᶜ))
  have hN_null (i : Fin m) : Measure.pi μ (N i) = 0 := by
    rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i.succ) (by simp [μ])
  have hT_sub : T ⊆ C₁ ∪ ⋃ i : Fin m, N i := fun x hx ↦ by
    by_cases hall : ∀ i : Fin m, x i.succ = 1
    · left; intro k _; refine Fin.cases ?_ (fun i ↦ by simp [hall i]) k
      simp only [Fin.cases_zero, T₀, Set.mem_ofPred_eq]
      exact (by ext r; exact Fin.cases rfl (fun i ↦ (hall i).symm) r :
        Fin.cases (x 0) (fun _ : Fin m ↦ 1) = x) ▸ hx
    · right; push Not at hall; obtain ⟨i, hi⟩ := hall
      exact Set.mem_iUnion.2 ⟨i, fun k _ ↦ by by_cases hk : k = i.succ <;> simp_all⟩
  refine le_antisymm ?_ (hC₁_meas ▸ measure_mono hC₁_sub)
  calc Measure.pi μ T ≤ Measure.pi μ (C₁ ∪ ⋃ i, N i) := measure_mono hT_sub
    _ ≤ Measure.pi μ C₁ + Measure.pi μ (⋃ i, N i) := measure_union_le _ _
    _ = unifFiveStepMeasure T₀ := by rw [hC₁_meas, measure_iUnion_null hN_null, add_zero]
private def consecIncrSeq (k : ℕ) : IncrSeq 2 :=
  ⟨fun i ↦ ⟨k + 1 + i.1, by omega⟩, fun a b hab ↦ by
    change k + 1 + a.1 < k + 1 + b.1; have : a.1 < b.1 := hab; omega⟩
/-- Sharpness of the `μ 0 = μ 1` hypothesis for single-deletion `alphaSeq 0`: under
`fiveDriftStepMeasures` (`μ 0 = Uniform{1, …, 5}`, `μ 1 = μ 2 = δ_1`) and addition on `ℕ+`,
deleting the smallest partial sum moves `partialOpMeasure (· + ·) _ fiveDriftStepMeasures 2` away
from `partialOpMeasure (· + ·) _ fiveDriftStepMeasures 1` by exactly `1 / 5` in total variation. -/
theorem measureTVDist_alphaSeq_zero_fiveDriftStepMeasures :
    measureTVDist
      ((partialOpMeasure (· + ·) PNat.lt_add_right fiveDriftStepMeasures 2).map (alphaSeq 0))
      (partialOpMeasure (· + ·) PNat.lt_add_right fiveDriftStepMeasures 1) = 1 / 5 := by
  classical
  let P := (partialOpMeasure (· + ·) PNat.lt_add_right fiveDriftStepMeasures 2).map (alphaSeq 0)
  let Q := partialOpMeasure (· + ·) PNat.lt_add_right fiveDriftStepMeasures 1
  have hseqQ (j : Fin 5) : partialOpSeq (· + ·) PNat.lt_add_right
      (Fin.cases j.1.succPNat (fun _ : Fin 1 ↦ 1)) = consecIncrSeq j.1 := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, partialOpSeq_apply_zero, Fin.cases_zero]
      exact PNat.eq (by simp [consecIncrSeq])
    · rw [Fin.mk_one, partialOpSeq_apply_one, Fin.cases_zero, ← Fin.succ_zero_eq_one,
        Fin.cases_succ]; exact PNat.eq (by simp [consecIncrSeq])
  have hseqP (j : Fin 5) : alphaSeq 0 (partialOpSeq (· + ·) PNat.lt_add_right
      (Fin.cases j.1.succPNat (fun _ : Fin 2 ↦ 1))) = consecIncrSeq (j.1 + 1) := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, alphaSeq_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
        partialOpSeq_apply_one, Fin.cases_zero, ← Fin.succ_zero_eq_one, Fin.cases_succ]
      exact PNat.eq (by simp [consecIncrSeq])
    · rw [Fin.mk_one, alphaSeq_apply, show ((0 : Fin 3).succAbove (1 : Fin 2)) = 2 from rfl,
        partialOpSeq_apply_two, Fin.cases_zero, ← Fin.succ_zero_eq_one, Fin.cases_succ,
        show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Fin.cases_succ]
      exact PNat.eq (by simp [consecIncrSeq])
  have hdiff (S : Set (IncrSeq 2)) : P.real S - Q.real S = (1 / 5 : ℝ) *
      ((if consecIncrSeq 5 ∈ S then 1 else 0) - (if consecIncrSeq 0 ∈ S then 1 else 0)) := by
    have hP : P.real S =
        (1 / 5 : ℝ) * ∑ j : Fin 5, if consecIncrSeq (j.1 + 1) ∈ S then 1 else 0 := by
      rw [show P = ((Measure.pi (fun k : Fin 3 ↦ fiveDriftStepMeasures k.1)).map
            (alphaSeq 0 ∘ partialOpSeq (· + ·) PNat.lt_add_right)) by
          change ((partialOpMeasure _ _ _ 2).map (alphaSeq 0)) = _
          rw [partialOpMeasure_def, Measure.map_map (measurable_of_countable_domain _)
            (measurable_of_countable_domain _)],
        measureReal_map_countable, Measure.real, pi_fiveDriftStepMeasures_apply, ← Measure.real,
        measureReal_unifFiveStepMeasure]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, hseqP, Pi.one_apply]
    have hQ : Q.real S =
        (1 / 5 : ℝ) * ∑ j : Fin 5, if consecIncrSeq j.1 ∈ S then 1 else 0 := by
      rw [show Q = (Measure.pi (fun k : Fin 2 ↦ fiveDriftStepMeasures k.1)).map
            (partialOpSeq (· + ·) PNat.lt_add_right) from rfl,
        measureReal_map_countable, Measure.real, pi_fiveDriftStepMeasures_apply, ← Measure.real,
        measureReal_unifFiveStepMeasure]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hseqQ, Pi.one_apply]
    rw [hP, hQ, Fin.sum_univ_five, Fin.sum_univ_five]; dsimp; ring
  refine le_antisymm (by rw [measureTVDist_le_iff P Q]; intro S _; rw [hdiff S]; split_ifs <;>
    norm_num) ?_
  have hne : consecIncrSeq 0 ≠ consecIncrSeq 5 := fun h ↦ by
    have h0 := congrArg (fun y : IncrSeq 2 ↦ (y.1 0 : ℕ)) h; simp [consecIncrSeq] at h0
  have hval : |P.real {consecIncrSeq 5} - Q.real {consecIncrSeq 5}| = 1 / 5 := by
    rw [hdiff]; simp [hne]
  exact hval ▸ abs_measureReal_sub_le_measureTVDist P Q (measurableSet_of_countable_singleton _)
/-- Corollary of `measureTVDist_alphaSeq_zero_fiveDriftStepMeasures`: when `μ 0 ≠ μ 1`, the
single-deletion `alphaSeq 0` total variation distance can be at most `1 / 4`, showing that the
`μ 0 = μ 1` hypothesis in `one_fourth_lt_measureTVDist_partialOpMeasure` cannot be dropped. -/
theorem measureTVDist_alphaSeq_zero_fiveDriftStepMeasures_le_one_fourth :
    measureTVDist
      ((partialOpMeasure (· + ·) PNat.lt_add_right fiveDriftStepMeasures 2).map (alphaSeq 0))
      (partialOpMeasure (· + ·) PNat.lt_add_right fiveDriftStepMeasures 1) ≤ 1 / 4 := by
  rw [measureTVDist_alphaSeq_zero_fiveDriftStepMeasures]; norm_num
/-- Non-identically-distributed step sequence on `ℕ+` with initial law `twoPointStepMeasure` and
deterministic unit steps `Measure.dirac 1` thereafter. -/
noncomputable def twoPointDriftStepMeasures : ℕ → Measure ℕ+
  | 0 => twoPointStepMeasure | _ + 1 => Measure.dirac 1
/-- Initial step distribution of `twoPointDriftStepMeasures`. -/
@[simp, grind =] theorem twoPointDriftStepMeasures_zero :
    twoPointDriftStepMeasures 0 = twoPointStepMeasure := by rfl
/-- Subsequent step distributions of `twoPointDriftStepMeasures`. -/
@[simp, grind =] theorem twoPointDriftStepMeasures_succ (i : ℕ) :
    twoPointDriftStepMeasures (i + 1) = Measure.dirac 1 := by rfl
/-- Every step distribution in `twoPointDriftStepMeasures` is a probability measure. -/
instance instIsProbabilityMeasureTwoPointDriftStepMeasures (i : ℕ) :
    IsProbabilityMeasure (twoPointDriftStepMeasures i) := by
  cases i <;>
    simp only [twoPointDriftStepMeasures_zero, twoPointDriftStepMeasures_succ] <;> infer_instance
/-- Concrete non-identically-distributed witness: `twoPointDriftStepMeasures` has distinct step
distributions `μ 0 ≠ μ 1` while its partial products under `mulSuccOp` satisfy the unconditional
`> 1 / 6` two-deletion total-variation obstruction at every length `n : ℕ`. -/
theorem nonIID_partialOp_obstruction_witness (n : ℕ) :
    twoPointDriftStepMeasures 0 ≠ twoPointDriftStepMeasures 1 ∧
    (1 / 6 : ℝ) < max
      (measureTVDist ((partialOpMeasure mulSuccOp lt_mulSuccOp twoPointDriftStepMeasures
          (n + 2)).map (alphaSeq 0))
        (partialOpMeasure mulSuccOp lt_mulSuccOp twoPointDriftStepMeasures (n + 1)))
      (measureTVDist ((partialOpMeasure mulSuccOp lt_mulSuccOp twoPointDriftStepMeasures
          (n + 2)).map (alphaSeq 1))
        (partialOpMeasure mulSuccOp lt_mulSuccOp twoPointDriftStepMeasures (n + 1))) := by
  refine ⟨fun h ↦ ?_, one_sixth_lt_max_measureTVDist_partialOpMeasure lt_mulSuccOp
    (fun _ _ _ _ ↦ mulSuccOp_lt_mulSuccOp) twoPointDriftStepMeasures n⟩
  have h1 := congrArg (fun μ : Measure ℕ+ ↦ μ {1}) h
  rw [twoPointDriftStepMeasures_zero, twoPointDriftStepMeasures_succ, twoPointStepMeasure_def,
    add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℕ+)),
    Measure.dirac_apply' 2 (measurableSet_singleton 1)] at h1
  simp [show (2 : ℕ+) ≠ 1 by decide] at h1

end Papers.arxiv_2505_21484
