module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Exchangeability.Arrays.Basic
public import TauCeti.Probability.Exchangeability.Arrays.Dissociated

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Core Definitions for the Jointly Exchangeable Collective Risk Model

This module introduces the model definitions, structural assumptions, loss sums, moments, and
normal mixture law for the dynamic collective risk model with contagious interactions.

## Main Definitions

* `Papers.arxiv_2504_06287.actualLoss`, `IsLossIndicators`, `IsLossExpenditures`: contagious
  infection/transmission indicators, conditional loss expenditures, and actual losses.
* `Papers.arxiv_2504_06287.IsCountingProcess`, `IsHomogeneousPoissonProcess`: event-count
  processes and homogeneous Poisson counting processes.
* `Papers.arxiv_2504_06287.Assumption1`–`Assumption4`: joint exchangeability and finite second
  moments, joint dissociation, finite second moments for the counting process, and i.i.d.
  loss-event arrays independent of the counting process.
* `Papers.arxiv_2504_06287.pairLoss`, `entityLoss`, `totalLoss`, `eventLoss`,
  `fixedCountPairLoss`, `fixedCountTotalLoss`, `claimCount`: dynamic and fixed-count portfolio
  losses and claim counts.
* `Papers.arxiv_2504_06287.muN`, `sigmaNSq`, `muL`, `sigmaLSq`, `muS`, `sigmaSSq`, `tauSq`,
  `normalMixture`: moments, limiting asymptotic variance parameter, and scale-location normal
  mixture distribution.

## Source correspondence

Formalizes the definitions and structural assumptions from `arXiv:2504.06287v2`
(`Risk-model.tex`, labels `con0`, `g:def`, `exc`, `a1`–`a4`, `number`, `total`, `exp`, `n incr`,
`rel`) using zero-based `ℕ` indexing (`Finset.range n`).

## Formalization notes

None.

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ## Contagious Loss Model -/

/-- Actual loss incurred by entity `p.1` due to entity `p.2` (infection when `p.1 = p.2`,
transmission otherwise). -/
noncomputable def actualLoss (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ)
    (p : ℕ × ℕ) (ω : Ω) : ℝ :=
  (I p ω : ℝ) * Z p ω

/-- Unfolding identity for `actualLoss`. -/
theorem actualLoss_def (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    actualLoss I Z p ω = (I p ω : ℝ) * Z p ω := by
  rfl

/-- Measurability of `actualLoss` from measurability of indicators and expenditures. -/
theorem measurable_actualLoss [MeasurableSpace Ω] {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ}
    {p : ℕ × ℕ} (hI : Measurable (I p)) (hZ : Measurable (Z p)) :
    Measurable (actualLoss I Z p) :=
  (measurable_from_nat.comp hI).mul hZ

/-- Nonnegativity of `actualLoss` from nonnegativity of conditional loss expenditures. -/
theorem actualLoss_nonneg {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {p : ℕ × ℕ} {ω : Ω}
    (hZ : 0 ≤ Z p ω) :
    0 ≤ actualLoss I Z p ω :=
  mul_nonneg (Nat.cast_nonneg _) hZ

section MeasurableModel

variable [MeasurableSpace Ω]

/-- Infection/transmission indicator array: measurable entries taking values in `{0, 1}`. -/
def IsLossIndicators (I : ℕ × ℕ → Ω → ℕ) : Prop :=
  (∀ p, Measurable (I p)) ∧ (∀ p ω, I p ω = 0 ∨ I p ω = 1)

/-- Definitional equivalence for `IsLossIndicators`. -/
theorem isLossIndicators_def (I : ℕ × ℕ → Ω → ℕ) :
    IsLossIndicators I ↔ (∀ p, Measurable (I p)) ∧ (∀ p ω, I p ω = 0 ∨ I p ω = 1) :=
  Iff.rfl

/-- Each entry of a loss indicator array is measurable. -/
theorem IsLossIndicators.measurable {I : ℕ × ℕ → Ω → ℕ} (hI : IsLossIndicators I)
    (p : ℕ × ℕ) : Measurable (I p) :=
  hI.1 p

/-- Each entry of a loss indicator array takes values in `{0, 1}`. -/
theorem IsLossIndicators.zero_or_one {I : ℕ × ℕ → Ω → ℕ} (hI : IsLossIndicators I)
    (p : ℕ × ℕ) (ω : Ω) : I p ω = 0 ∨ I p ω = 1 :=
  hI.2 p ω

/-- Each entry of a loss indicator array is at most `1`. -/
theorem IsLossIndicators.le_one {I : ℕ × ℕ → Ω → ℕ} (hI : IsLossIndicators I)
    (p : ℕ × ℕ) (ω : Ω) : I p ω ≤ 1 := by
  rcases hI.zero_or_one p ω with h | h <;> simp [h]

/-- Conditional loss expenditure array: measurable nonnegative entries. -/
def IsLossExpenditures (Z : ℕ × ℕ → Ω → ℝ) : Prop :=
  (∀ p, Measurable (Z p)) ∧ (∀ p ω, 0 ≤ Z p ω)

/-- Definitional equivalence for `IsLossExpenditures`. -/
theorem isLossExpenditures_def (Z : ℕ × ℕ → Ω → ℝ) :
    IsLossExpenditures Z ↔ (∀ p, Measurable (Z p)) ∧ (∀ p ω, 0 ≤ Z p ω) :=
  Iff.rfl

/-- Each entry of a loss expenditure array is measurable. -/
theorem IsLossExpenditures.measurable {Z : ℕ × ℕ → Ω → ℝ} (hZ : IsLossExpenditures Z)
    (p : ℕ × ℕ) : Measurable (Z p) :=
  hZ.1 p

/-- Each entry of a loss expenditure array is nonnegative. -/
theorem IsLossExpenditures.nonneg {Z : ℕ × ℕ → Ω → ℝ} (hZ : IsLossExpenditures Z)
    (p : ℕ × ℕ) (ω : Ω) : 0 ≤ Z p ω :=
  hZ.2 p ω

/-! ## Counting Process -/

/-- A counting process on `[0, ∞)`: measurable marginals, starting at `0`, with nondecreasing
right-continuous sample paths. -/
def IsCountingProcess (N : ℝ≥0 → Ω → ℕ) : Prop :=
  (∀ t, Measurable (N t)) ∧ (∀ ω, N 0 ω = 0) ∧ (∀ ω, Monotone (fun t ↦ N t ω)) ∧
    (∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)

/-- Definitional equivalence for `IsCountingProcess`. -/
theorem isCountingProcess_def (N : ℝ≥0 → Ω → ℕ) :
    IsCountingProcess N ↔
      (∀ t, Measurable (N t)) ∧ (∀ ω, N 0 ω = 0) ∧ (∀ ω, Monotone (fun t ↦ N t ω)) ∧
        (∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t) :=
  Iff.rfl

/-- Marginals of a counting process are measurable. -/
theorem IsCountingProcess.measurable {N : ℝ≥0 → Ω → ℕ} (hN : IsCountingProcess N) (t : ℝ≥0) :
    Measurable (N t) :=
  hN.1 t

/-- A counting process vanishes at time `0`. -/
theorem IsCountingProcess.zero {N : ℝ≥0 → Ω → ℕ} (hN : IsCountingProcess N) (ω : Ω) :
    N 0 ω = 0 :=
  hN.2.1 ω

/-- Sample paths of a counting process are monotone. -/
theorem IsCountingProcess.monotone {N : ℝ≥0 → Ω → ℕ} (hN : IsCountingProcess N) (ω : Ω) :
    Monotone (fun t ↦ N t ω) :=
  hN.2.2.1 ω

/-- Sample paths of a counting process are right-continuous. -/
theorem IsCountingProcess.continuousWithinAt {N : ℝ≥0 → Ω → ℕ} (hN : IsCountingProcess N)
    (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t :=
  hN.2.2.2 ω t

/-- Sample paths of a counting process are locally constant to the right. -/
theorem IsCountingProcess.locally_rightConstant {N : ℝ≥0 → Ω → ℕ} (hN : IsCountingProcess N)
    (ω : Ω) (s : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ Set.Ico s (s + δ), N u ω = N s ω := by
  have hmem : (fun u ↦ N u ω) ⁻¹' {N s ω} ∈ nhdsWithin s (Set.Ici s) :=
    (hN.continuousWithinAt ω s).preimage_mem_nhdsWithin (by simp [nhds_discrete])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨⟨ε / 2, (half_pos hε).le⟩, half_pos hε, fun u hu ↦ ?_⟩
  have hdist : dist u s < ε := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1))]
    have hu_lt : (u : ℝ) < (s : ℝ) + ε / 2 := by exact_mod_cast hu.2
    exact sub_lt_iff_lt_add'.mpr (hu_lt.trans (add_lt_add_of_le_of_lt le_rfl (half_lt_self hε)))
  exact hball ⟨hdist, hu.1⟩

/-- A homogeneous Poisson process with rate `r : ℝ≥0`: a counting process with independent
increments whose increments `N t - N s` (`s ≤ t`) follow `poissonMeasure (r * (t - s))`. -/
def IsHomogeneousPoissonProcess (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) : Prop :=
  IsCountingProcess N ∧ HasIndepIncrements N P ∧
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P

/-- Definitional equivalence for `IsHomogeneousPoissonProcess`. -/
theorem isHomogeneousPoissonProcess_def (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) :
    IsHomogeneousPoissonProcess P N r ↔
      IsCountingProcess N ∧ HasIndepIncrements N P ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P :=
  Iff.rfl

/-- A homogeneous Poisson process is a counting process. -/
theorem IsHomogeneousPoissonProcess.isCountingProcess {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) : IsCountingProcess N :=
  hN.1

/-- A homogeneous Poisson process has independent increments. -/
theorem IsHomogeneousPoissonProcess.hasIndepIncrements {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) : HasIndepIncrements N P :=
  hN.2.1

/-- Increments of a homogeneous Poisson process are Poisson distributed. -/
theorem IsHomogeneousPoissonProcess.hasLaw_sub {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P :=
  hN.2.2 hst

/-- Each marginal `N t` of a homogeneous Poisson process has law `poissonMeasure (r * t)`. -/
theorem IsHomogeneousPoissonProcess.hasLaw_eval {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (r * t)) P := by
  have h := hN.hasLaw_sub (s := 0) (t := t) zero_le
  rw [tsub_zero] at h
  refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [hN.isCountingProcess.zero ω]

/-- Real-cast marginals of a homogeneous Poisson process lie in `L²(P)`. -/
theorem IsHomogeneousPoissonProcess.memLp_natCast {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) (t : ℝ≥0) :
    MemLp (fun ω ↦ (N t ω : ℝ)) 2 P := by
  have hm : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
      (Measure.map (Nat.cast : ℕ → ℝ) (poissonMeasure (r * t))) :=
    TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r * t) 2
  have hnat : MemLp (Nat.cast : ℕ → ℝ) 2 (poissonMeasure (r * t)) :=
    (memLp_map_measure_iff hm.aestronglyMeasurable
      measurable_from_nat.aemeasurable).1 hm
  exact (hN.hasLaw_eval t).memLp_fun_comp hnat

/-! ## Structural Assumptions -/

/-- Assumption 1: the loss array `G` is jointly exchangeable, entrywise measurable, and has
finite second moments. -/
def Assumption1 (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) : Prop :=
  TauCeti.Probability.JointlyExchangeable P G ∧ (∀ p, Measurable (G p)) ∧
    (∀ p, MemLp (G p) 2 P)

/-- Definitional equivalence for `Assumption1`. -/
theorem assumption1_def (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) :
    Assumption1 P G ↔
      TauCeti.Probability.JointlyExchangeable P G ∧ (∀ p, Measurable (G p)) ∧
        (∀ p, MemLp (G p) 2 P) :=
  Iff.rfl

/-- Characterization of `Assumption1` via integrability of squared entries. -/
theorem assumption1_iff_integrable_sq (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) :
    Assumption1 P G ↔
      TauCeti.Probability.JointlyExchangeable P G ∧ (∀ p, Measurable (G p)) ∧
        (∀ p, Integrable (fun ω ↦ G p ω ^ 2) P) := by
  refine and_congr_right fun _ ↦ and_congr_right fun hmeas ↦ ?_
  refine forall_congr' fun p ↦ ?_
  exact memLp_two_iff_integrable_sq (hmeas p).aestronglyMeasurable

/-- Joint exchangeability from `Assumption1`. -/
theorem Assumption1.jointlyExchangeable {P : Measure Ω} {G : ℕ × ℕ → Ω → ℝ}
    (h : Assumption1 P G) : TauCeti.Probability.JointlyExchangeable P G :=
  h.1

/-- Entrywise measurability from `Assumption1`. -/
theorem Assumption1.measurable {P : Measure Ω} {G : ℕ × ℕ → Ω → ℝ}
    (h : Assumption1 P G) (p : ℕ × ℕ) : Measurable (G p) :=
  h.2.1 p

/-- Square-integrability in `L²(P)` from `Assumption1`. -/
theorem Assumption1.memLp {P : Measure Ω} {G : ℕ × ℕ → Ω → ℝ}
    (h : Assumption1 P G) (p : ℕ × ℕ) : MemLp (G p) 2 P :=
  h.2.2 p

/-- Integrability of squared entries from `Assumption1`. -/
theorem Assumption1.integrable_sq {P : Measure Ω} {G : ℕ × ℕ → Ω → ℝ}
    (h : Assumption1 P G) (p : ℕ × ℕ) : Integrable (fun ω ↦ G p ω ^ 2) P :=
  (h.memLp p).integrable_sq

/-- Assumption 2: the loss array `G` is jointly dissociated. -/
def Assumption2 (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) : Prop :=
  TauCeti.Probability.JointlyDissociated P G

/-- Definitional equivalence for `Assumption2`. -/
theorem assumption2_def (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) :
    Assumption2 P G ↔ TauCeti.Probability.JointlyDissociated P G :=
  Iff.rfl

/-- Joint dissociation from `Assumption2`. -/
theorem Assumption2.jointlyDissociated {P : Measure Ω} {G : ℕ × ℕ → Ω → ℝ}
    (h : Assumption2 P G) : TauCeti.Probability.JointlyDissociated P G :=
  h

/-- Assumption 3: every marginal `(N t · : ℝ)` of the counting process lies in `L²(P)`. -/
def Assumption3 (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) : Prop :=
  ∀ t : ℝ≥0, MemLp (fun ω ↦ (N t ω : ℝ)) 2 P

/-- Definitional equivalence for `Assumption3`. -/
theorem assumption3_def (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) :
    Assumption3 P N ↔ ∀ t : ℝ≥0, MemLp (fun ω ↦ (N t ω : ℝ)) 2 P :=
  Iff.rfl

/-- Characterization of `Assumption3` via integrability of `(N t ω : ℝ) ^ 2`. -/
theorem assumption3_iff_integrable_sq (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) :
    Assumption3 P N ↔ ∀ t : ℝ≥0, Integrable (fun ω ↦ (N t ω : ℝ) ^ 2) P := by
  refine forall_congr' fun t ↦ ⟨fun h ↦ h.integrable_sq, fun hint ↦ ?_⟩
  have hsqrt : AEStronglyMeasurable (fun ω ↦ Real.sqrt ((N t ω : ℝ) ^ 2)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hae : AEStronglyMeasurable (fun ω ↦ (N t ω : ℝ)) P := by
    refine hsqrt.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Real.sqrt_sq (Nat.cast_nonneg _)
  exact (memLp_two_iff_integrable_sq hae).2 hint

/-- `L²(P)` membership of `(N t · : ℝ)` from `Assumption3`. -/
theorem Assumption3.memLp {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    (h : Assumption3 P N) (t : ℝ≥0) : MemLp (fun ω ↦ (N t ω : ℝ)) 2 P :=
  h t

/-- Integrability of `(N t · : ℝ) ^ 2` from `Assumption3`. -/
theorem Assumption3.integrable_sq {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    (h : Assumption3 P N) (t : ℝ≥0) : Integrable (fun ω ↦ (N t ω : ℝ) ^ 2) P :=
  (h.memLp t).integrable_sq

/-- A homogeneous Poisson process satisfies `Assumption3`. -/
theorem IsHomogeneousPoissonProcess.assumption3 {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) : Assumption3 P N :=
  fun t ↦ hN.memLp_natCast t

end MeasurableModel

/-- Indexed family of pullback σ-algebras capturing joint independence of the counting process
`N`, the prototype array triple `(G, I, Z)`, and the sequence of event copies `(Gₖ k, Iₖ k, Zₖ k)`.
-/
@[instance_reducible]
def assumption4Sigma (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) :
    Option (Option ℕ) → MeasurableSpace Ω
  | none => MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance
  | some none =>
      MeasurableSpace.comap (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) inferInstance
  | some (some k) =>
      MeasurableSpace.comap
        (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) inferInstance

/-- Unfolding identity for `assumption4Sigma`. -/
theorem assumption4Sigma_def (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) :
    assumption4Sigma N I Z G Iₖ Zₖ Gₖ = fun x ↦ match x with
      | none => MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance
      | some none =>
          MeasurableSpace.comap
            (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) inferInstance
      | some (some k) =>
          MeasurableSpace.comap
            (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) inferInstance := by
  rfl

/-- Branch value of `assumption4Sigma` at `none`. -/
@[simp]
theorem assumption4Sigma_none (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) :
    assumption4Sigma N I Z G Iₖ Zₖ Gₖ none =
      MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance := by
  rfl

/-- Branch value of `assumption4Sigma` at `some none`. -/
@[simp]
theorem assumption4Sigma_some_none (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) :
    assumption4Sigma N I Z G Iₖ Zₖ Gₖ (some none) =
      MeasurableSpace.comap
        (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) inferInstance := by
  rfl

/-- Branch value of `assumption4Sigma` at `some (some k)`. -/
@[simp]
theorem assumption4Sigma_some_some (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (k : ℕ) :
    assumption4Sigma N I Z G Iₖ Zₖ Gₖ (some (some k)) =
      MeasurableSpace.comap
        (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) inferInstance := by
  rfl

section Assumption4Defs

variable [MeasurableSpace Ω]

/-- Assumption 4: `(G, I, Z)` and its copies `(Gₖ k, Iₖ k, Zₖ k)` satisfy the loss identity,
each copy is identically distributed to `(G, I, Z)`, and the counting process `N`, the
prototype `(G, I, Z)`, and the copies `(Gₖ k, Iₖ k, Zₖ k)` are mutually independent. -/
def Assumption4 (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) : Prop :=
  (IsLossIndicators I ∧ IsLossExpenditures Z ∧ (∀ p ω, G p ω = actualLoss I Z p ω)) ∧
  (∀ k, IsLossIndicators (Iₖ k) ∧ IsLossExpenditures (Zₖ k) ∧
    (∀ p ω, Gₖ k p ω = actualLoss (Iₖ k) (Zₖ k) p ω)) ∧
  (∀ k, IdentDistrib
    (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))
    (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) P P) ∧
  iIndep (assumption4Sigma N I Z G Iₖ Zₖ Gₖ) P

/-- Definitional equivalence for `Assumption4`. -/
theorem assumption4_def (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ)
    (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
    (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) :
    Assumption4 P N I Z G Iₖ Zₖ Gₖ ↔
      (IsLossIndicators I ∧ IsLossExpenditures Z ∧ (∀ p ω, G p ω = actualLoss I Z p ω)) ∧
      (∀ k, IsLossIndicators (Iₖ k) ∧ IsLossExpenditures (Zₖ k) ∧
        (∀ p ω, Gₖ k p ω = actualLoss (Iₖ k) (Zₖ k) p ω)) ∧
      (∀ k, IdentDistrib
        (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))
        (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) P P) ∧
      iIndep (assumption4Sigma N I Z G Iₖ Zₖ Gₖ) P :=
  Iff.rfl

/-- Direct constructor for `Assumption4`. -/
theorem Assumption4.mk {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (hI : IsLossIndicators I) (hZ : IsLossExpenditures Z)
    (hG : ∀ p ω, G p ω = actualLoss I Z p ω)
    (hIₖ : ∀ k, IsLossIndicators (Iₖ k)) (hZₖ : ∀ k, IsLossExpenditures (Zₖ k))
    (hGₖ : ∀ k p ω, Gₖ k p ω = actualLoss (Iₖ k) (Zₖ k) p ω)
    (hident : ∀ k, IdentDistrib
      (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))
      (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) P P)
    (hindep : iIndep (assumption4Sigma N I Z G Iₖ Zₖ Gₖ) P) :
    Assumption4 P N I Z G Iₖ Zₖ Gₖ :=
  ⟨⟨hI, hZ, hG⟩, fun k ↦ ⟨hIₖ k, hZₖ k, hGₖ k⟩, hident, hindep⟩

/-- Constructor for `Assumption4` from independence of `N` against the family of array triples
and mutual independence of that `Option ℕ`-indexed family. -/
theorem Assumption4.mk' {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (hI : IsLossIndicators I) (hZ : IsLossExpenditures Z)
    (hG : ∀ p ω, G p ω = actualLoss I Z p ω)
    (hIₖ : ∀ k, IsLossIndicators (Iₖ k)) (hZₖ : ∀ k, IsLossExpenditures (Zₖ k))
    (hGₖ : ∀ k p ω, Gₖ k p ω = actualLoss (Iₖ k) (Zₖ k) p ω)
    (hident : ∀ k, IdentDistrib
      (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))
      (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) P P)
    (hN : IndepFun (fun ω t ↦ N t ω)
      (fun ω x ↦ match x with
        | none => (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)
        | some k => (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) P)
    (harr : iIndepFun
      (fun (x : Option ℕ) ω ↦ match x with
        | none => (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)
        | some k => (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) P) :
    Assumption4 P N I Z G Iₖ Zₖ Gₖ := by
  refine Assumption4.mk hI hZ hG hIₖ hZₖ hGₖ hident ?_
  classical
  have hprob : IsProbabilityMeasure P := harr.isProbabilityMeasure
  rw [iIndep_iff]
  intro S s hs
  let S' : Finset (Option ℕ) := S.preimage some fun _ _ _ _ h ↦ Option.some_injective _ h
  let F : Option ℕ → Ω → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) := fun x ω ↦ match x with
    | none => (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)
    | some k => (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)
  have hs' : ∀ x ∈ S', MeasurableSet[MeasurableSpace.comap (F x) inferInstance] (s (some x)) := by
    intro x hx
    have hxS : some x ∈ S := Finset.mem_preimage.mp hx
    cases x with
    | none =>
      have h0 := hs (some none) hxS
      rwa [assumption4Sigma_some_none] at h0
    | some k =>
      have hk := hs (some (some k)) hxS
      rwa [assumption4Sigma_some_some] at hk
  have hsets : ∀ x ∈ S', ∃ T, MeasurableSet T ∧ F x ⁻¹' T = s (some x) :=
    fun x hx ↦ MeasurableSpace.measurableSet_comap.mp (hs' x hx)
  choose T₀ hT₀ using hsets
  let T : Option ℕ → Set ((ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) :=
    fun x ↦ if hx : x ∈ S' then T₀ x hx else Set.univ
  have hTm : ∀ x, MeasurableSet (T x) := fun x ↦ by
    dsimp only [T]
    split_ifs with hx
    · exact (hT₀ x hx).1
    · exact MeasurableSet.univ
  have hTeq : ∀ x ∈ S', s (some x) = F x ⁻¹' T x := fun x hx ↦ by
    simp only [T, hx, ↓reduceDIte]
    exact (hT₀ x hx).2.symm
  have hinter_some :
      (⋂ x ∈ S', s (some x)) = (fun ω x ↦ F x ω) ⁻¹' ((S' : Set (Option ℕ)).pi T) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h x hx
      change ω ∈ F x ⁻¹' T x
      rw [← hTeq x hx]
      exact h x hx
    · intro h x hx
      rw [hTeq x hx]
      exact h x hx
  have hpi_meas : MeasurableSet ((S' : Set (Option ℕ)).pi T) :=
    MeasurableSet.pi S'.countable_toSet fun x _ ↦ hTm x
  have hsplit : (⋂ i ∈ S, s i) =
      (if none ∈ S then s none else Set.univ) ∩ (⋂ x ∈ S', s (some x)) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨?_, fun x hx ↦ h (some x) (Finset.mem_preimage.mp hx)⟩
      split_ifs with h0
      · exact h none h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | none => simpa [hi] using h0
      | some x => exact h1 x (Finset.mem_preimage.mpr hi)
  have hmeas_none :
      MeasurableSet[MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance]
        (if none ∈ S then s none else Set.univ) := by
    split_ifs with h0
    · have hnone := hs none h0
      rwa [assumption4Sigma_none] at hnone
    · exact MeasurableSet.univ
  have hmeas_some : MeasurableSet[MeasurableSpace.comap (fun ω x ↦ F x ω) inferInstance]
      (⋂ x ∈ S', s (some x)) := by
    rw [hinter_some]
    exact ⟨_, hpi_meas, rfl⟩
  rw [hsplit, hN.meas_inter hmeas_none hmeas_some, harr.meas_biInter (fun x hx ↦ hs' x hx)]
  have hprod_S : (∏ i ∈ S, P (s i)) =
      P (if none ∈ S then s none else Set.univ) * ∏ x ∈ S', P (s (some x)) := by
    have hinj : ∀ a ∈ S', ∀ b ∈ S', some a = some b → a = b := fun _ _ _ _ h ↦
      Option.some_injective _ h
    have hpre_prod : (∏ x ∈ S', P (s (some x))) = ∏ i ∈ S'.image some, P (s i) := by
      rw [Finset.prod_image hinj]
    have himage_eq : S'.image some = S.erase none := by
      ext i
      simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Option.some_ne_none _, Finset.mem_preimage.mp hx⟩
      · rintro ⟨hi0, hiS⟩
        cases i with
        | none => contradiction
        | some x => exact ⟨x, Finset.mem_preimage.mpr hiS, rfl⟩
    rw [hpre_prod, himage_eq]
    split_ifs with h0
    · rw [Finset.mul_prod_erase S (fun i ↦ P (s i)) h0]
    · rw [Finset.erase_eq_of_notMem h0, measure_univ, one_mul]
  rw [hprod_S]

/-- Constructor for `Assumption4` from pairwise/indexed independence in a product-like
decomposition into `N`, `(G, I, Z)`, and `(Gₖ k, Iₖ k, Zₖ k)`. -/
theorem Assumption4.of_indepFun {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (hI : IsLossIndicators I) (hZ : IsLossExpenditures Z)
    (hG : ∀ p ω, G p ω = actualLoss I Z p ω)
    (hIₖ : ∀ k, IsLossIndicators (Iₖ k)) (hZₖ : ∀ k, IsLossExpenditures (Zₖ k))
    (hGₖ : ∀ k p ω, Gₖ k p ω = actualLoss (Iₖ k) (Zₖ k) p ω)
    (hident : ∀ k, IdentDistrib
      (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))
      (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) P P)
    (hN : IndepFun (fun ω t ↦ N t ω)
      (fun ω ↦ ((fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω),
        fun k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))) P)
    (h0 : IndepFun (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω))
      (fun ω k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) P)
    (hk : iIndepFun
      (fun k ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) P) :
    Assumption4 P N I Z G Iₖ Zₖ Gₖ := by
  have hprob : IsProbabilityMeasure P := hk.isProbabilityMeasure
  let F : Option ℕ → Ω → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) := fun x ω ↦ match x with
    | none => (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)
    | some k => (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)
  let equiv : ((ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) ×
      (ℕ → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) →
      Option ℕ → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) := fun p x ↦ match x with
    | none => p.1
    | some k => p.2 k
  have hequiv_meas : Measurable equiv := by
    refine Measurable.of_eval fun x ↦ ?_
    cases x with
    | none => exact measurable_fst
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  have hN' : IndepFun (fun ω t ↦ N t ω) (fun ω x ↦ F x ω) P := by
    have hcomp := hN.comp measurable_id hequiv_meas
    have hfun : (equiv ∘ fun ω ↦ ((fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω),
        fun k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))) =
        (fun ω x ↦ F x ω) := by
      funext ω x
      cases x <;> rfl
    rwa [hfun] at hcomp
  have harr : iIndepFun F P := by
    classical
    rw [iIndepFun_iff]
    intro S s hs
    let S₀ : Finset ℕ := S.preimage some fun _ _ _ _ h ↦ Option.some_injective _ h
    have hs₀ : ∀ k ∈ S₀,
        MeasurableSet[MeasurableSpace.comap (F (some k)) inferInstance] (s (some k)) := by
      intro k hkS
      exact hs (some k) (Finset.mem_preimage.mp hkS)
    have hsets : ∀ k ∈ S₀, ∃ T, MeasurableSet T ∧ F (some k) ⁻¹' T = s (some k) :=
      fun k hkS ↦ MeasurableSpace.measurableSet_comap.mp (hs₀ k hkS)
    choose T₀ hT₀ using hsets
    let T : ℕ → Set ((ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) :=
      fun k ↦ if hkS : k ∈ S₀ then T₀ k hkS else Set.univ
    have hTm : ∀ k, MeasurableSet (T k) := fun k ↦ by
      dsimp only [T]
      split_ifs with hkS
      · exact (hT₀ k hkS).1
      · exact MeasurableSet.univ
    have hTeq : ∀ k ∈ S₀, s (some k) = F (some k) ⁻¹' T k := fun k hkS ↦ by
      simp only [T, hkS, ↓reduceDIte]
      exact (hT₀ k hkS).2.symm
    have hinter_some :
        (⋂ k ∈ S₀, s (some k)) =
          (fun ω k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) ⁻¹'
            ((S₀ : Set ℕ).pi T) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      constructor
      · intro h k hkS
        change ω ∈ F (some k) ⁻¹' T k
        rw [← hTeq k hkS]
        exact h k hkS
      · intro h k hkS
        rw [hTeq k hkS]
        exact h k hkS
    have hsplit : (⋂ x ∈ S, s x) =
        (if none ∈ S then s none else Set.univ) ∩ (⋂ k ∈ S₀, s (some k)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨?_, fun k hkS ↦ h (some k) (Finset.mem_preimage.mp hkS)⟩
        split_ifs with h0mem
        · exact h none h0mem
        · trivial
      · rintro ⟨hA, hB⟩ x hx
        cases x with
        | none => simpa [hx] using hA
        | some k => exact hB k (Finset.mem_preimage.mpr hx)
    have hmeasA :
        MeasurableSet[MeasurableSpace.comap
            (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) inferInstance]
          (if none ∈ S then s none else Set.univ) := by
      split_ifs with h0mem
      · simpa [F] using hs none h0mem
      · exact MeasurableSet.univ
    have hmeasB :
        MeasurableSet[MeasurableSpace.comap
            (fun ω k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) inferInstance]
          (⋂ k ∈ S₀, s (some k)) := by
      rw [hinter_some]
      exact ⟨_, MeasurableSet.pi S₀.countable_toSet fun k _ ↦ hTm k, rfl⟩
    rw [hsplit, h0.meas_inter hmeasA hmeasB, hk.meas_biInter (fun k hkS ↦ hs₀ k hkS)]
    have hpre_prod : (∏ k ∈ S₀, P (s (some k))) = ∏ x ∈ S₀.image some, P (s x) := by
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
    have himage_eq : S₀.image some = S.erase none := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨k, hkS, rfl⟩
        exact ⟨Option.some_ne_none _, Finset.mem_preimage.mp hkS⟩
      · rintro ⟨hx0, hxS⟩
        cases x with
        | none => contradiction
        | some k => exact ⟨k, Finset.mem_preimage.mpr hxS, rfl⟩
    rw [hpre_prod, himage_eq]
    split_ifs with h0mem
    · rw [Finset.mul_prod_erase S (fun x ↦ P (s x)) h0mem]
    · rw [Finset.erase_eq_of_notMem h0mem, measure_univ, one_mul]
  exact Assumption4.mk' hI hZ hG hIₖ hZₖ hGₖ hident hN' harr

section Assumption4API

variable {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

/-- `IsLossIndicators I` from `Assumption4`. -/
theorem Assumption4.isLossIndicators (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    IsLossIndicators I :=
  h.1.1

/-- `IsLossExpenditures Z` from `Assumption4`. -/
theorem Assumption4.isLossExpenditures (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    IsLossExpenditures Z :=
  h.1.2.1

/-- Loss relation `G = actualLoss I Z` from `Assumption4`. -/
theorem Assumption4.eq_actualLoss (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (p : ℕ × ℕ) (ω : Ω) : G p ω = actualLoss I Z p ω :=
  h.1.2.2 p ω

/-- `IsLossIndicators (Iₖ k)` from `Assumption4`. -/
theorem Assumption4.isLossIndicators_copy (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (k : ℕ) :
    IsLossIndicators (Iₖ k) :=
  (h.2.1 k).1

/-- `IsLossExpenditures (Zₖ k)` from `Assumption4`. -/
theorem Assumption4.isLossExpenditures_copy (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (k : ℕ) :
    IsLossExpenditures (Zₖ k) :=
  (h.2.1 k).2.1

/-- Loss relation `Gₖ k = actualLoss (Iₖ k) (Zₖ k)` from `Assumption4`. -/
theorem Assumption4.eq_actualLoss_copy (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (k : ℕ) (p : ℕ × ℕ) (ω : Ω) : Gₖ k p ω = actualLoss (Iₖ k) (Zₖ k) p ω :=
  (h.2.1 k).2.2 p ω

/-- Measurability of the prototype loss array `G` from `Assumption4`. -/
theorem Assumption4.measurable_prototype (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (p : ℕ × ℕ) : Measurable (G p) := by
  have hfun : G p = actualLoss I Z p := funext fun ω ↦ h.eq_actualLoss p ω
  rw [hfun]
  exact measurable_actualLoss (h.isLossIndicators.measurable p) (h.isLossExpenditures.measurable p)

/-- Measurability of every copy loss array `Gₖ k` from `Assumption4`. -/
theorem Assumption4.measurable_copy (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (k : ℕ) (p : ℕ × ℕ) : Measurable (Gₖ k p) := by
  have hfun : Gₖ k p = actualLoss (Iₖ k) (Zₖ k) p := funext fun ω ↦ h.eq_actualLoss_copy k p ω
  rw [hfun]
  exact measurable_actualLoss
    ((h.isLossIndicators_copy k).measurable p) ((h.isLossExpenditures_copy k).measurable p)

/-- Nonnegativity of the prototype loss array `G` from `Assumption4`. -/
theorem Assumption4.nonneg_prototype (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (p : ℕ × ℕ) (ω : Ω) : 0 ≤ G p ω := by
  rw [h.eq_actualLoss p ω]
  exact actualLoss_nonneg (h.isLossExpenditures.nonneg p ω)

/-- Nonnegativity of every copy loss array `Gₖ k` from `Assumption4`. -/
theorem Assumption4.nonneg_copy (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (k : ℕ) (p : ℕ × ℕ) (ω : Ω) : 0 ≤ Gₖ k p ω := by
  rw [h.eq_actualLoss_copy k p ω]
  exact actualLoss_nonneg ((h.isLossExpenditures_copy k).nonneg p ω)

/-- Identical distribution of each copy triple `(Gₖ k, Iₖ k, Zₖ k)` and `(G, I, Z)`. -/
theorem Assumption4.identDistrib_triple (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (k : ℕ) :
    IdentDistrib
      (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω))
      (fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) P P :=
  h.2.2.1 k

/-- Identical distribution of each copy loss array `Gₖ k` and `G`. -/
theorem Assumption4.identDistrib_lossArray (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (k : ℕ) :
    IdentDistrib (fun ω p ↦ Gₖ k p ω) (fun ω p ↦ G p ω) P P :=
  (h.identDistrib_triple k).comp measurable_fst

/-- Entrywise identical distribution of `Gₖ k p` and `G p`. -/
theorem Assumption4.identDistrib_copy (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (k : ℕ) (p : ℕ × ℕ) : IdentDistrib (Gₖ k p) (G p) P P :=
  (h.identDistrib_lossArray k).comp (measurable_pi_apply p)

/-- `IsProbabilityMeasure P` deduced from `Assumption4`. -/
theorem Assumption4.isProbabilityMeasure (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    IsProbabilityMeasure P :=
  h.2.2.2.isProbabilityMeasure

/-- Mutual independence of the sequence of array triples `(Gₖ k, Iₖ k, Zₖ k)` under `Assumption4`.
-/
theorem Assumption4.iIndepFun_triple (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    iIndepFun
      (fun k ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) P := by
  rw [iIndepFun_iff_iIndep]
  have hind := h.2.2.2.precomp (g := fun k : ℕ ↦ some (some k))
    (fun a b hab ↦ by simpa using hab)
  have heq : (assumption4Sigma N I Z G Iₖ Zₖ Gₖ ∘ fun k : ℕ ↦ some (some k)) =
      (fun k ↦ MeasurableSpace.comap
        (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) inferInstance) := by
    funext k
    exact assumption4Sigma_some_some N I Z G Iₖ Zₖ Gₖ k
  rwa [heq] at hind

/-- Mutual independence of the sequence of loss arrays `Gₖ k` under `Assumption4`. -/
theorem Assumption4.iIndepFun_lossArrays (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    iIndepFun (fun k ω p ↦ Gₖ k p ω) P :=
  (h.iIndepFun_triple).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

private theorem indep_comap_iSup_of_iIndep {ι : Type*}
    {m : Option (Option ι) → MeasurableSpace Ω}
    (h_indep : iIndep m P)
    (hm : ∀ k : ι, m (some (some k)) ≤ (inferInstance : MeasurableSpace Ω)) :
    Indep (m none) (⨆ k : ι, m (some (some k))) P := by
  classical
  have hprob : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rw [Indep_iff]
  intro t1 t2 ht1 ht2
  have hm' : (⨆ k : ι, m (some (some k))) ≤ (inferInstance : MeasurableSpace Ω) := iSup_le hm
  have hm'_gen : (⨆ k : ι, m (some (some k))) = MeasurableSpace.generateFrom
      (piiUnionInter (fun k : ι ↦ {s | MeasurableSet[m (some (some k))] s}) Set.univ) := by
    rw [generateFrom_piiUnionInter_measurableSet (fun k ↦ m (some (some k))) Set.univ]
    simp
  have hC_pi : IsPiSystem
      (piiUnionInter (fun k : ι ↦ {s | MeasurableSet[m (some (some k))] s}) Set.univ) :=
    isPiSystem_piiUnionInter _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m _)) _
  have hμ₁_fin :
      @IsFiniteMeasure Ω (⨆ k : ι, m (some (some k))) ((P.restrict t1).trim hm') := by
    refine @IsFiniteMeasure.mk Ω (⨆ k : ι, m (some (some k))) _ ?_
    rw [trim_measurableSet_eq hm' (@MeasurableSet.univ Ω _),
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_lt_top P t1
  have h_univ :
      ((P.restrict t1).trim hm') Set.univ = ((P t1 • P).trim hm') Set.univ := by
    rw [trim_measurableSet_eq hm' (@MeasurableSet.univ Ω _),
      trim_measurableSet_eq hm' (@MeasurableSet.univ Ω _),
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hC_eq : ∀ s ∈ piiUnionInter (fun k : ι ↦ {s | MeasurableSet[m (some (some k))] s})
      Set.univ, ((P.restrict t1).trim hm') s = ((P t1 • P).trim hm') s := by
    rintro s ⟨p, -, f, hf, rfl⟩
    have hsm' : @MeasurableSet Ω (⨆ k : ι, m (some (some k))) (⋂ k ∈ p, f k) := by
      refine @MeasurableSet.biInter Ω ι (⨆ k : ι, m (some (some k))) f (fun k ↦ k ∈ p)
        p.countable_toSet fun k hk ↦ ?_
      exact le_iSup (fun i ↦ m (some (some i))) k _ (hf k hk)
    have hs_meas : MeasurableSet (⋂ k ∈ p, f k) := hm' _ hsm'
    rw [trim_measurableSet_eq hm' hsm', trim_measurableSet_eq hm' hsm',
      Measure.restrict_apply hs_meas, smul_apply, smul_eq_mul]
    let S : Finset (Option (Option ι)) :=
      insert none (p.image (some ∘ some))
    let g : Option (Option ι) → Set Ω
      | none => t1
      | some none => Set.univ
      | some (some k) => if k ∈ p then f k else Set.univ
    have hg_meas : ∀ i ∈ S, MeasurableSet[m i] (g i) := by
      intro i hi
      cases i with
      | none => exact ht1
      | some x =>
        cases x with
        | none => exact MeasurableSet.univ
        | some k =>
          dsimp only [g]
          split_ifs with hk
          · exact hf k hk
          · exact MeasurableSet.univ
    have hinter_eq : (⋂ k ∈ p, f k) ∩ t1 = ⋂ i ∈ S, g i := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert,
        Finset.mem_image, Function.comp_apply, S]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases hi with rfl | ⟨k, hk, rfl⟩
        · exact h2
        · simpa [g, hk] using h1 k hk
      · intro h
        refine ⟨fun k hk ↦ ?_, h none (Or.inl rfl)⟩
        simpa [g, hk] using h (some (some k)) (Or.inr ⟨k, hk, rfl⟩)
    have hp_meas : P (⋂ k ∈ p, f k) = ∏ k ∈ p, P (f k) := by
      have hinj : ∀ a ∈ p, ∀ b ∈ p,
          ((some ∘ some : ι → Option (Option ι)) a = (some ∘ some) b) → a = b := by
        intro a _ b _ hab
        simpa using hab
      have hsub : (⋂ k ∈ p, f k) = ⋂ i ∈ p.image (some ∘ some), g i := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_image, Function.comp_apply]
        constructor
        · rintro h _ ⟨k, hk, rfl⟩
          simpa [g, hk] using h k hk
        · intro h k hk
          simpa [g, hk] using h (some (some k)) ⟨k, hk, rfl⟩
      rw [hsub, h_indep.meas_biInter (fun i hi ↦ hg_meas i (Finset.mem_insert_of_mem hi)),
        Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [g, hk]
    have hnone_notMem : none ∉ p.image (some ∘ some) := by
      simp
    rw [hinter_eq, h_indep.meas_biInter hg_meas, Finset.prod_insert hnone_notMem]
    have hinj : ∀ a ∈ p, ∀ b ∈ p,
        ((some ∘ some : ι → Option (Option ι)) a = (some ∘ some) b) → a = b := by
      intro a _ b _ hab
      simpa using hab
    rw [Finset.prod_image hinj]
    have hprod_eq : (∏ x ∈ p, P (g ((some ∘ some) x))) = ∏ k ∈ p, P (f k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [g, hk]
    rw [hprod_eq, ← hp_meas]
  have hμ_eq : (P.restrict t1).trim hm' = (P t1 • P).trim hm' :=
    @ext_of_generate_finite Ω (⨆ k : ι, m (some (some k)))
      ((P.restrict t1).trim hm') ((P t1 • P).trim hm')
      (piiUnionInter (fun k : ι ↦ {s | MeasurableSet[m (some (some k))] s}) Set.univ)
      hm'_gen hC_pi hμ₁_fin hC_eq h_univ
  have ht2_eq :=
    congr_arg (fun (μ : @Measure Ω (⨆ k : ι, m (some (some k)))) ↦ μ t2) hμ_eq
  rw [trim_measurableSet_eq hm' ht2, trim_measurableSet_eq hm' ht2,
    Measure.restrict_apply (hm' _ ht2), smul_apply, smul_eq_mul, Set.inter_comm] at ht2_eq
  exact ht2_eq

/-- Independence of the counting process `N` and the sequence of copy triples under `Assumption4`.
-/
theorem Assumption4.indepFun_counting_copies (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    IndepFun (fun ω t ↦ N t ω)
      (fun ω k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) P := by
  rw [IndepFun_iff_Indep]
  have hpi : MeasurableSpace.comap
      (fun ω k ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) inferInstance =
      ⨆ k : ℕ, assumption4Sigma N I Z G Iₖ Zₖ Gₖ (some (some k)) := by
    change MeasurableSpace.comap _
        (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → _ ↦ x k) inferInstance) = _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hpi]
  refine indep_comap_iSup_of_iIndep h.2.2.2 fun k ↦ ?_
  rw [assumption4Sigma_some_some]
  have hm_copy : Measurable
      (fun ω ↦ (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)) := by
    refine Measurable.prodMk (Measurable.of_eval fun p ↦ h.measurable_copy k p) ?_
    exact Measurable.prodMk
      (Measurable.of_eval fun p ↦ (h.isLossIndicators_copy k).measurable p)
      (Measurable.of_eval fun p ↦ (h.isLossExpenditures_copy k).measurable p)
  exact hm_copy.comap_le

/-- Independence of the counting process `N` and the sequence of loss arrays `Gₖ` under
`Assumption4`. -/
theorem Assumption4.indepFun_counting_lossArrays (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) :
    IndepFun (fun ω t ↦ N t ω) (fun ω k p ↦ Gₖ k p ω) P := by
  let proj : (ℕ → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) → ℕ → ℕ × ℕ → ℝ :=
    fun x k ↦ (x k).1
  have hproj : Measurable proj :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  exact (h.indepFun_counting_copies).comp measurable_id hproj

/-- Every copy `Gₖ k` is jointly exchangeable if `G` satisfies `Assumption1` and `Assumption4`
holds. -/
theorem Assumption4.jointlyExchangeable_copy (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h1 : Assumption1 P G) (k : ℕ) :
    TauCeti.Probability.JointlyExchangeable P (Gₖ k) := by
  have hid := (h4.identDistrib_lossArray k).map_eq
  have hm_copy : ∀ p, AEMeasurable (Gₖ k p) P := fun p ↦ (h4.measurable_copy k p).aemeasurable
  have hm_proto : ∀ p, AEMeasurable (G p) P := fun p ↦ (h1.measurable p).aemeasurable
  rw [← TauCeti.Probability.jointlyExchangeable_map_iff hm_copy, hid,
    TauCeti.Probability.jointlyExchangeable_map_iff hm_proto]
  exact h1.jointlyExchangeable

/-- Every copy `Gₖ k` is jointly dissociated if `G` satisfies `Assumption2` and `Assumption4`
holds. -/
theorem Assumption4.jointlyDissociated_copy (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h2 : Assumption2 P G) (k : ℕ) :
    TauCeti.Probability.JointlyDissociated P (Gₖ k) := by
  have hprob : IsProbabilityMeasure P := h4.isProbabilityMeasure
  rw [TauCeti.Probability.jointlyDissociated_iff]
  intro e e' hdisj
  let Φ : (ℕ → ℕ) → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := fun f x p ↦ x (f p.1, f p.2)
  have hΦ : ∀ f, Measurable (Φ f) := fun f ↦
    Measurable.of_eval fun p ↦ measurable_pi_apply (f p.1, f p.2)
  have hpair : IdentDistrib
      (fun ω ↦ (fun (p : ℕ × ℕ) ↦ G (e p.1, e p.2) ω, fun (p : ℕ × ℕ) ↦ G (e' p.1, e' p.2) ω))
      (fun ω ↦ (fun (p : ℕ × ℕ) ↦ Gₖ k (e p.1, e p.2) ω,
        fun (p : ℕ × ℕ) ↦ Gₖ k (e' p.1, e' p.2) ω)) P P :=
    (h4.identDistrib_lossArray k).symm.comp ((hΦ e).prodMk (hΦ e'))
  exact indepFun_of_identDistrib_pair
    (TauCeti.Probability.jointlyDissociated_iff.mp h2.jointlyDissociated e e' hdisj) hpair

/-- Every entry `Gₖ k p` lies in `L²(P)` under `Assumption1` and `Assumption4`. -/
theorem Assumption4.memLp_copy (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h1 : Assumption1 P G) (k : ℕ) (p : ℕ × ℕ) :
    MemLp (Gₖ k p) 2 P :=
  (h4.identDistrib_copy k p).symm.memLp_snd (h1.memLp p)

end Assumption4API

end Assumption4Defs

/-! ## Dynamic and Fixed-Count Losses -/

/-- Accumulated loss incurred by entity `p.1` due to entity `p.2` up to time `t`. -/
noncomputable def pairLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (p : ℕ × ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (N t ω), Gₖ k p ω

/-- Unfolding identity for `pairLoss`. -/
theorem pairLoss_def (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (p : ℕ × ℕ) (t : ℝ≥0) (ω : Ω) :
    pairLoss Gₖ N p t ω = ∑ k ∈ Finset.range (N t ω), Gₖ k p ω := by
  rfl

/-- Total loss experienced by entity `i` across a portfolio of size `n` up to time `t`. -/
noncomputable def entityLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (i n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, pairLoss Gₖ N (i, j) t ω

/-- Unfolding identity for `entityLoss`. -/
theorem entityLoss_def (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (i n : ℕ) (t : ℝ≥0) (ω : Ω) :
    entityLoss Gₖ N i n t ω = ∑ j ∈ Finset.range n, pairLoss Gₖ N (i, j) t ω := by
  rfl

/-- Total portfolio loss up to time `t` for portfolio size `n`. -/
noncomputable def totalLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, entityLoss Gₖ N i n t ω

/-- Unfolding identity for `totalLoss`. -/
theorem totalLoss_def (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    totalLoss Gₖ N n t ω = ∑ i ∈ Finset.range n, entityLoss Gₖ N i n t ω := by
  rfl

/-- Total portfolio loss incurred during loss event `k` for portfolio size `n`. -/
noncomputable def eventLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Gₖ k (i, j) ω

/-- Unfolding identity for `eventLoss`. -/
theorem eventLoss_def (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    eventLoss Gₖ n k ω = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Gₖ k (i, j) ω := by
  rfl

/-- Accumulated loss for pair `p` over a fixed number `m` of loss events. -/
noncomputable def fixedCountPairLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ)
    (p : ℕ × ℕ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range m, Gₖ k p ω

/-- Unfolding identity for `fixedCountPairLoss`. -/
theorem fixedCountPairLoss_def (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ)
    (p : ℕ × ℕ) (m : ℕ) (ω : Ω) :
    fixedCountPairLoss Gₖ p m ω = ∑ k ∈ Finset.range m, Gₖ k p ω := by
  rfl

/-- Total portfolio loss for portfolio size `n` over a fixed number `m` of loss events. -/
noncomputable def fixedCountTotalLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, fixedCountPairLoss Gₖ (i, j) m ω

/-- Unfolding identity for `fixedCountTotalLoss`. -/
theorem fixedCountTotalLoss_def (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    fixedCountTotalLoss Gₖ n m ω =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, fixedCountPairLoss Gₖ (i, j) m ω := by
  rfl

/-- Total number of claims in a portfolio of size `n` up to time `t`. -/
def claimCount (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range (N t ω), ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Iₖ k (i, j) ω

/-- Unfolding identity for `claimCount`. -/
theorem claimCount_def (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    claimCount Iₖ N n t ω =
      ∑ k ∈ Finset.range (N t ω), ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Iₖ k (i, j) ω := by
  rfl

/-- Expression of `totalLoss` as a random sum of event losses `eventLoss`. -/
theorem totalLoss_eq_sum_eventLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    totalLoss Gₖ N n t ω = ∑ k ∈ Finset.range (N t ω), eventLoss Gₖ n k ω := by
  simp only [totalLoss, entityLoss, pairLoss, eventLoss]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (N t ω), Gₖ k (i, j) ω) =
        ∑ k ∈ Finset.range (N t ω), ∑ j ∈ Finset.range n, Gₖ k (i, j) ω :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Expression of `fixedCountTotalLoss` as a sum of event losses `eventLoss`. -/
theorem fixedCountTotalLoss_eq_sum_eventLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    fixedCountTotalLoss Gₖ n m ω = ∑ k ∈ Finset.range m, eventLoss Gₖ n k ω := by
  simp only [fixedCountTotalLoss, fixedCountPairLoss, eventLoss]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range m, Gₖ k (i, j) ω) =
        ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range n, Gₖ k (i, j) ω :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Identification of `totalLoss` with `fixedCountTotalLoss` evaluated at `N t ω`. -/
theorem totalLoss_eq_fixedCountTotalLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    totalLoss Gₖ N n t ω = fixedCountTotalLoss Gₖ n (N t ω) ω :=
  (totalLoss_eq_sum_eventLoss Gₖ N n t ω).trans
    (fixedCountTotalLoss_eq_sum_eventLoss Gₖ n (N t ω) ω).symm

/-- Identification of `pairLoss` with `fixedCountPairLoss` evaluated at `N t ω`. -/
theorem pairLoss_eq_fixedCountPairLoss (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (p : ℕ × ℕ) (t : ℝ≥0) (ω : Ω) :
    pairLoss Gₖ N p t ω = fixedCountPairLoss Gₖ p (N t ω) ω := by
  rfl

section MeasurableLosses

variable [MeasurableSpace Ω]

/-- Measurability of `eventLoss`. -/
theorem measurable_eventLoss {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ} {k : ℕ}
    (hG : ∀ p, Measurable (Gₖ k p)) (n : ℕ) :
    Measurable (eventLoss Gₖ n k) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hG (i, j)

/-- Measurability of `fixedCountPairLoss`. -/
theorem measurable_fixedCountPairLoss {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ} {p : ℕ × ℕ}
    (hG : ∀ k, Measurable (Gₖ k p)) (m : ℕ) :
    Measurable (fixedCountPairLoss Gₖ p m) :=
  Finset.measurable_sum _ fun k _ ↦ hG k

/-- Measurability of `fixedCountTotalLoss`. -/
theorem measurable_fixedCountTotalLoss {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (hG : ∀ k p, Measurable (Gₖ k p)) (n m : ℕ) :
    Measurable (fixedCountTotalLoss Gₖ n m) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_fixedCountPairLoss (fun k ↦ hG k (i, j)) m

/-- Measurability of `pairLoss`. -/
theorem measurable_pairLoss {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ}
    {p : ℕ × ℕ} {t : ℝ≥0} (hG : ∀ k, Measurable (Gₖ k p)) (hN : Measurable (N t)) :
    Measurable (pairLoss Gₖ N p t) := by
  intro s hs
  have hpre : pairLoss Gₖ N p t ⁻¹' s =
      ⋃ m : ℕ, (N t ⁻¹' {m}) ∩ (fixedCountPairLoss Gₖ p m ⁻¹' s) := by
    ext ω
    simp [pairLoss_eq_fixedCountPairLoss]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (hN (MeasurableSet.singleton m)).inter ((measurable_fixedCountPairLoss hG m) hs)

/-- Measurability of `entityLoss`. -/
theorem measurable_entityLoss {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0}
    (hG : ∀ k p, Measurable (Gₖ k p)) (hN : Measurable (N t)) (i n : ℕ) :
    Measurable (entityLoss Gₖ N i n t) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_pairLoss (fun k ↦ hG k (i, j)) hN

/-- Measurability of `totalLoss`. -/
theorem measurable_totalLoss {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0}
    (hG : ∀ k p, Measurable (Gₖ k p)) (hN : Measurable (N t)) (n : ℕ) :
    Measurable (totalLoss Gₖ N n t) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_entityLoss hG hN i n

/-- Measurability of `claimCount`. -/
theorem measurable_claimCount {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {N : ℝ≥0 → Ω → ℕ} {t : ℝ≥0}
    (hI : ∀ k p, Measurable (Iₖ k p)) (hN : Measurable (N t)) (n : ℕ) :
    Measurable (claimCount Iₖ N n t) := by
  intro s hs
  let f : ℕ → Ω → ℕ := fun m ω ↦
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Iₖ k (i, j) ω
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦
    Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hI k (i, j)
  have hpre : claimCount Iₖ N n t ⁻¹' s = ⋃ m : ℕ, (N t ⁻¹' {m}) ∩ (f m ⁻¹' s) := by
    ext ω
    simp [claimCount, f]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (hN (MeasurableSet.singleton m)).inter ((hf_meas m) hs)

section LossIndependence

variable {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

/-- Mutual independence of the event-loss sequence `k ↦ eventLoss Gₖ n k` under `Assumption4`. -/
theorem Assumption4.iIndepFun_eventLoss (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n : ℕ) :
    iIndepFun (fun k ω ↦ eventLoss Gₖ n k ω) P := by
  let φ : ℕ → (ℕ × ℕ → ℝ) → ℝ :=
    fun _ x ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x (i, j)
  have hφ : ∀ k, Measurable (φ k) := fun _ ↦
    Finset.measurable_sum (Finset.range n) fun i _ ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply (i, j)
  exact (h.iIndepFun_lossArrays).comp φ hφ

/-- Each event loss `eventLoss Gₖ n k` has the same distribution as the prototype portfolio sum.
-/
theorem Assumption4.identDistrib_eventLoss (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n k : ℕ) :
    IdentDistrib (eventLoss Gₖ n k)
      (fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω) P P := by
  let φ : (ℕ × ℕ → ℝ) → ℝ :=
    fun x ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x (i, j)
  have hφ : Measurable φ :=
    Finset.measurable_sum (Finset.range n) fun i _ ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply (i, j)
  exact (h.identDistrib_lossArray k).comp hφ

/-- Independence of `N t` and the event-loss sequence `k ↦ eventLoss Gₖ n k` under `Assumption4`.
-/
theorem Assumption4.indepFun_counting_eventLoss (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) :
    IndepFun (fun ω ↦ N t ω) (fun ω k ↦ eventLoss Gₖ n k ω) P := by
  let ψ : (ℕ → ℕ × ℕ → ℝ) → ℕ → ℝ :=
    fun x k ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x k (i, j)
  have hψ : Measurable ψ :=
    Measurable.of_eval fun k ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        Finset.measurable_sum (Finset.range n) fun j _ ↦
          (measurable_pi_apply (i, j)).comp (measurable_pi_apply k)
  exact (h.indepFun_counting_lossArrays).comp (measurable_pi_apply t) hψ

/-- Each `eventLoss Gₖ n k` lies in `L²(P)` under `Assumption1` and `Assumption4`. -/
theorem Assumption4.memLp_eventLoss (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h1 : Assumption1 P G) (n k : ℕ) :
    MemLp (eventLoss Gₖ n k) 2 P := by
  have hsum : eventLoss Gₖ n k =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Gₖ k (i, j) := by
    ext ω
    simp [eventLoss]
  rw [hsum]
  refine memLp_finsetSum' _ fun i _ ↦ memLp_finsetSum' _ fun j _ ↦ ?_
  exact h4.memLp_copy h1 k (i, j)

/-- Each `fixedCountTotalLoss Gₖ n m` lies in `L²(P)` under `Assumption1` and `Assumption4`. -/
theorem Assumption4.memLp_fixedCountTotalLoss (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h1 : Assumption1 P G) (n m : ℕ) :
    MemLp (fixedCountTotalLoss Gₖ n m) 2 P := by
  have hsum : fixedCountTotalLoss Gₖ n m = ∑ k ∈ Finset.range m, eventLoss Gₖ n k := by
    ext ω
    simp [fixedCountTotalLoss_eq_sum_eventLoss]
  rw [hsum]
  exact memLp_finsetSum' _ fun k _ ↦ h4.memLp_eventLoss h1 n k

end LossIndependence

/-! ## Moments and Normal Mixture -/

/-- Mean number of loss events up to time `t`. -/
noncomputable def muN (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) : ℝ :=
  ∫ ω, (N t ω : ℝ) ∂P

/-- Unfolding identity for `muN`. -/
theorem muN_def (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) :
    muN P N t = ∫ ω, (N t ω : ℝ) ∂P := by
  rfl

/-- Variance of the number of loss events up to time `t`. -/
noncomputable def sigmaNSq (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) : ℝ :=
  variance (fun ω ↦ (N t ω : ℝ)) P

/-- Unfolding identity for `sigmaNSq`. -/
theorem sigmaNSq_def (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) :
    sigmaNSq P N t = variance (fun ω ↦ (N t ω : ℝ)) P := by
  rfl

/-- Nonnegativity of `sigmaNSq`. -/
theorem sigmaNSq_nonneg (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) :
    0 ≤ sigmaNSq P N t :=
  variance_nonneg _ _

/-- Expected single-event portfolio loss for portfolio size `n`. -/
noncomputable def muL (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω) ∂P

/-- Unfolding identity for `muL`. -/
theorem muL_def (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) (n : ℕ) :
    muL P G n = ∫ ω, (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω) ∂P := by
  rfl

/-- Variance of the single-event portfolio loss for portfolio size `n`. -/
noncomputable def sigmaLSq (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  variance (fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω) P

/-- Unfolding identity for `sigmaLSq`. -/
theorem sigmaLSq_def (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) (n : ℕ) :
    sigmaLSq P G n =
      variance (fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω) P := by
  rfl

/-- Nonnegativity of `sigmaLSq`. -/
theorem sigmaLSq_nonneg (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) (n : ℕ) :
    0 ≤ sigmaLSq P G n :=
  variance_nonneg _ _

/-- Expected total portfolio loss up to time `t` for portfolio size `n`. -/
noncomputable def muS (P : Measure Ω) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) : ℝ :=
  ∫ ω, totalLoss Gₖ N n t ω ∂P

/-- Unfolding identity for `muS`. -/
theorem muS_def (P : Measure Ω) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) :
    muS P Gₖ N n t = ∫ ω, totalLoss Gₖ N n t ω ∂P := by
  rfl

/-- Variance of the total portfolio loss up to time `t` for portfolio size `n`. -/
noncomputable def sigmaSSq (P : Measure Ω) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) : ℝ :=
  variance (totalLoss Gₖ N n t) P

/-- Unfolding identity for `sigmaSSq`. -/
theorem sigmaSSq_def (P : Measure Ω) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) :
    sigmaSSq P Gₖ N n t = variance (totalLoss Gₖ N n t) P := by
  rfl

/-- Nonnegativity of `sigmaSSq`. -/
theorem sigmaSSq_nonneg (P : Measure Ω) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) :
    0 ≤ sigmaSSq P Gₖ N n t :=
  variance_nonneg _ _

/-- Asymptotic cubic variance coefficient `τ²` of the single-event portfolio loss `L₁(n)`. -/
noncomputable def tauSq (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) : ℝ :=
  cov[G (0, 1), G (0, 2); P] + cov[G (0, 1), G (2, 0); P] +
    cov[G (1, 0), G (0, 2); P] + cov[G (1, 0), G (2, 0); P]

/-- Unfolding identity for `tauSq`. -/
theorem tauSq_def (P : Measure Ω) (G : ℕ × ℕ → Ω → ℝ) :
    tauSq P G = cov[G (0, 1), G (0, 2); P] + cov[G (0, 1), G (2, 0); P] +
      cov[G (1, 0), G (0, 2); P] + cov[G (1, 0), G (2, 0); P] := by
  rfl

section MomentsAPI

variable {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

/-- Expected value of each event loss `eventLoss Gₖ n k` equals `muL P G n`. -/
theorem Assumption4.integral_eventLoss_eq_muL (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ) (n k : ℕ) :
    ∫ ω, eventLoss Gₖ n k ω ∂P = muL P G n :=
  (h.identDistrib_eventLoss n k).integral_eq

/-- Variance of each event loss `eventLoss Gₖ n k` equals `sigmaLSq P G n`. -/
theorem Assumption4.variance_eventLoss_eq_sigmaLSq (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n k : ℕ) :
    variance (eventLoss Gₖ n k) P = sigmaLSq P G n :=
  (h.identDistrib_eventLoss n k).variance_eq

/-- Expected value of `fixedCountTotalLoss Gₖ n m` equals `m * muL P G n`. -/
theorem Assumption4.integral_fixedCountTotalLoss_eq (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h1 : Assumption1 P G) (n m : ℕ) :
    ∫ ω, fixedCountTotalLoss Gₖ n m ω ∂P = (m : ℝ) * muL P G n := by
  have := h.isProbabilityMeasure
  simp_rw [fixedCountTotalLoss_eq_sum_eventLoss]
  rw [integral_finsetSum _ fun k _ ↦ (h.memLp_eventLoss h1 n k).integrable one_le_two]
  simp_rw [h.integral_eventLoss_eq_muL n]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Variance of `fixedCountTotalLoss Gₖ n m` equals `m * sigmaLSq P G n`. -/
theorem Assumption4.variance_fixedCountTotalLoss_eq (h : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (h1 : Assumption1 P G) (n m : ℕ) :
    variance (fixedCountTotalLoss Gₖ n m) P = (m : ℝ) * sigmaLSq P G n := by
  have hfun : fixedCountTotalLoss Gₖ n m = ∑ k ∈ Finset.range m, eventLoss Gₖ n k := by
    ext ω
    simp [fixedCountTotalLoss_eq_sum_eventLoss]
  rw [hfun, IndepFun.variance_sum (fun k _ ↦ h.memLp_eventLoss h1 n k)
    (fun j _ k _ hjk ↦ (h.iIndepFun_eventLoss n).indepFun hjk)]
  simp_rw [h.variance_eventLoss_eq_sigmaLSq n]
  simp [Finset.sum_const, nsmul_eq_mul]

end MomentsAPI

end MeasurableLosses

/-- Scale-location mixture of Gaussian distributions `m ↦ gaussianReal (m * μ) (m • σSq)`
with mixing distribution `ν : Measure ℕ`. -/
noncomputable def normalMixture (ν : Measure ℕ) (μ : ℝ) (σSq : ℝ≥0) : Measure ℝ :=
  ν.bind (fun m : ℕ ↦ gaussianReal ((m : ℝ) * μ) (m • σSq))

/-- Unfolding identity for `normalMixture`. -/
theorem normalMixture_def (ν : Measure ℕ) (μ : ℝ) (σSq : ℝ≥0) :
    normalMixture ν μ σSq = ν.bind (fun m : ℕ ↦ gaussianReal ((m : ℝ) * μ) (m • σSq)) := by
  rfl

/-- A normal mixture with a probability mixing measure is a probability measure. -/
instance instIsProbabilityMeasureNormalMixture (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : ℝ) (σSq : ℝ≥0) :
    IsProbabilityMeasure (normalMixture ν μ σSq) := by
  constructor
  rw [normalMixture,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

/-- Evaluation of `normalMixture` on a measurable set as a Lebesgue integral. -/
theorem normalMixture_apply (ν : Measure ℕ) (μ : ℝ) (σSq : ℝ≥0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    normalMixture ν μ σSq s = ∫⁻ m : ℕ, gaussianReal ((m : ℝ) * μ) (m • σSq) s ∂ν :=
  Measure.bind_apply hs (measurable_of_countable _).aemeasurable

/-- Evaluation of `normalMixture` on a measurable set as an infinite series. -/
theorem normalMixture_apply_eq_tsum (ν : Measure ℕ) (μ : ℝ) (σSq : ℝ≥0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    normalMixture ν μ σSq s = ∑' m : ℕ, ν {m} * gaussianReal ((m : ℝ) * μ) (m • σSq) s := by
  rw [normalMixture_apply ν μ σSq hs, lintegral_countable']
  exact tsum_congr fun m ↦ mul_comm _ _

/-- Cumulative distribution function of `normalMixture` expressed as an infinite series. -/
theorem cdf_normalMixture_eq_tsum (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : ℝ) (σSq : ℝ≥0) (x : ℝ) :
    cdf (normalMixture ν μ σSq) x =
      ∑' m : ℕ, ν.real {m} * cdf (gaussianReal ((m : ℝ) * μ) (m • σSq)) x := by
  rw [cdf_eq_real, measureReal_def, normalMixture_apply_eq_tsum ν μ σSq measurableSet_Iic,
    ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun m ↦ ?_
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← cdf_eq_real]
  · intro m
    exact ENNReal.mul_ne_top (measure_ne_top ν {m})
      (measure_ne_top (gaussianReal ((m : ℝ) * μ) (m • σSq)) (Set.Iic x))

end Papers.arxiv_2504_06287
