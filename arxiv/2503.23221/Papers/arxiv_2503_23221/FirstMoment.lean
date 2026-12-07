module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2503_23221.KolmogorovPDE
public import Papers.arxiv_2503_23221.MatrixODE

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# First Moment of the PDMP Record Process (`arXiv:2503.23221`, §3.1)

Formalizes the first-moment analysis of the piecewise deterministic Markov record process
`(R_t, \nu_t)_{t \in \mathbb{R}_+}` from Section 3.1 of Rolando Rubilar-Torrealba,
Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records with Piecewise Deterministic
Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Conditional & unconditional first moments**: `idIccObs`, `condMean`, `uncondMean`,
  `integral_pdmpUncondPathLaw`, `condMean_eq_integral_record`, `uncondMean_eq_integral_record`,
  `condMean_zero`, `uncondMean_zero`, `continuous_condMean_time`, `continuous_uncondMean_time`,
  `hasDerivWithinAt_condMean_nonneg`.
- **Lemma 1 affine scaling & linearized ODE**: `measurable_pdmpRecordProcess`,
  `condMean_record_affine`, `jumpMean`, `jumpMean_mem_Icc`,
  `hasDerivWithinAt_condMean_linear`, `hasDerivAt_condMean_linear`.
- **Matrix ODE and Proposition 1**: `condMeanVec`, `meanCoeffMatrix`,
  `isUnit_meanCoeffMatrix_of_pos`, `isUnit_meanCoeffMatrix_of_irreducible`,
  `hasDerivWithinAt_condMeanVec_nonneg`, `condMeanVec_eq_one_sub_exp`,
  `proposition1_condMeanVec`, `proposition1_firstMoment`,
  `uncondMean_eq_one_sub_exp`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Conditional & Unconditional First Moments (§3.1, Eqs. (12)–(13)) -/

section ConditionalFirstMoment

/-- Identity observable `r ↦ r` on `[0, 1]` for computing first moments `m(t, r, \nu)`. -/
@[expose] noncomputable def idIccObs (K : Type*) : PDMPObs K :=
  fun _ ↦ BoundedMeasurableIcc.ofContinuous ⟨Subtype.val, continuous_subtype_val⟩

/-- Definitional unfolding of `Papers.arxiv_2503_23221.idIccObs`. -/
theorem idIccObs_def (K : Type*) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    idIccObs K ν r = r.1 := rfl

@[simp, grind =]
theorem idIccObs_apply (K : Type*) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    idIccObs K ν r = r.1 := rfl

theorem extendPDMPObs_idIccObs_of_mem {K : Type*} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    extendPDMPObs (idIccObs K) r ν = r := by
  rw [extendPDMPObs_of_mem _ hr ν, idIccObs_apply]

/-- Sup-norm bound `‖idIccObs K‖ ≤ 1`. -/
theorem norm_idIccObs_le_one (K : Type*) [Fintype K] : ‖idIccObs K‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro ν
  rw [BoundedMeasurableIcc.norm_le _ zero_le_one]
  intro r
  rw [idIccObs_apply, abs_of_nonneg r.2.1]
  exact r.2.2

/-- **Conditional mean** `m(t, r, \nu) = \mathbb{E}_{(r, \nu)}[R_t]` of the record process at
time `t` given initial state `(R_0, \nu_0) = (r, \nu)` (Section 3.1). -/
@[expose] noncomputable def condMean {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) (ν : K) : ℝ :=
  pdmpExpectation lam hlam Q hQ G hG (idIccObs K) t r ν

/-- Definitional unfolding of `Papers.arxiv_2503_23221.condMean`. -/
theorem condMean_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) (ν : K) :
    condMean lam hlam Q hQ G hG t r ν =
      pdmpExpectation lam hlam Q hQ G hG (idIccObs K) t r ν := rfl

/-- **Unconditional mean** `m(t, r) = \sum_{\nu \in K} \pi_\nu m(t, r, \nu)` of the record
process given initial record `R_0 = r` and initial regime law `\pi` (Section 3.1). -/
@[expose] noncomputable def uncondMean {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (t r : ℝ) : ℝ :=
  ∑ ν : K, pi ν * condMean lam hlam Q hQ G hG t r ν

/-- Definitional unfolding of `Papers.arxiv_2503_23221.uncondMean`. -/
theorem uncondMean_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (t r : ℝ) :
    uncondMean lam hlam Q hQ G hG pi t r =
      ∑ ν : K, pi ν * condMean lam hlam Q hQ G hG t r ν := rfl

/-- Almost-everywhere transfer from regime path measures `pdmpPathLaw ... r \nu` to
`pdmpUncondPathLaw ... pi r`. -/
theorem ae_pdmpUncondPathLaw {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (r : ℝ) {p : (ℕ → PDMPStepState K) → Prop}
    (hp : ∀ ν, ∀ᵐ ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν), p ω) :
    ∀ᵐ ω ∂(pdmpUncondPathLaw lam hlam Q hQ G hG pi r), p ω := by
  rw [ae_iff]
  choose t ht_sub ht_meas ht_null using
    fun ν ↦ exists_measurable_superset_of_null (ae_iff.mp (hp ν))
  refine measure_mono_null (Set.subset_iInter ht_sub) ?_
  rw [pdmpUncondPathLaw_def, Measure.sum_apply _ (MeasurableSet.iInter ht_meas), tsum_fintype]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [smul_apply, smul_eq_mul,
    measure_mono_null (Set.iInter_subset t ν) (ht_null ν), mul_zero]

/-- Integration against `pdmpUncondPathLaw` decomposes as a weighted sum over initial regimes. -/
theorem integral_pdmpUncondPathLaw_fun {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    {pi : K → ℝ} (hpi : ∀ ν, 0 ≤ pi ν) (r : ℝ) {g : (ℕ → PDMPStepState K) → ℝ}
    (hg_int : ∀ ν, Integrable g (pdmpPathLaw lam hlam Q hQ G hG r ν)) :
    (∫ ω, g ω ∂(pdmpUncondPathLaw lam hlam Q hQ G hG pi r)) =
      ∑ ν : K, pi ν * ∫ ω, g ω ∂(pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  rw [pdmpUncondPathLaw_def, Measure.sum_fintype]
  have hint : ∀ ν : K, Integrable g (ENNReal.ofReal (pi ν) • pdmpPathLaw lam hlam Q hQ G hG r ν) :=
    fun ν ↦ (hg_int ν).smul_measure ENNReal.ofReal_ne_top
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_int : ∀ t : Finset K,
        Integrable g (∑ ν ∈ t, ENNReal.ofReal (pi ν) • pdmpPathLaw lam hlam Q hQ G hG r ν) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hb iht =>
        rw [Finset.sum_insert hb]
        exact (hint b).add_measure iht
    rw [Finset.sum_insert ha, integral_add_measure (hint a) (hsum_int s),
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hpi a),
      ih, Finset.sum_insert ha]

/-- Unconditional expectation identity `\mathbb{E}_{(r, \pi)}[f(R_t, \nu_t)] =
\sum_{\nu \in K} \pi_\nu \mathcal{P}_t f(r, \nu)` for any bounded measurable observable
`f : PDMPObs K` and nonnegative initial weights `\pi_\nu \ge 0`. -/
theorem integral_pdmpUncondPathLaw {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    {pi : K → ℝ} (hpi : ∀ ν, 0 ≤ pi ν) (f : PDMPObs K) (t r : ℝ) :
    (∫ ω, extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)
      ∂(pdmpUncondPathLaw lam hlam Q hQ G hG pi r)) =
      ∑ ν : K, pi ν * pdmpExpectation lam hlam Q hQ G hG f t r ν := by
  have hmeas : Measurable (fun ω : ℕ → PDMPStepState K ↦
      extendPDMPObs f (pdmpRecordProcess ω t) (pdmpRegimeProcess ω t)) :=
    (measurable_extendPDMPObs_pair f).comp
      ((measurable_pdmpRecordProcess t).prodMk (measurable_pdmpRegimeProcess t))
  rw [integral_pdmpUncondPathLaw_fun lam hlam Q hQ G hG hpi r fun ν ↦
    Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ extendPDMPObs_abs_le f _ _)]
  simp only [pdmpExpectation_def]

/-- Pathwise expectation identity `m(t, r, \nu) = \mathbb{E}_{(r, \nu)}[R_t]` for `r \in [0, 1]`
and jump laws supported on `[0, 1]`. -/
theorem condMean_eq_integral_record {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    condMean lam hlam Q hQ G hG t r ν =
      ∫ ω, pdmpRecordProcess ω t ∂(pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  rw [condMean_def, pdmpExpectation_def]
  refine integral_congr_ae ?_
  filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν] with ω hω
  exact extendPDMPObs_idIccObs_of_mem ⟨hr.1.trans (hω.2.2.2.2.2.1 t).1, (hω.2.2.2.2.2.1 t).2⟩ _

/-- Integrability of `ω ↦ pdmpRecordProcess ω t` under `pdmpPathLaw lam hlam Q hQ G hG r ν`. -/
lemma integrable_pdmpRecordProcess {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    Integrable (fun ω : ℕ → PDMPStepState K ↦ pdmpRecordProcess ω t)
      (pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  refine Integrable.of_bound (measurable_pdmpRecordProcess t).aestronglyMeasurable 1 ?_
  filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν] with ω hω
  have h01 := hω.2.2.2.2.2.1 t
  rw [Real.norm_eq_abs, abs_of_nonneg (hr.1.trans h01.1)]
  exact h01.2

/-- Unconditional pathwise expectation identity `m(t, r) = \mathbb{E}_{(r, \pi)}[R_t]` for
`r \in [0, 1]` and nonnegative initial distribution `\pi`. -/
theorem uncondMean_eq_integral_record {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {pi : K → ℝ} (hpi : ∀ ν, 0 ≤ pi ν) (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    uncondMean lam hlam Q hQ G hG pi t r =
      ∫ ω, pdmpRecordProcess ω t ∂(pdmpUncondPathLaw lam hlam Q hQ G hG pi r) := by
  rw [integral_pdmpUncondPathLaw_fun lam hlam Q hQ G hG hpi r
    (integrable_pdmpRecordProcess lam hlam Q hQ G hG hG_supp t hr), uncondMean_def]
  exact Finset.sum_congr rfl fun ν _ ↦
    congrArg (pi ν * ·) (condMean_eq_integral_record lam hlam Q hQ G hG hG_supp t hr ν)

/-- Initial condition `m(0, r, \nu) = r` for `r \in [0, 1]`. -/
@[simp]
theorem condMean_zero {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    condMean lam hlam Q hQ G hG 0 r ν = r := by
  rw [condMean_def, pdmpExpectation_zero lam hlam Q hQ G hG hG_supp,
    extendPDMPObs_idIccObs_of_mem hr]

/-- Initial condition `m(0, r) = r` for `r \in [0, 1]` and probability distribution `\pi`. -/
theorem uncondMean_zero {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {pi : K → ℝ} (hpi : IsProbabilityDist pi)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    uncondMean lam hlam Q hQ G hG pi 0 r = r := by
  simp [uncondMean_def, condMean_zero lam hlam Q hQ G hG hG_supp hr,
    ← Finset.sum_mul, hpi.sum_eq_one]

/-- Continuity in time `t ↦ m(t, r, \nu)` on `ℝ`. -/
theorem continuous_condMean_time {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℝ) (ν : K) :
    Continuous (fun t : ℝ ↦ condMean lam hlam Q hQ G hG t r ν) :=
  continuous_pdmpExpectation_time lam hlam Q hQ G hG hG_supp (idIccObs K) r ν

/-- Continuity in time `t ↦ m(t, r)` on `ℝ`. -/
theorem continuous_uncondMean_time {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (pi : K → ℝ) (r : ℝ) :
    Continuous (fun t : ℝ ↦ uncondMean lam hlam Q hQ G hG pi t r) :=
  continuous_finsetSum Finset.univ fun ν _ ↦
    continuous_const.mul (continuous_condMean_time lam hlam Q hQ G hG hG_supp r ν)

/-- **Kolmogorov ODE for the conditional mean** on `[0, \infty)` (Eq. (12)):
`\partial_t m(t, r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j}
\int_{[0, 1]} (m(t, r + \rho(1 - r), j) - m(t, r, \nu)) G_j(d\rho)`. -/
theorem hasDerivWithinAt_condMean_nonneg {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condMean lam hlam Q hQ G hG u r ν)
      (lam ν * ∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        (condMean lam hlam Q hQ G hG t (recordUpdate r ρ) j -
          condMean lam hlam Q hQ G hG t r ν) ∂(G j))
      (Set.Ici 0) t :=
  hasDerivWithinAt_pdmpExpectation_nonneg lam hlam Q hQ G hG hG_supp (idIccObs K) ht r ν

/-- **Lemma 1 affine scaling identity for the conditional mean** (Eq. (13)):
for `r, \rho \in [0, 1]`,
`m(t, r + \rho(1 - r), j) = \rho + (1 - \rho) m(t, r, j)`. -/
theorem condMean_record_affine {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r ρ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (j : K) :
    condMean lam hlam Q hQ G hG t (recordUpdate r ρ) j =
      ρ + (1 - ρ) * condMean lam hlam Q hQ G hG t r j := by
  let P₀ := pdmpPathLaw lam hlam Q hQ G hG 0 j
  have hup_mem : recordUpdate r ρ ∈ Set.Icc (0 : ℝ) 1 := recordUpdate_mem_Icc hr hρ
  have h_aff : ∀ {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1),
      condMean lam hlam Q hQ G hG t u j =
        ∫ ω, (u + (1 - u) * pdmpRecordProcess ω t) ∂P₀ := by
    intro u hu
    rw [condMean_def, pdmpExpectation_record_affine lam hlam Q hQ G hG hG_supp]
    refine integral_congr_ae ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp zero_le_one j] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    have hmem : u + (1 - u) * pdmpRecordProcess ω t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨add_nonneg hu.1 (mul_nonneg (sub_nonneg.mpr hu.2) h01.1), by nlinarith [hu.2, h01.2]⟩
    exact extendPDMPObs_idIccObs_of_mem hmem _
  have hint_P₀ : Integrable (fun ω : ℕ → PDMPStepState K ↦
      r + (1 - r) * pdmpRecordProcess ω t) P₀ := by
    have hmeas : Measurable (fun ω : ℕ → PDMPStepState K ↦
        r + (1 - r) * pdmpRecordProcess ω t) :=
      measurable_const.add (measurable_const.mul (measurable_pdmpRecordProcess t))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp zero_le_one j] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) h01.1))]
    nlinarith [hr.2, h01.2]
  rw [h_aff hup_mem, h_aff hr]
  have halg : (fun ω : ℕ → PDMPStepState K ↦
      recordUpdate r ρ + (1 - recordUpdate r ρ) * pdmpRecordProcess ω t) =
      fun ω : ℕ → PDMPStepState K ↦
        ρ + (1 - ρ) * (r + (1 - r) * pdmpRecordProcess ω t) := by
    ext ω
    rw [recordUpdate_def]
    ring
  rw [halg, integral_add (integrable_const ρ) (hint_P₀.const_mul (1 - ρ)),
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul]

/-- Expected relative jump fraction `\mu_j = \int_{[0, 1]} \rho \, G_j(d\rho)` in regime `j`
(Proposition 1). -/
@[expose] noncomputable def jumpMean {K : Type*} (G : K → Measure ℝ) (j : K) : ℝ :=
  ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ∂(G j)

/-- Definitional unfolding of `Papers.arxiv_2503_23221.jumpMean`. -/
theorem jumpMean_def {K : Type*} (G : K → Measure ℝ) (j : K) :
    jumpMean G j = ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ∂(G j) := rfl

/-- Full measure `G (Set.Icc 0 1) = 1` for a probability measure supported on `[0, 1]`. -/
lemma measure_Icc_eq_one_of_compl_null {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG_supp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    G (Set.Icc (0 : ℝ) 1) = 1 := by
  have h := measure_univ (μ := G)
  rwa [← Set.union_compl_self (Set.Icc (0 : ℝ) 1),
    measure_union disjoint_compl_right measurableSet_Icc.compl, hG_supp, add_zero] at h

/-- When `G_j` is a probability measure supported on `[0, 1]`, `\mu_j \in [0, 1]`. -/
theorem jumpMean_mem_Icc {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG_supp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ∂G ∈ Set.Icc (0 : ℝ) 1 := by
  have hreal : G.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, measure_Icc_eq_one_of_compl_null hG_supp, ENNReal.toReal_one]
  refine ⟨setIntegral_nonneg measurableSet_Icc fun ρ hρ ↦ hρ.1, ?_⟩
  have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂G) = 1 := by
    rw [setIntegral_const, hreal, one_smul]
  conv_rhs => rw [← hconst]
  exact setIntegral_mono_on (continuous_id (X := ℝ)).integrableOn_Icc
    (integrableOn_const (C := (1 : ℝ)) (hs := (measure_lt_top G _).ne))
    measurableSet_Icc fun ρ hρ ↦ hρ.2

/-- **Linearized Kolmogorov ODE for the conditional mean** (§3.1, Proof of Proposition 1):
for `r \in [0, 1]` and `t \ge 0`,
`\partial_t m(t, r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j}
(\mu_j + (1 - \mu_j) m(t, r, j) - m(t, r, \nu))`. -/
theorem hasDerivWithinAt_condMean_linear {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condMean lam hlam Q hQ G hG u r ν)
      (lam ν * ∑ j : K, Q ν j *
        (jumpMean G j + (1 - jumpMean G j) * condMean lam hlam Q hQ G hG t r j -
          condMean lam hlam Q hQ G hG t r ν))
      (Set.Ici 0) t := by
  have h := hasDerivWithinAt_condMean_nonneg lam hlam Q hQ G hG hG_supp ht r ν
  convert h using 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hreal : (G j).real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, measure_Icc_eq_one_of_compl_null (hG_supp j), ENNReal.toReal_one]
  have hcongr : (∫ ρ in Set.Icc (0 : ℝ) 1,
      (condMean lam hlam Q hQ G hG t (recordUpdate r ρ) j -
        condMean lam hlam Q hQ G hG t r ν) ∂(G j)) =
      ∫ ρ in Set.Icc (0 : ℝ) 1,
        (condMean lam hlam Q hQ G hG t r j - condMean lam hlam Q hQ G hG t r ν +
          (1 - condMean lam hlam Q hQ G hG t r j) * ρ) ∂(G j) := by
    refine setIntegral_congr_fun measurableSet_Icc fun ρ hρ ↦ ?_
    rw [condMean_record_affine lam hlam Q hQ G hG hG_supp t hr hρ j]
    ring
  have hint_c : IntegrableOn (fun _ : ℝ ↦ condMean lam hlam Q hQ G hG t r j -
      condMean lam hlam Q hQ G hG t r ν) (Set.Icc (0 : ℝ) 1) (G j) :=
    integrableOn_const (hs := (measure_lt_top (G j) _).ne)
  have hint_lin : IntegrableOn (fun ρ : ℝ ↦
      (1 - condMean lam hlam Q hQ G hG t r j) * ρ) (Set.Icc (0 : ℝ) 1) (G j) :=
    ((continuous_id (X := ℝ)).integrableOn_Icc).const_mul (1 - condMean lam hlam Q hQ G hG t r j)
  rw [hcongr, integral_add hint_c hint_lin, setIntegral_const, hreal, one_smul, integral_const_mul,
    jumpMean_def]
  ring

/-- Interior derivative (`t > 0`) for the linearized conditional mean ODE. -/
theorem hasDerivAt_condMean_linear {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    HasDerivAt (fun u : ℝ ↦ condMean lam hlam Q hQ G hG u r ν)
      (lam ν * ∑ j : K, Q ν j *
        (jumpMean G j + (1 - jumpMean G j) * condMean lam hlam Q hQ G hG t r j -
          condMean lam hlam Q hQ G hG t r ν))
      t :=
  (hasDerivWithinAt_condMean_linear lam hlam Q hQ G hG hG_supp ht.le hr ν).hasDerivAt
    (Ici_mem_nhds ht)

end ConditionalFirstMoment

/-! ### 2. Matrix ODE and Proposition 1 -/

section Proposition1

/-- Regime-indexed conditional mean vector
`\bar{m}(t, r) = (m(t, r, \nu))_{\nu \in K}` (Proposition 1). -/
@[expose] noncomputable def condMeanVec {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) : K → ℝ :=
  fun ν ↦ condMean lam hlam Q hQ G hG t r ν

/-- Definitional unfolding of `Papers.arxiv_2503_23221.condMeanVec`. -/
theorem condMeanVec_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) :
    condMeanVec lam hlam Q hQ G hG t r =
      fun ν ↦ condMean lam hlam Q hQ G hG t r ν := rfl

/-- Generator matrix `B = \Lambda Q (I - M) - \Lambda` governing the first-moment ODE system
(Proposition 1, Eq. (14)). -/
@[expose] def meanCoeffMatrix {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ : K → ℝ) : Matrix K K ℝ :=
  Matrix.diagonal lam * Q * (1 - Matrix.diagonal μ) - Matrix.diagonal lam

/-- Definitional unfolding of `Papers.arxiv_2503_23221.meanCoeffMatrix`. -/
theorem meanCoeffMatrix_def {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ : K → ℝ) :
    meanCoeffMatrix lam Q μ =
      Matrix.diagonal lam * Q * (1 - Matrix.diagonal μ) - Matrix.diagonal lam := rfl

/-- Identification `meanCoeffMatrix lam Q μ = pdmpLinearMatrix lam Q (fun j ↦ 1 - μ j)`. -/
theorem meanCoeffMatrix_eq_pdmpLinearMatrix {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ : K → ℝ) :
    meanCoeffMatrix lam Q μ = pdmpLinearMatrix lam Q (fun j ↦ 1 - μ j) := by
  rw [meanCoeffMatrix_def, pdmpLinearMatrix_def]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Row-sum identity `B \mathbf{1} = - \Lambda Q \mu` for `B = \Lambda Q (I - M) - \Lambda`. -/
theorem meanCoeffMatrix_mulVec_one {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (μ : K → ℝ) :
    meanCoeffMatrix lam Q μ *ᵥ (fun _ ↦ 1) = -((Matrix.diagonal lam * Q) *ᵥ μ) := by
  ext ν
  rw [meanCoeffMatrix_eq_pdmpLinearMatrix, pdmpLinearMatrix_mulVec_one lam hQ]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_sub_cancel]
  rw [Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Invertibility of `B = \Lambda Q (I - M) - \Lambda` when every regime has strictly positive
mean jump `0 < \mu_j \le 1` and `0 < \lambda_i`. -/
theorem isUnit_meanCoeffMatrix_of_pos {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {μ : K → ℝ} (hμ_mem : ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : ∀ j, 0 < μ j) :
    IsUnit (meanCoeffMatrix lam Q μ) := by
  rw [meanCoeffMatrix_eq_pdmpLinearMatrix]
  refine isUnit_pdmpLinearMatrix_of_rowSum_pos hlam hQ
    (fun j ↦ ⟨sub_nonneg.mpr (hμ_mem j).2, sub_le_self 1 (hμ_mem j).1⟩) fun i ↦ ?_
  have h1 : (∑ j : K, Q i j * (1 - (1 - μ j))) = ∑ j : K, Q i j * μ j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset K), 0 ≤ Q i j * μ j := fun j _ ↦
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ) (hμ_mem j).1
  by_contra hnot
  push Not at hnot
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    (le_antisymm hnot (Finset.sum_nonneg hnonneg))
  have hq0 : ∀ j : K, Q i j = 0 := fun j ↦
    (mul_eq_zero.mp (hall0 j (Finset.mem_univ j))).resolve_right (hμ_pos j).ne'
  have hrow1 := Matrix.sum_row_of_mem_rowStochastic hQ i
  simp [hq0] at hrow1

/-- Invertibility of `B = \Lambda Q (I - M) - \Lambda` when `Q` is irreducible and at least one
regime `j₀` has strictly positive mean jump `0 < \mu_{j₀}`. -/
theorem isUnit_meanCoeffMatrix_of_irreducible {K : Type*} [Fintype K] [DecidableEq K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (hQ_irr : Matrix.IsIrreducible Q)
    {μ : K → ℝ} (hμ_mem : ∀ j, μ j ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : ∃ j₀, 0 < μ j₀) :
    IsUnit (meanCoeffMatrix lam Q μ) := by
  rw [meanCoeffMatrix_eq_pdmpLinearMatrix]
  obtain ⟨j₀, hj₀⟩ := hμ_pos
  exact isUnit_pdmpLinearMatrix_of_irreducible hlam hQ hQ_irr
    (fun j ↦ ⟨sub_nonneg.mpr (hμ_mem j).2, sub_le_self 1 (hμ_mem j).1⟩)
    ⟨j₀, sub_lt_self 1 hj₀⟩

/-- **Matrix ODE system for the conditional mean vector** (Eq. (14)):
`\partial_t \bar{m}(t, r) = \Lambda Q \mu + B \bar{m}(t, r)` for all `t \ge 0` and
`r \in [0, 1]`. -/
theorem hasDerivWithinAt_condMeanVec_nonneg {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condMeanVec lam hlam Q hQ G hG u r ν)
      (((Matrix.diagonal lam * Q) *ᵥ jumpMean G +
        meanCoeffMatrix lam Q (jumpMean G) *ᵥ
          condMeanVec lam hlam Q hQ G hG t r) ν)
      (Set.Ici 0) t := by
  have h := hasDerivWithinAt_condMean_linear lam hlam Q hQ G hG hG_supp ht hr ν
  simp only [condMeanVec_def]
  convert h using 1
  rw [Pi.add_apply, meanCoeffMatrix_eq_pdmpLinearMatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    pdmpLinearMatrix_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrow : (∑ j : K, Q ν j) = 1 := Matrix.sum_row_of_mem_rowStochastic hQ ν
  have h1 : lam ν * condMean lam hlam Q hQ G hG t r ν =
      (∑ j : K, lam ν * Q ν j * condMean lam hlam Q hQ G hG t r ν) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]
  rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Interior derivative (`t > 0`) for the matrix first-moment ODE. -/
theorem hasDerivAt_condMeanVec {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    HasDerivAt (fun u : ℝ ↦ condMeanVec lam hlam Q hQ G hG u r ν)
      (((Matrix.diagonal lam * Q) *ᵥ jumpMean G +
        meanCoeffMatrix lam Q (jumpMean G) *ᵥ
          condMeanVec lam hlam Q hQ G hG t r) ν)
      t :=
  (hasDerivWithinAt_condMeanVec_nonneg lam hlam Q hQ G hG hG_supp ht.le hr ν).hasDerivAt
    (Ici_mem_nhds ht)

/-- Unconditional matrix-exponential identity `\bar{m}(t, r) = (I - (1 - r) e^{B t}) \mathbf{1}`
holding for all `t \ge 0` and `r \in [0, 1]` without requiring invertibility of `B`. -/
theorem condMeanVec_eq_one_sub_exp {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let B := meanCoeffMatrix lam Q (jumpMean G)
    condMeanVec lam hlam Q hQ G hG t r =
      (1 - (1 - r) • NormedSpace.exp (t • B)) *ᵥ (fun _ ↦ 1) := by
  intro B
  let z : ℝ → K → ℝ := fun u ν ↦ (1 : ℝ) - condMeanVec lam hlam Q hQ G hG u r ν
  have hz0 : z 0 = fun _ ↦ 1 - r := by
    ext ν
    simp [z, condMeanVec_def, condMean_zero lam hlam Q hQ G hG hG_supp hr ν]
  have hz_cont : ∀ ν, ContinuousOn (fun u ↦ z u ν) (Set.Ici 0) := fun ν ↦
    continuousOn_const.sub (continuous_condMean_time lam hlam Q hQ G hG hG_supp r ν).continuousOn
  have hz_deriv : ∀ u > 0, ∀ ν,
      HasDerivAt (fun s ↦ z s ν) ((B *ᵥ z u + (0 : K → ℝ)) ν) u := by
    intro u hu ν
    have h1 := (hasDerivAt_const u (1 : ℝ)).sub
      (hasDerivAt_condMeanVec lam hlam Q hQ G hG hG_supp hu hr ν)
    convert h1 using 1
    have hz_eq : z u = (fun _ ↦ 1) - condMeanVec lam hlam Q hQ G hG u r := rfl
    have hB1 : B *ᵥ (fun _ ↦ 1) = -((Matrix.diagonal lam * Q) *ᵥ jumpMean G) :=
      meanCoeffMatrix_mulVec_one lam hQ (jumpMean G)
    rw [Pi.add_apply, hz_eq, Matrix.mulVec_sub, hB1]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, zero_sub, add_zero]
    rw [Pi.add_apply]
    ring
  ext ν
  have hsol := linear_ode_duhamel_sol B (fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    z (fun _ ↦ 1 - r) hz0 hz_cont hz_deriv ht ν
  simp only [Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero,
    intervalIntegral.integral_zero, add_zero] at hsol
  have hm_eq : condMeanVec lam hlam Q hQ G hG t r ν = 1 - z t ν := by
    simp only [z, sub_sub_cancel]
  rw [hm_eq, hsol, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one,
    Finset.mul_sum]
  simp_rw [mul_comm _ (1 - r)]

/-- **Proposition 1, vector formula** (Eq. (15)):
`\bar{m}(t, r) = e^{B t} r + (e^{B t} - I) B^{-1} \Lambda Q \mu`
for `t \ge 0` and `r \in [0, 1]` whenever `B = \Lambda Q (I - M) - \Lambda` is invertible. -/
theorem proposition1_condMeanVec {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hB : IsUnit (meanCoeffMatrix lam Q (jumpMean G)))
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let B := meanCoeffMatrix lam Q (jumpMean G)
    condMeanVec lam hlam Q hQ G hG t r =
      NormedSpace.exp (t • B) *ᵥ (fun _ ↦ r) +
        (NormedSpace.exp (t • B) - 1) *ᵥ
          (B⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpMean G)) := by
  intro B
  have h1 := condMeanVec_eq_one_sub_exp lam hlam Q hQ G hG hG_supp ht hr
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hB1 : B *ᵥ (fun _ ↦ 1) = -((Matrix.diagonal lam * Q) *ᵥ jumpMean G) :=
    meanCoeffMatrix_mulVec_one lam hQ (jumpMean G)
  have hinv_sol : B⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpMean G) = fun _ ↦ -1 := by
    calc B⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpMean G)
        = B⁻¹ *ᵥ (-(B *ᵥ fun _ ↦ 1)) := by rw [hB1, neg_neg]
      _ = -(B⁻¹ *ᵥ (B *ᵥ fun _ ↦ 1)) := Matrix.mulVec_neg _ _
      _ = -((B⁻¹ * B) *ᵥ fun _ ↦ 1) := by rw [Matrix.mulVec_mulVec]
      _ = -(1 *ᵥ fun _ ↦ 1) := by rw [Matrix.nonsing_inv_mul B hdet]
      _ = fun _ ↦ -1 := by
          ext ν
          simp
  rw [h1, hinv_sol]
  simp_rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext ν
  simp only [B, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    mul_one, Finset.mul_sum, sub_neg_eq_add]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← add_assoc, add_comm _ (1 : ℝ),
    ← Finset.sum_add_distrib]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun x _ ↦ by ring)

/-- **Proposition 1, scalar unconditional mean** (Proposition 1, Eq. (11)):
`m(t, r) = \pi e^{B t} r + \pi (e^{B t} - I) B^{-1} \Lambda Q \mu`
for `t \ge 0` and `r \in [0, 1]` whenever `B = \Lambda Q (I - M) - \Lambda` is invertible. -/
theorem proposition1_firstMoment {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hB : IsUnit (meanCoeffMatrix lam Q (jumpMean G)))
    (pi : K → ℝ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let B := meanCoeffMatrix lam Q (jumpMean G)
    uncondMean lam hlam Q hQ G hG pi t r =
      dotProduct pi (NormedSpace.exp (t • B) *ᵥ (fun _ ↦ r)) +
        dotProduct pi ((NormedSpace.exp (t • B) - 1) *ᵥ
          (B⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpMean G))) := by
  intro B
  have hvec := proposition1_condMeanVec lam hlam Q hQ G hG hG_supp hB ht hr
  rw [uncondMean_def, ← dotProduct_add, ← hvec]
  rfl

/-- Unconditional scalar closed form `m(t, r) = 1 - (1 - r) \pi e^{B t} \mathbf{1}` when `\pi`
is a probability distribution (`\sum_\nu \pi_\nu = 1`). -/
theorem uncondMean_eq_one_sub_exp {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {pi : K → ℝ} (hpi : IsProbabilityDist pi)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let B := meanCoeffMatrix lam Q (jumpMean G)
    uncondMean lam hlam Q hQ G hG pi t r =
      1 - (1 - r) * dotProduct pi (NormedSpace.exp (t • B) *ᵥ (fun _ ↦ 1)) := by
  intro B
  have hvec := condMeanVec_eq_one_sub_exp lam hlam Q hQ G hG hG_supp ht hr
  rw [uncondMean_def]
  have hdot : (∑ ν : K, pi ν * condMean lam hlam Q hQ G hG t r ν) =
      dotProduct pi ((1 - (1 - r) • NormedSpace.exp (t • B)) *ᵥ (fun _ ↦ 1)) := by
    rw [← hvec]
    simp [dotProduct, condMeanVec_def]
  rw [hdot, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  have hpi1 : dotProduct pi (fun _ : K ↦ (1 : ℝ)) = 1 := by
    simp [dotProduct, hpi.sum_eq_one]
  rw [hpi1]

end Proposition1

end Papers.arxiv_2503_23221
