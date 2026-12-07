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
public import Papers.arxiv_2503_23221.FirstMoment

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Second Moment of the PDMP Record Process (`arXiv:2503.23221`, §3.2)

Formalizes the second-moment analysis of the piecewise deterministic Markov record process
`(R_t, \nu_t)_{t \in \mathbb{R}_+}` from Section 3.2 of Rolando Rubilar-Torrealba,
Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records with Piecewise Deterministic
Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Conditional & unconditional second moments**: `sqIccObs`, `condSecondMoment`,
  `uncondSecondMoment`, `condSecondMoment_eq_integral_record_sq`,
  `uncondSecondMoment_eq_integral_record_sq`, `condSecondMoment_zero`,
  `uncondSecondMoment_zero`, `continuous_condSecondMoment_time`,
  `continuous_uncondSecondMoment_time`, `hasDerivWithinAt_condSecondMoment_nonneg`.
- **Lemma 1 quadratic scaling & linearized ODE**: `condSecondMoment_record_affine`,
  `jumpSecondMoment`, `jumpSecondMoment_mem_Icc`,
  `jumpSecondMoment_le_jumpMean`, `hasDerivWithinAt_condSecondMoment_linear`,
  `hasDerivAt_condSecondMoment_linear`.
- **Coupled matrix ODE & Duhamel solution**: `condSecondMomentVec`, `secondMomentCoeffMatrix`
  (`H = \Lambda Q (I - 2M + M_2) - \Lambda`), `secondMomentCouplingMatrix`
  (`K = 2 \Lambda Q (M - M_2)`), `isUnit_secondMomentCoeffMatrix_of_pos`,
  `isUnit_secondMomentCoeffMatrix_of_irreducible`,
  `hasDerivWithinAt_condSecondMomentVec_nonneg`, `condSecondMomentVec_eq_integral`,
  `condSecondMomentVec_eq`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Conditional & Unconditional Second Moments (§3.2, Eqs. (23)–(24)) -/

section ConditionalSecondMoment

/-- Quadratic observable `r ↦ r^2` on `[0, 1]` for computing second moments
`m_2(t, r, \nu) = \mathbb{E}_{(r, \nu)}[R_t^2]`. -/
@[expose] noncomputable def sqIccObs (K : Type*) : PDMPObs K :=
  fun _ ↦ BoundedMeasurableIcc.ofContinuous ⟨fun r ↦ r.1 ^ 2, continuous_subtype_val.pow 2⟩

/-- Definitional unfolding of `Papers.arxiv_2503_23221.sqIccObs`. -/
theorem sqIccObs_def (K : Type*) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    sqIccObs K ν r = r.1 ^ 2 := rfl

@[simp, grind =]
theorem sqIccObs_apply (K : Type*) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    sqIccObs K ν r = r.1 ^ 2 := rfl

theorem extendPDMPObs_sqIccObs_of_mem {K : Type*} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    extendPDMPObs (sqIccObs K) r ν = r ^ 2 := by
  rw [extendPDMPObs_of_mem _ hr ν, sqIccObs_apply]

/-- Sup-norm bound `‖sqIccObs K‖ ≤ 1`. -/
theorem norm_sqIccObs_le_one (K : Type*) [Fintype K] : ‖sqIccObs K‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro ν
  rw [BoundedMeasurableIcc.norm_le _ zero_le_one]
  intro r
  rw [sqIccObs_apply, abs_of_nonneg (sq_nonneg r.1)]
  nlinarith [r.2.1, r.2.2]

/-- **Conditional second moment** `m_2(t, r, \nu) = \mathbb{E}_{(r, \nu)}[R_t^2]` of the record
process at time `t` given initial state `(R_0, \nu_0) = (r, \nu)` (Section 3.2). -/
@[expose] noncomputable def condSecondMoment {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) (ν : K) : ℝ :=
  pdmpExpectation lam hlam Q hQ G hG (sqIccObs K) t r ν

/-- Definitional unfolding of `Papers.arxiv_2503_23221.condSecondMoment`. -/
theorem condSecondMoment_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) (ν : K) :
    condSecondMoment lam hlam Q hQ G hG t r ν =
      pdmpExpectation lam hlam Q hQ G hG (sqIccObs K) t r ν := rfl

/-- **Unconditional second moment**
`m_2(t, r) = \sum_{\nu \in K} \pi_\nu m_2(t, r, \nu)` given initial record `R_0 = r` and initial
regime law `\pi` (Section 3.2). -/
@[expose] noncomputable def uncondSecondMoment {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (t r : ℝ) : ℝ :=
  ∑ ν : K, pi ν * condSecondMoment lam hlam Q hQ G hG t r ν

/-- Definitional unfolding of `Papers.arxiv_2503_23221.uncondSecondMoment`. -/
theorem uncondSecondMoment_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (pi : K → ℝ) (t r : ℝ) :
    uncondSecondMoment lam hlam Q hQ G hG pi t r =
      ∑ ν : K, pi ν * condSecondMoment lam hlam Q hQ G hG t r ν := rfl

/-- Pathwise expectation identity
`m_2(t, r, \nu) = \mathbb{E}_{(r, \nu)}[R_t^2]` for `r \in [0, 1]`. -/
theorem condSecondMoment_eq_integral_record_sq {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    condSecondMoment lam hlam Q hQ G hG t r ν =
      ∫ ω, pdmpRecordProcess ω t ^ 2 ∂(pdmpPathLaw lam hlam Q hQ G hG r ν) := by
  rw [condSecondMoment_def, pdmpExpectation_def]
  refine integral_congr_ae ?_
  filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν] with ω hω
  exact extendPDMPObs_sqIccObs_of_mem ⟨hr.1.trans (hω.2.2.2.2.2.1 t).1, (hω.2.2.2.2.2.1 t).2⟩ _

/-- Unconditional pathwise second-moment identity
`m_2(t, r) = \mathbb{E}_{(r, \pi)}[R_t^2]` for `r \in [0, 1]` and nonnegative `\pi`. -/
theorem uncondSecondMoment_eq_integral_record_sq {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {pi : K → ℝ} (hpi : ∀ ν, 0 ≤ pi ν) (t : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    uncondSecondMoment lam hlam Q hQ G hG pi t r =
      ∫ ω, pdmpRecordProcess ω t ^ 2 ∂(pdmpUncondPathLaw lam hlam Q hQ G hG pi r) := by
  have hint : ∀ ν, Integrable (fun ω : ℕ → PDMPStepState K ↦ pdmpRecordProcess ω t ^ 2)
      (pdmpPathLaw lam hlam Q hQ G hG r ν) := by
    intro ν
    refine Integrable.of_bound
      ((measurable_pdmpRecordProcess t).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp hr.2 ν] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hr.1.trans h01.1, h01.2]
  rw [integral_pdmpUncondPathLaw_fun lam hlam Q hQ G hG hpi r hint, uncondSecondMoment_def]
  exact Finset.sum_congr rfl fun ν _ ↦
    congrArg (pi ν * ·) (condSecondMoment_eq_integral_record_sq lam hlam Q hQ G hG hG_supp t hr ν)

/-- Initial condition `m_2(0, r, \nu) = r^2` for `r \in [0, 1]`. -/
@[simp]
theorem condSecondMoment_zero {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    condSecondMoment lam hlam Q hQ G hG 0 r ν = r ^ 2 := by
  rw [condSecondMoment_def, pdmpExpectation_zero lam hlam Q hQ G hG hG_supp,
    extendPDMPObs_sqIccObs_of_mem hr]

/-- Initial condition `m_2(0, r) = r^2` for `r \in [0, 1]` and probability distribution `\pi`. -/
theorem uncondSecondMoment_zero {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {pi : K → ℝ} (hpi : IsProbabilityDist pi)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    uncondSecondMoment lam hlam Q hQ G hG pi 0 r = r ^ 2 := by
  simp [uncondSecondMoment_def, condSecondMoment_zero lam hlam Q hQ G hG hG_supp hr,
    ← Finset.sum_mul, hpi.sum_eq_one]

/-- Continuity in time `t ↦ m_2(t, r, \nu)` on `ℝ`. -/
theorem continuous_condSecondMoment_time {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℝ) (ν : K) :
    Continuous (fun t : ℝ ↦ condSecondMoment lam hlam Q hQ G hG t r ν) :=
  continuous_pdmpExpectation_time lam hlam Q hQ G hG hG_supp (sqIccObs K) r ν

/-- Continuity in time `t ↦ m_2(t, r)` on `ℝ`. -/
theorem continuous_uncondSecondMoment_time {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (pi : K → ℝ) (r : ℝ) :
    Continuous (fun t : ℝ ↦ uncondSecondMoment lam hlam Q hQ G hG pi t r) :=
  continuous_finsetSum Finset.univ fun ν _ ↦
    continuous_const.mul (continuous_condSecondMoment_time lam hlam Q hQ G hG hG_supp r ν)

/-- **Kolmogorov ODE for the conditional second moment** on `[0, \infty)` (Eq. (23)):
`\partial_t m_2(t, r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j}
\int_{[0, 1]} (m_2(t, r + \rho(1 - r), j) - m_2(t, r, \nu)) G_j(d\rho)`. -/
theorem hasDerivWithinAt_condSecondMoment_nonneg {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condSecondMoment lam hlam Q hQ G hG u r ν)
      (lam ν * ∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        (condSecondMoment lam hlam Q hQ G hG t (recordUpdate r ρ) j -
          condSecondMoment lam hlam Q hQ G hG t r ν) ∂(G j))
      (Set.Ici 0) t :=
  hasDerivWithinAt_pdmpExpectation_nonneg lam hlam Q hQ G hG hG_supp (sqIccObs K) ht r ν

private lemma integral_const_add_mul_add_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c a b : ℝ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, c + a * f ω + b * g ω ∂μ) = c + a * (∫ ω, f ω ∂μ) + b * (∫ ω, g ω ∂μ) := by
  rw [integral_add (f := fun ω ↦ c + a * f ω) (g := fun ω ↦ b * g ω)
      ((integrable_const c).add (hf.const_mul a)) (hg.const_mul b),
    integral_add (f := fun _ ↦ c) (g := fun ω ↦ a * f ω) (integrable_const c) (hf.const_mul a),
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_const_mul]

private lemma setIntegral_const_add_mul_add_mul_sq {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG_supp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) (c a b : ℝ) :
    (∫ ρ in Set.Icc (0 : ℝ) 1, c + a * ρ + b * ρ ^ 2 ∂G) =
      c + a * (∫ ρ in Set.Icc (0 : ℝ) 1, ρ ∂G) + b * (∫ ρ in Set.Icc (0 : ℝ) 1, ρ ^ 2 ∂G) := by
  have hreal : G.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, measure_Icc_eq_one_of_compl_null hG_supp, ENNReal.toReal_one]
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) G :=
    integrableOn_const (hs := (measure_lt_top G _).ne)
  have hint_lin : IntegrableOn (fun ρ : ℝ ↦ a * ρ) (Set.Icc (0 : ℝ) 1) G :=
    (continuous_id (X := ℝ)).integrableOn_Icc.const_mul a
  have hint_sq : IntegrableOn (fun ρ : ℝ ↦ b * ρ ^ 2) (Set.Icc (0 : ℝ) 1) G :=
    ((continuous_id (X := ℝ)).pow 2).integrableOn_Icc.const_mul b
  rw [integral_add (f := fun ρ ↦ c + a * ρ) (g := fun ρ ↦ b * ρ ^ 2)
      (hint_c.add hint_lin) hint_sq,
    integral_add (f := fun _ ↦ c) (g := fun ρ ↦ a * ρ) hint_c hint_lin,
    setIntegral_const, hreal, one_smul, integral_const_mul, integral_const_mul]

/-- **Lemma 1 quadratic scaling identity for the conditional second moment** (Eq. (24)):
for `r, \rho \in [0, 1]`,
`m_2(t, r + \rho(1 - r), j) = \rho^2 + 2 \rho (1 - \rho) m(t, r, j) +
(1 - \rho)^2 m_2(t, r, j)`. -/
theorem condSecondMoment_record_affine {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (t : ℝ) {r ρ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (j : K) :
    condSecondMoment lam hlam Q hQ G hG t (recordUpdate r ρ) j =
      ρ ^ 2 + 2 * ρ * (1 - ρ) * condMean lam hlam Q hQ G hG t r j +
        (1 - ρ) ^ 2 * condSecondMoment lam hlam Q hQ G hG t r j := by
  let P₀ := pdmpPathLaw lam hlam Q hQ G hG 0 j
  have hup_mem : recordUpdate r ρ ∈ Set.Icc (0 : ℝ) 1 := recordUpdate_mem_Icc hr hρ
  have h1_aff : condMean lam hlam Q hQ G hG t r j =
      ∫ ω, (r + (1 - r) * pdmpRecordProcess ω t) ∂P₀ := by
    rw [condMean_def, pdmpExpectation_record_affine lam hlam Q hQ G hG hG_supp]
    refine integral_congr_ae ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp zero_le_one j] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    exact extendPDMPObs_idIccObs_of_mem
      ⟨add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) h01.1), by nlinarith [hr.2, h01.2]⟩ _
  have h2_aff : ∀ {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1),
      condSecondMoment lam hlam Q hQ G hG t u j =
        ∫ ω, (u + (1 - u) * pdmpRecordProcess ω t) ^ 2 ∂P₀ := by
    intro u hu
    rw [condSecondMoment_def, pdmpExpectation_record_affine lam hlam Q hQ G hG hG_supp]
    refine integral_congr_ae ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp zero_le_one j] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    exact extendPDMPObs_sqIccObs_of_mem
      ⟨add_nonneg hu.1 (mul_nonneg (sub_nonneg.mpr hu.2) h01.1), by nlinarith [hu.2, h01.2]⟩ _
  have hint1 : Integrable (fun ω : ℕ → PDMPStepState K ↦
      r + (1 - r) * pdmpRecordProcess ω t) P₀ := by
    refine Integrable.of_bound
      (measurable_const.add
        (measurable_const.mul (measurable_pdmpRecordProcess t))).aestronglyMeasurable
      1 ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp zero_le_one j] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) h01.1))]
    nlinarith [hr.2, h01.2]
  have hint2 : Integrable (fun ω : ℕ → PDMPStepState K ↦
      (r + (1 - r) * pdmpRecordProcess ω t) ^ 2) P₀ := by
    refine Integrable.of_bound
      ((measurable_const.add (measurable_const.mul (measurable_pdmpRecordProcess t))).pow_const
        2).aestronglyMeasurable 1 ?_
    filter_upwards [pdmpPathLaw_ae_path_properties hlam hQ hG hG_supp zero_le_one j] with ω hω
    have h01 := hω.2.2.2.2.2.1 t
    have hlo : 0 ≤ r + (1 - r) * pdmpRecordProcess ω t :=
      add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) h01.1)
    have hhi : r + (1 - r) * pdmpRecordProcess ω t ≤ 1 := by nlinarith [hr.2, h01.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  rw [h2_aff hup_mem, h1_aff, h2_aff hr]
  have halg : (fun ω : ℕ → PDMPStepState K ↦
      (recordUpdate r ρ + (1 - recordUpdate r ρ) * pdmpRecordProcess ω t) ^ 2) =
      fun ω : ℕ → PDMPStepState K ↦
        ρ ^ 2 + 2 * ρ * (1 - ρ) * (r + (1 - r) * pdmpRecordProcess ω t) +
          (1 - ρ) ^ 2 * (r + (1 - r) * pdmpRecordProcess ω t) ^ 2 := by
    ext ω
    rw [recordUpdate_def]
    ring
  rw [halg]
  exact integral_const_add_mul_add_mul P₀ (ρ ^ 2) (2 * ρ * (1 - ρ)) ((1 - ρ) ^ 2) hint1 hint2

/-- Second moment `\mu_{2,j} = \int_{[0, 1]} \rho^2 \, G_j(d\rho)` of the relative jump fraction
in regime `j` (Proposition 2). -/
@[expose] noncomputable def jumpSecondMoment {K : Type*} (G : K → Measure ℝ) (j : K) : ℝ :=
  ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ^ 2 ∂(G j)

/-- Definitional unfolding of `Papers.arxiv_2503_23221.jumpSecondMoment`. -/
theorem jumpSecondMoment_def {K : Type*} (G : K → Measure ℝ) (j : K) :
    jumpSecondMoment G j = ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ^ 2 ∂(G j) := rfl

/-- When `G_j` is a probability measure supported on `[0, 1]`, `\mu_{2,j} \in [0, 1]`. -/
theorem jumpSecondMoment_mem_Icc {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG_supp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ^ 2 ∂G ∈ Set.Icc (0 : ℝ) 1 := by
  have hreal : G.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, measure_Icc_eq_one_of_compl_null hG_supp, ENNReal.toReal_one]
  refine ⟨setIntegral_nonneg measurableSet_Icc fun ρ _ ↦ sq_nonneg ρ, ?_⟩
  have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂G) = 1 := by
    rw [setIntegral_const, hreal, one_smul]
  conv_rhs => rw [← hconst]
  exact setIntegral_mono_on ((continuous_id (X := ℝ)).pow 2).integrableOn_Icc
    (integrableOn_const (C := (1 : ℝ)) (hs := (measure_lt_top G _).ne))
    measurableSet_Icc fun ρ hρ ↦ by nlinarith [hρ.1, hρ.2]

/-- Moment ordering `\mu_{2,j} \le \mu_j` for jump distributions supported on `[0, 1]`. -/
theorem jumpSecondMoment_le_jumpMean {G : Measure ℝ} [IsProbabilityMeasure G] :
    (∫ ρ in Set.Icc (0 : ℝ) 1, ρ ^ 2 ∂G) ≤ ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ∂G :=
  setIntegral_mono_on ((continuous_id (X := ℝ)).pow 2).integrableOn_Icc
    (continuous_id (X := ℝ)).integrableOn_Icc measurableSet_Icc
    fun ρ hρ ↦ by nlinarith [hρ.1, hρ.2]

/-- Second-moment diagonal weight identity `1 - 2 \mu_j + \mu_{2,j} =
\int_{[0, 1]} (1 - \rho)^2 \, G_j(d\rho) \in [0, 1]`. -/
theorem one_sub_two_mul_jumpMean_add_jumpSecondMoment_mem_Icc
    {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG_supp : G (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    let μ := ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ∂G
    let μ₂ := ∫ ρ in Set.Icc (0 : ℝ) 1, ρ ^ 2 ∂G
    1 - 2 * μ + μ₂ ∈ Set.Icc (0 : ℝ) 1 := by
  intro μ μ₂
  have h01_1 : μ ∈ Set.Icc (0 : ℝ) 1 := jumpMean_mem_Icc hG_supp
  have hle : μ₂ ≤ μ := jumpSecondMoment_le_jumpMean
  refine ⟨?_, by linarith [h01_1.1]⟩
  have hcongr : (∫ ρ in Set.Icc (0 : ℝ) 1, (1 - ρ) ^ 2 ∂G) =
      ∫ ρ in Set.Icc (0 : ℝ) 1, (1 : ℝ) + (-2 : ℝ) * ρ + (1 : ℝ) * ρ ^ 2 ∂G :=
    setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ by ring
  have hnonneg : 0 ≤ ∫ ρ in Set.Icc (0 : ℝ) 1, (1 - ρ) ^ 2 ∂G :=
    setIntegral_nonneg measurableSet_Icc fun ρ _ ↦ sq_nonneg (1 - ρ)
  rw [hcongr, setIntegral_const_add_mul_add_mul_sq hG_supp 1 (-2) 1] at hnonneg
  linarith

/-- **Linearized Kolmogorov ODE for the conditional second moment** (§3.2, Proof of Proposition 2):
`\partial_t m_2(t, r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j}
(\mu_{2,j} + 2(\mu_j - \mu_{2,j}) m(t, r, j) +
(1 - 2\mu_j + \mu_{2,j}) m_2(t, r, j) - m_2(t, r, \nu))`. -/
theorem hasDerivWithinAt_condSecondMoment_linear {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ condSecondMoment lam hlam Q hQ G hG u r ν)
      (lam ν * ∑ j : K, Q ν j *
        (jumpSecondMoment G j +
          2 * (jumpMean G j - jumpSecondMoment G j) * condMean lam hlam Q hQ G hG t r j +
          (1 - 2 * jumpMean G j + jumpSecondMoment G j) *
            condSecondMoment lam hlam Q hQ G hG t r j -
          condSecondMoment lam hlam Q hQ G hG t r ν))
      (Set.Ici 0) t := by
  have h := hasDerivWithinAt_condSecondMoment_nonneg lam hlam Q hQ G hG hG_supp ht r ν
  convert h using 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  set m₁ := condMean lam hlam Q hQ G hG t r j
  set m₂ := condSecondMoment lam hlam Q hQ G hG t r j
  set m₂ν := condSecondMoment lam hlam Q hQ G hG t r ν
  have hcongr : (∫ ρ in Set.Icc (0 : ℝ) 1,
      (condSecondMoment lam hlam Q hQ G hG t (recordUpdate r ρ) j - m₂ν) ∂(G j)) =
      ∫ ρ in Set.Icc (0 : ℝ) 1,
        (m₂ - m₂ν) + 2 * (m₁ - m₂) * ρ + (1 - 2 * m₁ + m₂) * ρ ^ 2 ∂(G j) := by
    refine setIntegral_congr_fun measurableSet_Icc fun ρ hρ ↦ ?_
    rw [condSecondMoment_record_affine lam hlam Q hQ G hG hG_supp t hr hρ j]
    change (ρ ^ 2 + 2 * ρ * (1 - ρ) * m₁ + (1 - ρ) ^ 2 * m₂) - m₂ν = _
    ring
  rw [hcongr, setIntegral_const_add_mul_add_mul_sq (hG_supp j), jumpMean_def, jumpSecondMoment_def]
  ring

/-- Interior derivative (`t > 0`) for the linearized conditional second-moment ODE. -/
theorem hasDerivAt_condSecondMoment_linear {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    HasDerivAt (fun u : ℝ ↦ condSecondMoment lam hlam Q hQ G hG u r ν)
      (lam ν * ∑ j : K, Q ν j *
        (jumpSecondMoment G j +
          2 * (jumpMean G j - jumpSecondMoment G j) * condMean lam hlam Q hQ G hG t r j +
          (1 - 2 * jumpMean G j + jumpSecondMoment G j) *
            condSecondMoment lam hlam Q hQ G hG t r j -
          condSecondMoment lam hlam Q hQ G hG t r ν))
      t :=
  (hasDerivWithinAt_condSecondMoment_linear lam hlam Q hQ G hG hG_supp ht.le hr ν).hasDerivAt
    (Ici_mem_nhds ht)

end ConditionalSecondMoment

/-! ### 2. Coupled Second-Moment Matrix ODE and Duhamel Solution -/

section SecondMomentMatrixODE

/-- Regime-indexed conditional second-moment vector
`\bar{m}_2(t, r) = (m_2(t, r, \nu))_{\nu \in K}` (Proposition 2). -/
@[expose] noncomputable def condSecondMomentVec {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) : K → ℝ :=
  fun ν ↦ condSecondMoment lam hlam Q hQ G hG t r ν

/-- Definitional unfolding of `Papers.arxiv_2503_23221.condSecondMomentVec`. -/
theorem condSecondMomentVec_def {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t r : ℝ) :
    condSecondMomentVec lam hlam Q hQ G hG t r =
      fun ν ↦ condSecondMoment lam hlam Q hQ G hG t r ν := rfl

/-- Repaired second-moment generator matrix
`H = \Lambda Q (I - 2M + M_2) - \Lambda` governing `\partial_t \bar{m}_2(t, r)`
(Proposition 2, Eq. (25)). -/
@[expose] def secondMomentCoeffMatrix {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ μ₂ : K → ℝ) : Matrix K K ℝ :=
  Matrix.diagonal lam * Q *
    (1 - (2 : ℝ) • Matrix.diagonal μ + Matrix.diagonal μ₂) - Matrix.diagonal lam

/-- Definitional unfolding of `Papers.arxiv_2503_23221.secondMomentCoeffMatrix`. -/
theorem secondMomentCoeffMatrix_def {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ μ₂ : K → ℝ) :
    secondMomentCoeffMatrix lam Q μ μ₂ =
      Matrix.diagonal lam * Q *
        (1 - (2 : ℝ) • Matrix.diagonal μ + Matrix.diagonal μ₂) - Matrix.diagonal lam := rfl

/-- Identification
`secondMomentCoeffMatrix lam Q μ μ₂ = pdmpLinearMatrix lam Q (fun j ↦ 1 - 2 * μ j + μ₂ j)`. -/
theorem secondMomentCoeffMatrix_eq_pdmpLinearMatrix {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ μ₂ : K → ℝ) :
    secondMomentCoeffMatrix lam Q μ μ₂ =
      pdmpLinearMatrix lam Q (fun j ↦ 1 - 2 * μ j + μ₂ j) := by
  rw [secondMomentCoeffMatrix_def, pdmpLinearMatrix_def]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Coupling matrix `K = 2 \Lambda Q (M - M_2)` linking `\bar{m}(t, r)` into the second-moment
ODE `\partial_t \bar{m}_2(t, r) = H \bar{m}_2(t, r) + \Lambda Q \mu_2 + K \bar{m}(t, r)`
(Proposition 2, Eq. (25)). -/
@[expose] def secondMomentCouplingMatrix {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ μ₂ : K → ℝ) : Matrix K K ℝ :=
  (2 : ℝ) • (Matrix.diagonal lam * Q * (Matrix.diagonal μ - Matrix.diagonal μ₂))

/-- Definitional unfolding of `Papers.arxiv_2503_23221.secondMomentCouplingMatrix`. -/
theorem secondMomentCouplingMatrix_def {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ μ₂ : K → ℝ) :
    secondMomentCouplingMatrix lam Q μ μ₂ =
      (2 : ℝ) • (Matrix.diagonal lam * Q * (Matrix.diagonal μ - Matrix.diagonal μ₂)) := rfl

/-- Entrywise evaluation of `secondMomentCouplingMatrix`. -/
@[simp, grind =]
theorem secondMomentCouplingMatrix_apply {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (μ μ₂ : K → ℝ) (i j : K) :
    secondMomentCouplingMatrix lam Q μ μ₂ i j =
      2 * (lam i * Q i j * (μ j - μ₂ j)) := by
  simp only [secondMomentCouplingMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_sub, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Invertibility of `H = \Lambda Q (I - 2M + M_2) - \Lambda` when every regime has strictly
positive mean jump `0 < \mu_j` and `0 < \lambda_i`. -/
theorem isUnit_secondMomentCoeffMatrix_of_pos {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ_pos : ∀ j, 0 < jumpMean G j) :
    IsUnit (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)) := by
  rw [secondMomentCoeffMatrix_eq_pdmpLinearMatrix]
  refine isUnit_pdmpLinearMatrix_of_rowSum_pos hlam hQ
    (fun j ↦ @one_sub_two_mul_jumpMean_add_jumpSecondMoment_mem_Icc (G j) (hG j) (hG_supp j))
    fun i ↦ ?_
  have hw_pos : ∀ j, 0 < 1 - (1 - 2 * jumpMean G j + jumpSecondMoment G j) := fun j ↦ by
    have hle : jumpSecondMoment G j ≤ jumpMean G j := @jumpSecondMoment_le_jumpMean (G j) (hG j)
    linarith [hμ_pos j]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset K),
      0 ≤ Q i j * (1 - (1 - 2 * jumpMean G j + jumpSecondMoment G j)) := fun j _ ↦
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ) (hw_pos j).le
  by_contra hnot
  push Not at hnot
  have hall0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm hnot (Finset.sum_nonneg hnonneg))
  have hq0 : ∀ j : K, Q i j = 0 := fun j ↦
    (mul_eq_zero.mp (hall0 j (Finset.mem_univ j))).resolve_right (hw_pos j).ne'
  have hrow1 := Matrix.sum_row_of_mem_rowStochastic hQ i
  simp [hq0] at hrow1

/-- Invertibility of `H = \Lambda Q (I - 2M + M_2) - \Lambda` when `Q` is irreducible and at
least one regime `j₀` has strictly positive mean jump `0 < \mu_{j₀}`. -/
theorem isUnit_secondMomentCoeffMatrix_of_irreducible {K : Type*} [Fintype K] [DecidableEq K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (hQ_irr : Matrix.IsIrreducible Q)
    {G : K → Measure ℝ} (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ_pos : ∃ j₀, 0 < jumpMean G j₀) :
    IsUnit (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)) := by
  rw [secondMomentCoeffMatrix_eq_pdmpLinearMatrix]
  obtain ⟨j₀, hj₀⟩ := hμ_pos
  have hle : jumpSecondMoment G j₀ ≤ jumpMean G j₀ := @jumpSecondMoment_le_jumpMean (G j₀) (hG j₀)
  exact isUnit_pdmpLinearMatrix_of_irreducible hlam hQ hQ_irr
    (fun j ↦ @one_sub_two_mul_jumpMean_add_jumpSecondMoment_mem_Icc (G j) (hG j) (hG_supp j))
    ⟨j₀, by linarith⟩

/-- **Coupled matrix ODE for the conditional second moment** (Eq. (25)):
`\partial_t \bar{m}_2(t, r) = H \bar{m}_2(t, r) + (\Lambda Q \mu_2 + K \bar{m}(t, r))`
for all `t \ge 0` and `r \in [0, 1]`. -/
theorem hasDerivWithinAt_condSecondMomentVec_nonneg {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    let H := secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    let c := (Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G
    let b := secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G) *ᵥ
      condMeanVec lam hlam Q hQ G hG t r
    HasDerivWithinAt (fun u : ℝ ↦ condSecondMomentVec lam hlam Q hQ G hG u r ν)
      ((H *ᵥ condSecondMomentVec lam hlam Q hQ G hG t r + (c + b)) ν)
      (Set.Ici 0) t := by
  intro H c b
  have h := hasDerivWithinAt_condSecondMoment_linear lam hlam Q hQ G hG hG_supp ht hr ν
  simp only [condSecondMomentVec_def]
  convert h using 1
  dsimp only [H, c, b]
  rw [Pi.add_apply, Pi.add_apply, secondMomentCoeffMatrix_eq_pdmpLinearMatrix]
  simp only [condMeanVec_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.diagonal_apply, pdmpLinearMatrix_apply, secondMomentCouplingMatrix_apply, sub_mul,
    ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrow : (∑ j : K, Q ν j) = 1 := Matrix.sum_row_of_mem_rowStochastic hQ ν
  have h1 : lam ν * condSecondMoment lam hlam Q hQ G hG t r ν =
      ∑ j : K, lam ν * Q ν j * condSecondMoment lam hlam Q hQ G hG t r ν := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]
  rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Interior derivative (`t > 0`) for the matrix second-moment ODE. -/
theorem hasDerivAt_condSecondMomentVec {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    let H := secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    let c := (Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G
    let b := secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G) *ᵥ
      condMeanVec lam hlam Q hQ G hG t r
    HasDerivAt (fun u : ℝ ↦ condSecondMomentVec lam hlam Q hQ G hG u r ν)
      ((H *ᵥ condSecondMomentVec lam hlam Q hQ G hG t r + (c + b)) ν)
      t :=
  (hasDerivWithinAt_condSecondMomentVec_nonneg lam hlam Q hQ G hG hG_supp ht.le hr ν).hasDerivAt
    (Ici_mem_nhds ht)

private lemma continuousOn_coupling_mulVec {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0) (r : ℝ) (i : K) :
    ContinuousOn (fun s : ℝ ↦
      (secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G) *ᵥ
        condMeanVec lam hlam Q hQ G hG s r) i) (Set.Ici 0) := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul
    (continuous_condMean_time lam hlam Q hQ G hG hG_supp r j).continuousOn

/-- **Duhamel integral solution for the conditional second-moment vector** (unconditionally valid
without invertibility hypotheses on `H`):
`\bar{m}_2(t, r) = e^{H t} r^2 +
\int_0^t e^{H(t - s)} (\Lambda Q \mu_2 + K \bar{m}(s, r)) \, ds`. -/
theorem condSecondMomentVec_eq_integral {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    let H := secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    let c := (Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G
    let b : ℝ → K → ℝ := fun s ↦
      secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G) *ᵥ
        condMeanVec lam hlam Q hQ G hG s r
    condSecondMomentVec lam hlam Q hQ G hG t r ν =
      (NormedSpace.exp (t • H) *ᵥ (fun _ ↦ r ^ 2)) ν +
        ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • H) *ᵥ (c + b s)) ν :=
  linear_ode_duhamel_sol
    (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G))
    (fun s ↦ (Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G +
      secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G) *ᵥ
        condMeanVec lam hlam Q hQ G hG s r)
    (fun i ↦ continuousOn_const.add (continuousOn_coupling_mulVec lam hlam Q hQ G hG hG_supp r i))
    (fun s ↦ condSecondMomentVec lam hlam Q hQ G hG s r)
    (fun _ ↦ r ^ 2)
    (funext fun ν ↦ condSecondMoment_zero lam hlam Q hQ G hG hG_supp hr ν)
    (fun i ↦ (continuous_condSecondMoment_time lam hlam Q hQ G hG hG_supp r i).continuousOn)
    (fun _ hs i ↦ hasDerivAt_condSecondMomentVec lam hlam Q hQ G hG hG_supp hs hr i)
    ht ν

/-- **Closed-form Duhamel solution for the conditional second-moment vector** (repaired Eq. (27)):
whenever `H = \Lambda Q (I - 2M + M_2) - \Lambda` is invertible,
`\bar{m}_2(t, r) = e^{H t} r^2 + (e^{H t} - I) H^{-1} \Lambda Q \mu_2 +
\int_0^t e^{H(t - s)} K \bar{m}(s, r) \, ds` for `t \ge 0` and `r \in [0, 1]`. -/
theorem condSecondMomentVec_eq {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hH : IsUnit (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)))
    {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    let H := secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    let Kmat := secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G)
    condSecondMomentVec lam hlam Q hQ G hG t r ν =
      (NormedSpace.exp (t • H) *ᵥ (fun _ ↦ r ^ 2)) ν +
        ((NormedSpace.exp (t • H) - 1) *ᵥ
          (H⁻¹ *ᵥ ((Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G))) ν +
        ∫ s in (0 : ℝ)..t,
          (NormedSpace.exp ((t - s) • H) *ᵥ
            (Kmat *ᵥ condMeanVec lam hlam Q hQ G hG s r)) ν :=
  linear_ode_affine_duhamel_sol
    (secondMomentCoeffMatrix lam Q (jumpMean G) (jumpSecondMoment G)) hH
    ((Matrix.diagonal lam * Q) *ᵥ jumpSecondMoment G)
    (fun s ↦ secondMomentCouplingMatrix lam Q (jumpMean G) (jumpSecondMoment G) *ᵥ
      condMeanVec lam hlam Q hQ G hG s r)
    (continuousOn_coupling_mulVec lam hlam Q hQ G hG hG_supp r)
    (fun s ↦ condSecondMomentVec lam hlam Q hQ G hG s r)
    (fun _ ↦ r ^ 2)
    (funext fun ν ↦ condSecondMoment_zero lam hlam Q hQ G hG hG_supp hr ν)
    (fun i ↦ (continuous_condSecondMoment_time lam hlam Q hQ G hG hG_supp r i).continuousOn)
    (fun _ hs i ↦ hasDerivAt_condSecondMomentVec lam hlam Q hQ G hG hG_supp hs hr i)
    ht ν

end SecondMomentMatrixODE

end Papers.arxiv_2503_23221
