module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2509_13493.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2509_13493.DriftSpectra
import Papers.arxiv_2509_13493.StochasticApprox

/-!
# Reinforced Agent Dynamics with External Forcing Input

This module proves invertibility of the competitive and cooperative drift matrices and
almost-sure convergence to the unique affine equilibrium `-K⁻¹ c` for reinforced multi-agent
dynamics driven by an adapted random forcing sequence `(q_n)` in `[0, 1]^V` converging almost
surely to `q`, under standard Lean axioms. Both the sharp Taussky reachability condition and its
strongly connected corollary are proved, together with genuine probability-space counterexamples
demonstrating the necessity of reachability when `A` is reducible.

## Main declarations

- `Papers.arxiv_2509_13493.isUnit_competitiveK_of_taussky`,
  `Papers.arxiv_2509_13493.isUnit_competitiveK_of_irreducible_substochastic`,
  `Papers.arxiv_2509_13493.isUnit_cooperativeK_of_taussky`,
  `Papers.arxiv_2509_13493.isUnit_cooperativeK_of_irreducible_substochastic`:
  invertibility of `competitiveK A` and `cooperativeK A`.
- `Papers.arxiv_2509_13493.competitiveForcing_isUnit_and_ae_tendsto`,
  `Papers.arxiv_2509_13493.competitiveForcing_isUnit_and_ae_tendsto_of_irreducible`:
  almost-sure convergence of competitive forcing dynamics to `-(competitiveK A)⁻¹ *ᵥ c(ω)`.
- `Papers.arxiv_2509_13493.cooperativeForcing_isUnit_and_ae_tendsto`,
  `Papers.arxiv_2509_13493.cooperativeForcing_isUnit_and_ae_tendsto_of_irreducible`:
  almost-sure convergence of cooperative forcing dynamics to `-(cooperativeK A)⁻¹ *ᵥ c(ω)`,
  along with spatially uniform synchronization `cooperativeForcing_const_equilibrium`.
- `Papers.arxiv_2509_13493.erratumForcingMatrix`,
  `Papers.arxiv_2509_13493.not_isUnit_competitiveK_erratumForcingMatrix`,
  `Papers.arxiv_2509_13493.not_isUnit_cooperativeK_erratumForcingMatrix`,
  `Papers.arxiv_2509_13493.erratumForcing_counterexample`:
  two-agent reducible strictly row-substochastic counterexample showing that without reachability
  of strictly substochastic rows, neither `competitiveK A` nor `cooperativeK A` is invertible and
  valid forcing trajectories depend persistently on initial conditions.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section
  `\label{sec:competitiveforce}`, equations `\eqref{equation3}`–`\eqref{equation5}`, Theorem
  `\label{forcing}` at lines 392–411, and Remark `\label{THMQcooperative}` at lines 413–416).

## Formalization Notes

- Section `\label{sec:competitiveforce}` (`Main-arxiv.tex`, line 374) states as its standing
  assumption only that `A` is row-substochastic with at least one row `h` satisfying
  `∑_j α_{hj} < 1`, without assuming irreducibility of `A` or directed reachability to a strictly
  substochastic row, whereas the proof of Theorem `\label{forcing}` (line 405) invokes Theorem
  `\label{gervsgorin}`(ii) (which requires irreducibility). When an isolated closed class has row
  sums equal to `1` (`erratumForcingMatrix`), `K` is singular in both the competitive and
  cooperative settings and initial-condition-independent convergence fails; see
  `erratumForcing_counterexample` and `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Drift Matrix Invertibility and Forcing Drift Continuity -/

section DriftAndForcingLimits

variable {V : Type*} [Fintype V]

/-- Under Taussky reachability of strictly substochastic rows in `interactionDigraph A` for a
row-substochastic matrix `A`, the competitive drift matrix `competitiveK A` is invertible. -/
theorem isUnit_competitiveK_of_taussky [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1) :
    IsUnit (competitiveK A) :=
  (isUnit_and_isHurwitzStable_competitiveK_of_taussky hA hreach).1

/-- For a row-substochastic matrix `A` with strongly connected interaction digraph and at least
one strictly substochastic row, the competitive drift matrix `competitiveK A` is invertible. -/
theorem isUnit_competitiveK_of_irreducible_substochastic [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsRowSubstochastic) (hirr : (interactionDigraph A).IsStronglyConnected)
    (hstrict : ∃ h : V, ∑ j, A h j < 1) :
    IsUnit (competitiveK A) :=
  (isUnit_and_isHurwitzStable_competitiveK_of_irreducible_substochastic hA hirr hstrict).1

/-- Under Taussky reachability of strictly substochastic rows in `interactionDigraph A` for a
row-substochastic matrix `A`, the cooperative drift matrix `cooperativeK A` is invertible. -/
theorem isUnit_cooperativeK_of_taussky [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1) :
    IsUnit (cooperativeK A) :=
  (isUnit_and_isHurwitzStable_cooperativeK_of_taussky hA hreach).1

/-- For a row-substochastic matrix `A` with strongly connected interaction digraph and at least
one strictly substochastic row, the cooperative drift matrix `cooperativeK A` is invertible. -/
theorem isUnit_cooperativeK_of_irreducible_substochastic [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsRowSubstochastic) (hirr : (interactionDigraph A).IsStronglyConnected)
    (hstrict : ∃ h : V, ∑ j, A h j < 1) :
    IsUnit (cooperativeK A) :=
  (isUnit_and_isHurwitzStable_cooperativeK_of_irreducible_substochastic hA hirr hstrict).1

/-- Coordinatewise convergence `qSeq n i → qLim i` implies convergence of the competitive forcing
drift coordinate `competitiveForcingC A (qSeq n) i → competitiveForcingC A qLim i`. -/
theorem tendsto_competitiveForcingC_apply (A : Matrix V V ℝ) {qSeq : ℕ → V → ℝ} {qLim : V → ℝ}
    {i : V} (hq : Tendsto (fun n ↦ qSeq n i) atTop (𝓝 (qLim i))) :
    Tendsto (fun n ↦ competitiveForcingC A (qSeq n) i) atTop
      (𝓝 (competitiveForcingC A qLim i)) := by
  simp only [competitiveForcingC_apply]
  exact (hq.const_mul (1 - ∑ j, A i j)).const_add ((∑ j, A i j) - A i i)

/-- Coordinatewise convergence `qSeq n i → qLim i` implies convergence of the cooperative forcing
drift coordinate `cooperativeForcingC A (qSeq n) i → cooperativeForcingC A qLim i`. -/
theorem tendsto_cooperativeForcingC_apply (A : Matrix V V ℝ) {qSeq : ℕ → V → ℝ} {qLim : V → ℝ}
    {i : V} (hq : Tendsto (fun n ↦ qSeq n i) atTop (𝓝 (qLim i))) :
    Tendsto (fun n ↦ cooperativeForcingC A (qSeq n) i) atTop
      (𝓝 (cooperativeForcingC A qLim i)) := by
  simp only [cooperativeForcingC_apply]
  exact hq.const_mul (1 - ∑ j, A i j)

/-- Under spatially uniform forcing `q = fun _ ↦ c₀`, if `cooperativeK A` is invertible, then the
cooperative forcing equilibrium `-(cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (fun _ ↦ c₀)` is
the synchronized constant vector `fun _ ↦ c₀`. -/
theorem cooperativeForcing_const_equilibrium [DecidableEq V] {A : Matrix V V ℝ}
    (hunit : IsUnit (cooperativeK A)) (c₀ : ℝ) :
    -((cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (fun _ ↦ c₀)) = fun _ ↦ c₀ := by
  have hdet : IsUnit (cooperativeK A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : -cooperativeForcingC A (fun _ ↦ c₀) = cooperativeK A *ᵥ (fun _ : V ↦ c₀) := by
    ext i
    rw [Pi.neg_apply, cooperativeForcingC_apply, cooperativeK_def, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    simp_rw [← Finset.sum_mul]; ring
  rw [← Matrix.mulVec_neg, hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Under neutral forcing `q = fun _ ↦ 1 / 2`, if `competitiveK A` is invertible, then the
competitive forcing equilibrium `-(competitiveK A)⁻¹ *ᵥ competitiveForcingC A (fun _ ↦ 1 / 2)` is
the uniform vector `fun _ ↦ 1 / 2`. -/
theorem competitiveForcing_half_equilibrium [DecidableEq V] {A : Matrix V V ℝ}
    (hunit : IsUnit (competitiveK A)) :
    -((competitiveK A)⁻¹ *ᵥ competitiveForcingC A (fun _ ↦ (1 / 2 : ℝ))) =
      fun _ ↦ (1 / 2 : ℝ) := by
  have hdet : IsUnit (competitiveK A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : -competitiveForcingC A (fun _ ↦ (1 / 2 : ℝ)) =
      competitiveK A *ᵥ (fun _ : V ↦ (1 / 2 : ℝ)) := by
    ext i
    have hrew := competitiveK_mulVec_add_forcingC A (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) i
    have hrow : ∑ j ∈ Finset.univ.erase i, A i j = (∑ j, A i j) - A i i := by
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)]
    have hsub : ∑ j ∈ Finset.univ.erase i, A i j * (1 - (1 / 2 : ℝ)) =
        ((∑ j, A i j) - A i i) * (1 / 2 : ℝ) := by rw [← Finset.sum_mul, hrow]; ring
    rw [Pi.add_apply] at hrew; rw [Pi.neg_apply]; linarith
  rw [← Matrix.mulVec_neg, hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

end DriftAndForcingLimits

/-! ### 2. Competitive Dynamics with External Forcing -/

section CompetitiveForcing

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]

/-- **Convergence of competitive reinforced dynamics with external forcing (Taussky reachability
form)**: if `A` is row-substochastic and every agent `i` can reach an agent `h` with
`∑ j, A h j < 1` in `interactionDigraph A`, then `competitiveK A` is invertible, and for any
competitive forcing system `(Z, Y)` with step size `r` (`IsStepSize r`) whose adapted forcing
`q n` converges a.s. coordinatewise to `qLim`, `competitiveForcingC A (q n ω)` converges a.s. to
`competitiveForcingC A (qLim ω)` and `Z n ω` converges a.s. coordinatewise to
`-(competitiveK A)⁻¹ *ᵥ competitiveForcingC A (qLim ω)`. -/
theorem competitiveForcing_isUnit_and_ae_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1)
    {q : ℕ → Ω → V → ℝ} {qLim : Ω → V → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveForcingDynamics r A q ℱ P Z Y)
    (hq_tendsto : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ q n ω i) atTop (𝓝 (qLim ω i))) :
    IsUnit (competitiveK A) ∧
      (∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ competitiveForcingC A (q n ω) i) atTop
          (𝓝 (competitiveForcingC A (qLim ω) i))) ∧
      ∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ Z n ω i) atTop
          (𝓝 ((-((competitiveK A)⁻¹ *ᵥ competitiveForcingC A (qLim ω))) i)) := by
  obtain ⟨hunit, hhurw⟩ := isUnit_and_isHurwitzStable_competitiveK_of_taussky hA hreach
  obtain ⟨hbase, _, _, _⟩ := (isCompetitiveForcingDynamics_iff r A q ℱ P Z Y).mp hdyn
  have hc_tendsto : ∀ᵐ ω ∂P, ∀ i,
      Tendsto (fun n ↦ competitiveForcingC A (q n ω) i) atTop
        (𝓝 (competitiveForcingC A (qLim ω) i)) :=
    hq_tendsto.mono fun ω hω i ↦ tendsto_competitiveForcingC_apply A (hω i)
  have hZ_tendsto := hurwitz_affine_reinforced_ae_tendsto hr hhurw hbase hc_tendsto
    (ae_vecState_succ_competitiveForcing hdyn)
  exact ⟨hunit, hc_tendsto, hZ_tendsto.mono fun ω hω i ↦ tendsto_pi_nhds.mp hω i⟩

/-- **Convergence of competitive reinforced dynamics with external forcing (strongly connected
corollary)**: if `A` is row-substochastic with strongly connected `interactionDigraph A` and at
least one strictly substochastic row `∑ j, A h j < 1`, then `competitiveK A` is invertible and
`Z n` converges a.s. coordinatewise to `-(competitiveK A)⁻¹ *ᵥ competitiveForcingC A (qLim ·)`. -/
theorem competitiveForcing_isUnit_and_ae_tendsto_of_irreducible {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : A.IsRowSubstochastic) (hirr : (interactionDigraph A).IsStronglyConnected)
    (hstrict : ∃ h : V, ∑ j, A h j < 1) {q : ℕ → Ω → V → ℝ} {qLim : Ω → V → ℝ}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveForcingDynamics r A q ℱ P Z Y)
    (hq_tendsto : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ q n ω i) atTop (𝓝 (qLim ω i))) :
    IsUnit (competitiveK A) ∧
      (∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ competitiveForcingC A (q n ω) i) atTop
          (𝓝 (competitiveForcingC A (qLim ω) i))) ∧
      ∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ Z n ω i) atTop
          (𝓝 ((-((competitiveK A)⁻¹ *ᵥ competitiveForcingC A (qLim ω))) i)) := by
  obtain ⟨h₀, hh₀⟩ := hstrict
  exact competitiveForcing_isUnit_and_ae_tendsto hr hA
    (fun i ↦ ⟨h₀, Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr i h₀, hh₀⟩)
    hdyn hq_tendsto

/-- Almost-sure `[0, 1]` bounds on both `qLim` and the limiting equilibrium under competitive
forcing dynamics. -/
theorem ae_qLim_and_competitiveForcing_limit_mem_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1)
    {q : ℕ → Ω → V → ℝ} {qLim : Ω → V → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCompetitiveForcingDynamics r A q ℱ P Z Y)
    (hq_tendsto : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ q n ω i) atTop (𝓝 (qLim ω i))) :
    ∀ᵐ ω ∂P, (∀ i, qLim ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, (-((competitiveK A)⁻¹ *ᵥ competitiveForcingC A (qLim ω))) i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hbase, _, hq_mem, _⟩ := (isCompetitiveForcingDynamics_iff r A q ℱ P Z Y).mp hdyn
  filter_upwards [hq_tendsto,
    (competitiveForcing_isUnit_and_ae_tendsto hr hA hreach hdyn hq_tendsto).2.2] with ω hqω hZω
  exact ⟨fun i ↦ isClosed_Icc.mem_of_tendsto (hqω i)
      (Filter.Eventually.of_forall fun n ↦ hq_mem n ω i),
    fun i ↦ isClosed_Icc.mem_of_tendsto (hZω i)
      (Filter.Eventually.of_forall fun n ↦ hbase.Z_mem_Icc hr n ω i)⟩

end CompetitiveForcing

/-! ### 3. Cooperative Dynamics with External Forcing -/

section CooperativeForcing

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V] [DecidableEq V]

/-- **Convergence of cooperative reinforced dynamics with external forcing (Taussky reachability
form)**: if `A` is row-substochastic and every agent `i` can reach an agent `h` with
`∑ j, A h j < 1` in `interactionDigraph A`, then `cooperativeK A` is invertible, and for any
cooperative forcing system `(Z, Y)` with step size `r` (`IsStepSize r`) whose adapted forcing
`q n` converges a.s. coordinatewise to `qLim`, `cooperativeForcingC A (q n ω)` converges a.s. to
`cooperativeForcingC A (qLim ω)` and `Z n ω` converges a.s. coordinatewise to
`-(cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (qLim ω)`. -/
theorem cooperativeForcing_isUnit_and_ae_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1)
    {q : ℕ → Ω → V → ℝ} {qLim : Ω → V → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCooperativeForcingDynamics r A q ℱ P Z Y)
    (hq_tendsto : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ q n ω i) atTop (𝓝 (qLim ω i))) :
    IsUnit (cooperativeK A) ∧
      (∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ cooperativeForcingC A (q n ω) i) atTop
          (𝓝 (cooperativeForcingC A (qLim ω) i))) ∧
      ∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ Z n ω i) atTop
          (𝓝 ((-((cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (qLim ω))) i)) := by
  obtain ⟨hunit, hhurw⟩ := isUnit_and_isHurwitzStable_cooperativeK_of_taussky hA hreach
  obtain ⟨hbase, _, _, _⟩ := (isCooperativeForcingDynamics_iff r A q ℱ P Z Y).mp hdyn
  have hc_tendsto : ∀ᵐ ω ∂P, ∀ i,
      Tendsto (fun n ↦ cooperativeForcingC A (q n ω) i) atTop
        (𝓝 (cooperativeForcingC A (qLim ω) i)) :=
    hq_tendsto.mono fun ω hω i ↦ tendsto_cooperativeForcingC_apply A (hω i)
  have hZ_tendsto := hurwitz_affine_reinforced_ae_tendsto hr hhurw hbase hc_tendsto
    (ae_vecState_succ_cooperativeForcing hdyn)
  exact ⟨hunit, hc_tendsto, hZ_tendsto.mono fun ω hω i ↦ tendsto_pi_nhds.mp hω i⟩

/-- **Convergence of cooperative reinforced dynamics with external forcing (strongly connected
corollary)**: if `A` is row-substochastic with strongly connected `interactionDigraph A` and at
least one strictly substochastic row `∑ j, A h j < 1`, then `cooperativeK A` is invertible and
`Z n` converges a.s. coordinatewise to `-(cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (qLim ·)`. -/
theorem cooperativeForcing_isUnit_and_ae_tendsto_of_irreducible {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : A.IsRowSubstochastic) (hirr : (interactionDigraph A).IsStronglyConnected)
    (hstrict : ∃ h : V, ∑ j, A h j < 1) {q : ℕ → Ω → V → ℝ} {qLim : Ω → V → ℝ}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCooperativeForcingDynamics r A q ℱ P Z Y)
    (hq_tendsto : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ q n ω i) atTop (𝓝 (qLim ω i))) :
    IsUnit (cooperativeK A) ∧
      (∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ cooperativeForcingC A (q n ω) i) atTop
          (𝓝 (cooperativeForcingC A (qLim ω) i))) ∧
      ∀ᵐ ω ∂P, ∀ i,
        Tendsto (fun n ↦ Z n ω i) atTop
          (𝓝 ((-((cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (qLim ω))) i)) := by
  obtain ⟨h₀, hh₀⟩ := hstrict
  exact cooperativeForcing_isUnit_and_ae_tendsto hr hA
    (fun i ↦ ⟨h₀, Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hirr i h₀, hh₀⟩)
    hdyn hq_tendsto

/-- Almost-sure `[0, 1]` bounds on both `qLim` and the limiting equilibrium under cooperative
forcing dynamics. -/
theorem ae_qLim_and_cooperativeForcing_limit_mem_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : A.IsRowSubstochastic)
    (hreach : ∀ i : V, ∃ h : V,
      Relation.ReflTransGen (interactionDigraph A).Adj i h ∧ ∑ j, A h j < 1)
    {q : ℕ → Ω → V → ℝ} {qLim : Ω → V → ℝ} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsCooperativeForcingDynamics r A q ℱ P Z Y)
    (hq_tendsto : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ q n ω i) atTop (𝓝 (qLim ω i))) :
    ∀ᵐ ω ∂P, (∀ i, qLim ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, (-((cooperativeK A)⁻¹ *ᵥ cooperativeForcingC A (qLim ω))) i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hbase, _, hq_mem, _⟩ := (isCooperativeForcingDynamics_iff r A q ℱ P Z Y).mp hdyn
  filter_upwards [hq_tendsto,
    (cooperativeForcing_isUnit_and_ae_tendsto hr hA hreach hdyn hq_tendsto).2.2] with ω hqω hZω
  exact ⟨fun i ↦ isClosed_Icc.mem_of_tendsto (hqω i)
      (Filter.Eventually.of_forall fun n ↦ hq_mem n ω i),
    fun i ↦ isClosed_Icc.mem_of_tendsto (hZω i)
      (Filter.Eventually.of_forall fun n ↦ hbase.Z_mem_Icc hr n ω i)⟩

end CooperativeForcing

/-! ### 4. Reducible Counterexamples and Intended-Domain Non-Vacuity -/

section CounterexamplesAndNonVacuity

/-- Two-agent reducible interaction matrix `[[1, 0], [0, 0]]` on `Fin 2`, where agent `0` forms
an isolated closed class with row sum `1` and agent `1` has strictly substochastic row sum `0`. -/
def erratumForcingMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional expansion of `erratumForcingMatrix`. -/
theorem erratumForcingMatrix_def : erratumForcingMatrix = Matrix.of ![![1, 0], ![0, 0]] := by rfl

@[simp, grind =] theorem erratumForcingMatrix_zero_zero : erratumForcingMatrix 0 0 = 1 := by rfl
@[simp, grind =] theorem erratumForcingMatrix_zero_one : erratumForcingMatrix 0 1 = 0 := by rfl
@[simp, grind =] theorem erratumForcingMatrix_one_zero : erratumForcingMatrix 1 0 = 0 := by rfl
@[simp, grind =] theorem erratumForcingMatrix_one_one : erratumForcingMatrix 1 1 = 0 := by rfl

/-- `erratumForcingMatrix` is strictly row-substochastic (`∑ j, A 0 j = 1`, `∑ j, A 1 j = 0`). -/
theorem isStrictlyRowSubstochastic_erratumForcingMatrix :
    erratumForcingMatrix.IsStrictlyRowSubstochastic := by
  rw [Matrix.isStrictlyRowSubstochastic_iff, Matrix.isRowSubstochastic_iff]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, 1, by simp [Fin.sum_univ_two]⟩
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp [Fin.sum_univ_two]

/-- Agent `0` in `erratumForcingMatrix` cannot reach any strictly substochastic row in
`interactionDigraph erratumForcingMatrix`. -/
theorem not_taussky_erratumForcingMatrix :
    ¬ ∀ i : Fin 2, ∃ h : Fin 2,
      Relation.ReflTransGen (interactionDigraph erratumForcingMatrix).Adj i h ∧
        ∑ j, erratumForcingMatrix h j < 1 := by
  intro hall
  obtain ⟨h, hpath, hlt⟩ := hall 0
  have hno_edge : ∀ u v : Fin 2, ¬ (interactionDigraph erratumForcingMatrix).Adj u v := by
    intro u v hadj
    rw [interactionDigraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj
  have h0 : h = 0 := by
    induction hpath with
    | refl => rfl
    | @tail b c _ hbc _ => exact False.elim (hno_edge b c hbc)
  subst h0; simp [Fin.sum_univ_two] at hlt

/-- Despite `erratumForcingMatrix` being strictly row-substochastic, its competitive drift matrix
`competitiveK erratumForcingMatrix` is singular. -/
theorem not_isUnit_competitiveK_erratumForcingMatrix :
    ¬ IsUnit (competitiveK erratumForcingMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  have h00 : competitiveK erratumForcingMatrix 0 0 = 0 := by simp [competitiveK_apply_self]
  have h01 : competitiveK erratumForcingMatrix 0 1 = 0 := by
    rw [competitiveK_apply_ne _ (by decide)]; simp
  rw [h00, h01]; ring

/-- Despite `erratumForcingMatrix` being strictly row-substochastic, its cooperative drift matrix
`cooperativeK erratumForcingMatrix` is singular. -/
theorem not_isUnit_cooperativeK_erratumForcingMatrix :
    ¬ IsUnit (cooperativeK erratumForcingMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  have h00 : cooperativeK erratumForcingMatrix 0 0 = 0 := by simp [cooperativeK_apply_self]
  have h01 : cooperativeK erratumForcingMatrix 0 1 = 0 := by
    rw [cooperativeK_apply_ne _ (by decide)]; simp
  rw [h00, h01]; ring

/-- Constant forcing sequence `q_n(ω) = ![1 / 2, 0]` in `[0, 1]²` on `Ω = Unit`. -/
noncomputable def erratumForcingInput (_n : ℕ) (_ω : Unit) : Fin 2 → ℝ := ![1 / 2, 0]

/-- Definitional expansion of `erratumForcingInput`. -/
theorem erratumForcingInput_def : erratumForcingInput = fun _ _ ↦ ![1 / 2, 0] := by rfl

@[simp, grind =] theorem erratumForcingInput_apply (n : ℕ) (ω : Unit) (i : Fin 2) :
    erratumForcingInput n ω i = (![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) i := by rfl

/-- Stationary `[0, 0]` trajectory on `Ω = Unit`. -/
def erratumTrajectoryZero (_n : ℕ) (_ω : Unit) : Fin 2 → ℝ := ![0, 0]

/-- Definitional expansion of `erratumTrajectoryZero`. -/
theorem erratumTrajectoryZero_def : erratumTrajectoryZero = fun _ _ ↦ ![0, 0] := by rfl

@[simp, grind =] theorem erratumTrajectoryZero_apply (n : ℕ) (ω : Unit) (i : Fin 2) :
    erratumTrajectoryZero n ω i = (![(0 : ℝ), 0] : Fin 2 → ℝ) i := by rfl

/-- Stationary `[1, 0]` trajectory on `Ω = Unit`. -/
def erratumTrajectoryOneZero (_n : ℕ) (_ω : Unit) : Fin 2 → ℝ := ![1, 0]

/-- Definitional expansion of `erratumTrajectoryOneZero`. -/
theorem erratumTrajectoryOneZero_def : erratumTrajectoryOneZero = fun _ _ ↦ ![1, 0] := by rfl

@[simp, grind =] theorem erratumTrajectoryOneZero_apply (n : ℕ) (ω : Unit) (i : Fin 2) :
    erratumTrajectoryOneZero n ω i = (![(1 : ℝ), 0] : Fin 2 → ℝ) i := by rfl

private lemma erase_fin_two_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma erase_fin_two_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma isReinforcedBase_timeConst {Ω : Type*} {mΩ : MeasurableSpace Ω} (r : ℕ → ℝ)
    {ℱ : Filtration ℕ mΩ} {v : Ω → Fin 2 → ℝ} (hmeas : ∀ n i, StronglyMeasurable[ℱ n] (v · i))
    (h01 : ∀ ω i, v ω i = 0 ∨ v ω i = 1) :
    IsReinforcedBase r ℱ (fun _ ↦ v) (fun _ ↦ v) := by
  rw [isReinforcedBase_iff]
  refine ⟨fun i ↦ hmeas 0 i, fun n i ↦ hmeas (n + 1) i, fun ω i ↦ ?_, fun _ ω i ↦ h01 ω i,
    fun _ _ _ ↦ by ring⟩
  rcases h01 ω i with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma isForcingDynamics_unit_const (r : ℕ → ℝ)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
    (P : Measure Unit) [IsProbabilityMeasure P] {a₀ : ℝ} (ha₀ : a₀ = 0 ∨ a₀ = 1) :
    IsCompetitiveForcingDynamics r erratumForcingMatrix erratumForcingInput ℱ P
        (fun _ _ ↦ ![a₀, 0]) (fun _ _ ↦ ![a₀, 0]) ∧
      IsCooperativeForcingDynamics r erratumForcingMatrix erratumForcingInput ℱ P
        (fun _ _ ↦ ![a₀, 0]) (fun _ _ ↦ ![a₀, 0]) := by
  have hq_mem : ∀ ω : Unit, ∀ i : Fin 2,
      (![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun _ i ↦ by
    fin_cases i <;> norm_num
  have hbase : IsReinforcedBase r ℱ (fun _ _ ↦ ![a₀, 0]) (fun _ _ ↦ ![a₀, 0]) :=
    isReinforcedBase_timeConst r (fun _ _ ↦ stronglyMeasurable_const) fun _ i ↦ by
      fin_cases i
      · exact ha₀
      · exact Or.inl rfl
  refine ⟨(isCompetitiveForcingDynamics_iff _ _ _ _ _ _ _).mpr
      ⟨hbase, fun _ _ ↦ stronglyMeasurable_const, fun _ ↦ hq_mem, fun n i ↦ ?_⟩,
    (isCooperativeForcingDynamics_iff _ _ _ _ _ _ _).mpr
      ⟨hbase, fun _ _ ↦ stronglyMeasurable_const, fun _ ↦ hq_mem, fun n i ↦ ?_⟩⟩
  · rw [condExp_const (ℱ.le n)]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    fin_cases i <;> simp [erase_fin_two_zero, erase_fin_two_one, Fin.sum_univ_two]
  · rw [condExp_const (ℱ.le n)]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- **Genuine-carrier counterexample to un-repaired forcing convergence on reducible graphs**:
for the strictly row-substochastic matrix `erratumForcingMatrix`, Polya urn step size
`urnStepSize 1`, probability measure `Measure.dirac ()`, constant filtration, and constant forcing
input `erratumForcingInput` (`![1 / 2, 0] ∈ [0, 1]²`), both `erratumTrajectoryZero` (`![0, 0]`)
and `erratumTrajectoryOneZero` (`![1, 0]`) satisfy both `IsCompetitiveForcingDynamics` and
`IsCooperativeForcingDynamics`, yet neither `competitiveK` nor `cooperativeK` is invertible and no
initial-state-independent random vector `zLim` is the almost-sure limit of both trajectories. -/
theorem erratumForcing_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      Filtration.const ℕ inferInstance le_rfl
    let r : ℕ → ℝ := urnStepSize 1
    let qLim : Unit → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 0]
    erratumForcingMatrix.IsStrictlyRowSubstochastic ∧
      IsStepSize r ∧
      (∀ ω i, qLim ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ erratumForcingInput n ω i) atTop (𝓝 (qLim ω i))) ∧
      ¬ IsUnit (competitiveK erratumForcingMatrix) ∧
      ¬ IsUnit (cooperativeK erratumForcingMatrix) ∧
      IsCompetitiveForcingDynamics r erratumForcingMatrix erratumForcingInput ℱ P
        erratumTrajectoryZero erratumTrajectoryZero ∧
      IsCompetitiveForcingDynamics r erratumForcingMatrix erratumForcingInput ℱ P
        erratumTrajectoryOneZero erratumTrajectoryOneZero ∧
      IsCooperativeForcingDynamics r erratumForcingMatrix erratumForcingInput ℱ P
        erratumTrajectoryZero erratumTrajectoryZero ∧
      IsCooperativeForcingDynamics r erratumForcingMatrix erratumForcingInput ℱ P
        erratumTrajectoryOneZero erratumTrajectoryOneZero ∧
      ¬ ∃ zLim : Unit → Fin 2 → ℝ,
        (∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ erratumTrajectoryZero n ω i) atTop (𝓝 (zLim ω i))) ∧
        (∀ᵐ ω ∂P, ∀ i,
          Tendsto (fun n ↦ erratumTrajectoryOneZero n ω i) atTop (𝓝 (zLim ω i))) := by
  intro P ℱ r qLim
  obtain ⟨hcomp0, hcoop0⟩ := isForcingDynamics_unit_const r ℱ P (Or.inl rfl)
  obtain ⟨hcomp1, hcoop1⟩ := isForcingDynamics_unit_const r ℱ P (Or.inr rfl)
  refine ⟨isStrictlyRowSubstochastic_erratumForcingMatrix, isStepSize_urnStepSize le_rfl,
    fun _ i ↦ by fin_cases i <;> norm_num [qLim],
    Filter.Eventually.of_forall fun _ _ ↦ tendsto_const_nhds,
    not_isUnit_competitiveK_erratumForcingMatrix, not_isUnit_cooperativeK_erratumForcingMatrix,
    hcomp0, hcomp1, hcoop0, hcoop1, ?_⟩
  rintro ⟨zLim, h0_ae, h1_ae⟩
  have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, h0ω, h1ω⟩ := (h0_ae.and h1_ae).exists
  have hz0 : zLim ω 0 = 0 := tendsto_nhds_unique (h0ω 0) tendsto_const_nhds
  have hz1 : zLim ω 0 = 1 := tendsto_nhds_unique (h1ω 0) tendsto_const_nhds
  linarith

/-- Non-vacuity witness on `V = Fin 2` and `Ω = Bool` confirming that all hypotheses of
`competitiveForcing_isUnit_and_ae_tendsto_of_irreducible` and
`cooperativeForcing_isUnit_and_ae_tendsto_of_irreducible` are jointly satisfiable on a strongly
connected, strictly row-substochastic two-agent interaction matrix with non-constant random
forcing. -/
theorem exists_irreducible_forcing_nonvacuous_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (r : ℕ → ℝ) (qComp qCoop ZComp YComp ZCoop YCoop : ℕ → Bool → Fin 2 → ℝ)
      (qCompLim qCoopLim : Bool → Fin 2 → ℝ),
      A.IsRowSubstochastic ∧
      (interactionDigraph A).IsStronglyConnected ∧
      (∃ h : Fin 2, ∑ j, A h j < 1) ∧
      IsStepSize r ∧
      qCompLim true ≠ qCompLim false ∧
      qCoopLim true ≠ qCoopLim false ∧
      IsCompetitiveForcingDynamics r A qComp ℱ P ZComp YComp ∧
      IsCooperativeForcingDynamics r A qCoop ℱ P ZCoop YCoop ∧
      (∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ qComp n ω i) atTop (𝓝 (qCompLim ω i))) ∧
      (∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ qCoop n ω i) atTop (𝓝 (qCoopLim ω i))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℕ inferInstance le_rfl
  let r : ℕ → ℝ := urnStepSize 1
  let vComp : Bool → Fin 2 → ℝ := fun b ↦ if b then ![1, 0] else ![0, 1]
  let vCoop : Bool → Fin 2 → ℝ := fun b ↦ if b then ![1, 1] else ![0, 0]
  have hA_sub : A.IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_iff]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
      fun i ↦ by fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num⟩
  have hA_irr : (interactionDigraph A).IsStronglyConnected := by
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [interactionDigraph_adj, A])
    · exact Relation.ReflTransGen.single (by simp [interactionDigraph_adj, A])
    · exact Relation.ReflTransGen.refl
  have hmeas_bool : ∀ f : Bool → ℝ, StronglyMeasurable[inferInstance] f := fun f ↦
    Measurable.stronglyMeasurable (measurable_of_finite f)
  refine ⟨A, P, hP_prob, ℱ, r, (fun _ ↦ vComp), (fun _ ↦ vCoop), (fun _ ↦ vComp),
    (fun _ ↦ vComp), (fun _ ↦ vCoop), (fun _ ↦ vCoop), vComp, vCoop, hA_sub, hA_irr,
    ⟨0, by simp [A, Fin.sum_univ_two]; norm_num⟩, isStepSize_urnStepSize le_rfl,
    fun h ↦ by have h0 := congr_fun h 0; norm_num [vComp] at h0,
    fun h ↦ by have h0 := congr_fun h 0; norm_num [vCoop] at h0, ?_, ?_,
    Filter.Eventually.of_forall fun _ _ ↦ tendsto_const_nhds,
    Filter.Eventually.of_forall fun _ _ ↦ tendsto_const_nhds⟩
  · refine (isCompetitiveForcingDynamics_iff _ _ _ _ _ _ _).mpr
      ⟨isReinforcedBase_timeConst r (fun _ _ ↦ hmeas_bool _)
        (fun b i ↦ by cases b <;> fin_cases i <;> simp [vComp]),
      fun _ _ ↦ hmeas_bool _,
      fun _ b i ↦ by cases b <;> fin_cases i <;> simp [vComp], fun n i ↦ ?_⟩
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hmeas_bool _) (Integrable.of_finite (μ := P))]
    refine Filter.Eventually.of_forall fun b ↦ ?_
    cases b <;> fin_cases i <;>
      simp [vComp, A, erase_fin_two_zero, erase_fin_two_one, Fin.sum_univ_two]
  · refine (isCooperativeForcingDynamics_iff _ _ _ _ _ _ _).mpr
      ⟨isReinforcedBase_timeConst r (fun _ _ ↦ hmeas_bool _)
        (fun b i ↦ by cases b <;> fin_cases i <;> simp [vCoop]),
      fun _ _ ↦ hmeas_bool _,
      fun _ b i ↦ by cases b <;> fin_cases i <;> simp [vCoop], fun n i ↦ ?_⟩
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hmeas_bool _) (Integrable.of_finite (μ := P))]
    refine Filter.Eventually.of_forall fun b ↦ ?_
    cases b <;> fin_cases i <;> simp [vCoop, A, Fin.sum_univ_two]

end CounterexamplesAndNonVacuity

end Papers.arxiv_2509_13493
