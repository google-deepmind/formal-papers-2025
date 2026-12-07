module

/- Source paper attribution (adapted work):
Title: Quantum-Assisted Space Logistics Mission Planning
Authors: Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, Hao Chen
Source: arXiv:2501.05046 (v1), https://arxiv.org/abs/2501.05046v1, DOI: 10.2514/6.2025-1107
Copyright: Copyright (c) 2025 Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert,
Wesley Dyk, Hao Chen
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_05046.HamiltonianEncoding

import Mathlib.Tactic.Positivity

/-!
# Explicit MCNF-to-QUBO and Continuous-Simplex Dirac-3 Encoding

This module constructs (under standard Lean axioms) the explicit linear-equality matrix
representation, QUBO expansion, coefficient spectrum, and multi-time-bin continuous-simplex Dirac-3
quintic polynomial encoding of the MCNF penalty Hamiltonian `mcnfHamiltonian` from Sections III.B
and IV.B of *Quantum-Assisted Space Logistics Mission Planning* (`arXiv:2501.05046v1`).

## Main declarations

- `Papers.arxiv_2501_05046.MCNFArc`, `Papers.arxiv_2501_05046.MCNFVar`,
  `Papers.arxiv_2501_05046.MCNFConstraint`, `Papers.arxiv_2501_05046.mcnfEncodeVec`,
  `Papers.arxiv_2501_05046.mcnfCostVec`, `Papers.arxiv_2501_05046.mcnfMatrix`,
  `Papers.arxiv_2501_05046.mcnfRhs`: explicit variable, constraint, objective, and equality
  system representation of MCNF over `(flow, vehicles, slack)`.
- `Papers.arxiv_2501_05046.penalizedHamiltonian_mcnfMatrix`,
  `Papers.arxiv_2501_05046.mcnfHamiltonian_eq_quboObj`,
  `Papers.arxiv_2501_05046.mcnfQuboLinear_vehicle`,
  `Papers.arxiv_2501_05046.mcnfHamiltonianCoeffSet`: exact equivalence between `mcnfHamiltonian`,
  `penalizedHamiltonian`, and `Optimization.Qubo.quboObj`, showing every vehicle linear coefficient
  equals `net.arcCost e.1`.
- `Papers.arxiv_2501_05046.decodedQuboMatrix`, `Papers.arxiv_2501_05046.decodedQuboLinear`,
  `Papers.arxiv_2501_05046.multiBinQuboToDiracQuintic`,
  `Papers.arxiv_2501_05046.diracQuinticEnergy_multiBinQuboToDiracQuintic`,
  `Papers.arxiv_2501_05046.mcnfDiracQuintic`,
  `Papers.arxiv_2501_05046.diracQuinticEnergy_mcnfDiracQuintic_eq`,
  `Papers.arxiv_2501_05046.exists_scaledSimplex_binary_mcnf_encoding`,
  `Papers.arxiv_2501_05046.isMCNFGroundState_diracQuintic_of_isMCNFOptimal`: explicit multi-time-bin
  continuous-simplex Dirac-3 quintic encoding of `mcnfHamiltonian` on `scaledSimplex _ R` and
  exact ground-state optimality over photon-number simplex encodings.

## Source correspondence

- **Continuous-simplex EQC and multi-time-bin discrete variable encoding (`main.tex`,
  Section III.B, Equation (5), lines 147–157)**:
  `multiBinQuboToDiracQuintic`, `diracQuinticEnergy_multiBinQuboToDiracQuintic`.
- **Linear-equality penalty system, QUBO Hamiltonian `H = P_1 + α P_2`, and time-bin level
  encoding (`quantumresults.tex`, Section IV.B, Equation (7), lines 1–5)**:
  `mcnfCostVec`, `mcnfMatrix`, `mcnfRhs`, `penalizedHamiltonian_mcnfMatrix`,
  `mcnfHamiltonian_eq_quboObj`, `mcnfHamiltonianCoeffSet`, `mcnfDiracQuintic`,
  `exists_scaledSimplex_binary_mcnf_encoding`, and
  `isMCNFGroundState_diracQuintic_of_isMCNFOptimal`.
-/

public section

open Matrix Optimization.SimplexPolynomial

namespace Papers.arxiv_2501_05046

/-! ### 1. Explicit Linear-Equality and QUBO Representation of MCNF -/

section McnfMatrixEncoding

variable {N K : Type*} {T : ℕ}

/-- Directed route belonging to `arcs`. -/
@[ext] structure MCNFArc {N : Type*} (arcs : Finset (N × N)) where
  /-- Underlying ordered depot pair `(i, j)`. -/
  val : N × N
  /-- Membership proof that `val ∈ arcs`. -/
  mem : val ∈ arcs
  deriving DecidableEq

instance instFintypeMCNFArc {N : Type*} (arcs : Finset (N × N)) :
    Fintype (MCNFArc arcs) :=
  Fintype.ofEquiv (↥arcs)
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Joint decision-and-slack variable index for MCNF: commodity flows `(k, t, e)`, vehicle counts
`(t, e)`, and capacity slacks `(t, e)` along routes `e ∈ arcs`. -/
abbrev MCNFVar (N K : Type*) (T : ℕ) (arcs : Finset (N × N)) : Type _ :=
  (K × Fin T × MCNFArc arcs) ⊕ (Fin T × MCNFArc arcs) ⊕ (Fin T × MCNFArc arcs)

/-- Joint constraint index for MCNF: nodal flow conservation `(k, t, i)` and arc capacity-slack
equalities `(t, e)`. -/
abbrev MCNFConstraint (N K : Type*) (T : ℕ) (arcs : Finset (N × N)) : Type _ :=
  (K × Fin T × N) ⊕ (Fin T × MCNFArc arcs)

/-- Real-valued decision-and-slack vector encoding `(flow, vehicles, slack)` on
`MCNFVar N K T net.arcs`. -/
@[expose] def mcnfEncodeVec (net : LogisticsNetwork N K) (flow : K → Fin T → N × N → ℤ)
    (vehicles slack : Fin T → N × N → ℤ) : MCNFVar N K T net.arcs → ℝ
  | Sum.inl (k, t, e) => (flow k t e.1 : ℝ)
  | Sum.inr (Sum.inl (t, e)) => (vehicles t e.1 : ℝ)
  | Sum.inr (Sum.inr (t, e)) => (slack t e.1 : ℝ)

@[simp, grind =] theorem mcnfEncodeVec_flow (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (e : MCNFArc net.arcs) :
    mcnfEncodeVec net flow vehicles slack (Sum.inl (k, t, e)) = (flow k t e.1 : ℝ) := rfl

@[simp, grind =] theorem mcnfEncodeVec_vehicles (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    (t : Fin T) (e : MCNFArc net.arcs) :
    mcnfEncodeVec net flow vehicles slack (Sum.inr (Sum.inl (t, e))) =
      (vehicles t e.1 : ℝ) := rfl

@[simp, grind =] theorem mcnfEncodeVec_slack (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    (t : Fin T) (e : MCNFArc net.arcs) :
    mcnfEncodeVec net flow vehicles slack (Sum.inr (Sum.inr (t, e))) = (slack t e.1 : ℝ) := rfl

section Decode

variable [DecidableEq N]

/-- Extract the commodity flow schedule from an integer vector on `MCNFVar N K T net.arcs`,
extending by `0` outside `net.arcs`. -/
@[expose] def mcnfDecodeFlow (net : LogisticsNetwork N K) (z : MCNFVar N K T net.arcs → ℤ)
    (k : K) (t : Fin T) (e : N × N) : ℤ :=
  if h : e ∈ net.arcs then z (Sum.inl (k, t, ⟨e, h⟩)) else 0

/-- Extract the vehicle schedule from an integer vector on `MCNFVar N K T net.arcs`, extending by
`0` outside `net.arcs`. -/
@[expose] def mcnfDecodeVehicles (net : LogisticsNetwork N K) (z : MCNFVar N K T net.arcs → ℤ)
    (t : Fin T) (e : N × N) : ℤ :=
  if h : e ∈ net.arcs then z (Sum.inr (Sum.inl (t, ⟨e, h⟩))) else 0

/-- Extract the capacity-slack schedule from an integer vector on `MCNFVar N K T net.arcs`,
extending by `0` outside `net.arcs`. -/
@[expose] def mcnfDecodeSlack (net : LogisticsNetwork N K) (z : MCNFVar N K T net.arcs → ℤ)
    (t : Fin T) (e : N × N) : ℤ :=
  if h : e ∈ net.arcs then z (Sum.inr (Sum.inr (t, ⟨e, h⟩))) else 0

/-- Re-encoding `(mcnfDecodeFlow z, mcnfDecodeVehicles z, mcnfDecodeSlack z)` recovers `z` cast
to `ℝ`. -/
theorem mcnfEncodeVec_mcnfDecode (net : LogisticsNetwork N K) (z : MCNFVar N K T net.arcs → ℤ) :
    mcnfEncodeVec net (mcnfDecodeFlow net z) (mcnfDecodeVehicles net z)
      (mcnfDecodeSlack net z) = fun v ↦ (z v : ℝ) := by
  ext v
  rcases v with ⟨k, t, ⟨e, he⟩⟩ | ⟨t, ⟨e, he⟩⟩ | ⟨t, ⟨e, he⟩⟩ <;>
    simp [mcnfDecodeFlow, mcnfDecodeVehicles, mcnfDecodeSlack, he]

/-- Decoding a natural-valued vector `y : MCNFVar N K T net.arcs → ℕ` yields a nonnegative
schedule. -/
theorem isNonnegSchedule_mcnfDecode_nat (net : LogisticsNetwork N K)
    (y : MCNFVar N K T net.arcs → ℕ) :
    IsNonnegSchedule net (mcnfDecodeFlow net fun v ↦ (y v : ℤ))
      (mcnfDecodeVehicles net fun v ↦ (y v : ℤ)) := by
  refine ⟨fun k t e he ↦ ?_, fun t e he ↦ ?_⟩
  · simp [mcnfDecodeFlow, he]
  · simp [mcnfDecodeVehicles, he]

/-- Decoding a natural-valued vector `y : MCNFVar N K T net.arcs → ℕ` yields nonnegative capacity
slacks along `net.arcs`. -/
theorem isNonnegSlack_mcnfDecode_nat (net : LogisticsNetwork N K)
    (y : MCNFVar N K T net.arcs → ℕ) :
    IsNonnegSlack net.arcs (mcnfDecodeSlack net fun v ↦ (y v : ℤ)) := by
  rw [isNonnegSlack_iff net.arcs]
  intro t e he
  simp [mcnfDecodeSlack, he]

end Decode

/-- Linear objective vector `P_1` on `MCNFVar N K T net.arcs`, assigning `net.arcCost e.1` to
vehicle variables and `0` to flow and slack variables. -/
@[expose] def mcnfCostVec (net : LogisticsNetwork N K) : MCNFVar N K T net.arcs → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (_, e)) => net.arcCost e.1
  | Sum.inr (Sum.inr _) => 0

@[simp, grind =] theorem mcnfCostVec_flow (net : LogisticsNetwork N K)
    (p : K × Fin T × MCNFArc net.arcs) : mcnfCostVec net (Sum.inl p) = 0 := rfl

@[simp, grind =] theorem mcnfCostVec_vehicles (net : LogisticsNetwork N K)
    (t : Fin T) (e : MCNFArc net.arcs) :
    mcnfCostVec net (Sum.inr (Sum.inl (t, e))) = net.arcCost e.1 := rfl

@[simp, grind =] theorem mcnfCostVec_slack (net : LogisticsNetwork N K)
    (p : Fin T × MCNFArc net.arcs) : mcnfCostVec net (Sum.inr (Sum.inr p)) = 0 := rfl

/-- MCNF linear-equality constraint matrix `A` on `MCNFConstraint × MCNFVar`. -/
@[expose] def mcnfMatrix [DecidableEq N] [DecidableEq K] (net : LogisticsNetwork N K) :
    Matrix (MCNFConstraint N K T net.arcs) (MCNFVar N K T net.arcs) ℝ :=
  Matrix.of fun c v ↦ match c, v with
    | Sum.inl (k, t, i), Sum.inl (k', t', e) =>
        if k' = k then
          (if t' = t ∧ e.1.1 = i then net.loadSize k else 0) -
            (if t'.1 + net.transitTime e.1 = t.1 ∧ e.1.2 = i then net.loadSize k else 0)
        else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (t, e), Sum.inl (k', t', e') =>
        if t' = t ∧ e' = e then net.loadSize k' else 0
    | Sum.inr (t, e), Sum.inr (Sum.inl (t', e')) =>
        if t' = t ∧ e' = e then -net.vehicleCap else 0
    | Sum.inr (t, e), Sum.inr (Sum.inr (t', e')) =>
        if t' = t ∧ e' = e then 1 else 0

@[simp] theorem mcnfMatrix_inl_inl [DecidableEq N] [DecidableEq K] (net : LogisticsNetwork N K)
    (k : K) (t : Fin T) (i : N) (k' : K) (t' : Fin T) (e : MCNFArc net.arcs) :
    mcnfMatrix net (Sum.inl (k, t, i)) (Sum.inl (k', t', e)) =
      if k' = k then
        (if t' = t ∧ e.1.1 = i then net.loadSize k else 0) -
          (if t'.1 + net.transitTime e.1 = t.1 ∧ e.1.2 = i then net.loadSize k else 0)
      else 0 := rfl

@[simp] theorem mcnfMatrix_inl_inr [DecidableEq N] [DecidableEq K] (net : LogisticsNetwork N K)
    (p : K × Fin T × N) (q : (Fin T × MCNFArc net.arcs) ⊕ (Fin T × MCNFArc net.arcs)) :
    mcnfMatrix net (Sum.inl p) (Sum.inr q) = 0 := rfl

@[simp] theorem mcnfMatrix_inr_inl [DecidableEq N] [DecidableEq K] (net : LogisticsNetwork N K)
    (t : Fin T) (e : MCNFArc net.arcs) (k' : K) (t' : Fin T) (e' : MCNFArc net.arcs) :
    mcnfMatrix net (Sum.inr (t, e)) (Sum.inl (k', t', e')) =
      if t' = t ∧ e' = e then net.loadSize k' else 0 := rfl

@[simp] theorem mcnfMatrix_inr_inr_inl [DecidableEq N] [DecidableEq K]
    (net : LogisticsNetwork N K) (t : Fin T) (e : MCNFArc net.arcs)
    (t' : Fin T) (e' : MCNFArc net.arcs) :
    mcnfMatrix net (Sum.inr (t, e)) (Sum.inr (Sum.inl (t', e'))) =
      if t' = t ∧ e' = e then -net.vehicleCap else 0 := rfl

@[simp] theorem mcnfMatrix_inr_inr_inr [DecidableEq N] [DecidableEq K]
    (net : LogisticsNetwork N K) (t : Fin T) (e : MCNFArc net.arcs)
    (t' : Fin T) (e' : MCNFArc net.arcs) :
    mcnfMatrix net (Sum.inr (t, e)) (Sum.inr (Sum.inr (t', e'))) =
      if t' = t ∧ e' = e then 1 else 0 := rfl

theorem mcnfMatrix_mk_eq [DecidableEq N] [DecidableEq K] (arcs : Finset (N × N))
    (cost₁ cost₂ : N × N → ℝ) (tt : N × N → ℕ) (cap : ℝ) (ls : K → ℝ) :
    mcnfMatrix (T := T) ⟨arcs, cost₁, tt, cap, ls⟩ =
      mcnfMatrix (T := T) ⟨arcs, cost₂, tt, cap, ls⟩ := by
  ext c v
  rcases c with ⟨k, t, i⟩ | ⟨t, e⟩ <;> rcases v with ⟨k', t', e'⟩ | ⟨t', e'⟩ | ⟨t', e'⟩ <;>
    simp [mcnfMatrix]

/-- MCNF linear-equality right-hand-side vector `b`, matching `d k t i` on flow-conservation rows
and `0` on capacity-slack rows. -/
@[expose] def mcnfRhs (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) :
    MCNFConstraint N K T net.arcs → ℝ
  | Sum.inl (k, t, i) => d k t i
  | Sum.inr _ => 0

@[simp, grind =] theorem mcnfRhs_inl (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (k : K) (t : Fin T) (i : N) : mcnfRhs net d (Sum.inl (k, t, i)) = d k t i := rfl

@[simp, grind =] theorem mcnfRhs_inr (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (p : Fin T × MCNFArc net.arcs) : mcnfRhs net d (Sum.inr p) = 0 := rfl

private lemma sum_coe_arcs {M : Type*} [AddCommMonoid M] (s : Finset (N × N))
    (f : N × N → M) : (∑ e : MCNFArc s, f e.1) = ∑ e ∈ s, f e := by
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv ⟨fun e ↦ ⟨e.1, e.2⟩, fun e ↦ ⟨e.1, e.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl

section MatrixEquiv

variable [Fintype K]

/-- `mcnfCostVec net ⬝ᵥ mcnfEncodeVec net flow vehicles slack` equals `objectiveCost net vehicles`.
-/
theorem mcnfCostVec_dot_mcnfEncodeVec (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    mcnfCostVec net ⬝ᵥ mcnfEncodeVec net flow vehicles slack = objectiveCost net vehicles := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mcnfCostVec_flow, zero_mul, Finset.sum_const_zero, zero_add,
    mcnfCostVec_slack, add_zero, Fintype.sum_prod_type]
  rw [objectiveCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← sum_coe_arcs net.arcs (fun e ↦ net.arcCost e * (vehicles t e : ℝ))]
  rfl

section MatrixRows

variable [DecidableEq N] [DecidableEq K]

/-- Evaluating the flow-conservation row `(k, t, i)` of `mcnfMatrix net *ᵥ mcnfEncodeVec ...`
recovers `outflowLoad net flow k t i - delayedInflowLoad net flow k t i`. -/
theorem mcnfMatrix_mulVec_mcnfEncodeVec_inl (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    (k : K) (t : Fin T) (i : N) :
    (mcnfMatrix net *ᵥ mcnfEncodeVec net flow vehicles slack) (Sum.inl (k, t, i)) =
      outflowLoad net flow k t i - delayedInflowLoad net flow k t i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mcnfMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  have hk : (∑ k' : K, ∑ p : Fin T × MCNFArc net.arcs,
      (if k' = k then (if p.1 = t ∧ p.2.1.1 = i then net.loadSize k else 0) -
        (if p.1.1 + net.transitTime p.2.1 = t.1 ∧ p.2.1.2 = i then net.loadSize k else 0) else 0) *
      mcnfEncodeVec net flow vehicles slack (Sum.inl (k', p))) =
      ∑ p : Fin T × MCNFArc net.arcs,
        ((if p.1 = t ∧ p.2.1.1 = i then net.loadSize k else 0) -
          (if p.1.1 + net.transitTime p.2.1 = t.1 ∧ p.2.1.2 = i then net.loadSize k else 0)) *
        (flow k p.1 p.2.1 : ℝ) := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hk'])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mcnfEncodeVec_flow]; simp
  rw [hk, Fintype.sum_prod_type]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm, outflowLoad_def, Finset.sum_filter, ← sum_coe_arcs net.arcs]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single t]
    · by_cases h2 : e.1.1 = i <;> simp [h2, mul_comm]
    · intro s _ hs; split_ifs with h <;> [exact absurd h.1 hs; simp]
    · intro h; exact absurd (Finset.mem_univ t) h
  · rw [Finset.sum_comm, delayedInflowLoad_def, Finset.sum_filter, ← sum_coe_arcs net.arcs]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s.1 + net.transitTime e.1 = t.1
      · simp [hs, he, mul_comm]
      · simp [hs]
    · exact Finset.sum_eq_zero fun s _ ↦ by simp [he]

/-- Evaluating the capacity-slack row `(t, e)` of `mcnfMatrix net *ᵥ mcnfEncodeVec ...` recovers
`arcCargoLoad net flow t e.1 + slack t e.1 - vehicles t e.1 * net.vehicleCap`. -/
theorem mcnfMatrix_mulVec_mcnfEncodeVec_inr (net : LogisticsNetwork N K)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    (t : Fin T) (e : MCNFArc net.arcs) :
    (mcnfMatrix net *ᵥ mcnfEncodeVec net flow vehicles slack) (Sum.inr (t, e)) =
      arcCargoLoad net flow t e.1 + (slack t e.1 : ℝ) -
        (vehicles t e.1 : ℝ) * net.vehicleCap := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hFlow : (∑ p : K × Fin T × MCNFArc net.arcs,
      mcnfMatrix net (Sum.inr (t, e)) (Sum.inl p) *
        mcnfEncodeVec net flow vehicles slack (Sum.inl p)) =
      arcCargoLoad net flow t e.1 := by
    rw [Fintype.sum_prod_type]
    simp only [mcnfMatrix, Matrix.of_apply]
    rw [arcCargoLoad_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single e]
      · simp; ring
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ e) h
    · intro t' _ ht'; exact Finset.sum_eq_zero fun e' _ ↦ by simp [ht']
    · intro h; exact absurd (Finset.mem_univ t) h
  have hVeh : (∑ p : Fin T × MCNFArc net.arcs,
      mcnfMatrix net (Sum.inr (t, e)) (Sum.inr (Sum.inl p)) *
        mcnfEncodeVec net flow vehicles slack (Sum.inr (Sum.inl p))) =
      -((vehicles t e.1 : ℝ) * net.vehicleCap) := by
    rw [Finset.sum_eq_single (t, e)]
    · simp [mcnfMatrix]; ring
    · intro p _ hp
      have hne : ¬ (p.1 = t ∧ p.2 = e) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [mcnfMatrix, hne]
    · intro h; exact absurd (Finset.mem_univ (t, e)) h
  have hSlk : (∑ p : Fin T × MCNFArc net.arcs,
      mcnfMatrix net (Sum.inr (t, e)) (Sum.inr (Sum.inr p)) *
        mcnfEncodeVec net flow vehicles slack (Sum.inr (Sum.inr p))) =
      (slack t e.1 : ℝ) := by
    rw [Finset.sum_eq_single (t, e)]
    · simp [mcnfMatrix]
    · intro p _ hp
      have hne : ¬ (p.1 = t ∧ p.2 = e) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [mcnfMatrix, hne]
    · intro h; exact absurd (Finset.mem_univ (t, e)) h
  rw [hFlow, hVeh, hSlk]; ring

end MatrixRows

variable [Fintype N] [DecidableEq N] [DecidableEq K]

/-- `linEqPenalty (mcnfMatrix net) (mcnfRhs net d)` at `mcnfEncodeVec net flow vehicles slack`
equals `mcnfConstraintPenalty net d flow vehicles slack`. -/
theorem linEqPenalty_mcnfMatrix (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    linEqPenalty (mcnfMatrix net) (mcnfRhs net d)
        (mcnfEncodeVec net flow vehicles slack) =
      mcnfConstraintPenalty net d flow vehicles slack := by
  rw [linEqPenalty_def, Fintype.sum_sum_type, mcnfConstraintPenalty_def]
  congr 1
  · rw [Fintype.sum_prod_type, flowBalancePenalty_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mcnfMatrix_mulVec_mcnfEncodeVec_inl, mcnfRhs_inl]
  · rw [Fintype.sum_prod_type, capacitySlackPenalty_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← sum_coe_arcs net.arcs (fun e ↦
        (arcCargoLoad net flow t e + (slack t e : ℝ) -
          (vehicles t e : ℝ) * net.vehicleCap) ^ 2)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [mcnfMatrix_mulVec_mcnfEncodeVec_inr, mcnfRhs_inr, sub_zero]

/-- `penalizedHamiltonian (mcnfCostVec net) (mcnfMatrix net) (mcnfRhs net d) α` evaluated on
`mcnfEncodeVec net flow vehicles slack` equals `mcnfHamiltonian net d α flow vehicles slack`. -/
theorem penalizedHamiltonian_mcnfMatrix (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (α : ℝ) (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    penalizedHamiltonian (mcnfCostVec net) (mcnfMatrix net) (mcnfRhs net d) α
        (mcnfEncodeVec net flow vehicles slack) =
      mcnfHamiltonian net d α flow vehicles slack := by
  rw [penalizedHamiltonian_def, mcnfHamiltonian_def net, mcnfCostVec_dot_mcnfEncodeVec net,
    linEqPenalty_mcnfMatrix net]

/-- Quadratic coupling matrix `α • ((mcnfMatrix net)ᵀ * mcnfMatrix net)` of the MCNF penalty
Hamiltonian as a QUBO objective. -/
def mcnfQuboMatrix (net : LogisticsNetwork N K) (α : ℝ) :
    Matrix (MCNFVar N K T net.arcs) (MCNFVar N K T net.arcs) ℝ :=
  α • ((mcnfMatrix net)ᵀ * mcnfMatrix net)

/-- Linear coefficient vector `mcnfCostVec net - (2 * α) • ((mcnfMatrix net)ᵀ *ᵥ mcnfRhs net d)`
of the MCNF penalty Hamiltonian as a QUBO objective. -/
def mcnfQuboLinear (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ) :
    MCNFVar N K T net.arcs → ℝ :=
  mcnfCostVec net - (2 * α) • ((mcnfMatrix net)ᵀ *ᵥ mcnfRhs net d)

/-- Constant offset `α * (mcnfRhs net d ⬝ᵥ mcnfRhs net d)` of the MCNF penalty Hamiltonian as a
QUBO objective. -/
def mcnfQuboConst (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ) : ℝ :=
  α * (mcnfRhs net d ⬝ᵥ mcnfRhs net d)

/-- Exact QUBO expansion of `mcnfHamiltonian net d α` via `penalizedHamiltonian_eq_quboObj`. -/
theorem mcnfHamiltonian_eq_quboObj (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ) :
    mcnfHamiltonian net d α flow vehicles slack =
      Optimization.Qubo.quboObj (mcnfQuboMatrix net α) (mcnfQuboLinear net d α)
        (mcnfQuboConst net d α) (mcnfEncodeVec net flow vehicles slack) := by
  rw [← penalizedHamiltonian_mcnfMatrix net, penalizedHamiltonian_eq_quboObj]
  simp only [mcnfQuboMatrix, mcnfQuboLinear, mcnfQuboConst]

/-- Entrywise expansion of the quadratic coupling matrix `mcnfQuboMatrix`. -/
theorem mcnfQuboMatrix_apply (net : LogisticsNetwork N K) (α : ℝ)
    (u v : MCNFVar N K T net.arcs) :
    mcnfQuboMatrix net α u v =
      α * ∑ c : MCNFConstraint N K T net.arcs, mcnfMatrix net c u * mcnfMatrix net c v := by
  have hMat : mcnfQuboMatrix (T := T) net α =
      α • ((mcnfMatrix (T := T) net)ᵀ * mcnfMatrix (T := T) net) := rfl
  rw [hMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp [Matrix.transpose_apply]

/-- `mcnfQuboMatrix` does not depend on `arcCost`. -/
theorem mcnfQuboMatrix_mk_eq (arcs : Finset (N × N)) (cost₁ cost₂ : N × N → ℝ)
    (tt : N × N → ℕ) (cap : ℝ) (ls : K → ℝ) (α : ℝ) :
    mcnfQuboMatrix (T := T) ⟨arcs, cost₁, tt, cap, ls⟩ α =
      mcnfQuboMatrix (T := T) ⟨arcs, cost₂, tt, cap, ls⟩ α := by
  rw [mcnfQuboMatrix, mcnfQuboMatrix, mcnfMatrix_mk_eq]

/-- Flow-variable entries of `mcnfQuboLinear` depend only on `mcnfMatrix` and `mcnfRhs`. -/
theorem mcnfQuboLinear_inl (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (p : K × Fin T × MCNFArc net.arcs) :
    mcnfQuboLinear net d α (Sum.inl p) =
      -(2 * α) * ∑ c : MCNFConstraint N K T net.arcs,
        mcnfMatrix net c (Sum.inl p) * mcnfRhs net d c := by
  rw [mcnfQuboLinear, Pi.sub_apply, mcnfCostVec_flow net, zero_sub, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, neg_mul]
  simp [Matrix.transpose_apply]

/-- Flow-variable entries of `mcnfQuboLinear` do not depend on `arcCost`. -/
theorem mcnfQuboLinear_inl_mk_eq (arcs : Finset (N × N)) (cost₁ cost₂ : N × N → ℝ)
    (tt : N × N → ℕ) (cap : ℝ) (ls : K → ℝ) (d : K → Fin T → N → ℝ) (α : ℝ)
    (p : K × Fin T × MCNFArc arcs) :
    mcnfQuboLinear (T := T) ⟨arcs, cost₁, tt, cap, ls⟩ d α (Sum.inl p) =
      mcnfQuboLinear (T := T) ⟨arcs, cost₂, tt, cap, ls⟩ d α (Sum.inl p) := by
  have hr : mcnfRhs (T := T) ⟨arcs, cost₁, tt, cap, ls⟩ d =
      mcnfRhs (T := T) ⟨arcs, cost₂, tt, cap, ls⟩ d := by
    ext c; cases c <;> rfl
  rw [mcnfQuboLinear_inl, mcnfQuboLinear_inl, hr]
  simp only [mcnfMatrix_mk_eq arcs cost₁ cost₂ tt cap ls]

/-- Because vehicle variables appear only in capacity-slack constraints (whose right-hand side is
`0`), every vehicle linear coefficient in `mcnfQuboLinear net d α` equals `net.arcCost e.1`
independently of `α` and `d`. -/
theorem mcnfQuboLinear_vehicle (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (t : Fin T) (e : MCNFArc net.arcs) :
    mcnfQuboLinear net d α (Sum.inr (Sum.inl (t, e))) = net.arcCost e.1 := by
  have hzero : ((mcnfMatrix net)ᵀ *ᵥ mcnfRhs net d) (Sum.inr (Sum.inl (t, e))) = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 : (∑ p : K × Fin T × N, (mcnfMatrix net)ᵀ (Sum.inr (Sum.inl (t, e))) (Sum.inl p) *
        mcnfRhs net d (Sum.inl p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [mcnfMatrix]
    have h2 : (∑ p : Fin T × MCNFArc net.arcs,
        (mcnfMatrix net)ᵀ (Sum.inr (Sum.inl (t, e))) (Sum.inr p) *
          mcnfRhs net d (Sum.inr p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [mcnfRhs_inr]
    rw [h1, h2, add_zero]
  simp [mcnfQuboLinear, hzero]

/-- Because slack variables have zero objective cost and appear only in capacity-slack constraints
(whose right-hand side is `0`), every slack linear coefficient in `mcnfQuboLinear net d α` vanishes.
-/
theorem mcnfQuboLinear_slack (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ) (α : ℝ)
    (t : Fin T) (e : MCNFArc net.arcs) :
    mcnfQuboLinear net d α (Sum.inr (Sum.inr (t, e))) = 0 := by
  have hzero : ((mcnfMatrix net)ᵀ *ᵥ mcnfRhs net d) (Sum.inr (Sum.inr (t, e))) = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 : (∑ p : K × Fin T × N, (mcnfMatrix net)ᵀ (Sum.inr (Sum.inr (t, e))) (Sum.inl p) *
        mcnfRhs net d (Sum.inl p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [mcnfMatrix]
    have h2 : (∑ p : Fin T × MCNFArc net.arcs,
        (mcnfMatrix net)ᵀ (Sum.inr (Sum.inr (t, e))) (Sum.inr p) *
          mcnfRhs net d (Sum.inr p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [mcnfRhs_inr]
    rw [h1, h2, add_zero]
  simp [mcnfQuboLinear, hzero]

/-- Finite set of all linear and quadratic interaction coefficients of the full MCNF penalty
Hamiltonian `H(x, z, s) = P_1(z) + α P_2(x, z, s)`. -/
noncomputable def mcnfHamiltonianCoeffSet (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) : Finset ℝ :=
  Finset.univ.image (mcnfQuboLinear net d α) ∪
    Finset.univ.image fun p : MCNFVar N K T net.arcs × MCNFVar N K T net.arcs ↦
      mcnfQuboMatrix net α p.1 p.2

/-- Membership characterization for `mcnfHamiltonianCoeffSet`. -/
theorem mem_mcnfHamiltonianCoeffSet_iff (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α y : ℝ) :
    y ∈ mcnfHamiltonianCoeffSet net d α ↔
      (∃ v : MCNFVar N K T net.arcs, mcnfQuboLinear net d α v = y) ∨
        (∃ u v : MCNFVar N K T net.arcs, mcnfQuboMatrix net α u v = y) := by
  change y ∈ Finset.univ.image (mcnfQuboLinear net d α) ∪
    Finset.univ.image (fun p : MCNFVar N K T net.arcs × MCNFVar N K T net.arcs ↦
      mcnfQuboMatrix net α p.1 p.2) ↔ _
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Prod.exists]

theorem mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) (v : MCNFVar N K T net.arcs) :
    mcnfQuboLinear net d α v ∈ mcnfHamiltonianCoeffSet net d α :=
  (mem_mcnfHamiltonianCoeffSet_iff net d α _).mpr (Or.inl ⟨v, rfl⟩)

theorem mcnfQuboMatrix_mem_mcnfHamiltonianCoeffSet (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) (u v : MCNFVar N K T net.arcs) :
    mcnfQuboMatrix net α u v ∈ mcnfHamiltonianCoeffSet net d α :=
  (mem_mcnfHamiltonianCoeffSet_iff net d α _).mpr (Or.inr ⟨u, v, rfl⟩)

/-- Zeroing out a subset of arc costs preserves inclusion in `mcnfHamiltonianCoeffSet`. -/
theorem mcnfHamiltonianCoeffSet_mk_subset (arcs : Finset (N × N))
    (cost₁ cost₂ : N × N → ℝ) (tt : N × N → ℕ) (cap : ℝ) (ls : K → ℝ)
    (d : K → Fin T → N → ℝ) (α : ℝ)
    (hcost : ∀ e ∈ arcs, cost₁ e = 0 ∨ cost₁ e = cost₂ e) :
    mcnfHamiltonianCoeffSet ⟨arcs, cost₁, tt, cap, ls⟩ d α ⊆
      mcnfHamiltonianCoeffSet ⟨arcs, cost₂, tt, cap, ls⟩ d α := by
  intro y hy
  rcases (mem_mcnfHamiltonianCoeffSet_iff _ _ _ _).mp hy with ⟨v, rfl⟩ | ⟨u, v, rfl⟩
  · rcases v with p | ⟨t, e⟩ | ⟨t, e⟩
    · rw [mcnfQuboLinear_inl_mk_eq]
      exact mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet _ _ _ _
    · rw [mcnfQuboLinear_vehicle]
      rcases hcost e.1 e.2 with h0 | heq
      · change cost₁ e.1 ∈ _
        rw [h0, ← mcnfQuboLinear_slack ⟨arcs, cost₂, tt, cap, ls⟩ d α t e]
        exact mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet _ _ _ _
      · change cost₁ e.1 ∈ _
        rw [heq]
        have hvh : mcnfQuboLinear ⟨arcs, cost₂, tt, cap, ls⟩ d α (Sum.inr (Sum.inl (t, e))) =
            cost₂ e.1 := mcnfQuboLinear_vehicle _ _ _ _ _
        rw [← hvh]
        exact mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet _ _ _ _
    · rw [mcnfQuboLinear_slack, ← mcnfQuboLinear_slack ⟨arcs, cost₂, tt, cap, ls⟩ d α t e]
      exact mcnfQuboLinear_mem_mcnfHamiltonianCoeffSet _ _ _ _
  · rw [mcnfQuboMatrix_mk_eq]
    exact mcnfQuboMatrix_mem_mcnfHamiltonianCoeffSet _ _ _ _ _

end MatrixEquiv

end McnfMatrixEncoding

/-! ### 2. Continuous-Simplex Dirac-3 Encoding via Multi-Time-Bin Photon Modes -/

section MultiBinSimplexBridge

variable {V B : Type*} [Fintype V] [Fintype B]

/-- Pullback of a quadratic coupling matrix `A : Matrix V V ℝ` along the linear multi-time-bin
decoder `multiBinDecode levelWeight ∘ photonDecode` on `(V × B) ⊕ Unit`. -/
@[expose] def decodedQuboMatrix (A : Matrix V V ℝ) (levelWeight : B → ℝ) :
    Matrix ((V × B) ⊕ Unit) ((V × B) ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl (u, β), Sum.inl (v, γ) => A u v * levelWeight β * levelWeight γ
    | _, _ => 0

/-- Pullback of a linear QUBO vector `b : V → ℝ` along `multiBinDecode levelWeight ∘ photonDecode`
on `(V × B) ⊕ Unit`. -/
@[expose] def decodedQuboLinear (b : V → ℝ) (levelWeight : B → ℝ) : ((V × B) ⊕ Unit) → ℝ
  | Sum.inl (v, β) => b v * levelWeight β
  | Sum.inr () => 0

/-- Evaluating `quboObj (decodedQuboMatrix A levelWeight) (decodedQuboLinear b levelWeight) c₀` at
a photon-mode vector `p` equals `quboObj A b c₀ (multiBinDecode levelWeight (photonDecode p))`. -/
theorem quboObj_decodedQubo (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) (levelWeight : B → ℝ)
    (p : ((V × B) ⊕ Unit) → ℝ) :
    Optimization.Qubo.quboObj (decodedQuboMatrix A levelWeight)
        (decodedQuboLinear b levelWeight) c₀ p =
      Optimization.Qubo.quboObj A b c₀ (multiBinDecode levelWeight (photonDecode p)) := by
  rw [Optimization.Qubo.quboObj_apply, Optimization.Qubo.quboObj_apply]
  have hquad : p ⬝ᵥ (decodedQuboMatrix A levelWeight) *ᵥ p =
      multiBinDecode levelWeight (photonDecode p) ⬝ᵥ
        A *ᵥ multiBinDecode levelWeight (photonDecode p) := by
    rw [dotProduct, dotProduct, Fintype.sum_sum_type]
    have hinr : (∑ u : Unit, p (Sum.inr u) *
        ((decodedQuboMatrix A levelWeight) *ᵥ p) (Sum.inr u)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        simp [Matrix.mulVec, dotProduct, decodedQuboMatrix]
    rw [hinr, add_zero, Fintype.sum_prod_type]
    simp_rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, decodedQuboMatrix, Matrix.of_apply]
    have hrow : ∀ u : V, ∀ β : B,
        ((∑ x : V × B, (A u x.1 * levelWeight β * levelWeight x.2) * p (Sum.inl x)) +
          ∑ x : Unit, 0 * p (Sum.inr x)) =
        levelWeight β * ∑ v : V, A u v *
          multiBinDecode levelWeight (photonDecode p) v := fun u β ↦ by
      simp only [zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
        multiBinDecode_apply, photonDecode_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    simp_rw [Matrix.mulVec, dotProduct] at *
    have hfin : (∑ u : V, ∑ β : B, p (Sum.inl (u, β)) *
        ((∑ x : V × B, (A u x.1 * levelWeight β * levelWeight x.2) * p (Sum.inl x)) +
          ∑ x : Unit, 0 * p (Sum.inr x))) =
        ∑ u : V, (∑ β : B, levelWeight β * p (Sum.inl (u, β))) *
          ∑ v : V, A u v * multiBinDecode levelWeight (photonDecode p) v := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [hrow u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hfin]
    simp [multiBinDecode_apply, photonDecode_apply]
  have hlin : decodedQuboLinear b levelWeight ⬝ᵥ p =
      b ⬝ᵥ multiBinDecode levelWeight (photonDecode p) := by
    rw [dotProduct, dotProduct, Fintype.sum_sum_type]
    have hinr : (∑ u : Unit, decodedQuboLinear b levelWeight (Sum.inr u) * p (Sum.inr u)) = 0 :=
      Finset.sum_eq_zero fun ⟨⟩ _ ↦ by simp [decodedQuboLinear]
    rw [hinr, add_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [decodedQuboLinear, multiBinDecode_apply, photonDecode_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hquad, hlin]

/-- Fully symmetric Dirac-3 quintic polynomial coefficients implementing a general QUBO objective
`(A, b, c₀)` over multi-time-bin photon modes on `scaledSimplex ((V × B) ⊕ Unit) R`. -/
@[expose] noncomputable def multiBinQuboToDiracQuintic (R : ℝ) (levelWeight : B → ℝ)
    (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) : DiracQuinticCoeffs ((V × B) ⊕ Unit) :=
  quboToDiracQuintic R (decodedQuboMatrix A levelWeight) (decodedQuboLinear b levelWeight) c₀

omit [Fintype V] [Fintype B] in
/-- `multiBinQuboToDiracQuintic` is always fully symmetric. -/
theorem isFullySymmetric_multiBinQuboToDiracQuintic (R : ℝ) (levelWeight : B → ℝ)
    (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ) :
    (multiBinQuboToDiracQuintic R levelWeight A b c₀).IsFullySymmetric :=
  isFullySymmetric_quboToDiracQuintic _ _ _ _

/-- On `scaledSimplex ((V × B) ⊕ Unit) R` with `R ≠ 0`, `diracQuinticEnergy` of
`multiBinQuboToDiracQuintic` evaluates to `quboObj A b c₀` applied to the decoded variable vector
`multiBinDecode levelWeight (photonDecode p)`. -/
theorem diracQuinticEnergy_multiBinQuboToDiracQuintic {R : ℝ} (hR : R ≠ 0)
    (levelWeight : B → ℝ) (A : Matrix V V ℝ) (b : V → ℝ) (c₀ : ℝ)
    {p : ((V × B) ⊕ Unit) → ℝ} (hp : p ∈ scaledSimplex ((V × B) ⊕ Unit) R) :
    diracQuinticEnergy (multiBinQuboToDiracQuintic R levelWeight A b c₀) p =
      Optimization.Qubo.quboObj A b c₀ (multiBinDecode levelWeight (photonDecode p)) := by
  rw [multiBinQuboToDiracQuintic, diracQuinticEnergy_quboToDiracQuintic hR _ _ _ hp,
    quboObj_decodedQubo]

end MultiBinSimplexBridge

section McnfSimplexEncoding

variable {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] {T : ℕ}

/-- Explicit continuous-simplex Dirac-3 quintic polynomial coefficients for the full MCNF penalty
Hamiltonian `H(x, z, s) = P_1(z) + α P_2(x, z, s)` using multi-time-bin photon modes `B` per
MCNF decision/slack variable and one reservoir mode `Unit`. -/
@[expose] noncomputable def mcnfDiracQuintic (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (α R : ℝ) {B : Type*} (levelWeight : B → ℝ) :
    DiracQuinticCoeffs ((MCNFVar N K T net.arcs × B) ⊕ Unit) :=
  multiBinQuboToDiracQuintic R levelWeight (mcnfQuboMatrix net α)
    (mcnfQuboLinear net d α) (mcnfQuboConst net d α)

/-- `mcnfDiracQuintic` is always fully symmetric across all interaction orders. -/
theorem isFullySymmetric_mcnfDiracQuintic (net : LogisticsNetwork N K) (d : K → Fin T → N → ℝ)
    (α R : ℝ) {B : Type*} (levelWeight : B → ℝ) :
    (mcnfDiracQuintic net d α R levelWeight).IsFullySymmetric :=
  isFullySymmetric_multiBinQuboToDiracQuintic R levelWeight (mcnfQuboMatrix net α)
    (mcnfQuboLinear net d α) (mcnfQuboConst net d α)

/-- Exact simplex energy identity: for `R ≠ 0`, any point `p ∈ scaledSimplex _ R` whose multi-bin
decoding equals `mcnfEncodeVec net flow vehicles slack` has `diracQuinticEnergy` equal to
`mcnfHamiltonian net d α flow vehicles slack`. -/
theorem diracQuinticEnergy_mcnfDiracQuintic_eq (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) {R : ℝ} (hR : R ≠ 0) {B : Type*} [Fintype B]
    (levelWeight : B → ℝ) (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    {p : ((MCNFVar N K T net.arcs × B) ⊕ Unit) → ℝ}
    (hp : p ∈ scaledSimplex ((MCNFVar N K T net.arcs × B) ⊕ Unit) R)
    (hdec : multiBinDecode levelWeight (photonDecode p) =
      mcnfEncodeVec net flow vehicles slack) :
    diracQuinticEnergy (mcnfDiracQuintic net d α R levelWeight) p =
      mcnfHamiltonian net d α flow vehicles slack := by
  rw [mcnfDiracQuintic, diracQuinticEnergy_multiBinQuboToDiracQuintic hR _ _ _ _ hp, hdec,
    ← mcnfHamiltonian_eq_quboObj net]

/-- Exact multi-time-bin simplex embedding of an MCNF schedule `(flow, vehicles, slack)`: any
natural photon occupation vector `n` with total photon count `≤ R` (`0 < R`) decoding to
`mcnfEncodeVec net flow vehicles slack` realizes `mcnfHamiltonian net d α flow vehicles slack` as
`diracQuinticEnergy (mcnfDiracQuintic ...)` on `scaledSimplex _ R`. -/
theorem exists_scaledSimplex_mcnf_encoding (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) {R : ℝ} (hR : 0 < R) {B : Type*} [Fintype B]
    (levelWeight : B → ℝ) (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    {n : MCNFVar N K T net.arcs × B → ℕ}
    (hn_sum : ∑ q : MCNFVar N K T net.arcs × B, (n q : ℝ) ≤ R)
    (hn_dec : ∀ v : MCNFVar N K T net.arcs,
      (∑ b : B, levelWeight b * (n (v, b) : ℝ)) = mcnfEncodeVec net flow vehicles slack v) :
    ∃ p ∈ scaledSimplex ((MCNFVar N K T net.arcs × B) ⊕ Unit) R,
      multiBinDecode levelWeight (photonDecode p) = mcnfEncodeVec net flow vehicles slack ∧
        diracQuinticEnergy (mcnfDiracQuintic net d α R levelWeight) p =
          mcnfHamiltonian net d α flow vehicles slack := by
  refine ⟨photonLift R n, photonLift_mem_scaledSimplex_iff.mpr hn_sum, ?_, ?_⟩
  · ext v
    rw [multiBinDecode_photonDecode_photonLift, hn_dec v]
  · refine diracQuinticEnergy_mcnfDiracQuintic_eq net d α hR.ne' levelWeight flow vehicles slack
      (photonLift_mem_scaledSimplex_iff.mpr hn_sum) ?_
    ext v
    rw [multiBinDecode_photonDecode_photonLift, hn_dec v]

/-- Binary `2^b` multi-time-bin continuous-simplex encoding of MCNF schedules: any nonnegative
integer schedule `(flow, vehicles, slack)` whose values on `net.arcs` are bounded by `2^m` embeds
into `scaledSimplex ((MCNFVar N K T net.arcs × Fin m) ⊕ Unit) R` whenever
`Fintype.card (MCNFVar N K T net.arcs) * m ≤ R` (with `0 < R`), matching `mcnfHamiltonian`
identically. -/
theorem exists_scaledSimplex_binary_mcnf_encoding (net : LogisticsNetwork N K)
    (d : K → Fin T → N → ℝ) (α : ℝ) {m : ℕ} {R : ℝ} (hR : 0 < R)
    (hR_card : ((Fintype.card (MCNFVar N K T net.arcs) * m : ℕ) : ℝ) ≤ R)
    (flow : K → Fin T → N × N → ℤ) (vehicles slack : Fin T → N × N → ℤ)
    (hNonneg : IsNonnegSchedule net flow vehicles) (hSlack : IsNonnegSlack net.arcs slack)
    (hFlowBound : ∀ k t, ∀ e ∈ net.arcs, flow k t e < (2 : ℤ) ^ m)
    (hVehBound : ∀ t, ∀ e ∈ net.arcs, vehicles t e < (2 : ℤ) ^ m)
    (hSlackBound : ∀ t, ∀ e ∈ net.arcs, slack t e < (2 : ℤ) ^ m) :
    ∃ p ∈ scaledSimplex ((MCNFVar N K T net.arcs × Fin m) ⊕ Unit) R,
      multiBinDecode (fun b : Fin m ↦ (2 : ℝ) ^ (b : ℕ)) (photonDecode p) =
        mcnfEncodeVec net flow vehicles slack ∧
      diracQuinticEnergy
          (mcnfDiracQuintic net d α R (fun b : Fin m ↦ (2 : ℝ) ^ (b : ℕ))) p =
        mcnfHamiltonian net d α flow vehicles slack := by
  let y : MCNFVar N K T net.arcs → ℕ := fun v ↦ match v with
    | Sum.inl (k, t, e) => (flow k t e.1).toNat
    | Sum.inr (Sum.inl (t, e)) => (vehicles t e.1).toNat
    | Sum.inr (Sum.inr (t, e)) => (slack t e.1).toNat
  have hy_lt : ∀ v : MCNFVar N K T net.arcs, y v < 2 ^ m := by
    rintro (⟨k, t, ⟨e, he⟩⟩ | ⟨t, ⟨e, he⟩⟩ | ⟨t, ⟨e, he⟩⟩)
    · have h0 := hNonneg.1 k t e he
      have hlt := hFlowBound k t e he
      dsimp only [y]
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
      exact_mod_cast hlt
    · have h0 := hNonneg.2 t e he
      have hlt := hVehBound t e he
      dsimp only [y]
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
      exact_mod_cast hlt
    · have h0 := hSlack t e he
      have hlt := hSlackBound t e he
      dsimp only [y]
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg h0]
      exact_mod_cast hlt
  obtain ⟨p, hp_mem, hp_dec⟩ := exists_scaledSimplex_binary_multiBin_encoding hy_lt hR_card
  have hdec : multiBinDecode (fun b : Fin m ↦ (2 : ℝ) ^ (b : ℕ)) (photonDecode p) =
      mcnfEncodeVec net flow vehicles slack := by
    ext v
    rw [hp_dec v]
    rcases v with ⟨k, t, ⟨e, he⟩⟩ | ⟨t, ⟨e, he⟩⟩ | ⟨t, ⟨e, he⟩⟩
    · have h0 := hNonneg.1 k t e he
      simp only [y, mcnfEncodeVec_flow]
      exact_mod_cast Int.toNat_of_nonneg h0
    · have h0 := hNonneg.2 t e he
      simp only [y, mcnfEncodeVec_vehicles]
      exact_mod_cast Int.toNat_of_nonneg h0
    · have h0 := hSlack t e he
      simp only [y, mcnfEncodeVec_slack]
      exact_mod_cast Int.toNat_of_nonneg h0
  exact ⟨p, hp_mem, hdec, diracQuinticEnergy_mcnfDiracQuintic_eq net d α hR.ne' _ flow vehicles
    slack hp_mem hdec⟩

/-- Exact ground-state optimality of an MCNF-optimal schedule on the continuous photon-number
simplex `scaledSimplex ((MCNFVar N K T net.arcs × B) ⊕ Unit) R`: under natural bin weights
`b ↦ (wNat b : ℝ)`, integral scaling, nonnegative route costs, and
`objectiveCost net vehicles₀ < α`, any MCNF-optimal schedule `(flow, vehicles, slack)` realized at
`p ∈ scaledSimplex _ R` attains minimum `diracQuinticEnergy (mcnfDiracQuintic ...)` over all
natural-occupation simplex points `photonLift R n ∈ scaledSimplex _ R`, with ground-state energy
`objectiveCost net vehicles`. -/
theorem isMCNFGroundState_diracQuintic_of_isMCNFOptimal {net : LogisticsNetwork N K}
    {d : K → Fin T → N → ℝ} {α R : ℝ} {flow₀ : K → Fin T → N × N → ℤ}
    {vehicles₀ : Fin T → N × N → ℤ} {B : Type*} [Fintype B] (wNat : B → ℕ)
    (hInt : IsIntegrallyScaled net d) (hCost : ∀ e ∈ net.arcs, 0 ≤ net.arcCost e)
    (hFeas₀ : IsMCNFFeasible net d flow₀ vehicles₀) (hα : objectiveCost net vehicles₀ < α)
    (hR : 0 < R) {flow : K → Fin T → N × N → ℤ} {vehicles slack : Fin T → N × N → ℤ}
    (hOpt : IsMCNFOptimal net d flow vehicles) (hSlack : IsNonnegSlack net.arcs slack)
    (hPen : mcnfConstraintPenalty net d flow vehicles slack = 0)
    {p : ((MCNFVar N K T net.arcs × B) ⊕ Unit) → ℝ}
    (hp : p ∈ scaledSimplex ((MCNFVar N K T net.arcs × B) ⊕ Unit) R)
    (hdec : multiBinDecode (fun b ↦ (wNat b : ℝ)) (photonDecode p) =
      mcnfEncodeVec net flow vehicles slack) :
    diracQuinticEnergy (mcnfDiracQuintic net d α R (fun b ↦ (wNat b : ℝ))) p =
        objectiveCost net vehicles ∧
      ∀ (n : MCNFVar N K T net.arcs × B → ℕ),
        photonLift R n ∈ scaledSimplex ((MCNFVar N K T net.arcs × B) ⊕ Unit) R →
          diracQuinticEnergy (mcnfDiracQuintic net d α R (fun b ↦ (wNat b : ℝ))) p ≤
            diracQuinticEnergy (mcnfDiracQuintic net d α R (fun b ↦ (wNat b : ℝ)))
              (photonLift R n) := by
  have hGS : IsMCNFGroundState net d α flow vehicles slack :=
    (isMCNFGroundState_iff_isMCNFOptimal hInt hCost hFeas₀ hα flow vehicles slack).mpr
      ⟨hOpt, hSlack, hPen⟩
  have hp_energy :
      diracQuinticEnergy (mcnfDiracQuintic net d α R (fun b ↦ (wNat b : ℝ))) p =
        objectiveCost net vehicles := by
    rw [diracQuinticEnergy_mcnfDiracQuintic_eq net d α hR.ne' _ flow vehicles slack hp hdec,
      mcnfHamiltonian_of_mcnfConstraintPenalty_eq_zero α hPen]
  refine ⟨hp_energy, fun n hn ↦ ?_⟩
  let zNat : MCNFVar N K T net.arcs → ℕ := fun v ↦ ∑ b : B, wNat b * n (v, b)
  let zInt : MCNFVar N K T net.arcs → ℤ := fun v ↦ (zNat v : ℤ)
  have hn_dec : multiBinDecode (fun b ↦ (wNat b : ℝ)) (photonDecode (photonLift R n)) =
      mcnfEncodeVec net (mcnfDecodeFlow net zInt) (mcnfDecodeVehicles net zInt)
        (mcnfDecodeSlack net zInt) := by
    rw [mcnfEncodeVec_mcnfDecode]
    ext v
    rw [multiBinDecode_photonDecode_photonLift]
    simp [zInt, zNat]
  rw [diracQuinticEnergy_mcnfDiracQuintic_eq net d α hR.ne' _ flow vehicles slack hp hdec,
    diracQuinticEnergy_mcnfDiracQuintic_eq net d α hR.ne' _ (mcnfDecodeFlow net zInt)
      (mcnfDecodeVehicles net zInt) (mcnfDecodeSlack net zInt) hn hn_dec]
  exact hGS.2.2 _ _ _ (isNonnegSchedule_mcnfDecode_nat net zNat)
    (isNonnegSlack_mcnfDecode_nat net zNat)

end McnfSimplexEncoding

end Papers.arxiv_2501_05046
