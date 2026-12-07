module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.Defs
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Data.EReal.Operations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sample-Centered Uncertainty Sets, SRO Model, and Proposition 1 (`arXiv:2509.07387`)

Formalization of Sections 4.1–4.2 and Appendix B.1 of
Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals:
A Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Sample-centered $\ell_\infty$ uncertainty sets**: nonnegative
   infinity-norm ball
   `sroUncertaintySet ξ₀ ε = {ζ | IsNonnegDemand ζ ∧ ∀ t i, |ζ t i - ξ₀ t i| ≤ ε}`, exact
   coordinatewise box bounds `boxLower ξ₀ ε t i = max (ξ₀ t i - ε) 0` and
   `boxUpper ξ₀ ε t i = ξ₀ t i + ε`, Sample Average Approximation (SAA) singleton limit at `ε = 0`
   (`sroUncertaintySet_zero_eq_singleton`), and exact `Matrix.matrixPolyhedron` characterization
   (`sroUncertaintySet_eq_matrixPolyhedron`).
2. **Sample robust optimization problem**: worst-case sample cost
   `worstCaseSampleCost`, sample robust objective `sroPolicyObj`, and exact SAA specialization
   `sroPolicyObj_zero_eq_stochasticObj`.
3. **Epigraph linearization Proposition 1**: auxiliary epigraph cost
   `dailyEpigraphDeployCost` / `epigraphDeployCost`, feasibility `IsPointEpigraphFeasible` /
   `IsEpigraphPolicyFeasible`, exact lift `(exactEpigraphX, exactEpigraphY)`, upper bound
   `deployCost_le_epigraphDeployCost`, single-policy inequality `prop_reformulation_policy_le`,
   exact lifting `prop_reformulation_exact_lift`, and optimal-value equivalence
   `prop_reformulation_inf_eq`.

## Main declarations

- `Papers.arxiv_2509_07387.boxLower`, `Papers.arxiv_2509_07387.boxUpper`,
  `Papers.arxiv_2509_07387.sroUncertaintySet`,
  `Papers.arxiv_2509_07387.mem_sroUncertaintySet_iff`,
  `Papers.arxiv_2509_07387.sroUncertaintySet_zero_eq_singleton`,
  `Papers.arxiv_2509_07387.boxConstraintMatrix`,
  `Papers.arxiv_2509_07387.sroUncertaintySet_eq_matrixPolyhedron`.
- `Papers.arxiv_2509_07387.worstCaseSampleCost`, `Papers.arxiv_2509_07387.sroPolicyObj`,
  `Papers.arxiv_2509_07387.sroPolicyObj_zero_eq_stochasticObj`.
- `Papers.arxiv_2509_07387.dailyEpigraphDeployCost`,
  `Papers.arxiv_2509_07387.epigraphDeployCost`,
  `Papers.arxiv_2509_07387.IsPointEpigraphFeasible`,
  `Papers.arxiv_2509_07387.exactEpigraphX`, `Papers.arxiv_2509_07387.exactEpigraphY`,
  `Papers.arxiv_2509_07387.deployCost_le_epigraphDeployCost`,
  `Papers.arxiv_2509_07387.IsEpigraphPolicyFeasible`,
  `Papers.arxiv_2509_07387.sroEpigraphObj`,
  `Papers.arxiv_2509_07387.prop_reformulation_policy_le`,
  `Papers.arxiv_2509_07387.prop_reformulation_exact_lift`,
  `Papers.arxiv_2509_07387.sroPolicyObj_nonneg`,
  `Papers.arxiv_2509_07387.prop_reformulation_inf_eq`,
  `Papers.arxiv_2509_07387.deployCost_bddAbove_of_isPolicyFeasible`,
  `Papers.arxiv_2509_07387.prop_reformulation_inf_eq_of_one_le_minStay`,
  `Papers.arxiv_2509_07387.worstCaseSampleCostEReal`,
  `Papers.arxiv_2509_07387.sroPolicyObjEReal`, `Papers.arxiv_2509_07387.sroEpigraphObjEReal`,
  `Papers.arxiv_2509_07387.sroPolicyObjEReal_eq_coe`,
  `Papers.arxiv_2509_07387.sroEpigraphObjEReal_eq_coe`,
  `Papers.arxiv_2509_07387.prop_reformulation_inf_eq_ereal`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Sections 4.1–4.2 and Appendix B.1:
  - Uncertainty set Eq. (17) (L1002–1065): `sroUncertaintySet`,
    `mem_sroUncertaintySet_iff`, `sroUncertaintySet_zero_eq_singleton`.
  - SRO model (L1076–1086): `worstCaseSampleCost`, `sroPolicyObj`,
    `sroPolicyObj_zero_eq_stochasticObj`.
  - Proposition 1 (L1130–1150, Eq. (18d)–(18k), proof L2477–2542):
    `deployCost_le_epigraphDeployCost`, `prop_reformulation_policy_le`,
    `prop_reformulation_exact_lift`, `prop_reformulation_inf_eq`,
    `prop_reformulation_inf_eq_of_one_le_minStay`, `prop_reformulation_inf_eq_ereal`.

## Formalization Notes

- For Eq. (17) (L1059–1062, L2490), the interval rewrite omits the nonnegativity constraint
  `ζ ∈ Ξ` (`max (ξ - ε) 0 ≤ ζ`) and swaps `\bar ζ` / `\underline ζ` in L2490 (see
  `Discrepancies.lean` and `README.md`).
- For Proposition 1 (L1130–1150), `prop_reformulation_policy_le` and
  `prop_reformulation_inf_eq` state explicitly the economically implicit nonnegativity hypotheses
  `0 ≤ spec.shortageCost t i` and `0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j`
  (proved sharp in `Witnesses.lean`: `prop1_neg_shortage_sharpness` and
  `prop1_neg_emergency_sharpness`). For the real-valued `sInf` theorems,
  `prop_reformulation_inf_eq` also explicitly includes nonnegative capacities `0 ≤ K^i` and
  nonnegative unit cost coefficients (`hP, hE, hC`), while
  `prop_reformulation_inf_eq_of_one_le_minStay` uses `1 ≤ minStay` and `0 ≤ K^i` to discharge
  both primal `BddAbove` (`deployCost_bddAbove_of_isPolicyFeasible`) and `BddBelow` without
  cost-sign assumptions on `plannedUnitCost`, `emergencyUnitCost`, or `cancelFee`, and
  `prop_reformulation_inf_eq_ereal` operates directly in `EReal` with zero `BddAbove`/`BddBelow`
  guards.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

/-! ### 1. Sample-Centered Infinity-Norm Uncertainty Sets and Polyhedron Characterization -/

section UncertaintySet

variable {L T : ℕ}

/-- Lower coordinate bound `max (ξ_t^{i,n} - ε_N) 0` of the nonnegative `\ell_\infty` ball
`sroUncertaintySet`. -/
@[expose] def boxLower (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) : ℝ :=
  max (ξ₀ t i - ε) 0

/-- Definitional unfolding lemma for `boxLower`. -/
lemma boxLower_def (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) :
    boxLower ξ₀ ε t i = max (ξ₀ t i - ε) 0 := rfl

/-- Upper coordinate bound `ξ_t^{i,n} + ε_N` of `sroUncertaintySet`. -/
@[expose] def boxUpper (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) : ℝ :=
  ξ₀ t i + ε

/-- Definitional unfolding lemma for `boxUpper`. -/
lemma boxUpper_def (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) :
    boxUpper ξ₀ ε t i = ξ₀ t i + ε := rfl

/-- Lower bound `boxLower` is always nonnegative. -/
lemma zero_le_boxLower (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) :
    0 ≤ boxLower ξ₀ ε t i :=
  le_max_right _ _

/-- When `IsNonnegDemand ξ₀` and `0 ≤ ε`, `boxLower ξ₀ ε t i ≤ boxUpper ξ₀ ε t i`. -/
lemma boxLower_le_boxUpper {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) (t : Fin T) (i : Fin L) :
    boxLower ξ₀ ε t i ≤ boxUpper ξ₀ ε t i := by
  rw [boxLower_def, boxUpper_def]
  exact max_le (by linarith) (by linarith [hξ₀ t i])

/-- Sample-centered `\ell_\infty` uncertainty set
`\mathcal{U}_N^n = { ζ ∈ Ξ | ‖ζ - ξ^n‖_∞ ≤ ε_N }`. -/
@[expose] def sroUncertaintySet (ξ₀ : DemandMatrix L T) (ε : ℝ) : Set (DemandMatrix L T) :=
  {ζ : DemandMatrix L T | IsNonnegDemand ζ ∧ ∀ t i, |ζ t i - ξ₀ t i| ≤ ε}

/-- Definitional unfolding lemma for `sroUncertaintySet`. -/
lemma sroUncertaintySet_def (ξ₀ : DemandMatrix L T) (ε : ℝ) :
    sroUncertaintySet ξ₀ ε =
      {ζ : DemandMatrix L T | IsNonnegDemand ζ ∧ ∀ t i, |ζ t i - ξ₀ t i| ≤ ε} := rfl

/-- Exact coordinatewise interval characterization of `\mathcal{U}_N^n`:
`ζ ∈ sroUncertaintySet ξ₀ ε ↔ ∀ t i, boxLower ξ₀ ε t i ≤ ζ t i ∧ ζ t i ≤ boxUpper ξ₀ ε t i`. -/
@[grind =]
theorem mem_sroUncertaintySet_iff {ξ₀ : DemandMatrix L T} {ε : ℝ} {ζ : DemandMatrix L T} :
    ζ ∈ sroUncertaintySet ξ₀ ε ↔
      ∀ t i, boxLower ξ₀ ε t i ≤ ζ t i ∧ ζ t i ≤ boxUpper ξ₀ ε t i := by
  simp only [sroUncertaintySet, Set.mem_ofPred_eq, isNonnegDemand_iff, boxLower, boxUpper, abs_le,
    max_le_iff]
  constructor
  · intro ⟨h0, hdiff⟩ t i
    exact ⟨⟨by linarith [(hdiff t i).1], h0 t i⟩, by linarith [(hdiff t i).2]⟩
  · intro h
    refine ⟨fun t i ↦ (h t i).1.2, fun t i ↦ ⟨?_, ?_⟩⟩
    · linarith [(h t i).1.1]
    · linarith [(h t i).2]

/-- The sample path `ξ₀` itself lies in `sroUncertaintySet ξ₀ ε` whenever `IsNonnegDemand ξ₀`
and `0 ≤ ε`. -/
lemma self_mem_sroUncertaintySet {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ξ₀ ∈ sroUncertaintySet ξ₀ ε :=
  ⟨hξ₀, fun _ _ ↦ by simpa using hε⟩

/-- `sroUncertaintySet ξ₀ ε` is nonempty whenever `IsNonnegDemand ξ₀` and `0 ≤ ε`. -/
lemma sroUncertaintySet_nonempty {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (sroUncertaintySet ξ₀ ε).Nonempty :=
  ⟨ξ₀, self_mem_sroUncertaintySet hξ₀ hε⟩

/-- When `ε = 0` and `IsNonnegDemand ξ₀`, the uncertainty set reduces to `{ξ₀}`, yielding the
Sample Average Approximation (SAA) baseline. -/
theorem sroUncertaintySet_zero_eq_singleton {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀) :
    sroUncertaintySet ξ₀ 0 = {ξ₀} := by
  ext ζ
  rw [mem_sroUncertaintySet_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    ext t i
    have hti := h t i
    simp only [boxLower_def, boxUpper_def, sub_zero, add_zero, max_eq_left (hξ₀ t i)] at hti
    exact le_antisymm hti.2 hti.1
  · rintro rfl t i
    simp only [boxLower_def, boxUpper_def, sub_zero, add_zero, max_eq_left (hξ₀ t i)]
    exact ⟨le_rfl, le_rfl⟩

/-- The upper-corner matrix `boxUpper ξ₀ ε` lies in `sroUncertaintySet ξ₀ ε` whenever
`IsNonnegDemand ξ₀` and `0 ≤ ε`. -/
lemma boxUpper_mem_sroUncertaintySet {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    boxUpper ξ₀ ε ∈ sroUncertaintySet ξ₀ ε :=
  mem_sroUncertaintySet_iff.mpr fun t i ↦ ⟨boxLower_le_boxUpper hξ₀ hε t i, le_rfl⟩

/-- Every matrix in `sroUncertaintySet ξ₀ ε` is componentwise bounded above by `boxUpper ξ₀ ε`. -/
lemma le_boxUpper_of_mem {ξ₀ : DemandMatrix L T} {ε : ℝ} {ζ : DemandMatrix L T}
    (hζ : ζ ∈ sroUncertaintySet ξ₀ ε) (t : Fin T) (i : Fin L) :
    ζ t i ≤ boxUpper ξ₀ ε t i :=
  (mem_sroUncertaintySet_iff.mp hζ t i).2

/-- Monotonicity of uncertainty sets with respect to the robust radius `ε`. -/
lemma sroUncertaintySet_mono {ξ₀ : DemandMatrix L T} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sroUncertaintySet ξ₀ ε₁ ⊆ sroUncertaintySet ξ₀ ε₂ := fun _ hζ ↦
  ⟨hζ.1, fun t i ↦ (hζ.2 t i).trans hε⟩

/-- Box constraint matrix `[I; -I]` for representing `sroUncertaintySet` as a
`Matrix.matrixPolyhedron`. -/
@[expose] def boxConstraintMatrix (L T : ℕ) :
    Matrix ((Fin T × Fin L) ⊕ (Fin T × Fin L)) (Fin T × Fin L) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl p => if p = c then 1 else 0
    | Sum.inr p => if p = c then -1 else 0

/-- Left block entry of `boxConstraintMatrix`. -/
@[simp]
lemma boxConstraintMatrix_apply_inl (L T : ℕ) (p c : Fin T × Fin L) :
    boxConstraintMatrix L T (Sum.inl p) c = if p = c then 1 else 0 := rfl

/-- Right block entry of `boxConstraintMatrix`. -/
@[simp]
lemma boxConstraintMatrix_apply_inr (L T : ℕ) (p c : Fin T × Fin L) :
    boxConstraintMatrix L T (Sum.inr p) c = if p = c then -1 else 0 := rfl

/-- Connection to `Matrix.matrixPolyhedron`: viewing `DemandMatrix L T` as `(Fin T × Fin L) → ℝ`
via `Matrix.stackVec`, `sroUncertaintySet ξ₀ ε` equals the box polyhedron determined by upper and
lower half-spaces. -/
theorem sroUncertaintySet_eq_matrixPolyhedron (ξ₀ : DemandMatrix L T) (ε : ℝ) :
    sroUncertaintySet ξ₀ ε =
      {ζ : DemandMatrix L T |
        Matrix.stackVec ζ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix L T)
          (Sum.elim (Matrix.stackVec (boxUpper ξ₀ ε)) (-Matrix.stackVec (boxLower ξ₀ ε)))} := by
  ext ζ
  rw [mem_sroUncertaintySet_iff]
  simp only [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Prod.forall, Matrix.stackVec_apply]
  have hmul (t : Fin T) (i : Fin L) :
      Matrix.mulVec (boxConstraintMatrix L T) (Matrix.stackVec ζ) (Sum.inl (t, i)) = ζ t i ∧
      Matrix.mulVec (boxConstraintMatrix L T) (Matrix.stackVec ζ) (Sum.inr (t, i)) = -ζ t i := by
    simp only [Matrix.mulVec, dotProduct, boxConstraintMatrix_apply_inl,
      boxConstraintMatrix_apply_inr, Matrix.stackVec_apply]
    constructor
    · rw [Finset.sum_eq_single (t, i)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (t, i)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
  constructor
  · intro h
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_⟩
    · rw [(hmul t i).1]; exact (h t i).2
    · rw [(hmul t i).2]; exact neg_le_neg (h t i).1
  · intro ⟨h1, h2⟩ t i
    have hu := h1 t i
    have hl := h2 t i
    rw [(hmul t i).1] at hu
    rw [(hmul t i).2, neg_le_neg_iff] at hl
    exact ⟨hl, hu⟩

end UncertaintySet

/-! ### 2. Sample Robust Optimization Model and Proposition 1 Epigraph Reformulation -/

section SampleRobustAndProp1

variable {L T : ℕ}

/-- Worst-case second-stage cost `sSup_{ζ ∈ U_N^n} deployCost spec a (b ζ) ζ` for sample `ξ₀`. -/
@[expose] noncomputable def worstCaseSampleCost (spec : NetworkSpec L T) (ξ₀ : DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) : ℝ :=
  sSup ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet ξ₀ ε)

/-- Definitional unfolding lemma for `worstCaseSampleCost`. -/
lemma worstCaseSampleCost_def (spec : NetworkSpec L T) (ξ₀ : DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    worstCaseSampleCost spec ξ₀ ε a b =
      sSup ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet ξ₀ ε) := rfl

/-- Sample Robust Optimization (SRO) objective (L1076) over `N` samples with empirical
weight `N⁻¹`. -/
@[expose] noncomputable def sroPolicyObj {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T)
    (b : DemandMatrix L T → TransferSchedule L T) : ℝ :=
  plannedCost spec a +
    (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b

/-- Definitional unfolding lemma for `sroPolicyObj`. -/
lemma sroPolicyObj_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    sroPolicyObj spec ξ ε a b =
      plannedCost spec a +
        (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b := rfl

/-- When `ε = 0` and all sample trajectories are nonnegative, `sroPolicyObj` specializes exactly to
the uniform-weight Sample Average Approximation (SAA) stochastic objective `stochasticObj`. -/
theorem sroPolicyObj_zero_eq_stochasticObj {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    sroPolicyObj spec ξ 0 a b = stochasticObj spec (fun _ ↦ (N : ℝ)⁻¹) ξ a b := by
  rw [sroPolicyObj_def spec, stochasticObj_def spec]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [worstCaseSampleCost_def, sroUncertaintySet_zero_eq_singleton (hξ n), Set.image_singleton,
    csSup_singleton]

/-- Linearized second-stage epigraph cost (Eq. (18a) inside supremum) using
auxiliary variables `x` and `y`. -/
@[expose] def dailyEpigraphDeployCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) (t : Fin T) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L,
    (emergencyUnitCost spec t i j * x t i j +
      cancelAdjUnitCost spec t i j * (x t i j - b t i j + a t i j)) +
    ∑ i : Fin L, spec.shortageCost t i * y t i

/-- Definitional unfolding lemma for `dailyEpigraphDeployCost`. -/
lemma dailyEpigraphDeployCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) (t : Fin T) :
    dailyEpigraphDeployCost spec a b x y t =
      ∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec t i j * x t i j +
          cancelAdjUnitCost spec t i j * (x t i j - b t i j + a t i j)) +
        ∑ i : Fin L, spec.shortageCost t i * y t i := rfl

/-- Total linearized second-stage epigraph cost across `t : Fin T`. -/
@[expose] def epigraphDeployCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) : ℝ :=
  ∑ t : Fin T, dailyEpigraphDeployCost spec a b x y t

/-- Definitional unfolding lemma for `epigraphDeployCost`. -/
lemma epigraphDeployCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) :
    epigraphDeployCost spec a b x y = ∑ t : Fin T, dailyEpigraphDeployCost spec a b x y t := rfl

/-- Pointwise epigraph constraint predicate for auxiliary `(x, y)` on a demand matrix `ζ`
(Eq. (18d)–(18g)). -/
@[expose] def IsPointEpigraphFeasible (spec : NetworkSpec L T) (a b x : TransferSchedule L T)
    (y ζ : DemandMatrix L T) : Prop :=
  (∀ t i, staffingImbalance spec b ζ t i ≤ y t i) ∧
  (∀ t i j, b t i j - a t i j ≤ x t i j) ∧
  (∀ t i j, 0 ≤ x t i j) ∧
  (∀ t i, 0 ≤ y t i)

/-- Definitional unfolding lemma for `IsPointEpigraphFeasible`. -/
lemma isPointEpigraphFeasible_def (spec : NetworkSpec L T) (a b x : TransferSchedule L T)
    (y ζ : DemandMatrix L T) :
    IsPointEpigraphFeasible spec a b x y ζ =
      ((∀ t i, staffingImbalance spec b ζ t i ≤ y t i) ∧
        (∀ t i j, b t i j - a t i j ≤ x t i j) ∧
        (∀ t i j, 0 ≤ x t i j) ∧
        (∀ t i, 0 ≤ y t i)) := rfl

@[grind =]
lemma isPointEpigraphFeasible_iff (spec : NetworkSpec L T) (a b x : TransferSchedule L T)
    (y ζ : DemandMatrix L T) :
    IsPointEpigraphFeasible spec a b x y ζ ↔
      (∀ t i, staffingImbalance spec b ζ t i ≤ y t i) ∧
      (∀ t i j, b t i j - a t i j ≤ x t i j) ∧
      (∀ t i j, 0 ≤ x t i j) ∧
      (∀ t i, 0 ≤ y t i) := by
  rw [isPointEpigraphFeasible_def spec]

/-- Canonical exact choice of auxiliary variable `x`: `(b - a)⁺`. -/
@[expose] def exactEpigraphX (a b : TransferSchedule L T) : TransferSchedule L T :=
  fun t i j ↦ max (b t i j - a t i j) 0

/-- Definitional unfolding lemma for `exactEpigraphX`. -/
lemma exactEpigraphX_def (a b : TransferSchedule L T) (t : Fin T) (i j : Fin L) :
    exactEpigraphX a b t i j = max (b t i j - a t i j) 0 := rfl

/-- Canonical exact choice of auxiliary variable `y`: `(δ(b, ζ))⁺`. -/
@[expose] def exactEpigraphY (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (ζ : DemandMatrix L T) : DemandMatrix L T :=
  fun t i ↦ max (staffingImbalance spec b ζ t i) 0

/-- Definitional unfolding lemma for `exactEpigraphY`. -/
lemma exactEpigraphY_def (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    exactEpigraphY spec b ζ t i = max (staffingImbalance spec b ζ t i) 0 := rfl

/-- Under exact choices `exactEpigraphX` and `exactEpigraphY`, `IsPointEpigraphFeasible` holds
identically. -/
lemma exactEpigraph_isPointEpigraphFeasible (spec : NetworkSpec L T)
    (a b : TransferSchedule L T) (ζ : DemandMatrix L T) :
    IsPointEpigraphFeasible spec a b (exactEpigraphX a b) (exactEpigraphY spec b ζ) ζ :=
  ⟨fun _ _ ↦ le_max_left _ _, fun _ _ _ ↦ le_max_left _ _,
    fun _ _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _⟩

/-- Under `exactEpigraphX` and `exactEpigraphY`, `epigraphDeployCost` equals `deployCost`
identically (with `(a - b)⁺ = x - b + a`). -/
theorem epigraphDeployCost_exact_eq_deployCost (spec : NetworkSpec L T)
    (a b : TransferSchedule L T) (ζ : DemandMatrix L T) :
    epigraphDeployCost spec a b (exactEpigraphX a b) (exactEpigraphY spec b ζ) =
      deployCost spec a b ζ := by
  rw [epigraphDeployCost_def spec, deployCost_def spec]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [dailyEpigraphDeployCost_def, dailyDeployCost_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [exactEpigraphX]
  congr 2
  rcases le_total (b t i j) (a t i j) with hba | hab
  · rw [max_eq_right (sub_nonpos.mpr hba), max_eq_left (sub_nonneg.mpr hba)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hab)]
    ring

/-- Monotonicity / upper bound in Proposition 1: when shortage costs `0 ≤ spec.shortageCost t i`
and emergency-plus-cancellation unit cost coefficients
`0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j` are nonnegative, any
epigraph-feasible `(x, y)` upper-bounds `deployCost spec a b ζ`. -/
theorem deployCost_le_epigraphDeployCost (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    {a b x : TransferSchedule L T} {y ζ : DemandMatrix L T}
    (hfeas : IsPointEpigraphFeasible spec a b x y ζ) :
    deployCost spec a b ζ ≤ epigraphDeployCost spec a b x y := by
  rw [← epigraphDeployCost_exact_eq_deployCost spec a b ζ, epigraphDeployCost_def,
    epigraphDeployCost_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  simp only [dailyEpigraphDeployCost_def]
  refine add_le_add
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  · have hx_ge : exactEpigraphX a b t i j ≤ x t i j :=
      max_le (hfeas.2.1 t i j) (hfeas.2.2.1 t i j)
    have hcoeff := hec t i j
    have hlin : emergencyUnitCost spec t i j * x t i j +
        cancelAdjUnitCost spec t i j * (x t i j - b t i j + a t i j) -
      (emergencyUnitCost spec t i j * exactEpigraphX a b t i j +
        cancelAdjUnitCost spec t i j * (exactEpigraphX a b t i j - b t i j + a t i j)) =
      (emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j) *
        (x t i j - exactEpigraphX a b t i j) := by
      ring
    have hd : 0 ≤ (emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j) *
        (x t i j - exactEpigraphX a b t i j) :=
      mul_nonneg hcoeff (sub_nonneg.mpr hx_ge)
    linarith
  · have hy_ge : exactEpigraphY spec b ζ t i ≤ y t i :=
      max_le (hfeas.1 t i) (hfeas.2.2.2 t i)
    exact mul_le_mul_of_nonneg_left hy_ge (hs t i)

/-- Sample-wise policy epigraph feasibility across union of sample uncertainty sets. -/
@[expose] def IsEpigraphPolicyFeasible {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    Prop :=
  IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
  (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → x ζ₁ t = x ζ₂ t) ∧
  (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → y ζ₁ t = y ζ₂ t) ∧
  ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
    IsPointEpigraphFeasible spec a (b ζ) (x ζ) (y ζ) ζ

/-- Definitional unfolding lemma for `IsEpigraphPolicyFeasible`. -/
lemma isEpigraphPolicyFeasible_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    IsEpigraphPolicyFeasible spec ξ ε a b x y =
      (IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
        (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → x ζ₁ t = x ζ₂ t) ∧
        (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → y ζ₁ t = y ζ₂ t) ∧
        ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
          IsPointEpigraphFeasible spec a (b ζ) (x ζ) (y ζ) ζ) := rfl

@[grind =]
lemma isEpigraphPolicyFeasible_iff {N : ℕ} {spec : NetworkSpec L T}
    {ξ : Fin N → DemandMatrix L T} {ε : ℝ} {a : TransferSchedule L T}
    {b x : DemandMatrix L T → TransferSchedule L T} {y : DemandMatrix L T → DemandMatrix L T} :
    IsEpigraphPolicyFeasible spec ξ ε a b x y ↔
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → x ζ₁ t = x ζ₂ t) ∧
      (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → y ζ₁ t = y ζ₂ t) ∧
      ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsPointEpigraphFeasible spec a (b ζ) (x ζ) (y ζ) ζ := Iff.rfl

/-- Epigraph SRO objective Eq. (18a) across `N` samples. -/
@[expose] noncomputable def sroEpigraphObj {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    ℝ :=
  plannedCost spec a +
    (N : ℝ)⁻¹ * ∑ n : Fin N,
      sSup ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)

/-- Definitional unfolding lemma for `sroEpigraphObj`. -/
lemma sroEpigraphObj_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    sroEpigraphObj spec ξ ε a b x y =
      plannedCost spec a +
        (N : ℝ)⁻¹ * ∑ n : Fin N,
          sSup ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
            sroUncertaintySet (ξ n) ε) := rfl

/-- Non-anticipativity of `exactEpigraphY` whenever `b` is non-anticipative. -/
lemma exactEpigraphY_nonanticipative (spec : NetworkSpec L T)
    {b : DemandMatrix L T → TransferSchedule L T} (hb : IsNonanticipative b) :
    ∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ →
      exactEpigraphY spec (b ζ₁) ζ₁ t = exactEpigraphY spec (b ζ₂) ζ₂ t := by
  intro t ζ₁ ζ₂ hpref
  ext i
  simp only [exactEpigraphY, staffingImbalance_def]
  have hζt : ζ₁ t i = ζ₂ t i := congrFun (hpref t le_rfl) i
  have hOut : activeOut spec (b ζ₁) t i = activeOut spec (b ζ₂) t i := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := activeWindow_le hk
    have hprefk : DemandPrefixEq k ζ₁ ζ₂ := fun s hs ↦ hpref s (hs.trans hk_le)
    rw [hb k ζ₁ ζ₂ hprefk]
  have hIn : activeIn spec (b ζ₁) t i = activeIn spec (b ζ₂) t i := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := activeWindow_le hk
    have hprefk : DemandPrefixEq k ζ₁ ζ₂ := fun s hs ↦ hpref s (hs.trans hk_le)
    rw [hb k ζ₁ ζ₂ hprefk]
  rw [hζt, hOut, hIn]

/-- Non-anticipativity of `fun ζ ↦ exactEpigraphX a (b ζ)` whenever `b` is non-anticipative. -/
lemma exactEpigraphX_nonanticipative (a : TransferSchedule L T)
    {b : DemandMatrix L T → TransferSchedule L T} (hb : IsNonanticipative b) :
    ∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ →
      exactEpigraphX a (b ζ₁) t = exactEpigraphX a (b ζ₂) t := by
  intro t ζ₁ ζ₂ hpref
  ext i j
  simp only [exactEpigraphX, hb t ζ₁ ζ₂ hpref]

/-- **Proposition 1 — Forward inequality**: for any planned schedule
`a`, non-anticipative feasible `(b, x, y)` on `⋃ n, U_N^n`, and nonnegative cost coefficients
`hs` and `hec`, `sroPolicyObj spec ξ ε a b ≤ sroEpigraphObj spec ξ ε a b x y`. -/
theorem prop_reformulation_policy_le {N : ℕ} (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T)
    (hfeas : IsEpigraphPolicyFeasible spec ξ ε a b x y)
    (hbdd : ∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
      sroUncertaintySet (ξ n) ε)) :
    sroPolicyObj spec ξ ε a b ≤ sroEpigraphObj spec ξ ε a b x y := by
  rw [sroPolicyObj_def, sroEpigraphObj_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N)))
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [worstCaseSampleCost_def]
  have hne : ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet (ξ n) ε).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (self_mem_sroUncertaintySet (hξ n) hε)⟩
  refine csSup_le hne ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  have hle : deployCost spec a (b ζ) ζ ≤ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ) :=
    deployCost_le_epigraphDeployCost spec hs hec (hfeas.2.2.2 n ζ hζ)
  exact hle.trans (le_csSup (hbdd n) (Set.mem_image_of_mem _ hζ))

/-- **Proposition 1 — Exact lift**: for any feasible `(a, b)`, the
canonical non-anticipative epigraph lift `(exactEpigraphX a ∘ b, exactEpigraphY spec ∘ b)` is
epigraph-feasible and attains exact objective equality `sroEpigraphObj = sroPolicyObj`. -/
theorem prop_reformulation_exact_lift {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T)
    (hb : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b) :
    IsEpigraphPolicyFeasible spec ξ ε a b (fun ζ ↦ exactEpigraphX a (b ζ))
      (fun ζ ↦ exactEpigraphY spec (b ζ) ζ) ∧
    sroEpigraphObj spec ξ ε a b (fun ζ ↦ exactEpigraphX a (b ζ))
      (fun ζ ↦ exactEpigraphY spec (b ζ) ζ) = sroPolicyObj spec ξ ε a b := by
  refine ⟨⟨hb, exactEpigraphX_nonanticipative a hb.1, exactEpigraphY_nonanticipative spec hb.1,
    fun _ ζ _ ↦ exactEpigraph_isPointEpigraphFeasible spec a (b ζ) ζ⟩, ?_⟩
  rw [sroEpigraphObj_def, sroPolicyObj_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [worstCaseSampleCost_def]
  congr 1
  ext v
  simp only [Set.mem_image]
  exact exists_congr fun ζ ↦ and_congr_right fun _ ↦ by
    rw [epigraphDeployCost_exact_eq_deployCost]

/-- Under nonnegative capacities and nonnegative cost coefficients (`hP, hE, hC, hs`), every
feasible SRO policy `(a, b)` has nonnegative objective `0 ≤ sroPolicyObj spec ξ ε a b`. -/
lemma sroPolicyObj_nonneg {N : ℕ} (spec : NetworkSpec L T)
    (hP : ∀ t i j, 0 ≤ plannedUnitCost spec t i j)
    (hE : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j)
    (hC : ∀ t i j, 0 ≤ spec.cancelFee * plannedUnitCost spec t i j)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T) (ha : IsPlannedFeasible spec a)
    (b : DemandMatrix L T → TransferSchedule L T)
    (hb : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b)
    (hbdd : ∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
      sroUncertaintySet (ξ n) ε)) :
    0 ≤ sroPolicyObj spec ξ ε a b := by
  rw [sroPolicyObj_def]
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      add_zero, plannedCost_def, dailyPlannedCost_def]
    exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hP t i j) (ha.1 t i j)
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hterm (n : Fin N) : 0 ≤ plannedCost spec a + worstCaseSampleCost spec (ξ n) ε a b := by
      have hmem := self_mem_sroUncertaintySet (hξ n) hε
      have hsup : deployCost spec a (b (ξ n)) (ξ n) ≤ worstCaseSampleCost spec (ξ n) ε a b := by
        rw [worstCaseSampleCost_def]
        exact le_csSup (hbdd n) (Set.mem_image_of_mem _ hmem)
      have h0 : 0 ≤ plannedCost spec a + deployCost spec a (b (ξ n)) (ξ n) := by
        rw [plannedCost_def, deployCost_def, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun t _ ↦ ?_
        rw [dailyPlannedCost_def, dailyDeployCost_def]
        have hpair :
            (∑ i : Fin L, ∑ j : Fin L, plannedUnitCost spec t i j * a t i j) +
              ∑ i : Fin L, ∑ j : Fin L,
                (emergencyUnitCost spec t i j * max (b (ξ n) t i j - a t i j) 0 +
                  cancelAdjUnitCost spec t i j * max (a t i j - b (ξ n) t i j) 0) =
            ∑ i : Fin L, ∑ j : Fin L,
              (plannedUnitCost spec t i j * a t i j +
                emergencyUnitCost spec t i j * max (b (ξ n) t i j - a t i j) 0 +
                cancelAdjUnitCost spec t i j * max (a t i j - b (ξ n) t i j) 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hpair0 : 0 ≤ ∑ i : Fin L, ∑ j : Fin L,
            (plannedUnitCost spec t i j * a t i j +
              emergencyUnitCost spec t i j * max (b (ξ n) t i j - a t i j) 0 +
              cancelAdjUnitCost spec t i j * max (a t i j - b (ξ n) t i j) 0) := by
          refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
          have ha0 := ha.1 t i j
          have hb0 := (hb.2 (ξ n) (Set.mem_iUnion.mpr ⟨n, hmem⟩)).1 t i j
          rcases le_total (b (ξ n) t i j) (a t i j) with hba | hab
          · rw [max_eq_right (sub_nonpos.mpr hba), max_eq_left (sub_nonneg.mpr hba),
              mul_zero, add_zero, cancelAdjUnitCost_def]
            have hrew : plannedUnitCost spec t i j * a t i j +
                (spec.cancelFee - 1) * plannedUnitCost spec t i j * (a t i j - b (ξ n) t i j) =
                plannedUnitCost spec t i j * b (ξ n) t i j +
                spec.cancelFee * plannedUnitCost spec t i j * (a t i j - b (ξ n) t i j) := by
              ring
            rw [hrew]
            exact add_nonneg (mul_nonneg (hP t i j) hb0)
              (mul_nonneg (hC t i j) (sub_nonneg.mpr hba))
          · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hab),
              mul_zero, add_zero]
            exact add_nonneg (mul_nonneg (hP t i j) ha0)
              (mul_nonneg (hE t i j) (sub_nonneg.mpr hab))
        have hsh0 : 0 ≤ ∑ i : Fin L,
            spec.shortageCost t i * max (staffingImbalance spec (b (ξ n)) (ξ n) t i) 0 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs t i) (le_max_right _ _)
        linarith
      linarith
    have havg : 0 ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
        (plannedCost spec a + worstCaseSampleCost spec (ξ n) ε a b) :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun n _ ↦ hterm n)
    have heq_avg : (N : ℝ)⁻¹ * ∑ n : Fin N,
        (plannedCost spec a + worstCaseSampleCost spec (ξ n) ε a b) =
        plannedCost spec a + (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    linarith

private lemma prop_reformulation_inf_eq_aux {N : ℕ} (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hne1 : {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b}.Nonempty)
    (hbdd1 : BddBelow {v : ℝ | ∃ (a : TransferSchedule L T)
      (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b}) :
    sInf {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b} =
    sInf {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y} := by
  let S₁ : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
      (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b}
  let S₂ : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y}
  have hsub : S₁ ⊆ S₂ := by
    rintro v ⟨a, b, ha, hb, hbdd, rfl⟩
    obtain ⟨hepi, heq⟩ := prop_reformulation_exact_lift spec ξ ε a b hb
    refine ⟨a, b, fun ζ ↦ exactEpigraphX a (b ζ), fun ζ ↦ exactEpigraphY spec (b ζ) ζ,
      ha, hepi, fun n ↦ ?_, heq.symm⟩
    have himg : ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (exactEpigraphX a (b ζ))
        (exactEpigraphY spec (b ζ) ζ)) '' sroUncertaintySet (ξ n) ε) =
        ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet (ξ n) ε) := by
      ext v'
      simp only [Set.mem_image]
      exact exists_congr fun ζ ↦ and_congr_right fun _ ↦ by
        rw [epigraphDeployCost_exact_eq_deployCost]
    rw [himg]
    exact hbdd n
  have hS2_le : ∀ v₂ ∈ S₂, ∃ v₁ ∈ S₁, v₁ ≤ v₂ := by
    rintro v₂ ⟨a, b, x, y, ha, hepi, hbdd2, rfl⟩
    have hbdd1' : ∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε) := by
      intro n
      obtain ⟨M, hM⟩ := hbdd2 n
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (deployCost_le_epigraphDeployCost spec hs hec (hepi.2.2.2 n ζ hζ)).trans
        (hM (Set.mem_image_of_mem _ hζ))
    refine ⟨sroPolicyObj spec ξ ε a b, ⟨a, b, ha, hepi.1, hbdd1', rfl⟩, ?_⟩
    exact prop_reformulation_policy_le spec hs hec ξ hξ hε a b x y hepi hbdd2
  have hne2 : S₂.Nonempty := hne1.mono hsub
  have hbdd2 : BddBelow S₂ := by
    obtain ⟨m, hm⟩ := hbdd1
    refine ⟨m, fun v₂ hv₂ ↦ ?_⟩
    obtain ⟨v₁, hv₁, hv₁₂⟩ := hS2_le v₂ hv₂
    exact (hm hv₁).trans hv₁₂
  change sInf S₁ = sInf S₂
  refine le_antisymm ?_ (csInf_le_csInf hbdd2 hne1 hsub)
  exact le_csInf hne2 fun v₂ hv₂ ↦ by
    obtain ⟨v₁, hv₁, hv₁₂⟩ := hS2_le v₂ hv₂
    exact (csInf_le hbdd1 hv₁).trans hv₁₂

/-- **Proposition 1 — Optimal value equivalence between the SRO model and Eq. (18)**:
under nonnegative hospital capacities `0 ≤ K^i` and nonnegative cost parameters (`hP, hE, hC, hs,
hec`), the infimal objective value over feasible `(a, b)` of the SRO model equals the infimal
objective value over feasible `(a, b, x, y)` of Eq. (18). -/
theorem prop_reformulation_inf_eq {N : ℕ} (spec : NetworkSpec L T)
    (hK : ∀ i, 0 ≤ spec.capacity i)
    (hP : ∀ t i j, 0 ≤ plannedUnitCost spec t i j)
    (hE : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j)
    (hC : ∀ t i j, 0 ≤ spec.cancelFee * plannedUnitCost spec t i j)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    {ε : ℝ} (hε : 0 ≤ ε) :
    sInf {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b} =
    sInf {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y} := by
  have hzero_bdd (n : Fin N) :
      BddAbove ((fun ζ ↦ deployCost spec 0 (fun _ ↦ 0) ζ) '' sroUncertaintySet (ξ n) ε) := by
    refine ⟨∑ t : Fin T, ∑ i : Fin L,
      |spec.shortageCost t i| * (boxUpper (ξ n) ε t i + |spec.capacity i|), ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [deployCost_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [dailyDeployCost_def]
    have hzero0 : ∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec t i j * max ((0 : ℝ) - 0) 0 +
          cancelAdjUnitCost spec t i j * max ((0 : ℝ) - 0) 0) = 0 := by
      simp
    simp only [Pi.zero_apply] at *
    rw [hzero0, zero_add]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have himb : max (staffingImbalance spec 0 ζ t i) 0 ≤
        boxUpper (ξ n) ε t i + |spec.capacity i| := by
      rw [staffingImbalance_def, activeOut_def, activeIn_def]
      simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero]
      have hζ0 : 0 ≤ ζ t i := (zero_le_boxLower (ξ n) ε t i).trans
        (mem_sroUncertaintySet_iff.mp hζ t i).1
      have hζu : ζ t i ≤ boxUpper (ξ n) ε t i := le_boxUpper_of_mem hζ t i
      exact max_le (by linarith [neg_le_abs (spec.capacity i)])
        (by linarith [abs_nonneg (spec.capacity i)])
    change spec.shortageCost t i * max (staffingImbalance spec 0 ζ t i) 0 ≤
      |spec.shortageCost t i| * (boxUpper (ξ n) ε t i + |spec.capacity i|)
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (le_max_right (staffingImbalance spec 0 ζ t i) 0)]
      exact mul_le_mul_of_nonneg_left himb (abs_nonneg _))
  refine prop_reformulation_inf_eq_aux spec hs hec ξ hξ hε
    ⟨sroPolicyObj spec ξ ε 0 (fun _ ↦ 0),
      ⟨0, fun _ ↦ 0, zeroPlanned_isPlannedFeasible spec hK,
        zeroPolicy_isPolicyFeasible spec hK _, hzero_bdd, rfl⟩⟩
    ⟨0, ?_⟩
  rintro _ ⟨a, b, ha, hb, hbdd, rfl⟩
  exact sroPolicyObj_nonneg spec hP hE hC hs ξ hξ hε a ha b hb hbdd

/-- When `1 ≤ spec.minStay i j`, any deploy-feasible policy `b` on `⋃ n, U_N^n` satisfies
`0 ≤ b ζ t i j ≤ spec.capacity i` across `sroUncertaintySet (ξ n) ε`, so `deployCost` is
automatically `BddAbove` on each `sroUncertaintySet (ξ n) ε`. -/
lemma deployCost_bddAbove_of_isPolicyFeasible {N : ℕ} (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (ξ : Fin N → DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T)
    (hb : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b) (n : Fin N) :
    BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet (ξ n) ε) := by
  let M_b : ℝ := ∑ i : Fin L, |spec.capacity i|
  let M_ξ : ℝ := ∑ t : Fin T, ∑ i : Fin L, |boxUpper (ξ n) ε t i|
  have hMb : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMξ : 0 ≤ M_ξ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := ∑ t : Fin T,
    ((∑ i : Fin L, ∑ j : Fin L,
      (|emergencyUnitCost spec t i j| * (M_b + |a t i j|) +
        |cancelAdjUnitCost spec t i j| * (|a t i j| + M_b))) +
      ∑ i : Fin L, |spec.shortageCost t i| *
        (M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b)))
  refine ⟨C, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  have hdep : IsDeployFeasible spec (b ζ) := hb.2 ζ (Set.mem_iUnion.mpr ⟨n, hζ⟩)
  have hb_le (s : Fin T) (i j : Fin L) : |b ζ s i j| ≤ M_b := by
    have h0 : 0 ≤ b ζ s i j := hdep.1 s i j
    have hself : s ∈ activeWindow (spec.minStay i j) s := self_mem_activeWindow (hω i j) s
    have hle1 : b ζ s i j ≤ ∑ k ∈ activeWindow (spec.minStay i j) s, b ζ k i j :=
      Finset.single_le_sum (fun k _ ↦ hdep.1 k i j) hself
    have hle2 : ∑ k ∈ activeWindow (spec.minStay i j) s, b ζ k i j ≤ activeOut spec (b ζ) s i := by
      rw [activeOut_def]
      exact Finset.single_le_sum
        (f := fun j' : Fin L ↦ ∑ k ∈ activeWindow (spec.minStay i j') s, b ζ k i j')
        (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ hdep.1 k i j') (Finset.mem_univ j)
    have hcap : activeOut spec (b ζ) s i ≤ spec.capacity i := hdep.2.2 s i
    have hcapM : spec.capacity i ≤ M_b :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i' : Fin L ↦ |spec.capacity i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    rw [abs_of_nonneg h0]
    exact hle1.trans (hle2.trans (hcap.trans hcapM))
  have hζ_le (t : Fin T) (i : Fin L) : |ζ t i| ≤ M_ξ := by
    have hmem := mem_sroUncertaintySet_iff.mp hζ t i
    have h0 : 0 ≤ ζ t i := (zero_le_boxLower (ξ n) ε t i).trans hmem.1
    rw [abs_of_nonneg h0]
    have hup : ζ t i ≤ |boxUpper (ξ n) ε t i| := hmem.2.trans (le_abs_self _)
    exact hup.trans (le_trans
      (Finset.single_le_sum (f := fun i' : Fin L ↦ |boxUpper (ξ n) ε t i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun t' : Fin T ↦ ∑ i' : Fin L, |boxUpper (ξ n) ε t' i'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ t)))
  dsimp only
  rw [deployCost_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [dailyDeployCost_def]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hbt := hb_le t i j
    have h1 : emergencyUnitCost spec t i j * max (b ζ t i j - a t i j) 0 ≤
        |emergencyUnitCost spec t i j| * (M_b + |a t i j|) := by
      have hm : max (b ζ t i j - a t i j) 0 ≤ M_b + |a t i j| :=
        max_le (by linarith [le_abs_self (b ζ t i j), neg_le_abs (a t i j)])
          (by linarith [abs_nonneg (a t i j)])
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (le_max_right (b ζ t i j - a t i j) 0)]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    have h2 : cancelAdjUnitCost spec t i j * max (a t i j - b ζ t i j) 0 ≤
        |cancelAdjUnitCost spec t i j| * (|a t i j| + M_b) := by
      have hm : max (a t i j - b ζ t i j) 0 ≤ |a t i j| + M_b :=
        max_le (by linarith [le_abs_self (a t i j), neg_le_abs (b ζ t i j)])
          (by linarith [abs_nonneg (a t i j)])
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (le_max_right (a t i j - b ζ t i j) 0)]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    exact add_le_add h1 h2
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have hOut : |activeOut spec (b ζ) t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
      rw [activeOut_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay i j) t, b ζ k i j|
          ≤ ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay i j) t, |b ζ k i j| :=
            Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin L, (T : ℝ) * M_b := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc ∑ k ∈ activeWindow (spec.minStay i j) t, |b ζ k i j|
                ≤ ∑ _k ∈ activeWindow (spec.minStay i j) t, M_b :=
                  Finset.sum_le_sum fun k _ ↦ hb_le k i j
              _ = ((activeWindow (spec.minStay i j) t).card : ℝ) * M_b := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (T : ℝ) * M_b := by
                  have hc : (activeWindow (spec.minStay i j) t).card ≤ T := by
                    simpa [Fintype.card_fin] using
                      Finset.card_le_univ (activeWindow (spec.minStay i j) t)
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hMb
        _ = (L : ℝ) * (T : ℝ) * M_b := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hIn : |activeIn spec (b ζ) t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
      rw [activeIn_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay j i) t, b ζ k j i|
          ≤ ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay j i) t, |b ζ k j i| :=
            Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin L, (T : ℝ) * M_b := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc ∑ k ∈ activeWindow (spec.minStay j i) t, |b ζ k j i|
                ≤ ∑ _k ∈ activeWindow (spec.minStay j i) t, M_b :=
                  Finset.sum_le_sum fun k _ ↦ hb_le k j i
              _ = ((activeWindow (spec.minStay j i) t).card : ℝ) * M_b := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (T : ℝ) * M_b := by
                  have hc : (activeWindow (spec.minStay j i) t).card ≤ T := by
                    simpa [Fintype.card_fin] using
                      Finset.card_le_univ (activeWindow (spec.minStay j i) t)
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hMb
        _ = (L : ℝ) * (T : ℝ) * M_b := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have himb : max (staffingImbalance spec (b ζ) ζ t i) 0 ≤
        M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b) := by
      rw [staffingImbalance_def]
      have hm1 : ζ t i - (spec.capacity i - activeOut spec (b ζ) t i + activeIn spec (b ζ) t i) ≤
          M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b) := by
        linarith [le_abs_self (ζ t i), hζ_le t i, neg_le_abs (spec.capacity i),
          le_abs_self (activeOut spec (b ζ) t i), neg_le_abs (activeIn spec (b ζ) t i)]
      exact max_le hm1 (by positivity)
    exact (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (le_max_right (staffingImbalance spec (b ζ) ζ t i) 0)]
      exact mul_le_mul_of_nonneg_left himb (abs_nonneg _))

/-- **Proposition 1 without primal `BddAbove` guard when `1 ≤ minStay`**:
under nonnegative capacities `0 ≤ K^i` and `1 ≤ minStay`, boundedness above of `deployCost` over
`sroUncertaintySet` holds automatically by `deployCost_bddAbove_of_isPolicyFeasible`, and
planned/deployed transfers remain bounded by `∑ i, |K^i|` even without sign hypotheses on
`plannedUnitCost`, `emergencyUnitCost`, or `cancelFee`. -/
theorem prop_reformulation_inf_eq_of_one_le_minStay {N : ℕ} (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (hK : ∀ i, 0 ≤ spec.capacity i)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    {ε : ℝ} (hε : 0 ≤ ε) :
    sInf {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      v = sroPolicyObj spec ξ ε a b} =
    sInf {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y} := by
  have hset : {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      v = sroPolicyObj spec ξ ε a b} =
      {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
        IsPlannedFeasible spec a ∧
        IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
        (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
          sroUncertaintySet (ξ n) ε)) ∧
        v = sroPolicyObj spec ξ ε a b} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, b, ha, hb, deployCost_bddAbove_of_isPolicyFeasible spec hω ξ ε a b hb, rfl⟩
    · rintro ⟨a, b, ha, hb, _, rfl⟩
      exact ⟨a, b, ha, hb, rfl⟩
  let M_b : ℝ := ∑ i : Fin L, |spec.capacity i|
  let M_ξ : ℝ := ∑ n : Fin N, ∑ t : Fin T, ∑ i : Fin L, |ξ n t i|
  have hMb : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMξ : 0 ≤ M_ξ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs_le (s : TransferSchedule L T) (hs0 : ∀ t i j, 0 ≤ s t i j)
      (hsc : ∀ t i, activeOut spec s t i ≤ spec.capacity i) (t : Fin T) (i j : Fin L) :
      |s t i j| ≤ M_b := by
    have h1 : s t i j ≤ ∑ k ∈ activeWindow (spec.minStay i j) t, s k i j :=
      Finset.single_le_sum (fun k _ ↦ hs0 k i j) (self_mem_activeWindow (hω i j) t)
    have h2 : ∑ k ∈ activeWindow (spec.minStay i j) t, s k i j ≤ activeOut spec s t i := by
      rw [activeOut_def]
      exact Finset.single_le_sum
        (f := fun j' : Fin L ↦ ∑ k ∈ activeWindow (spec.minStay i j') t, s k i j')
        (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ hs0 k i j') (Finset.mem_univ j)
    have h3 : spec.capacity i ≤ M_b :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i' : Fin L ↦ |spec.capacity i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    rw [abs_of_nonneg (hs0 t i j)]
    exact h1.trans (h2.trans ((hsc t i).trans h3))
  let M_plan : ℝ := ∑ t : Fin T, ∑ i : Fin L, ∑ j : Fin L, |plannedUnitCost spec t i j| * M_b
  let M_dep : ℝ := ∑ t : Fin T,
    ((∑ i : Fin L, ∑ j : Fin L,
      (|emergencyUnitCost spec t i j| * (2 * M_b) +
        |cancelAdjUnitCost spec t i j| * (2 * M_b))) +
      ∑ i : Fin L, |spec.shortageCost t i| *
        (M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b)))
  have hMdep : 0 ≤ M_dep := Finset.sum_nonneg fun t _ ↦ add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
  rw [hset]
  refine prop_reformulation_inf_eq_aux spec hs hec ξ hξ hε ?_ ⟨-(M_plan + M_dep), ?_⟩
  · have hb0 : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) (fun _ ↦ 0) :=
      zeroPolicy_isPolicyFeasible spec hK _
    exact ⟨sroPolicyObj spec ξ ε 0 (fun _ ↦ 0),
      ⟨0, fun _ ↦ 0, zeroPlanned_isPlannedFeasible spec hK, hb0,
        deployCost_bddAbove_of_isPolicyFeasible spec hω ξ ε 0 (fun _ ↦ 0) hb0, rfl⟩⟩
  · rintro _ ⟨a, b, ha, hb, hbdd, rfl⟩
    have ha_le := hs_le a ha.1 ha.2.2
    have hplan_le : |plannedCost spec a| ≤ M_plan := by
      rw [plannedCost_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ha_le t i j) (abs_nonneg _)
    have hdep_le (n : Fin N) : |deployCost spec a (b (ξ n)) (ξ n)| ≤ M_dep := by
      have hmem := self_mem_sroUncertaintySet (hξ n) hε
      have hdepn := hb.2 (ξ n) (Set.mem_iUnion.mpr ⟨n, hmem⟩)
      have hb_le := hs_le (b (ξ n)) hdepn.1 hdepn.2.2
      have hξ_le (t : Fin T) (i : Fin L) : |ξ n t i| ≤ M_ξ := by
        have h1 : |ξ n t i| ≤ ∑ i' : Fin L, |ξ n t i'| :=
          Finset.single_le_sum (f := fun i' : Fin L ↦ |ξ n t i'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 : ∑ i' : Fin L, |ξ n t i'| ≤ ∑ s' : Fin T, ∑ i' : Fin L, |ξ n s' i'| :=
          Finset.single_le_sum (f := fun s' : Fin T ↦ ∑ i' : Fin L, |ξ n s' i'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
        have h3 : ∑ s' : Fin T, ∑ i' : Fin L, |ξ n s' i'| ≤ M_ξ :=
          Finset.single_le_sum (f := fun n' : Fin N ↦ ∑ s' : Fin T, ∑ i' : Fin L, |ξ n' s' i'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ n)
        exact h1.trans (h2.trans h3)
      rw [deployCost_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [dailyDeployCost_def]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hm1 : |max (b (ξ n) t i j - a t i j) 0| ≤ 2 * M_b := by
          rw [abs_le]
          refine ⟨by linarith [le_max_right (b (ξ n) t i j - a t i j) 0],
            max_le ?_ (by positivity)⟩
          linarith [le_abs_self (b (ξ n) t i j), neg_le_abs (a t i j), hb_le t i j, ha_le t i j]
        have hm2 : |max (a t i j - b (ξ n) t i j) 0| ≤ 2 * M_b := by
          rw [abs_le]
          refine ⟨by linarith [le_max_right (a t i j - b (ξ n) t i j) 0],
            max_le ?_ (by positivity)⟩
          linarith [le_abs_self (a t i j), neg_le_abs (b (ξ n) t i j), ha_le t i j, hb_le t i j]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hOut : |activeOut spec (b (ξ n)) t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
          rw [activeOut_def]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay i j) t, b (ξ n) k i j|
              ≤ ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay i j) t, |b (ξ n) k i j| :=
                Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin L, (T : ℝ) * M_b := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                calc ∑ k ∈ activeWindow (spec.minStay i j) t, |b (ξ n) k i j|
                    ≤ ∑ _k ∈ activeWindow (spec.minStay i j) t, M_b :=
                      Finset.sum_le_sum fun k _ ↦ hb_le k i j
                  _ = ((activeWindow (spec.minStay i j) t).card : ℝ) * M_b := by
                      simp [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (T : ℝ) * M_b := by
                      have hc : (activeWindow (spec.minStay i j) t).card ≤ T := by
                        simpa [Fintype.card_fin] using
                          Finset.card_le_univ (activeWindow (spec.minStay i j) t)
                      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hMb
            _ = (L : ℝ) * (T : ℝ) * M_b := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have hIn : |activeIn spec (b (ξ n)) t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
          rw [activeIn_def]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay j i) t, b (ξ n) k j i|
              ≤ ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay j i) t, |b (ξ n) k j i| :=
                Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin L, (T : ℝ) * M_b := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                calc ∑ k ∈ activeWindow (spec.minStay j i) t, |b (ξ n) k j i|
                    ≤ ∑ _k ∈ activeWindow (spec.minStay j i) t, M_b :=
                      Finset.sum_le_sum fun k _ ↦ hb_le k j i
                  _ = ((activeWindow (spec.minStay j i) t).card : ℝ) * M_b := by
                      simp [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (T : ℝ) * M_b := by
                      have hc : (activeWindow (spec.minStay j i) t).card ≤ T := by
                        simpa [Fintype.card_fin] using
                          Finset.card_le_univ (activeWindow (spec.minStay j i) t)
                      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hMb
            _ = (L : ℝ) * (T : ℝ) * M_b := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have himb : |staffingImbalance spec (b (ξ n)) (ξ n) t i| ≤
            M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b) := by
          rw [staffingImbalance_def]
          linarith [abs_sub (ξ n t i)
            (spec.capacity i - activeOut spec (b (ξ n)) t i + activeIn spec (b (ξ n)) t i),
            abs_add_le (spec.capacity i - activeOut spec (b (ξ n)) t i)
              (activeIn spec (b (ξ n)) t i),
            abs_sub (spec.capacity i) (activeOut spec (b (ξ n)) t i), hξ_le t i]
        have hbound_nn :
            0 ≤ M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b +
              (L : ℝ) * (T : ℝ) * M_b) := by
          positivity
        rw [abs_le]
        refine ⟨by linarith [le_max_right (staffingImbalance spec (b (ξ n)) (ξ n) t i) 0],
          max_le ((le_abs_self _).trans himb) hbound_nn⟩
    rw [sroPolicyObj_def]
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Nat.cast_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        add_zero]
      linarith [(abs_le.mp hplan_le).1]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hterm (n : Fin N) : -M_dep ≤ worstCaseSampleCost spec (ξ n) ε a b := by
        rw [worstCaseSampleCost_def]
        have hmem := self_mem_sroUncertaintySet (hξ n) hε
        have hsup := le_csSup (hbdd n) (Set.mem_image_of_mem _ hmem)
        linarith [(abs_le.mp (hdep_le n)).1]
      have hsum : -M_dep ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b := by
        calc -M_dep = (N : ℝ)⁻¹ * ((N : ℝ) * (-M_dep)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
          _ = (N : ℝ)⁻¹ * ∑ _n : Fin N, (-M_dep) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm n)
                (inv_nonneg.mpr hNpos.le)
      linarith [(abs_le.mp hplan_le).1]

/-- `EReal`-valued worst-case sample cost avoiding `Real.sSup` totalization. -/
@[expose] noncomputable def worstCaseSampleCostEReal (spec : NetworkSpec L T)
    (ξ₀ : DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T)
    (b : DemandMatrix L T → TransferSchedule L T) : EReal :=
  ⨆ ζ ∈ sroUncertaintySet ξ₀ ε, (deployCost spec a (b ζ) ζ : EReal)

/-- Definitional unfolding lemma for `worstCaseSampleCostEReal`. -/
lemma worstCaseSampleCostEReal_def (spec : NetworkSpec L T) (ξ₀ : DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    worstCaseSampleCostEReal spec ξ₀ ε a b =
      ⨆ ζ ∈ sroUncertaintySet ξ₀ ε, (deployCost spec a (b ζ) ζ : EReal) := rfl

/-- `EReal`-valued SRO policy objective avoiding `Real.sSup` totalization. -/
@[expose] noncomputable def sroPolicyObjEReal {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T)
    (b : DemandMatrix L T → TransferSchedule L T) : EReal :=
  (plannedCost spec a : EReal) +
    (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ n : Fin N, worstCaseSampleCostEReal spec (ξ n) ε a b

/-- Definitional unfolding lemma for `sroPolicyObjEReal`. -/
lemma sroPolicyObjEReal_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    sroPolicyObjEReal spec ξ ε a b =
      (plannedCost spec a : EReal) +
        (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ n : Fin N, worstCaseSampleCostEReal spec (ξ n) ε a b := rfl

/-- `EReal`-valued epigraph SRO objective avoiding `Real.sSup` totalization. -/
@[expose] noncomputable def sroEpigraphObjEReal {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    EReal :=
  (plannedCost spec a : EReal) +
    (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ n : Fin N,
      ⨆ ζ ∈ sroUncertaintySet (ξ n) ε, (epigraphDeployCost spec a (b ζ) (x ζ) (y ζ) : EReal)

/-- Definitional unfolding lemma for `sroEpigraphObjEReal`. -/
lemma sroEpigraphObjEReal_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    sroEpigraphObjEReal spec ξ ε a b x y =
      (plannedCost spec a : EReal) +
        (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ n : Fin N,
          ⨆ ζ ∈ sroUncertaintySet (ξ n) ε,
            (epigraphDeployCost spec a (b ζ) (x ζ) (y ζ) : EReal) := rfl

private lemma iSup_ereal_coe_eq_coe_sSup {α : Type*} {s : Set α} (hne : s.Nonempty)
    {f : α → ℝ} (hbdd : BddAbove (f '' s)) :
    (⨆ ζ ∈ s, (f ζ : EReal)) = ((sSup (f '' s) : ℝ) : EReal) := by
  have himg_ne : (f '' s).Nonempty := hne.image f
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ζ hζ ↦ EReal.coe_le_coe_iff.mpr ?_
    exact le_csSup hbdd (Set.mem_image_of_mem _ hζ)
  · cases h : (⨆ ζ ∈ s, (f ζ : EReal)) with
    | bot =>
      obtain ⟨ζ₀, hζ₀⟩ := hne
      have hle : (f ζ₀ : EReal) ≤ (⊥ : EReal) :=
        (le_iSup₂ (f := fun ζ _ ↦ (f ζ : EReal)) ζ₀ hζ₀).trans_eq h
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le himg_ne ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [← EReal.coe_le_coe_iff, ← h]
      exact le_iSup₂ (f := fun ζ _ ↦ (f ζ : EReal)) ζ hζ

private lemma finset_sum_coe_ereal {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ n ∈ s, (f n : EReal) = ((∑ n ∈ s, f n : ℝ) : EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [hx, ih, EReal.coe_add]

/-- Whenever `deployCost` is bounded above on `sroUncertaintySet ξ₀ ε`,
`worstCaseSampleCostEReal` coincides with `(worstCaseSampleCost spec ξ₀ ε a b : EReal)`. -/
lemma worstCaseSampleCostEReal_eq_coe (spec : NetworkSpec L T) (ξ₀ : DemandMatrix L T)
    (hξ₀ : IsNonnegDemand ξ₀) {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T)
    (hbdd : BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet ξ₀ ε)) :
    worstCaseSampleCostEReal spec ξ₀ ε a b =
      (worstCaseSampleCost spec ξ₀ ε a b : EReal) := by
  rw [worstCaseSampleCostEReal_def, worstCaseSampleCost_def]
  exact iSup_ereal_coe_eq_coe_sSup ⟨ξ₀, self_mem_sroUncertaintySet hξ₀ hε⟩ hbdd

/-- Whenever `deployCost` is bounded above on `sroUncertaintySet (ξ n) ε` (e.g., when
`1 ≤ spec.minStay i j`), `sroPolicyObjEReal` coincides with
`(sroPolicyObj spec ξ ε a b : EReal)`. -/
lemma sroPolicyObjEReal_eq_coe {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T)
    (hbdd : ∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
      sroUncertaintySet (ξ n) ε)) :
    sroPolicyObjEReal spec ξ ε a b = (sroPolicyObj spec ξ ε a b : EReal) := by
  rw [sroPolicyObjEReal_def, sroPolicyObj_def]
  simp_rw [fun n ↦ worstCaseSampleCostEReal_eq_coe spec (ξ n) (hξ n) hε a b (hbdd n)]
  rw [finset_sum_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add]

/-- Whenever `epigraphDeployCost` is bounded above on `sroUncertaintySet (ξ n) ε`,
`sroEpigraphObjEReal` coincides with `(sroEpigraphObj spec ξ ε a b x y : EReal)`. -/
lemma sroEpigraphObjEReal_eq_coe {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T) (b x : DemandMatrix L T → TransferSchedule L T)
    (y : DemandMatrix L T → DemandMatrix L T)
    (hbdd : ∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
      sroUncertaintySet (ξ n) ε)) :
    sroEpigraphObjEReal spec ξ ε a b x y = (sroEpigraphObj spec ξ ε a b x y : EReal) := by
  rw [sroEpigraphObjEReal_def, sroEpigraphObj_def]
  simp_rw [fun n ↦ iSup_ereal_coe_eq_coe_sSup
    ⟨ξ n, self_mem_sroUncertaintySet (hξ n) hε⟩ (hbdd n)]
  rw [finset_sum_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add]

/-- **Proposition 1 in `EReal` (zero `BddAbove` totalization guards)**:
when shortage costs `0 ≤ s_t^i` and emergency-plus-cancellation unit costs
`0 ≤ (θ_t + η - 1) p μ + η τ` are nonnegative, the `EReal` infimal objective value over all
feasible `(a, b)` equals the `EReal` infimal objective value over all epigraph-feasible
`(a, b, x, y)`. -/
theorem prop_reformulation_inf_eq_ereal {N : ℕ} (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) :
    (⨅ a : TransferSchedule L T, ⨅ _ : IsPlannedFeasible spec a,
      ⨅ b : DemandMatrix L T → TransferSchedule L T,
      ⨅ _ : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b,
        sroPolicyObjEReal spec ξ ε a b) =
    (⨅ a : TransferSchedule L T, ⨅ _ : IsPlannedFeasible spec a,
      ⨅ b : DemandMatrix L T → TransferSchedule L T,
      ⨅ x : DemandMatrix L T → TransferSchedule L T,
      ⨅ y : DemandMatrix L T → DemandMatrix L T,
      ⨅ _ : IsEpigraphPolicyFeasible spec ξ ε a b x y,
        sroEpigraphObjEReal spec ξ ε a b x y) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun b ↦ le_iInf fun x ↦ le_iInf fun y ↦
      le_iInf fun hepi ↦ ?_
    refine iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le b (iInf_le_of_le hepi.1 ?_)))
    rw [sroPolicyObjEReal_def, sroEpigraphObjEReal_def]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (by positivity)))
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [worstCaseSampleCostEReal_def]
    refine iSup₂_le fun ζ hζ ↦
      le_iSup₂_of_le ζ hζ (EReal.coe_le_coe_iff.mpr
        (deployCost_le_epigraphDeployCost spec hs hec (hepi.2.2.2 n ζ hζ)))
  · refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun b ↦ le_iInf fun hb ↦ ?_
    obtain ⟨hepi, _⟩ := prop_reformulation_exact_lift spec ξ ε a b hb
    refine iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le b
      (iInf_le_of_le (fun ζ ↦ exactEpigraphX a (b ζ))
      (iInf_le_of_le (fun ζ ↦ exactEpigraphY spec (b ζ) ζ) (iInf_le_of_le hepi ?_)))))
    refine le_of_eq ?_
    rw [sroEpigraphObjEReal_def, sroPolicyObjEReal_def]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [worstCaseSampleCostEReal_def]
    refine iSup_congr fun ζ ↦ iSup_congr fun _ ↦ ?_
    rw [epigraphDeployCost_exact_eq_deployCost]

end SampleRobustAndProp1

end Papers.arxiv_2509_07387
