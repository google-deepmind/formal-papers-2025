module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Romero, Felipe Verástegui, Matías
   Villagra, "A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing",
   arXiv:2504.09008, https://arxiv.org/abs/2504.09008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09008.CuttingPlane
public import Papers.arxiv_2504_09008.PowerFlowModels
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Cutting-Plane Power Flows, CH/IP Operational Formulations, and CPPA

This module formalizes Section III together with the
cutting-plane power-flow outer approximations from Section II.D and Section IV.B of Romero,
Verástegui, and Villagra, *A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing*
(`arXiv:2504.09008`), under standard Lean axioms:

1. **Polyhedral cutting-plane power-flow region $\mathcal{Q}^{\mathrm{CP}}$**:
   `cpLiftedRegion`, `cpFlowRegion`, explicit continuous linear branch cut constructors
   (`jabrBranchCut`, `appCurrFwdBranchCut`, `appCurrRevBranchCut`), validity on
   `jabrLiftedRegion`, outer-approximation sandwich
   `acFlowRegion ⊆ jabrFlowRegion ⊆ cpFlowRegion`, polyhedrality and convexity, and exact
   branch-cut separation (`exists_separating_branchCut_of_notMem_jabrLiftedRegion`).
2. **Convex operational product and CH vs. IP pricing formulations**: fixed-commitment IP
   feasibility `IsFixedCommitmentFeasible`, joint convex-hull CH feasibility `IsCHJointFeasible`,
   convexity and polyhedrality of the operational product
   $\mathcal{P}_{\mathcal{L}} \times \mathcal{P}_{\mathcal{G}} \times \mathcal{Q}$,
   IP optimality preservation at `x*`, and welfare comparison bounds across binary MIP, relaxed
   CH, Jabr SOC, and CP models.
3. **Algorithm 1: Cutting-Plane Pricing Algorithm (`CPPA`)**:
   `PricingRule`, `CppaConfig`, `CppaLoopState` (including contingency warm-start initialization),
   `cppaStep`, `cppaLoop`, outer-approximation preservation, exact Jabr optimality on zero
   violation, and finite-step termination under positive step times.

## Main declarations

- `Papers.arxiv_2504_09008.cpLiftedRegion`, `Papers.arxiv_2504_09008.cpFlowRegion`,
  `Papers.arxiv_2504_09008.jabrBranchCut`, `Papers.arxiv_2504_09008.appCurrFwdBranchCut`,
  `Papers.arxiv_2504_09008.appCurrRevBranchCut`,
  `Papers.arxiv_2504_09008.cp_outer_approx_sandwich`,
  `Papers.arxiv_2504_09008.exists_separating_branchCut_of_notMem_jabrLiftedRegion`.
- `Papers.arxiv_2504_09008.IsFixedCommitmentFeasible`,
  `Papers.arxiv_2504_09008.IsCHJointFeasible`,
  `Papers.arxiv_2504_09008.optimalWelfareValue_le_relaxed`,
  `Papers.arxiv_2504_09008.isOptimal_fixedCommitment_of_binaryOptimal`.
- `Papers.arxiv_2504_09008.PricingRule`, `Papers.arxiv_2504_09008.CppaConfig`,
  `Papers.arxiv_2504_09008.CppaLoopState`, `Papers.arxiv_2504_09008.cppaStep`,
  `Papers.arxiv_2504_09008.cppaLoop`,
  `Papers.arxiv_2504_09008.cppaMasterFeasible`,
  `Papers.arxiv_2504_09008.cppaPostLoopPricingFeasible`,
  `Papers.arxiv_2504_09008.cppaLoop_preserves_valid`,
  `Papers.arxiv_2504_09008.cppa_zero_violation_optimal_jabr`,
  `Papers.arxiv_2504_09008.cppaLoop_terminates_in_bounded_steps`,
  `Papers.arxiv_2504_09008.cppaPostLoopPricing_optimal_of_loop`.

## Source correspondence

Anchored to `arxiv_main.tex`:
- Section II.D (lines 282–283) and Section III.B (lines 343–348): `cpLiftedRegion`,
  `cpFlowRegion`, branch rotated-cone cuts, outer-approximation sandwich, exact separation.
- Section III.A (Algorithmic Price Formation, lines 331–342):
  `IsFixedCommitmentFeasible`, `IsCHJointFeasible`, CH/IP convexity and welfare bounds.
- Section III.B (Algorithm 1, lines 350–378) and Section IV.B (lines
  658–661): `PricingRule`, `CppaConfig`, `CppaLoopState`, `cppaStep`, `cppaLoop`, termination,
  valid outer approximation, zero-violation Jabr optimality, post-loop CH/IP pricing selection,
  and contingency warm-starts.

## Formalization Notes

- `cppaStep` and `cppaLoop` abstract the master-problem solver as an oracle `solveMaster`
  parameterized by `cfg.pricingRule`, and initialize `prevObj := none` (encoding $z_0 = +\infty$)
  with `stallCount := 0` on the first iteration before applying `nextStallCount`.
- Cut parallelism filtering in `cppaStep` is parameterized over an arbitrary real inner-product
  space `V` via `cutVec : TrackedLinearCut (JabrLiftedState B E) → V`, allowing full-state
  normal vectors across multi-branch networks without dimension collapse.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2504_09008

/-! ### 1. Polyhedral Cutting-Plane Power-Flow Region and Branch Cut Separation -/

section CuttingPlanePowerFlow

variable {B E G L : Type*}

/-- Lifted cutting-plane power-flow region in `JabrLiftedState B E`, defined as `cutPoolRegion`
over the linear relaxation `jabrLinearRelaxRegion net`. -/
def cpLiftedRegion (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E))) : Set (JabrLiftedState B E) :=
  cutPoolRegion (jabrLinearRelaxRegion net) pool

/-- Definitional equality for `cpLiftedRegion`. -/
lemma cpLiftedRegion_def (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E))) :
    cpLiftedRegion net pool = cutPoolRegion (jabrLinearRelaxRegion net) pool := by rfl

/-- Membership characterization for `cpLiftedRegion`. -/
@[grind =] lemma mem_cpLiftedRegion_iff {net : PowerNetwork B E G L}
    {pool : List (TrackedLinearCut (JabrLiftedState B E))} {w : JabrLiftedState B E} :
    w ∈ cpLiftedRegion net pool ↔
      IsJabrLinearWitness net w ∧ ∀ cut ∈ pool, cut.lhs w ≤ cut.rhs := by
  simp only [cpLiftedRegion_def, mem_cutPoolRegion_iff, mem_jabrLinearRelaxRegion_iff]

/-- Projected cutting-plane branch power-flow region $\mathcal{Q}^{\mathrm{CP}} \subseteq
\mathrm{BranchFlow}(E)$ obtained by projecting `cpLiftedRegion` onto branch flows `flow`. -/
def cpFlowRegion (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E))) : Set (BranchFlow E) :=
  JabrLiftedState.flow '' cpLiftedRegion net pool

/-- Definitional equality for `cpFlowRegion`. -/
lemma cpFlowRegion_def (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E))) :
    cpFlowRegion net pool = JabrLiftedState.flow '' cpLiftedRegion net pool := by rfl

/-- Membership characterization for `cpFlowRegion`. -/
@[grind =] lemma mem_cpFlowRegion_iff {net : PowerNetwork B E G L}
    {pool : List (TrackedLinearCut (JabrLiftedState B E))} {f : BranchFlow E} :
    f ∈ cpFlowRegion net pool ↔
      ∃ vSq : B → ℝ, ∃ c s : E → ℝ, (f, vSq, c, s) ∈ cpLiftedRegion net pool := by
  simp only [cpFlowRegion_def, Set.mem_image, Prod.exists]
  exact ⟨fun ⟨f', vSq, c, s, hw, hf⟩ ↦ ⟨vSq, c, s, hf ▸ hw⟩,
    fun ⟨vSq, c, s, hw⟩ ↦ ⟨f, vSq, c, s, hw, rfl⟩⟩

section BranchCoordinateMaps

/-- Continuous linear map extracting the Jabr rotated-cone quadruple
`(c_e, s_e, v^{(2)}_{src e}, v^{(2)}_{dst e})` from a `JabrLiftedState B E`. -/
@[expose] def jabrConeMap (net : PowerNetwork B E G L) (e : E) :
    JabrLiftedState B E →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
  let vSqV : JabrLiftedState B E →L[ℝ] (B → ℝ) :=
    (ContinuousLinearMap.fst ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  let csV : JabrLiftedState B E →L[ℝ] ((E → ℝ) × (E → ℝ)) :=
    (ContinuousLinearMap.snd ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  let cM : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj e).comp ((ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ)).comp csV)
  let sM : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj e).comp ((ContinuousLinearMap.snd ℝ (E → ℝ) (E → ℝ)).comp csV)
  let vkM : JabrLiftedState B E →L[ℝ] ℝ := (ContinuousLinearMap.proj (net.src e)).comp vSqV
  let vmM : JabrLiftedState B E →L[ℝ] ℝ := (ContinuousLinearMap.proj (net.dst e)).comp vSqV
  cM.prod (sM.prod (vkM.prod vmM))

/-- Definitional formula for `jabrConeMap`. -/
lemma jabrConeMap_def (net : PowerNetwork B E G L) (e : E) (w : JabrLiftedState B E) :
    jabrConeMap net e w =
      (w.cLift e, w.sLift e, w.vSq (net.src e), w.vSq (net.dst e)) := by rfl

/-- Evaluation formula for `jabrConeMap`. -/
@[simp, grind =] lemma jabrConeMap_apply (net : PowerNetwork B E G L) (e : E)
    (w : JabrLiftedState B E) :
    jabrConeMap net e w =
      (w.cLift e, w.sLift e, w.vSq (net.src e), w.vSq (net.dst e)) := by rfl

/-- Continuous linear map extracting `(P_{km}, Q_{km}, 0, v_k^{(2)})` for sending-end apparent
current cuts on branch `e`. -/
def appCurrFwdLinMap (net : PowerNetwork B E G L) (e : E) :
    JabrLiftedState B E →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
  let fl : JabrLiftedState B E →L[ℝ] BranchFlow E :=
    ContinuousLinearMap.fst ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ))
  let br : JabrLiftedState B E →L[ℝ] ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.proj e).comp fl
  let pM : JabrLiftedState B E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp br
  let qM : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp br))
  let vSqV : JabrLiftedState B E →L[ℝ] (B → ℝ) :=
    (ContinuousLinearMap.fst ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  let vkM : JabrLiftedState B E →L[ℝ] ℝ := (ContinuousLinearMap.proj (net.src e)).comp vSqV
  pM.prod (qM.prod ((0 : JabrLiftedState B E →L[ℝ] ℝ).prod vkM))

/-- Definitional formula for `appCurrFwdLinMap`. -/
lemma appCurrFwdLinMap_def (net : PowerNetwork B E G L) (e : E) (w : JabrLiftedState B E) :
    appCurrFwdLinMap net e w = (w.flow.pFwd e, w.flow.qFwd e, 0, w.vSq (net.src e)) := by rfl

/-- Evaluation formula for `appCurrFwdLinMap`. -/
@[simp, grind =] lemma appCurrFwdLinMap_apply (net : PowerNetwork B E G L) (e : E)
    (w : JabrLiftedState B E) :
    appCurrFwdLinMap net e w = (w.flow.pFwd e, w.flow.qFwd e, 0, w.vSq (net.src e)) := by rfl

/-- Continuous linear map extracting `(P_{mk}, Q_{mk}, 0, v_m^{(2)})` for receiving-end apparent
current cuts on branch `e`. -/
def appCurrRevLinMap (net : PowerNetwork B E G L) (e : E) :
    JabrLiftedState B E →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
  let fl : JabrLiftedState B E →L[ℝ] BranchFlow E :=
    ContinuousLinearMap.fst ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ))
  let br : JabrLiftedState B E →L[ℝ] ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.proj e).comp fl
  let pM : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp br)
  let qM : JabrLiftedState B E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp br))
  let vSqV : JabrLiftedState B E →L[ℝ] (B → ℝ) :=
    (ContinuousLinearMap.fst ℝ (B → ℝ) ((E → ℝ) × (E → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  let vmM : JabrLiftedState B E →L[ℝ] ℝ := (ContinuousLinearMap.proj (net.dst e)).comp vSqV
  pM.prod (qM.prod ((0 : JabrLiftedState B E →L[ℝ] ℝ).prod vmM))

/-- Definitional formula for `appCurrRevLinMap`. -/
lemma appCurrRevLinMap_def (net : PowerNetwork B E G L) (e : E) (w : JabrLiftedState B E) :
    appCurrRevLinMap net e w = (w.flow.pRev e, w.flow.qRev e, 0, w.vSq (net.dst e)) := by rfl

/-- Evaluation formula for `appCurrRevLinMap`. -/
@[simp, grind =] lemma appCurrRevLinMap_apply (net : PowerNetwork B E G L) (e : E)
    (w : JabrLiftedState B E) :
    appCurrRevLinMap net e w = (w.flow.pRev e, w.flow.qRev e, 0, w.vSq (net.dst e)) := by rfl

/-- Tracked linear cut for the Jabr rotated-cone constraint on branch `e` generated at `w'`. -/
@[expose] noncomputable def jabrBranchCut (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ := 0) : TrackedLinearCut (JabrLiftedState B E) :=
  let cutForm := rotatedCutLinearForm (w'.cLift e) (w'.sLift e)
    (w'.vSq (net.src e)) (w'.vSq (net.dst e))
  { lhs := cutForm.comp (jabrConeMap net e)
    rhs := 0
    age := age }

/-- Evaluation of `(jabrBranchCut net e w' age).lhs` on `w`. -/
@[simp, grind =] lemma jabrBranchCut_lhs_apply (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ) (w : JabrLiftedState B E) :
    (jabrBranchCut net e w' age).lhs w =
      rotatedCutLinearForm (w'.cLift e) (w'.sLift e) (w'.vSq (net.src e)) (w'.vSq (net.dst e))
        (w.cLift e, w.sLift e, w.vSq (net.src e), w.vSq (net.dst e)) := by rfl

/-- Right-hand side of `jabrBranchCut`. -/
@[simp, grind =] lemma jabrBranchCut_rhs (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ) : (jabrBranchCut net e w' age).rhs = 0 := by rfl

/-- Age field of `jabrBranchCut`. -/
@[simp, grind =] lemma jabrBranchCut_age (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ) : (jabrBranchCut net e w' age).age = age := by rfl

/-- Tracked linear cut for the sending-end apparent current-squared rotated-cone constraint on
branch `e` generated at `w'`, derived by splitting the constant `iMaxSq` offset of
`apparentCurrentCutAffineMap` into `lhs` and `rhs`. -/
noncomputable def appCurrFwdBranchCut (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ := 0) : TrackedLinearCut (JabrLiftedState B E) :=
  let bp := net.branch e
  let cutForm := rotatedCutLinearForm (w'.flow.pFwd e) (w'.flow.qFwd e)
    bp.maxCurrentSq (w'.vSq (net.src e))
  { lhs := cutForm.comp (appCurrFwdLinMap net e)
    rhs := -cutForm (0, 0, bp.maxCurrentSq, 0)
    age := age }

/-- Tracked linear cut for the receiving-end apparent current-squared rotated-cone constraint on
branch `e` generated at `w'`. -/
noncomputable def appCurrRevBranchCut (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ := 0) : TrackedLinearCut (JabrLiftedState B E) :=
  let bp := net.branch e
  let cutForm := rotatedCutLinearForm (w'.flow.pRev e) (w'.flow.qRev e)
    bp.maxCurrentSq (w'.vSq (net.dst e))
  { lhs := cutForm.comp (appCurrRevLinMap net e)
    rhs := -cutForm (0, 0, bp.maxCurrentSq, 0)
    age := age }

/-- Exact equivalence between `appCurrFwdBranchCut` residual and `apparentCurrentCutAffineMap`. -/
theorem appCurrFwdBranchCut_sub_eq (net : PowerNetwork B E G L) (e : E)
    (w' w : JabrLiftedState B E) (age : ℕ) :
    (appCurrFwdBranchCut net e w' age).lhs w - (appCurrFwdBranchCut net e w' age).rhs =
      apparentCurrentCutAffineMap (net.branch e).maxCurrentSq (w'.flow.pFwd e) (w'.flow.qFwd e)
        (w'.vSq (net.src e)) (w.flow.pFwd e, w.flow.qFwd e, w.vSq (net.src e)) := by
  let bp := net.branch e
  let cutForm := rotatedCutLinearForm (w'.flow.pFwd e) (w'.flow.qFwd e)
    bp.maxCurrentSq (w'.vSq (net.src e))
  have hlhs : (appCurrFwdBranchCut net e w' age).lhs w =
      cutForm (w.flow.pFwd e, w.flow.qFwd e, 0, w.vSq (net.src e)) := rfl
  have hrhs : (appCurrFwdBranchCut net e w' age).rhs = -cutForm (0, 0, bp.maxCurrentSq, 0) := rfl
  rw [hlhs, hrhs, apparentCurrentCutAffineMap_apply]
  have hsum : (w.flow.pFwd e, w.flow.qFwd e, bp.maxCurrentSq, w.vSq (net.src e)) =
      (w.flow.pFwd e, w.flow.qFwd e, 0, w.vSq (net.src e)) + (0, 0, bp.maxCurrentSq, 0) := by
    ext <;> simp
  change cutForm (w.flow.pFwd e, w.flow.qFwd e, 0, w.vSq (net.src e)) -
      (-cutForm (0, 0, bp.maxCurrentSq, 0)) =
    cutForm (w.flow.pFwd e, w.flow.qFwd e, bp.maxCurrentSq, w.vSq (net.src e))
  rw [hsum, map_add]
  ring

/-- Exact equivalence between `appCurrRevBranchCut` residual and `apparentCurrentCutAffineMap`. -/
theorem appCurrRevBranchCut_sub_eq (net : PowerNetwork B E G L) (e : E)
    (w' w : JabrLiftedState B E) (age : ℕ) :
    (appCurrRevBranchCut net e w' age).lhs w - (appCurrRevBranchCut net e w' age).rhs =
      apparentCurrentCutAffineMap (net.branch e).maxCurrentSq (w'.flow.pRev e) (w'.flow.qRev e)
        (w'.vSq (net.dst e)) (w.flow.pRev e, w.flow.qRev e, w.vSq (net.dst e)) := by
  let bp := net.branch e
  let cutForm := rotatedCutLinearForm (w'.flow.pRev e) (w'.flow.qRev e)
    bp.maxCurrentSq (w'.vSq (net.dst e))
  have hlhs : (appCurrRevBranchCut net e w' age).lhs w =
      cutForm (w.flow.pRev e, w.flow.qRev e, 0, w.vSq (net.dst e)) := rfl
  have hrhs : (appCurrRevBranchCut net e w' age).rhs = -cutForm (0, 0, bp.maxCurrentSq, 0) := rfl
  rw [hlhs, hrhs, apparentCurrentCutAffineMap_apply]
  have hsum : (w.flow.pRev e, w.flow.qRev e, bp.maxCurrentSq, w.vSq (net.dst e)) =
      (w.flow.pRev e, w.flow.qRev e, 0, w.vSq (net.dst e)) + (0, 0, bp.maxCurrentSq, 0) := by
    ext <;> simp
  change cutForm (w.flow.pRev e, w.flow.qRev e, 0, w.vSq (net.dst e)) -
      (-cutForm (0, 0, bp.maxCurrentSq, 0)) =
    cutForm (w.flow.pRev e, w.flow.qRev e, bp.maxCurrentSq, w.vSq (net.dst e))
  rw [hsum, map_add]
  ring

/-- Every `jabrBranchCut` is unconditionally valid on `jabrLiftedRegion net`. -/
theorem isCutValid_jabrBranchCut (net : PowerNetwork B E G L) (e : E)
    (w' : JabrLiftedState B E) (age : ℕ := 0) :
    IsCutValid (jabrLiftedRegion net) (jabrBranchCut net e w' age) := by
  rw [isCutValid_iff]
  intro w hw
  rw [mem_jabrLiftedRegion_iff, isJabrWitness_iff] at hw
  obtain ⟨_, hv, hbr⟩ := hw
  obtain ⟨hj, _, _⟩ := hbr e
  rw [jabrBranchCut_lhs_apply, jabrBranchCut_rhs]
  exact mem_rotatedCutHalfspace_iff.mp (rotatedConeSet_subset_rotatedCutHalfspace _ _ _ _
    (mem_rotatedConeSet_iff.mpr ⟨hv (net.src e), hv (net.dst e), hj⟩))

/-- Whenever `0 ≤ (net.branch e).maxCurrentSq`, every `appCurrFwdBranchCut` is valid on
`jabrLiftedRegion net`. -/
theorem isCutValid_appCurrFwdBranchCut {net : PowerNetwork B E G L} {e : E}
    (hcur : 0 ≤ (net.branch e).maxCurrentSq) (w' : JabrLiftedState B E) (age : ℕ := 0) :
    IsCutValid (jabrLiftedRegion net) (appCurrFwdBranchCut net e w' age) := by
  rw [isCutValid_iff]
  intro w hw
  rw [mem_jabrLiftedRegion_iff, isJabrWitness_iff] at hw
  obtain ⟨_, hv, hbr⟩ := hw
  obtain ⟨_, hc1, _⟩ := hbr e
  rw [← sub_nonpos, appCurrFwdBranchCut_sub_eq, apparentCurrentCutAffineMap_apply]
  exact mem_rotatedCutHalfspace_iff.mp (rotatedConeSet_subset_rotatedCutHalfspace _ _ _ _
    (mem_rotatedConeSet_iff.mpr ⟨hcur, hv (net.src e), hc1⟩))

/-- Whenever `0 ≤ (net.branch e).maxCurrentSq`, every `appCurrRevBranchCut` is valid on
`jabrLiftedRegion net`. -/
theorem isCutValid_appCurrRevBranchCut {net : PowerNetwork B E G L} {e : E}
    (hcur : 0 ≤ (net.branch e).maxCurrentSq) (w' : JabrLiftedState B E) (age : ℕ := 0) :
    IsCutValid (jabrLiftedRegion net) (appCurrRevBranchCut net e w' age) := by
  rw [isCutValid_iff]
  intro w hw
  rw [mem_jabrLiftedRegion_iff, isJabrWitness_iff] at hw
  obtain ⟨_, hv, hbr⟩ := hw
  obtain ⟨_, _, hc2⟩ := hbr e
  rw [← sub_nonpos, appCurrRevBranchCut_sub_eq, apparentCurrentCutAffineMap_apply]
  exact mem_rotatedCutHalfspace_iff.mp (rotatedConeSet_subset_rotatedCutHalfspace _ _ _ _
    (mem_rotatedConeSet_iff.mpr ⟨hcur, hv (net.dst e), hc2⟩))

/-- **Outer-approximation sandwich for $\mathcal{Q}^{\mathrm{CP}}$**: for any pool of cuts valid on
`jabrLiftedRegion net`, `jabrLiftedRegion net ⊆ cpLiftedRegion net pool ⊆ jabrLinearRelaxRegion net`
and `jabrFlowRegion net ⊆ cpFlowRegion net pool`, with convex polyhedrality for finite `B, E` and
convexity of `cpFlowRegion`. -/
theorem cp_outer_approx_sandwich {net : PowerNetwork B E G L}
    {pool : List (TrackedLinearCut (JabrLiftedState B E))}
    (hvalid : ∀ cut ∈ pool, IsCutValid (jabrLiftedRegion net) cut) :
    jabrLiftedRegion net ⊆ cpLiftedRegion net pool ∧
      cpLiftedRegion net pool ⊆ jabrLinearRelaxRegion net ∧
      jabrFlowRegion net ⊆ cpFlowRegion net pool ∧
      Convex ℝ (cpFlowRegion net pool) := by
  have hsub1 : jabrLiftedRegion net ⊆ cpLiftedRegion net pool :=
    subset_cutPoolRegion_of_valid (jabrLiftedRegion_subset_jabrLinearRelaxRegion net) hvalid
  have hsub2 : cpLiftedRegion net pool ⊆ jabrLinearRelaxRegion net :=
    fun _ hw ↦ (mem_jabrLinearRelaxRegion_iff net _).mpr (mem_cpLiftedRegion_iff.mp hw).1
  have hflow : jabrFlowRegion net ⊆ cpFlowRegion net pool := by
    rw [jabrFlowRegion_def, cpFlowRegion_def]
    exact Set.image_mono hsub1
  have hconv_lift : Convex ℝ (cpLiftedRegion net pool) := by
    rw [cpLiftedRegion_def, cutPoolRegion_def]
    refine (convex_jabrLinearRelaxRegion net).inter fun w₁ hw₁ w₂ hw₂ a b ha hb hab cut hc ↦ ?_
    calc
      cut.lhs (a • w₁ + b • w₂) = a * cut.lhs w₁ + b * cut.lhs w₂ := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ ≤ a * cut.rhs + b * cut.rhs :=
        add_le_add (mul_le_mul_of_nonneg_left (hw₁ cut hc) ha)
          (mul_le_mul_of_nonneg_left (hw₂ cut hc) hb)
      _ = cut.rhs := by rw [← add_mul, hab, one_mul]
  have hconv : Convex ℝ (cpFlowRegion net pool) := by
    rw [cpFlowRegion_def]
    exact hconv_lift.linear_image (LinearMap.fst ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ)))
  exact ⟨hsub1, hsub2, hflow, hconv⟩

/-- **AC-to-CP outer-approximation inclusion**: under polar voltage-bound compatibility,
$\mathcal{Q}^{\mathrm{AC}} \subseteq \mathcal{Q}^{\mathrm{Jabr}} \subseteq
\mathcal{Q}^{\mathrm{CP}}$. -/
theorem acFlowRegion_subset_cpFlowRegion {net : PowerNetwork B E G L}
    (hvMin0 : ∀ k : B, 0 ≤ net.vMin k)
    (hvMin : ∀ k : B, net.vSqMin k ≤ (net.vMin k) ^ 2)
    (hvMax : ∀ k : B, (net.vMax k) ^ 2 ≤ net.vSqMax k)
    {pool : List (TrackedLinearCut (JabrLiftedState B E))}
    (hvalid : ∀ cut ∈ pool, IsCutValid (jabrLiftedRegion net) cut) :
    acFlowRegion net ⊆ cpFlowRegion net pool :=
  (acFlowRegion_subset_jabrFlowRegion hvMin0 hvMin hvMax).trans
    (cp_outer_approx_sandwich hvalid).2.2.1

/-- Polyhedrality of `cpLiftedRegion net pool` for finite bus and branch types. -/
theorem isConvexPolyhedron_cpLiftedRegion [Finite B] [Finite E]
    (net : PowerNetwork B E G L) (pool : List (TrackedLinearCut (JabrLiftedState B E))) :
    TauCeti.IsConvexPolyhedron (cpLiftedRegion net pool) :=
  isConvexPolyhedron_cutPoolRegion (isConvexPolyhedron_jabrLinearRelaxRegion net) pool

/-- **Exact outer-envelope characterization of $\mathcal{Q}^{\mathrm{Jabr}}$ inside
$\mathrm{Rel}(\mathcal{Q}^{\mathrm{Jabr}})$**: when squared-voltage lower bounds and current limits
are nonnegative, a point `w' ∈ jabrLinearRelaxRegion net` belongs to `jabrLiftedRegion net` if and
only if it satisfies all three rotated-cone linear cuts at every branch `e`. -/
theorem mem_jabrLiftedRegion_iff_forall_branchCuts {net : PowerNetwork B E G L}
    (hvSq0 : ∀ k : B, 0 ≤ net.vSqMin k)
    (hcur : ∀ e : E, 0 ≤ (net.branch e).maxCurrentSq)
    {w' : JabrLiftedState B E} (hwLin : w' ∈ jabrLinearRelaxRegion net) :
    w' ∈ jabrLiftedRegion net ↔
      ∀ (e : E) (r : JabrLiftedState B E),
        (jabrBranchCut net e r).lhs w' ≤ (jabrBranchCut net e r).rhs ∧
          (appCurrFwdBranchCut net e r).lhs w' ≤ (appCurrFwdBranchCut net e r).rhs ∧
          (appCurrRevBranchCut net e r).lhs w' ≤ (appCurrRevBranchCut net e r).rhs := by
  have hwLin' : IsJabrLinearWitness net w' := (mem_jabrLinearRelaxRegion_iff net w').mp hwLin
  have hv0 : ∀ k : B, 0 ≤ w'.vSq k :=
    fun k ↦ (hvSq0 k).trans (((isJabrLinearWitness_iff net w').mp hwLin').1 k).1
  refine ⟨fun hw e r ↦
      ⟨(isCutValid_iff.mp (isCutValid_jabrBranchCut net e r 0)) w' hw,
        (isCutValid_iff.mp (isCutValid_appCurrFwdBranchCut (hcur e) r 0)) w' hw,
        (isCutValid_iff.mp (isCutValid_appCurrRevBranchCut (hcur e) r 0)) w' hw⟩,
    fun hall ↦ (mem_jabrLiftedRegion_iff net w').mpr
      ((isJabrWitness_iff net w').mpr ⟨hwLin', hv0, fun e ↦ ?_⟩)⟩
  by_contra hnot
  rcases not_and_or.mp hnot with hj | hcurr
  · have hjlt : w'.vSq (net.src e) * w'.vSq (net.dst e) < w'.cLift e ^ 2 + w'.sLift e ^ 2 :=
      lt_of_not_ge hj
    have hpos := (rotatedCutLinearForm_pos_of_violated (hv0 (net.src e))
      (hv0 (net.dst e)) hjlt).1
    have hle := (hall e w').1
    rw [jabrBranchCut_lhs_apply, jabrBranchCut_rhs] at hle
    exact not_lt_of_ge hle hpos
  · rcases not_and_or.mp hcurr with hc1 | hc2
    · have hc1lt : (net.branch e).maxCurrentSq * w'.vSq (net.src e) <
          w'.flow.pFwd e ^ 2 + w'.flow.qFwd e ^ 2 := lt_of_not_ge hc1
      have hpos := (rotatedCutLinearForm_pos_of_violated (hcur e) (hv0 (net.src e)) hc1lt).1
      have hle := (hall e w').2.1
      have hsub : (appCurrFwdBranchCut net e w' 0).lhs w' -
          (appCurrFwdBranchCut net e w' 0).rhs ≤ 0 := sub_nonpos.mpr hle
      rw [appCurrFwdBranchCut_sub_eq, apparentCurrentCutAffineMap_apply] at hsub
      exact not_lt_of_ge hsub hpos
    · have hc2lt : (net.branch e).maxCurrentSq * w'.vSq (net.dst e) <
          w'.flow.pRev e ^ 2 + w'.flow.qRev e ^ 2 := lt_of_not_ge hc2
      have hpos := (rotatedCutLinearForm_pos_of_violated (hcur e) (hv0 (net.dst e)) hc2lt).1
      have hle := (hall e w').2.2
      have hsub : (appCurrRevBranchCut net e w' 0).lhs w' -
          (appCurrRevBranchCut net e w' 0).rhs ≤ 0 := sub_nonpos.mpr hle
      rw [appCurrRevBranchCut_sub_eq, apparentCurrentCutAffineMap_apply] at hsub
      exact not_lt_of_ge hsub hpos

/-- **Exact separation theorem for $\mathcal{Q}^{\mathrm{Jabr}}$ inside
$\mathrm{Rel}(\mathcal{Q}^{\mathrm{Jabr}})$**: any `w' ∈ jabrLinearRelaxRegion net \
jabrLiftedRegion net` admits a branch `e` and an explicit valid cut on `jabrLiftedRegion net`
strictly separating `w'` (`cut.rhs < cut.lhs w'`), so appending `cut` excludes `w'` from
`cpLiftedRegion net (pool ++ [cut])`. -/
theorem exists_separating_branchCut_of_notMem_jabrLiftedRegion {net : PowerNetwork B E G L}
    (hvSq0 : ∀ k : B, 0 ≤ net.vSqMin k)
    (hcur : ∀ e : E, 0 ≤ (net.branch e).maxCurrentSq)
    {w' : JabrLiftedState B E}
    (hwLin : w' ∈ jabrLinearRelaxRegion net) (hwNot : w' ∉ jabrLiftedRegion net) :
    ∃ (e : E) (cut : TrackedLinearCut (JabrLiftedState B E)),
      (cut = jabrBranchCut net e w' 0 ∨ cut = appCurrFwdBranchCut net e w' 0 ∨
        cut = appCurrRevBranchCut net e w' 0) ∧
      IsCutValid (jabrLiftedRegion net) cut ∧ cut.rhs < cut.lhs w' ∧
      ∀ pool, w' ∉ cpLiftedRegion net (pool ++ [cut]) := by
  have hwLin' : IsJabrLinearWitness net w' := (mem_jabrLinearRelaxRegion_iff net w').mp hwLin
  have hv0 : ∀ k : B, 0 ≤ w'.vSq k :=
    fun k ↦ (hvSq0 k).trans (((isJabrLinearWitness_iff net w').mp hwLin').1 k).1
  have hnotAll : ¬ ∀ e : E,
      w'.cLift e ^ 2 + w'.sLift e ^ 2 ≤ w'.vSq (net.src e) * w'.vSq (net.dst e) ∧
        (w'.flow.pFwd e ^ 2 + w'.flow.qFwd e ^ 2 ≤
          (net.branch e).maxCurrentSq * w'.vSq (net.src e) ∧
        w'.flow.pRev e ^ 2 + w'.flow.qRev e ^ 2 ≤
          (net.branch e).maxCurrentSq * w'.vSq (net.dst e)) :=
    fun hbr ↦ hwNot ((mem_jabrLiftedRegion_iff net w').mpr
      ((isJabrWitness_iff net w').mpr ⟨hwLin', hv0, fun e ↦ ⟨(hbr e).1, (hbr e).2.1, (hbr e).2.2⟩⟩))
  push Not at hnotAll
  obtain ⟨e, he⟩ := hnotAll
  by_cases hj : w'.cLift e ^ 2 + w'.sLift e ^ 2 ≤ w'.vSq (net.src e) * w'.vSq (net.dst e)
  · by_cases hc1 : w'.flow.pFwd e ^ 2 + w'.flow.qFwd e ^ 2 ≤
        (net.branch e).maxCurrentSq * w'.vSq (net.src e)
    · have hc2 : (net.branch e).maxCurrentSq * w'.vSq (net.dst e) <
          w'.flow.pRev e ^ 2 + w'.flow.qRev e ^ 2 := by
        exact he hj hc1
      have hpos := (rotatedCutLinearForm_pos_of_violated (hcur e) (hv0 (net.dst e)) hc2).1
      rw [← apparentCurrentCutAffineMap_apply, ← appCurrRevBranchCut_sub_eq net e w' w' 0,
        sub_pos] at hpos
      exact ⟨e, appCurrRevBranchCut net e w' 0, .inr (.inr rfl),
        isCutValid_appCurrRevBranchCut (hcur e) w' 0, hpos, fun pool hmem ↦
          not_lt_of_ge ((mem_cpLiftedRegion_iff.mp hmem).2 _ (by simp)) hpos⟩
    · have hc1lt : (net.branch e).maxCurrentSq * w'.vSq (net.src e) <
          w'.flow.pFwd e ^ 2 + w'.flow.qFwd e ^ 2 := lt_of_not_ge hc1
      have hpos := (rotatedCutLinearForm_pos_of_violated (hcur e) (hv0 (net.src e)) hc1lt).1
      rw [← apparentCurrentCutAffineMap_apply, ← appCurrFwdBranchCut_sub_eq net e w' w' 0,
        sub_pos] at hpos
      exact ⟨e, appCurrFwdBranchCut net e w' 0, .inr (.inl rfl),
        isCutValid_appCurrFwdBranchCut (hcur e) w' 0, hpos, fun pool hmem ↦
          not_lt_of_ge ((mem_cpLiftedRegion_iff.mp hmem).2 _ (by simp)) hpos⟩
  · have hjlt : w'.vSq (net.src e) * w'.vSq (net.dst e) < w'.cLift e ^ 2 + w'.sLift e ^ 2 :=
      lt_of_not_ge hj
    have hpos := (rotatedCutLinearForm_pos_of_violated (hv0 (net.src e)) (hv0 (net.dst e)) hjlt).1
    rw [← jabrBranchCut_lhs_apply net e w' 0 w', ← jabrBranchCut_rhs net e w' 0] at hpos
    exact ⟨e, jabrBranchCut net e w' 0, .inl rfl, isCutValid_jabrBranchCut net e w' 0, hpos,
      fun pool hmem ↦ not_lt_of_ge ((mem_cpLiftedRegion_iff.mp hmem).2 _ (by simp)) hpos⟩

end BranchCoordinateMaps

end CuttingPlanePowerFlow

/-! ### 2. Convex Operational Product and CH vs. IP Pricing Formulations -/

section OperationalConvexityAndPricingRules

variable {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]

/-- Fixed-commitment feasibility predicate for **Integer Programming (IP) Pricing**: fixes the
generator commitment tuple `alloc.2.2.2 = xStar` and enforces nodal power balance, buyer feasibility
`PL`, seller feasibility `PG xStar`, and steady-state power-flow membership `Q`. -/
@[expose] def IsFixedCommitmentFeasible (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (xStar : GenCommitment G) (alloc : MarketAllocation E G L) : Prop :=
  IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    alloc.2.2.2 = xStar ∧ alloc.2.1 ∈ PG xStar ∧ alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q

/-- Characterization of `IsFixedCommitmentFeasible`. -/
@[grind =] lemma isFixedCommitmentFeasible_iff (net : PowerNetwork B E G L)
    (Q : Set (BranchFlow E)) (PL : Set (LoadDispatch L))
    (PG : GenCommitment G → Set (GenDispatch G)) (xStar : GenCommitment G)
    (alloc : MarketAllocation E G L) :
    IsFixedCommitmentFeasible net Q PL PG xStar alloc ↔
      IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        alloc.2.2.2 = xStar ∧ alloc.2.1 ∈ PG xStar ∧ alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q :=
  Iff.rfl

/-- Joint convex-hull **CH Pricing** feasibility predicate with joint `(dG, x)` feasible region
`PGRel : Set (GenDispatch G × GenCommitment G)`, modeling the convex hull / binary relaxation
`RelBin(M)` of operational generator dispatch and unit commitments. -/
@[expose] def IsCHJointFeasible (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PGRel : Set (GenDispatch G × GenCommitment G))
    (alloc : MarketAllocation E G L) : Prop :=
  IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
    IsRelaxedCommitment alloc.2.2.2 ∧ (alloc.2.1, alloc.2.2.2) ∈ PGRel ∧
    alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q

/-- Characterization of `IsCHJointFeasible`. -/
@[grind =] lemma isCHJointFeasible_iff (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PGRel : Set (GenDispatch G × GenCommitment G))
    (alloc : MarketAllocation E G L) :
    IsCHJointFeasible net Q PL PGRel alloc ↔
      IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsRelaxedCommitment alloc.2.2.2 ∧ (alloc.2.1, alloc.2.2.2) ∈ PGRel ∧
        alloc.2.2.1 ∈ PL ∧ alloc.1 ∈ Q := Iff.rfl

private lemma convex_powerBalance_set (net : PowerNetwork B E G L) :
    Convex ℝ {alloc : MarketAllocation E G L |
      IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
        IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1} := by
  rintro ⟨f₁, dG₁, dL₁, x₁⟩ ⟨ha₁, hr₁⟩ ⟨f₂, dG₂, dL₂, x₂⟩ ⟨ha₂, hr₂⟩ a b _ _ _
  have ha₁' := (isActivePowerBalance_iff _ _ _ _).mp ha₁
  have ha₂' := (isActivePowerBalance_iff _ _ _ _).mp ha₂
  have hr₁' := (isReactivePowerBalance_iff _ _ _ _).mp hr₁
  have hr₂' := (isReactivePowerBalance_iff _ _ _ _).mp hr₂
  have hpG (g : G) : (a • dG₁ + b • dG₂).pGen g = a * dG₁.pGen g + b * dG₂.pGen g := rfl
  have hpL (l : L) : (a • dL₁ + b • dL₂).pLoad l = a * dL₁.pLoad l + b * dL₂.pLoad l := rfl
  have hqG (g : G) : (a • dG₁ + b • dG₂).qGen g = a * dG₁.qGen g + b * dG₂.qGen g := rfl
  have hqL (l : L) : (a • dL₁ + b • dL₂).qLoad l = a * dL₁.qLoad l + b * dL₂.qLoad l := rfl
  refine ⟨(isActivePowerBalance_iff _ _ _ _).mpr fun k ↦ ?_,
    (isReactivePowerBalance_iff _ _ _ _).mpr fun k ↦ ?_⟩
  · change net.nodalActiveFlow (a • f₁ + b • f₂) k =
      (∑ g : G with net.genBus g = k, (a • dG₁ + b • dG₂).pGen g) -
        (∑ l : L with net.loadBus l = k, (a • dL₁ + b • dL₂).pLoad l)
    have hfa := ha₁' k; have hfb := ha₂' k
    simp only [PowerNetwork.nodalActiveFlow_apply, BranchFlow.pFwd_add, BranchFlow.pFwd_smul,
      BranchFlow.pRev_add, BranchFlow.pRev_smul, hpG, hpL] at hfa hfb ⊢
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hl := congrArg (a * ·) hfa
    have hr := congrArg (b * ·) hfb
    linarith
  · change net.nodalReactiveFlow (a • f₁ + b • f₂) k =
      (∑ g : G with net.genBus g = k, (a • dG₁ + b • dG₂).qGen g) -
        (∑ l : L with net.loadBus l = k, (a • dL₁ + b • dL₂).qLoad l)
    have hra := hr₁' k; have hrb := hr₂' k
    simp only [PowerNetwork.nodalReactiveFlow_apply, BranchFlow.qFwd_add, BranchFlow.qFwd_smul,
      BranchFlow.qRev_add, BranchFlow.qRev_smul, hqG, hqL] at hra hrb ⊢
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hl := congrArg (a * ·) hra
    have hr := congrArg (b * ·) hrb
    linarith

/-- **Convexity of fixed-commitment IP pricing feasible set**: whenever `PL`, `PG xStar`, and `Q`
are convex, `{alloc | IsFixedCommitmentFeasible net Q PL PG xStar alloc}` is convex. -/
theorem convex_isFixedCommitmentFeasible {net : PowerNetwork B E G L} {Q : Set (BranchFlow E)}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {xStar : GenCommitment G}
    (hPL : Convex ℝ PL) (hPG : Convex ℝ (PG xStar)) (hQ : Convex ℝ Q) :
    Convex ℝ {alloc | IsFixedCommitmentFeasible net Q PL PG xStar alloc} := by
  rintro a₁ h₁ a₂ h₂ α β hα hβ hαβ
  have hbal := convex_powerBalance_set net ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ hα hβ hαβ
  refine ⟨hbal.1, hbal.2, ?_, hPG h₁.2.2.2.1 h₂.2.2.2.1 hα hβ hαβ,
    hPL h₁.2.2.2.2.1 h₂.2.2.2.2.1 hα hβ hαβ, hQ h₁.2.2.2.2.2 h₂.2.2.2.2.2 hα hβ hαβ⟩
  change α • a₁.2.2.2 + β • a₂.2.2.2 = xStar
  rw [h₁.2.2.1, h₂.2.2.1, ← add_smul, hαβ, one_smul]

/-- **IP fixed-commitment convexity instantiation for $\mathcal{Q}^{\mathrm{CP}}$,
$\mathcal{Q}^{\mathrm{Jabr}}$, and $\mathcal{Q}^{\mathrm{DC}}$**. -/
theorem convex_isFixedCommitmentFeasible_models {net : PowerNetwork B E G L}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {xStar : GenCommitment G} (hPL : Convex ℝ PL) (hPG : Convex ℝ (PG xStar))
    {pool : List (TrackedLinearCut (JabrLiftedState B E))}
    (hvalid : ∀ cut ∈ pool, IsCutValid (jabrLiftedRegion net) cut)
    (hcur : ∀ e : E, 0 ≤ (net.branch e).maxCurrentSq) :
    Convex ℝ {alloc | IsFixedCommitmentFeasible net (cpFlowRegion net pool) PL PG xStar alloc} ∧
      Convex ℝ {alloc | IsFixedCommitmentFeasible net (jabrFlowRegion net) PL PG xStar alloc} ∧
      Convex ℝ {alloc | IsFixedCommitmentFeasible net (dcFlowRegion net) PL PG xStar alloc} :=
  ⟨convex_isFixedCommitmentFeasible hPL hPG (cp_outer_approx_sandwich hvalid).2.2.2,
    convex_isFixedCommitmentFeasible hPL hPG (convex_jabrFlowRegion hcur),
    convex_isFixedCommitmentFeasible hPL hPG (convex_dcFlowRegion net)⟩

/-- **IP pricing optimality preservation at $x^*$**: if `allocStar` is optimal for the mixed-integer
welfare problem `IsWelfareFeasible`, then `allocStar` is also optimal for the fixed-commitment
convex problem at `xStar = allocStar.2.2.2`. -/
theorem isOptimal_fixedCommitment_of_binaryOptimal {net : PowerNetwork B E G L}
    {Q : Set (BranchFlow E)} {PL : Set (LoadDispatch L)}
    {PG : GenCommitment G → Set (GenDispatch G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    {allocStar : MarketAllocation E G L}
    (hfeas : IsWelfareFeasible net Q PL PG allocStar)
    (hopt : ∀ alloc, IsWelfareFeasible net Q PL PG alloc →
      welfareObjective πL πG alloc ≤ welfareObjective πL πG allocStar) :
    IsFixedCommitmentFeasible net Q PL PG allocStar.2.2.2 allocStar ∧
      ∀ alloc, IsFixedCommitmentFeasible net Q PL PG allocStar.2.2.2 alloc →
        welfareObjective πL πG alloc ≤ welfareObjective πL πG allocStar := by
  rcases (isWelfareFeasible_iff _ _ _ _ _).mp hfeas with ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩
  refine ⟨⟨hf1, hf2, rfl, hf4, hf5, hf6⟩, fun alloc hfix ↦
    hopt alloc ((isWelfareFeasible_iff _ _ _ _ _).mpr ⟨hfix.1, hfix.2.1, ?_, ?_,
      hfix.2.2.2.2.1, hfix.2.2.2.2.2⟩)⟩
  · rw [hfix.2.2.1]; exact hf3
  · rw [hfix.2.2.1]; exact hfix.2.2.2.1

/-- **Convexity of CH joint feasible set**: whenever `PL`, `PGRel`, and `Q` are convex,
`{alloc | IsCHJointFeasible net Q PL PGRel alloc}` is convex. -/
theorem convex_isCHJointFeasible {net : PowerNetwork B E G L} {Q : Set (BranchFlow E)}
    {PL : Set (LoadDispatch L)} {PGRel : Set (GenDispatch G × GenCommitment G)}
    (hPL : Convex ℝ PL) (hPG : Convex ℝ PGRel) (hQ : Convex ℝ Q) :
    Convex ℝ {alloc | IsCHJointFeasible net Q PL PGRel alloc} := by
  rintro a₁ h₁ a₂ h₂ α β hα hβ hαβ
  have hbal := convex_powerBalance_set net ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ hα hβ hαβ
  have hbox := convex_isRelaxedCommitment G h₁.2.2.1 h₂.2.2.1 hα hβ hαβ
  have hpair := hPG h₁.2.2.2.1 h₂.2.2.2.1 hα hβ hαβ
  exact ⟨hbal.1, hbal.2, hbox, hpair, hPL h₁.2.2.2.2.1 h₂.2.2.2.2.1 hα hβ hαβ,
    hQ h₁.2.2.2.2.2 h₂.2.2.2.2.2 hα hβ hαβ⟩

/-- **Polyhedrality of the operational product and CH feasible set**: if `PL` and `PGRel` are
convex polyhedra and `B` is finite, then:
1. the CH feasible set over `dcFlowRegion net` is a convex polyhedron, and
2. the lifted CH feasible set with `w ∈ cpLiftedRegion net pool` and `alloc.1 = w.flow` is a
   convex polyhedron. -/
theorem isConvexPolyhedron_ch_operational [Finite B] (net : PowerNetwork B E G L)
    {PL : Set (LoadDispatch L)} {PGRel : Set (GenDispatch G × GenCommitment G)}
    (hPL : TauCeti.IsConvexPolyhedron PL) (hPG : TauCeti.IsConvexPolyhedron PGRel)
    (pool : List (TrackedLinearCut (JabrLiftedState B E))) :
    TauCeti.IsConvexPolyhedron {alloc | IsCHJointFeasible net (dcFlowRegion net) PL PGRel alloc} ∧
      TauCeti.IsConvexPolyhedron
        {p : MarketAllocation E G L × JabrLiftedState B E |
          IsCHJointFeasible net Set.univ PL PGRel p.1 ∧
            p.2 ∈ cpLiftedRegion net pool ∧ p.1.1 = p.2.flow} := by
  classical
  cases nonempty_fintype B
  let flowOf : MarketAllocation E G L →L[ℝ] BranchFlow E :=
    ContinuousLinearMap.fst ℝ (BranchFlow E) _
  let dGOf : MarketAllocation E G L →L[ℝ] GenDispatch G :=
    (ContinuousLinearMap.fst ℝ (GenDispatch G) _).comp (ContinuousLinearMap.snd ℝ (BranchFlow E) _)
  let dLOf : MarketAllocation E G L →L[ℝ] LoadDispatch L :=
    (ContinuousLinearMap.fst ℝ (LoadDispatch L) _).comp
      ((ContinuousLinearMap.snd ℝ (GenDispatch G) _).comp
        (ContinuousLinearMap.snd ℝ (BranchFlow E) _))
  let xOf : MarketAllocation E G L →L[ℝ] GenCommitment G :=
    (ContinuousLinearMap.snd ℝ (LoadDispatch L) _).comp
      ((ContinuousLinearMap.snd ℝ (GenDispatch G) _).comp
        (ContinuousLinearMap.snd ℝ (BranchFlow E) _))
  let pFwdCLM (e : E) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp ((ContinuousLinearMap.proj e).comp flowOf)
  let pRevCLM (e : E) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp ((ContinuousLinearMap.proj e).comp flowOf))
  let qFwdCLM (e : E) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp ((ContinuousLinearMap.proj e).comp flowOf)))
  let qRevCLM (e : E) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp ((ContinuousLinearMap.proj e).comp flowOf)))
  let pGenCLM (g : G) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj g).comp dGOf)
  let qGenCLM (g : G) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj g).comp dGOf)
  let pLoadCLM (l : L) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj l).comp dLOf)
  let qLoadCLM (l : L) : MarketAllocation E G L →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj l).comp dLOf)
  let balMap : MarketAllocation E G L →L[ℝ] (B × Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun ⟨k, idx⟩ ↦
      match idx with
      | 0 => (∑ e : E with net.src e = k, pFwdCLM e) +
          (∑ e : E with net.dst e = k, pRevCLM e) -
          ((∑ g : G with net.genBus g = k, pGenCLM g) -
            (∑ l : L with net.loadBus l = k, pLoadCLM l))
      | 1 => (∑ e : E with net.src e = k, qFwdCLM e) +
          (∑ e : E with net.dst e = k, qRevCLM e) -
          ((∑ g : G with net.genBus g = k, qGenCLM g) -
            (∑ l : L with net.loadBus l = k, qLoadCLM l))
  have hpolyBal : TauCeti.IsConvexPolyhedron
      {alloc : MarketAllocation E G L |
        IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1 ∧
          IsReactivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1} := by
    have hpre : TauCeti.IsConvexPolyhedron
        (balMap.toContinuousAffineMap ⁻¹' Set.pi Set.univ fun _ : B × Fin 2 ↦ Set.Icc (0 : ℝ) 0) :=
      (TauCeti.isConvexPolyhedron_pi_Icc (fun _ : B × Fin 2 ↦ (0 : ℝ)) fun _ ↦ 0).preimage
        balMap.toContinuousAffineMap
    convert hpre using 1
    ext alloc
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.Icc_self, Set.mem_singleton_iff, Prod.forall, Fin.forall_fin_succ, Fin.isValue,
      Fin.succ_zero_eq_one, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.pi_apply, sub_apply, add_apply, sum_apply, balMap]
    have hpF (e : E) : pFwdCLM e alloc = alloc.1.pFwd e := rfl
    have hpR (e : E) : pRevCLM e alloc = alloc.1.pRev e := rfl
    have hqF (e : E) : qFwdCLM e alloc = alloc.1.qFwd e := rfl
    have hqR (e : E) : qRevCLM e alloc = alloc.1.qRev e := rfl
    have hpG (g : G) : pGenCLM g alloc = alloc.2.1.pGen g := rfl
    have hqG (g : G) : qGenCLM g alloc = alloc.2.1.qGen g := rfl
    have hpL (l : L) : pLoadCLM l alloc = alloc.2.2.1.pLoad l := rfl
    have hqL (l : L) : qLoadCLM l alloc = alloc.2.2.1.qLoad l := rfl
    constructor
    · intro ⟨ha, hr⟩ k
      have ha' := (isActivePowerBalance_iff _ _ _ _).mp ha
      have hr' := (isReactivePowerBalance_iff _ _ _ _).mp hr
      refine ⟨sub_eq_zero.mpr ?_, sub_eq_zero.mpr ?_, fun i ↦ Fin.elim0 i⟩
      · simpa only [PowerNetwork.nodalActiveFlow_apply, hpF, hpR, hpG, hpL] using ha' k
      · simpa only [PowerNetwork.nodalReactiveFlow_apply, hqF, hqR, hqG, hqL] using hr' k
    · intro h
      refine ⟨(isActivePowerBalance_iff _ _ _ _).mpr fun k ↦ ?_,
        (isReactivePowerBalance_iff _ _ _ _).mpr fun k ↦ ?_⟩
      · simpa only [PowerNetwork.nodalActiveFlow_apply, hpF, hpR, hpG, hpL] using
          sub_eq_zero.mp (h k).1
      · simpa only [PowerNetwork.nodalReactiveFlow_apply, hqF, hqR, hqG, hqL] using
          sub_eq_zero.mp (h k).2.1
  have hpolyBase : TauCeti.IsConvexPolyhedron
      {alloc : MarketAllocation E G L | IsCHJointFeasible net Set.univ PL PGRel alloc} := by
    have hbox : TauCeti.IsConvexPolyhedron {alloc : MarketAllocation E G L |
        IsRelaxedCommitment alloc.2.2.2} :=
      (isConvexPolyhedron_isRelaxedCommitment G).preimage xOf.toContinuousAffineMap
    have hpg : TauCeti.IsConvexPolyhedron {alloc : MarketAllocation E G L |
        (alloc.2.1, alloc.2.2.2) ∈ PGRel} :=
      hPG.preimage (dGOf.prod xOf).toContinuousAffineMap
    have hpl : TauCeti.IsConvexPolyhedron {alloc : MarketAllocation E G L |
        alloc.2.2.1 ∈ PL} :=
      hPL.preimage dLOf.toContinuousAffineMap
    convert ((hpolyBal.inter hbox).inter hpg).inter hpl using 1
    ext alloc
    simp only [isCHJointFeasible_iff, Set.mem_univ, and_true, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  refine ⟨?_, ?_⟩
  · have hq : TauCeti.IsConvexPolyhedron {alloc : MarketAllocation E G L |
        alloc.1 ∈ dcFlowRegion net} :=
      (isConvexPolyhedron_dcFlowRegion net).preimage flowOf.toContinuousAffineMap
    convert hpolyBase.inter hq using 1
    ext alloc
    simp only [isCHJointFeasible_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  · let fstP : (MarketAllocation E G L × JabrLiftedState B E) →L[ℝ] MarketAllocation E G L :=
      ContinuousLinearMap.fst ℝ (MarketAllocation E G L) (JabrLiftedState B E)
    let sndP : (MarketAllocation E G L × JabrLiftedState B E) →L[ℝ] JabrLiftedState B E :=
      ContinuousLinearMap.snd ℝ (MarketAllocation E G L) (JabrLiftedState B E)
    let flowW : JabrLiftedState B E →L[ℝ] BranchFlow E :=
      ContinuousLinearMap.fst ℝ (BranchFlow E) ((B → ℝ) × (E → ℝ) × (E → ℝ))
    let eqMap : (MarketAllocation E G L × JabrLiftedState B E) →L[ℝ] (E × Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun ⟨e, idx⟩ ↦
        let fa := (ContinuousLinearMap.proj e).comp (flowOf.comp fstP)
        let fw := (ContinuousLinearMap.proj e).comp (flowW.comp sndP)
        match idx with
        | 0 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp fa -
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp fw
        | 1 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp fa) -
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp fw)
        | 2 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp fa)) -
            (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
                ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp fw))
        | 3 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp fa)) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
                ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp fw))
    have hpolyEq : TauCeti.IsConvexPolyhedron
        {p : MarketAllocation E G L × JabrLiftedState B E | p.1.1 = p.2.flow} := by
      have hpre : TauCeti.IsConvexPolyhedron
          (eqMap.toContinuousAffineMap ⁻¹' Set.pi Set.univ fun _ : E × Fin 4 ↦ Set.Icc (0 : ℝ) 0) :=
        (TauCeti.isConvexPolyhedron_pi_Icc (fun _ : E × Fin 4 ↦ (0 : ℝ)) fun _ ↦ 0).preimage
          eqMap.toContinuousAffineMap
      convert hpre using 1
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.Icc_self, Set.mem_singleton_iff, Prod.forall, Fin.forall_fin_succ, Fin.isValue,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.pi_apply,
        sub_apply, eqMap]
      constructor
      · intro hp e
        have he := congrFun hp e
        have hp1 : p.1.1.pFwd e = p.2.flow.pFwd e := congrArg Prod.fst he
        have hp2 : p.1.1.pRev e = p.2.flow.pRev e := congrArg (fun z ↦ z.2.1) he
        have hq1 : p.1.1.qFwd e = p.2.flow.qFwd e := congrArg (fun z ↦ z.2.2.1) he
        have hq2 : p.1.1.qRev e = p.2.flow.qRev e := congrArg (fun z ↦ z.2.2.2) he
        exact ⟨sub_eq_zero.mpr hp1, sub_eq_zero.mpr hp2, sub_eq_zero.mpr hq1,
          sub_eq_zero.mpr hq2, fun i ↦ Fin.elim0 i⟩
      · intro h
        refine BranchFlow.ext (fun e ↦ sub_eq_zero.mp (h e).1)
          (fun e ↦ sub_eq_zero.mp (h e).2.1)
          (fun e ↦ sub_eq_zero.mp (h e).2.2.1)
          (fun e ↦ sub_eq_zero.mp (h e).2.2.2.1)
    have hpolyA := hpolyBase.preimage fstP.toContinuousAffineMap
    have hpolyW := (isConvexPolyhedron_cpLiftedRegion net pool).preimage sndP.toContinuousAffineMap
    convert (hpolyA.inter hpolyW).inter hpolyEq using 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, fstP, sndP]
    tauto

/-- Optimal social-welfare supremum `sSup` over all relaxed-commitment allocations (`RelBin(M)`)
for power-flow region `Q`. -/
noncomputable def relaxedOptimalWelfareValue (net : PowerNetwork B E G L)
    (Q : Set (BranchFlow E)) (PL : Set (LoadDispatch L))
    (PG : GenCommitment G → Set (GenDispatch G)) (πL : L → ℝ → ℝ)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) : ℝ :=
  sSup (welfareObjective πL πG '' {alloc | IsRelaxedWelfareFeasible net Q PL PG alloc})

/-- Definitional equality for `relaxedOptimalWelfareValue`. -/
lemma relaxedOptimalWelfareValue_def (net : PowerNetwork B E G L) (Q : Set (BranchFlow E))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) :
    relaxedOptimalWelfareValue net Q PL PG πL πG =
      sSup (welfareObjective πL πG ''
        {alloc | IsRelaxedWelfareFeasible net Q PL PG alloc}) := by rfl

/-- **MIP-to-CH relaxation bound**: whenever binary welfare is feasible and the relaxed CH welfare
problem is bounded above, the MIP optimal welfare is at most the CH relaxed optimal welfare. -/
theorem optimalWelfareValue_le_relaxed {net : PowerNetwork B E G L} {Q : Set (BranchFlow E)}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    (hne : {alloc | IsWelfareFeasible net Q PL PG alloc}.Nonempty)
    (hbdd : BddAbove
      (welfareObjective πL πG '' {alloc | IsRelaxedWelfareFeasible net Q PL PG alloc})) :
    optimalWelfareValue net Q PL PG πL πG ≤
      relaxedOptimalWelfareValue net Q PL PG πL πG := by
  rw [optimalWelfareValue_def, relaxedOptimalWelfareValue_def]
  exact csSup_le_csSup hbdd (hne.image _)
    (Set.image_mono fun _ hfeas ↦ hfeas.isRelaxedWelfareFeasible)

/-- **Jabr-to-CP optimal welfare relaxation bound**: for any pool of valid cuts on
`jabrLiftedRegion net`, Jabr SOC optimal welfare is at most CP optimal welfare (both for binary
commitments and for relaxed commitments). -/
theorem jabr_optimalWelfareValue_le_cp {net : PowerNetwork B E G L}
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    {pool : List (TrackedLinearCut (JabrLiftedState B E))}
    (hvalid : ∀ cut ∈ pool, IsCutValid (jabrLiftedRegion net) cut)
    (hne : {alloc | IsWelfareFeasible net (jabrFlowRegion net) PL PG alloc}.Nonempty)
    (hbdd : BddAbove (welfareObjective πL πG ''
      {alloc | IsWelfareFeasible net (cpFlowRegion net pool) PL PG alloc}))
    (hneRel : {alloc | IsRelaxedWelfareFeasible net (jabrFlowRegion net) PL PG alloc}.Nonempty)
    (hbddRel : BddAbove (welfareObjective πL πG ''
      {alloc | IsRelaxedWelfareFeasible net (cpFlowRegion net pool) PL PG alloc})) :
    optimalWelfareValue net (jabrFlowRegion net) PL PG πL πG ≤
        optimalWelfareValue net (cpFlowRegion net pool) PL PG πL πG ∧
      relaxedOptimalWelfareValue net (jabrFlowRegion net) PL PG πL πG ≤
        relaxedOptimalWelfareValue net (cpFlowRegion net pool) PL PG πL πG := by
  have hsub := (cp_outer_approx_sandwich hvalid).2.2.1
  refine ⟨optimalWelfareValue_mono_flowRegion hsub hne hbdd,
    csSup_le_csSup hbddRel (hneRel.image _) (Set.image_mono fun _ hfeas ↦ ?_)⟩
  rcases (isRelaxedWelfareFeasible_iff _ _ _ _ _).mp hfeas with ⟨h1, h2, h3, h4, h5, h6⟩
  exact (isRelaxedWelfareFeasible_iff _ _ _ _ _).mpr ⟨h1, h2, h3, h4, h5, hsub h6⟩

end OperationalConvexityAndPricingRules

/-! ### 3. Cutting-Plane Pricing Algorithm (Algorithm 1, CPPA) -/

section CuttingPlanePricingAlgorithm

/-- Market pricing rule selecting between Convex Hull (`ch`) and Integer Programming (`ip`)
pricing in the cutting-plane pricing algorithm. -/
inductive PricingRule : Type
  /-- Convex Hull (`ch`) pricing: relaxes binary commitment integrality (`RelBin(M)`) before
  iterating cutting planes and extracting dual nodal prices. -/
  | ch
  /-- Integer Programming (`ip`) pricing: solves the MILP cutting-plane master problem, fixes
  binary commitments to the optimal solution, and re-solves the fixed-commitment LP for dual
  prices. -/
  | ip
  deriving DecidableEq, Repr

/-- Configuration parameters for the cutting-plane pricing algorithm (CPPA):
- `pricingRule`: `PricingRule.ch` or `PricingRule.ip`,
- `timeLimit`: positive time budget $T > 0$,
- `maxStallRounds`: stall tolerance $T_{\mathrm{ftol}} \in \mathbb{N}$,
- `relImproveTol`: relative objective improvement tolerance $\varepsilon_{\mathrm{ftol}} > 0$,
- `maxCutAge`: expiration threshold $T_{\mathrm{age}} \in \mathbb{N}$,
- `parallelTol`: cosine parallelism filter $\varepsilon_{\mathrm{par}} > 0$,
- `slackTol`: cut non-tightness slack threshold $\varepsilon > 0$. -/
structure CppaConfig where
  /-- Pricing rule (`ch` or `ip`). -/
  pricingRule : PricingRule
  /-- Time limit $T > 0$. -/
  timeLimit : ℝ
  /-- Maximum consecutive stall rounds $T_{\mathrm{ftol}}$. -/
  maxStallRounds : ℕ
  /-- Relative objective improvement threshold $\varepsilon_{\mathrm{ftol}} > 0$. -/
  relImproveTol : ℝ
  /-- Cut expiration age threshold $T_{\mathrm{age}}$. -/
  maxCutAge : ℕ
  /-- Cosine parallelism threshold $\varepsilon_{\mathrm{par}} > 0$. -/
  parallelTol : ℝ
  /-- Slack tolerance $\varepsilon > 0$ for pruning expired cuts. -/
  slackTol : ℝ

/-- Iteration state of the cutting-plane pricing algorithm (CPPA). -/
structure CppaLoopState (B E : Type*) where
  /-- Current linear cut pool representing $\mathcal{Q}^{\mathrm{CP}}$. -/
  pool : List (TrackedLinearCut (JabrLiftedState B E))
  /-- Previous master objective value $z_0$ (`none` encodes $z_0 = +\infty$ at initialization). -/
  prevObj : Option ℝ
  /-- Current consecutive stall round counter $r$. -/
  stallCount : ℕ
  /-- Elapsed runtime $t$. -/
  elapsedTime : ℝ
  /-- Iteration index $k$. -/
  iterCount : ℕ

/-- Initial CPPA state: empty cut pool (`Q = Rel(Q^Jabr)`),
$z_0 = +\infty$ (`none`), $r = 0$, $t = 0$, $k = 0$. -/
@[expose] def CppaLoopState.init (B E : Type*) : CppaLoopState B E where
  pool := []
  prevObj := none
  stallCount := 0
  elapsedTime := 0
  iterCount := 0

/-- Definitional equality for `CppaLoopState.init`. -/
lemma CppaLoopState.init_def (B E : Type*) :
    CppaLoopState.init B E = ⟨[], none, 0, 0, 0⟩ := by rfl

@[simp, grind =] lemma CppaLoopState.init_pool (B E : Type*) :
    (CppaLoopState.init B E).pool = [] := rfl

@[simp, grind =] lemma CppaLoopState.init_prevObj (B E : Type*) :
    (CppaLoopState.init B E).prevObj = none := rfl

@[simp, grind =] lemma CppaLoopState.init_stallCount (B E : Type*) :
    (CppaLoopState.init B E).stallCount = 0 := rfl

@[simp, grind =] lemma CppaLoopState.init_elapsedTime (B E : Type*) :
    (CppaLoopState.init B E).elapsedTime = 0 := rfl

@[simp, grind =] lemma CppaLoopState.init_iterCount (B E : Type*) :
    (CppaLoopState.init B E).iterCount = 0 := rfl

/-- Initial state using a warm-start pool of branch-tagged cuts mapped onto surviving branches. -/
@[expose] def CppaLoopState.initWarmStart {B E E' : Type*} (mapEdge : E' → Option E)
    (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) : CppaLoopState B E where
  pool := warmCuts.filterMap fun bc ↦ (mapEdge bc.branch).map (convertCut bc)
  prevObj := none
  stallCount := 0
  elapsedTime := 0
  iterCount := 0

/-- Definitional equality for `CppaLoopState.initWarmStart`. -/
lemma CppaLoopState.initWarmStart_def {B E E' : Type*} (mapEdge : E' → Option E)
    (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) :
    CppaLoopState.initWarmStart mapEdge warmCuts convertCut =
      ⟨warmCuts.filterMap fun bc ↦ (mapEdge bc.branch).map (convertCut bc),
        none, 0, 0, 0⟩ := by rfl

@[simp, grind =] lemma CppaLoopState.initWarmStart_pool {B E E' : Type*} (mapEdge : E' → Option E)
    (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) :
    (CppaLoopState.initWarmStart mapEdge warmCuts convertCut).pool =
      warmCuts.filterMap fun bc ↦ (mapEdge bc.branch).map (convertCut bc) := rfl

@[simp, grind =] lemma CppaLoopState.initWarmStart_prevObj {B E E' : Type*}
    (mapEdge : E' → Option E) (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) :
    (CppaLoopState.initWarmStart mapEdge warmCuts convertCut).prevObj = none := rfl

@[simp, grind =] lemma CppaLoopState.initWarmStart_stallCount {B E E' : Type*}
    (mapEdge : E' → Option E) (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) :
    (CppaLoopState.initWarmStart mapEdge warmCuts convertCut).stallCount = 0 := rfl

@[simp, grind =] lemma CppaLoopState.initWarmStart_elapsedTime {B E E' : Type*}
    (mapEdge : E' → Option E) (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) :
    (CppaLoopState.initWarmStart mapEdge warmCuts convertCut).elapsedTime = 0 := rfl

@[simp, grind =] lemma CppaLoopState.initWarmStart_iterCount {B E E' : Type*}
    (mapEdge : E' → Option E) (warmCuts : List (BranchTaggedCut E' (JabrLiftedState B E)))
    (convertCut : BranchTaggedCut E' (JabrLiftedState B E) → E →
      TrackedLinearCut (JabrLiftedState B E)) :
    (CppaLoopState.initWarmStart mapEdge warmCuts convertCut).iterCount = 0 := rfl

/-- Continuation guard of the CPPA `while` loop (`t < T ∧ r < T_ftol`). -/
@[expose] def CppaLoopState.shouldContinue {B E : Type*} (cfg : CppaConfig)
    (st : CppaLoopState B E) : Prop :=
  st.elapsedTime < cfg.timeLimit ∧ st.stallCount < cfg.maxStallRounds

/-- Definitional equality for `CppaLoopState.shouldContinue`. -/
lemma CppaLoopState.shouldContinue_def {B E : Type*} (cfg : CppaConfig)
    (st : CppaLoopState B E) :
    st.shouldContinue cfg =
      (st.elapsedTime < cfg.timeLimit ∧ st.stallCount < cfg.maxStallRounds) := by rfl

/-- Characterization of `CppaLoopState.shouldContinue`. -/
@[grind =] lemma CppaLoopState.shouldContinue_iff {B E : Type*} (cfg : CppaConfig)
    (st : CppaLoopState B E) :
    st.shouldContinue cfg ↔
      st.elapsedTime < cfg.timeLimit ∧ st.stallCount < cfg.maxStallRounds := Iff.rfl

/-- Negated continuation guard: Algorithm 1 termination condition
`T ≤ t ∨ T_ftol ≤ r`. -/
lemma CppaLoopState.not_shouldContinue_iff {B E : Type*} (cfg : CppaConfig)
    (st : CppaLoopState B E) :
    ¬ st.shouldContinue cfg ↔
      cfg.timeLimit ≤ st.elapsedTime ∨ cfg.maxStallRounds ≤ st.stallCount := by
  rw [shouldContinue_iff cfg st, not_and_or, not_lt, not_lt]

/-- Single iteration of the cutting-plane pricing algorithm (CPPA):
1. Checks the `while` guard `t < T ∧ r < T_ftol`;
2. Queries a master solution `(objVal, wBar, stepTime)` from `solveMaster cfg.pricingRule`;
3. If `wBar ∉ jabrLiftedRegion net`, selects candidate valid cuts `candCuts wBar`, filters out
   cuts $\varepsilon_{\mathrm{par}}$-parallel (in an arbitrary real inner-product space `V` via
   `cutVec`) to kept cuts, ages and prunes expired $\varepsilon$-slack cuts
   (`age ≥ T_age` and `rhs - lhs wBar > ε`), and appends the new non-parallel cuts;
4. Updates the stall counter `r` (`nextStallCount`) and sets `z₀ ← some objVal`, `t ← t + stepTime`,
   and `k ← k + 1`. -/
noncomputable def cppaStep {B E G L V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (net : PowerNetwork B E G L) (cfg : CppaConfig)
    (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
      ℝ × JabrLiftedState B E × ℝ)
    (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
    (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)
    (st : CppaLoopState B E) : CppaLoopState B E :=
  @dite _ (st.shouldContinue cfg) (Classical.propDecidable _)
    (fun _ ↦
      let sol := solveMaster cfg.pricingRule st.pool
      let z := sol.1
      let wBar := sol.2.1
      let dt := sol.2.2
      let agedPool := st.pool.map TrackedLinearCut.stepAge
      let keptPool :=
        if @decide (wBar ∈ jabrLiftedRegion net) (Classical.propDecidable _) then agedPool
        else pruneExpiredCuts cfg.maxCutAge cfg.slackTol wBar agedPool
      let rawNew :=
        if @decide (wBar ∈ jabrLiftedRegion net) (Classical.propDecidable _) then []
        else candCuts wBar
      let newCuts :=
        rawNew.filter fun c ↦
          @decide (∀ c' ∈ keptPool, ¬ IsTooParallel cfg.parallelTol (cutVec c) (cutVec c'))
            (Classical.propDecidable _)
      let nextR := match st.prevObj with
        | none => 0
        | some z0 => nextStallCount cfg.relImproveTol z0 z st.stallCount
      { pool := keptPool ++ newCuts
        prevObj := some z
        stallCount := nextR
        elapsedTime := st.elapsedTime + dt
        iterCount := st.iterCount + 1 })
    (fun _ ↦ st)

/-- Bounded `n`-step execution of the cutting-plane pricing algorithm (`cppaLoop`). -/
noncomputable def cppaLoop {B E G L V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (net : PowerNetwork B E G L) (cfg : CppaConfig)
    (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
      ℝ × JabrLiftedState B E × ℝ)
    (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
    (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)
    (st0 : CppaLoopState B E) : ℕ → CppaLoopState B E
  | 0 => st0
  | n + 1 => cppaStep net cfg solveMaster candCuts cutVec
      (cppaLoop net cfg solveMaster candCuts cutVec st0 n)

section CppaApi
variable {B E G L V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (net : PowerNetwork B E G L) (cfg : CppaConfig)
  (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
    ℝ × JabrLiftedState B E × ℝ)
  (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
  (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)

/-- Definitional equation for `cppaStep`. -/
lemma cppaStep_def (st : CppaLoopState B E) :
    cppaStep net cfg solveMaster candCuts cutVec st =
      @dite _ (st.shouldContinue cfg) (Classical.propDecidable _)
        (fun _ ↦
          let sol := solveMaster cfg.pricingRule st.pool
          let z := sol.1
          let wBar := sol.2.1
          let dt := sol.2.2
          let agedPool := st.pool.map TrackedLinearCut.stepAge
          let keptPool :=
            if @decide (wBar ∈ jabrLiftedRegion net) (Classical.propDecidable _) then agedPool
            else pruneExpiredCuts cfg.maxCutAge cfg.slackTol wBar agedPool
          let rawNew :=
            if @decide (wBar ∈ jabrLiftedRegion net) (Classical.propDecidable _) then []
            else candCuts wBar
          let newCuts :=
            rawNew.filter fun c ↦
              @decide (∀ c' ∈ keptPool, ¬ IsTooParallel cfg.parallelTol (cutVec c) (cutVec c'))
                (Classical.propDecidable _)
          let nextR := match st.prevObj with
            | none => 0
            | some z0 => nextStallCount cfg.relImproveTol z0 z st.stallCount
          { pool := keptPool ++ newCuts
            prevObj := some z
            stallCount := nextR
            elapsedTime := st.elapsedTime + dt
            iterCount := st.iterCount + 1 })
        (fun _ ↦ st) := by rfl

/-- When the continuation guard fails, `cppaStep` leaves `st` unchanged. -/
lemma cppaStep_of_not_shouldContinue {st : CppaLoopState B E} (hnot : ¬ st.shouldContinue cfg) :
    cppaStep net cfg solveMaster candCuts cutVec st = st := by
  rw [cppaStep_def, @dite_eq_right_iff _ _ (Classical.propDecidable _)]
  exact fun hc ↦ absurd hc hnot

/-- Evaluation formula for `cppaStep` when `st.shouldContinue cfg` holds. -/
lemma cppaStep_of_shouldContinue {st : CppaLoopState B E} (hcont : st.shouldContinue cfg) :
    cppaStep net cfg solveMaster candCuts cutVec st =
      let sol := solveMaster cfg.pricingRule st.pool
      let z := sol.1
      let wBar := sol.2.1
      let dt := sol.2.2
      let agedPool := st.pool.map TrackedLinearCut.stepAge
      let keptPool :=
        if @decide (wBar ∈ jabrLiftedRegion net) (Classical.propDecidable _) then agedPool
        else pruneExpiredCuts cfg.maxCutAge cfg.slackTol wBar agedPool
      let rawNew :=
        if @decide (wBar ∈ jabrLiftedRegion net) (Classical.propDecidable _) then []
        else candCuts wBar
      let newCuts :=
        rawNew.filter fun c ↦
          @decide (∀ c' ∈ keptPool, ¬ IsTooParallel cfg.parallelTol (cutVec c) (cutVec c'))
            (Classical.propDecidable _)
      let nextR := match st.prevObj with
        | none => 0
        | some z0 => nextStallCount cfg.relImproveTol z0 z st.stallCount
      { pool := keptPool ++ newCuts
        prevObj := some z
        stallCount := nextR
        elapsedTime := st.elapsedTime + dt
        iterCount := st.iterCount + 1 } := by
  rw [cppaStep_def]
  exact (@dite_eq_left_iff _ _ (Classical.propDecidable _)).mpr fun hc ↦ absurd hcont hc

lemma cppaStep_elapsedTime_of_shouldContinue {st : CppaLoopState B E}
    (hcont : st.shouldContinue cfg) :
    (cppaStep net cfg solveMaster candCuts cutVec st).elapsedTime =
      st.elapsedTime + (solveMaster cfg.pricingRule st.pool).2.2 := by
  rw [cppaStep_of_shouldContinue net cfg solveMaster candCuts cutVec hcont]

lemma cppaStep_iterCount_of_shouldContinue {st : CppaLoopState B E}
    (hcont : st.shouldContinue cfg) :
    (cppaStep net cfg solveMaster candCuts cutVec st).iterCount = st.iterCount + 1 := by
  rw [cppaStep_of_shouldContinue net cfg solveMaster candCuts cutVec hcont]

lemma cppaStep_prevObj_of_shouldContinue {st : CppaLoopState B E}
    (hcont : st.shouldContinue cfg) :
    (cppaStep net cfg solveMaster candCuts cutVec st).prevObj =
      some (solveMaster cfg.pricingRule st.pool).1 := by
  rw [cppaStep_of_shouldContinue net cfg solveMaster candCuts cutVec hcont]

lemma cppaStep_stallCount_of_shouldContinue {st : CppaLoopState B E}
    (hcont : st.shouldContinue cfg) :
    (cppaStep net cfg solveMaster candCuts cutVec st).stallCount =
      match st.prevObj with
      | none => 0
      | some z0 =>
          nextStallCount cfg.relImproveTol z0
            (solveMaster cfg.pricingRule st.pool).1 st.stallCount := by
  rw [cppaStep_of_shouldContinue net cfg solveMaster candCuts cutVec hcont]

lemma cppaStep_pool_of_shouldContinue_mem {st : CppaLoopState B E}
    (hcont : st.shouldContinue cfg)
    (hw : (solveMaster cfg.pricingRule st.pool).2.1 ∈ jabrLiftedRegion net) :
    (cppaStep net cfg solveMaster candCuts cutVec st).pool =
      st.pool.map TrackedLinearCut.stepAge := by
  classical
  rw [cppaStep_of_shouldContinue net cfg solveMaster candCuts cutVec hcont]
  simp only [decide_eq_true_eq, hw, ↓reduceIte, List.filter_nil, List.append_nil]

lemma cppaStep_pool_of_shouldContinue_notMem {st : CppaLoopState B E}
    (hcont : st.shouldContinue cfg)
    (hw : (solveMaster cfg.pricingRule st.pool).2.1 ∉ jabrLiftedRegion net) :
    (cppaStep net cfg solveMaster candCuts cutVec st).pool =
      let keptPool := pruneExpiredCuts cfg.maxCutAge cfg.slackTol
        (solveMaster cfg.pricingRule st.pool).2.1 (st.pool.map TrackedLinearCut.stepAge)
      keptPool ++ (candCuts (solveMaster cfg.pricingRule st.pool).2.1).filter fun c ↦
        @decide (∀ c' ∈ keptPool, ¬ IsTooParallel cfg.parallelTol (cutVec c) (cutVec c'))
          (Classical.propDecidable _) := by
  classical
  rw [cppaStep_of_shouldContinue net cfg solveMaster candCuts cutVec hcont]
  simp only [decide_eq_true_eq, hw, ↓reduceIte]
  congr!

@[simp, grind =] lemma cppaLoop_zero (st0 : CppaLoopState B E) :
    cppaLoop net cfg solveMaster candCuts cutVec st0 0 = st0 := by rfl

@[simp, grind =] lemma cppaLoop_succ (st0 : CppaLoopState B E) (n : ℕ) :
    cppaLoop net cfg solveMaster candCuts cutVec st0 (n + 1) =
      cppaStep net cfg solveMaster candCuts cutVec
        (cppaLoop net cfg solveMaster candCuts cutVec st0 n) := by rfl

end CppaApi

/-- **Outer-approximation invariant of `cppaStep`**: if every cut in `st.pool` and every candidate
cut produced by `candCuts` is valid on `jabrLiftedRegion net`, then every cut in
`(cppaStep ...).pool` remains valid on `jabrLiftedRegion net`. -/
theorem cppaStep_preserves_valid {B E G L V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (net : PowerNetwork B E G L) (cfg : CppaConfig)
    (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
      ℝ × JabrLiftedState B E × ℝ)
    (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
    (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)
    {st : CppaLoopState B E}
    (hpool : ∀ cut ∈ st.pool, IsCutValid (jabrLiftedRegion net) cut)
    (hcand : ∀ wBar cut, cut ∈ candCuts wBar → IsCutValid (jabrLiftedRegion net) cut) :
    ∀ cut ∈ (cppaStep net cfg solveMaster candCuts cutVec st).pool,
      IsCutValid (jabrLiftedRegion net) cut := by
  classical
  dsimp [cppaStep]
  split_ifs with hguard hw
  · intro cut hmem
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with hkept | ⟨hraw, _⟩
    · rcases List.mem_map.mp hkept with ⟨c0, hc0, rfl⟩
      exact (isCutValid_def _ _).mpr
        ((TrackedLinearCut.halfspace_stepAge c0).symm ▸ (isCutValid_def _ _).mp (hpool c0 hc0))
    · simp at hraw
  · intro cut hmem
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with hkept | ⟨hraw, _⟩
    · have hmem_aged := (mem_pruneExpiredCuts_iff.mp hkept).1
      rcases List.mem_map.mp hmem_aged with ⟨c0, hc0, rfl⟩
      exact (isCutValid_def _ _).mpr
        ((TrackedLinearCut.halfspace_stepAge c0).symm ▸ (isCutValid_def _ _).mp (hpool c0 hc0))
    · exact hcand _ cut hraw
  · exact hpool

/-- **Multi-step outer-approximation & welfare-sandwich invariant of `cppaLoop`**: after any
number `n` of iterations starting from a valid pool `st0.pool`, every cut in `(cppaLoop ... n).pool`
is valid on `jabrLiftedRegion net`, so `jabrFlowRegion net ⊆ cpFlowRegion net pool`. -/
theorem cppaLoop_preserves_valid {B E G L V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (net : PowerNetwork B E G L) (cfg : CppaConfig)
    (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
      ℝ × JabrLiftedState B E × ℝ)
    (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
    (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)
    {st0 : CppaLoopState B E}
    (h0 : ∀ cut ∈ st0.pool, IsCutValid (jabrLiftedRegion net) cut)
    (hcand : ∀ wBar cut, cut ∈ candCuts wBar → IsCutValid (jabrLiftedRegion net) cut) (n : ℕ) :
    (∀ cut ∈ (cppaLoop net cfg solveMaster candCuts cutVec st0 n).pool,
      IsCutValid (jabrLiftedRegion net) cut) ∧
      jabrFlowRegion net ⊆
        cpFlowRegion net (cppaLoop net cfg solveMaster candCuts cutVec st0 n).pool := by
  have hvalid : ∀ cut ∈ (cppaLoop net cfg solveMaster candCuts cutVec st0 n).pool,
      IsCutValid (jabrLiftedRegion net) cut := by
    induction n with
    | zero => exact h0
    | succ k ih => exact cppaStep_preserves_valid net cfg solveMaster candCuts cutVec ih hcand
  exact ⟨hvalid, (cp_outer_approx_sandwich hvalid).2.2.1⟩

/-- **Exact Jabr optimality recovery upon zero violation**: if a CP master optimal allocation
`(wBar.flow, dG, dL, x)` lies in `jabrLiftedRegion net` (zero Jabr/current-limit violation), then
it is feasible and optimal for the exact Jabr SOC market clearing problem. -/
theorem cppa_zero_violation_optimal_jabr {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] {net : PowerNetwork B E G L}
    {pool : List (TrackedLinearCut (JabrLiftedState B E))}
    (hvalid : ∀ cut ∈ pool, IsCutValid (jabrLiftedRegion net) cut)
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ}
    {wBar : JabrLiftedState B E} {dG : GenDispatch G} {dL : LoadDispatch L} {x : GenCommitment G}
    (hwJabr : wBar ∈ jabrLiftedRegion net)
    (hopt : IsWelfareFeasible net (cpFlowRegion net pool) PL PG (wBar.flow, dG, dL, x) ∧
      ∀ alloc, IsWelfareFeasible net (cpFlowRegion net pool) PL PG alloc →
        welfareObjective πL πG alloc ≤ welfareObjective πL πG (wBar.flow, dG, dL, x)) :
    IsWelfareFeasible net (jabrFlowRegion net) PL PG (wBar.flow, dG, dL, x) ∧
      ∀ alloc, IsWelfareFeasible net (jabrFlowRegion net) PL PG alloc →
        welfareObjective πL πG alloc ≤ welfareObjective πL πG (wBar.flow, dG, dL, x) := by
  have hsub := (cp_outer_approx_sandwich hvalid).2.2.1
  have hopt1 := (isWelfareFeasible_iff _ _ _ _ _).mp hopt.1
  have hfeasJ : IsWelfareFeasible net (jabrFlowRegion net) PL PG (wBar.flow, dG, dL, x) :=
    (isWelfareFeasible_iff _ _ _ _ _).mpr ⟨hopt1.1, hopt1.2.1, hopt1.2.2.1, hopt1.2.2.2.1,
      hopt1.2.2.2.2.1, (mem_jabrFlowRegion_iff _ _).mpr
        ⟨wBar.vSq, wBar.cLift, wBar.sLift, (mem_jabrLiftedRegion_iff _ _).mp hwJabr⟩⟩
  refine ⟨hfeasJ, fun alloc ha ↦ hopt.2 alloc ?_⟩
  have ha' := (isWelfareFeasible_iff _ _ _ _ _).mp ha
  exact (isWelfareFeasible_iff _ _ _ _ _).mpr
    ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.1, hsub ha'.2.2.2.2.2⟩

/-- **Finite-step termination of `cppaLoop`** whenever each guarded iteration adds strictly
positive runtime `dt ≥ dtMin > 0`. -/
theorem cppaLoop_terminates_in_bounded_steps {B E G L V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (net : PowerNetwork B E G L) (cfg : CppaConfig)
    (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
      ℝ × JabrLiftedState B E × ℝ)
    (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
    (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)
    {dtMin : ℝ} (hdtMin : 0 < dtMin)
    (hstepDt : ∀ pool, dtMin ≤ (solveMaster cfg.pricingRule pool).2.2)
    (st0 : CppaLoopState B E) :
    ∃ N : ℕ, ¬ (cppaLoop net cfg solveMaster candCuts cutVec st0 N).shouldContinue cfg := by
  have htime : ∀ n : ℕ,
      (cppaLoop net cfg solveMaster candCuts cutVec st0 n).shouldContinue cfg →
        st0.elapsedTime + (n : ℝ) * dtMin ≤
          (cppaLoop net cfg solveMaster candCuts cutVec st0 n).elapsedTime := by
    intro n
    induction n with
    | zero => intro _; simp [cppaLoop]
    | succ k ih =>
      intro hcont
      have hguard :
          (cppaLoop net cfg solveMaster candCuts cutVec st0 k).shouldContinue cfg := by
        by_contra hnot
        have heq : cppaLoop net cfg solveMaster candCuts cutVec st0 (k + 1) =
            cppaLoop net cfg solveMaster candCuts cutVec st0 k :=
          cppaStep_of_not_shouldContinue net cfg solveMaster candCuts cutVec hnot
        rw [heq] at hcont
        exact hnot hcont
      have hk := ih hguard
      have hev : (cppaLoop net cfg solveMaster candCuts cutVec st0 (k + 1)).elapsedTime =
          (cppaLoop net cfg solveMaster candCuts cutVec st0 k).elapsedTime +
            (solveMaster cfg.pricingRule
              (cppaLoop net cfg solveMaster candCuts cutVec st0 k).pool).2.2 :=
        cppaStep_elapsedTime_of_shouldContinue net cfg solveMaster candCuts cutVec hguard
      rw [hev]
      have hdt := hstepDt (cppaLoop net cfg solveMaster candCuts cutVec st0 k).pool
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((cfg.timeLimit - st0.elapsedTime) / dtMin)
  refine ⟨N, fun hcont ↦ ?_⟩
  have hlb := htime N hcont
  have hlt := hcont.1
  have hN' : cfg.timeLimit - st0.elapsedTime < (N : ℝ) * dtMin := (div_lt_iff₀ hdtMin).mp hN
  linarith

/-- Master-problem feasible allocation set selected by `rule : PricingRule` over
`cpFlowRegion net pool`: `RelBin(M)` (`IsRelaxedWelfareFeasible`) under `PricingRule.ch`, and
binary-commitment feasibility (`IsWelfareFeasible`) under `PricingRule.ip`
(Algorithm 1, lines 355–357). -/
@[expose] def cppaMasterFeasible {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (rule : PricingRule) (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E)))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G)) :
    Set (MarketAllocation E G L) :=
  match rule with
  | .ch => {alloc | IsRelaxedWelfareFeasible net (cpFlowRegion net pool) PL PG alloc}
  | .ip => {alloc | IsWelfareFeasible net (cpFlowRegion net pool) PL PG alloc}

lemma cppaMasterFeasible_ch {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (pool : List (TrackedLinearCut (JabrLiftedState B E)))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G)) :
    cppaMasterFeasible .ch net pool PL PG =
      {alloc | IsRelaxedWelfareFeasible net (cpFlowRegion net pool) PL PG alloc} := rfl

lemma cppaMasterFeasible_ip {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (pool : List (TrackedLinearCut (JabrLiftedState B E)))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G)) :
    cppaMasterFeasible .ip net pool PL PG =
      {alloc | IsWelfareFeasible net (cpFlowRegion net pool) PL PG alloc} := rfl

/-- Post-loop convex pricing feasible set of Algorithm 1 (lines 370–372) after obtaining an
optimal master allocation `allocStar`: `RelBin(M)` (`IsRelaxedWelfareFeasible`) for
`PricingRule.ch`, and the fixed-commitment problem `IsFixedCommitmentFeasible` at
`allocStar.2.2.2` for `PricingRule.ip`. -/
@[expose] def cppaPostLoopPricingFeasible {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (rule : PricingRule) (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E)))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (allocStar : MarketAllocation E G L) : Set (MarketAllocation E G L) :=
  match rule with
  | .ch => {alloc | IsRelaxedWelfareFeasible net (cpFlowRegion net pool) PL PG alloc}
  | .ip => {alloc | IsFixedCommitmentFeasible net (cpFlowRegion net pool) PL PG
      allocStar.2.2.2 alloc}

lemma cppaPostLoopPricingFeasible_ch {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E)))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (allocStar : MarketAllocation E G L) :
    cppaPostLoopPricingFeasible .ch net pool PL PG allocStar =
      {alloc | IsRelaxedWelfareFeasible net (cpFlowRegion net pool) PL PG alloc} := rfl

lemma cppaPostLoopPricingFeasible_ip {B E G L : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (net : PowerNetwork B E G L)
    (pool : List (TrackedLinearCut (JabrLiftedState B E)))
    (PL : Set (LoadDispatch L)) (PG : GenCommitment G → Set (GenDispatch G))
    (allocStar : MarketAllocation E G L) :
    cppaPostLoopPricingFeasible .ip net pool PL PG allocStar =
      {alloc | IsFixedCommitmentFeasible net (cpFlowRegion net pool) PL PG
        allocStar.2.2.2 alloc} := rfl

/-- **Algorithm 1 post-loop pricing validity and optimality preservation**: starting from a valid
cut pool `st0.pool` and valid candidate cuts `candCuts`, any `n`-step CPPA state `stN` preserves
cut validity and the Jabr outer-approximation `jabrFlowRegion net ⊆ cpFlowRegion net stN.pool`,
and any allocation `allocStar` optimal over `cppaMasterFeasible cfg.pricingRule net stN.pool PL PG`
remains feasible and optimal for the post-loop pricing problem `cppaPostLoopPricingFeasible`
(`RelBin(M)` for `ch`, fixed-commitment LP/convex problem at `allocStar.2.2.2` for `ip`). -/
theorem cppaPostLoopPricing_optimal_of_loop {B E G L V : Type*} [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (net : PowerNetwork B E G L) (cfg : CppaConfig)
    (solveMaster : PricingRule → List (TrackedLinearCut (JabrLiftedState B E)) →
      ℝ × JabrLiftedState B E × ℝ)
    (candCuts : JabrLiftedState B E → List (TrackedLinearCut (JabrLiftedState B E)))
    (cutVec : TrackedLinearCut (JabrLiftedState B E) → V)
    {st0 : CppaLoopState B E}
    (h0 : ∀ cut ∈ st0.pool, IsCutValid (jabrLiftedRegion net) cut)
    (hcand : ∀ wBar cut, cut ∈ candCuts wBar → IsCutValid (jabrLiftedRegion net) cut) (n : ℕ)
    {PL : Set (LoadDispatch L)} {PG : GenCommitment G → Set (GenDispatch G)}
    {πL : L → ℝ → ℝ} {πG : G → ℝ × ℝ × ℝ × ℝ → ℝ} {allocStar : MarketAllocation E G L}
    (hfeas : allocStar ∈
      cppaMasterFeasible cfg.pricingRule net
        (cppaLoop net cfg solveMaster candCuts cutVec st0 n).pool PL PG)
    (hopt : ∀ alloc ∈
      cppaMasterFeasible cfg.pricingRule net
        (cppaLoop net cfg solveMaster candCuts cutVec st0 n).pool PL PG,
      welfareObjective πL πG alloc ≤ welfareObjective πL πG allocStar) :
    let stN := cppaLoop net cfg solveMaster candCuts cutVec st0 n
    (∀ cut ∈ stN.pool, IsCutValid (jabrLiftedRegion net) cut) ∧
      jabrFlowRegion net ⊆ cpFlowRegion net stN.pool ∧
      allocStar ∈ cppaPostLoopPricingFeasible cfg.pricingRule net stN.pool PL PG allocStar ∧
      ∀ alloc ∈ cppaPostLoopPricingFeasible cfg.pricingRule net stN.pool PL PG allocStar,
        welfareObjective πL πG alloc ≤ welfareObjective πL πG allocStar := by
  have hinv := cppaLoop_preserves_valid net cfg solveMaster candCuts cutVec h0 hcand n
  refine ⟨hinv.1, hinv.2, ?_⟩
  cases hrule : cfg.pricingRule with
  | ch =>
    rw [hrule] at hfeas hopt
    exact ⟨hfeas, hopt⟩
  | ip =>
    rw [hrule] at hfeas hopt
    exact isOptimal_fixedCommitment_of_binaryOptimal hfeas hopt

end CuttingPlanePricingAlgorithm

end Papers.arxiv_2504_09008
