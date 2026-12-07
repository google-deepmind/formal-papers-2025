module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canchen Jiang, Ariel Liebman, Bo Jie, Hao
   Wang, "Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of
   Electric Vehicles Under Uncertainties", arXiv:2502.09290, https://arxiv.org/abs/2502.09290,
   DOI: https://doi.org/10.1016/j.renene.2025.122668. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2502_09290.CommunityModel
public import Papers.arxiv_2502_09290.DistFlowNetwork

/-!
# V2X Value-Stacking Model (Section 4.1)

Lean 4 formalization of Section 4.1 ("Value-Stacking Model", lines 379–439) of Canchen Jiang,
Ariel Liebman, Bo Jie, and Hao Wang, *Dynamic Rolling Horizon Optimization for Network-Constrained
V2X Value Stacking of Electric Vehicles Under Uncertainties*
(`main.tex`, `arXiv:2502.09290v2`).

## Main declarations

- **Parameters, variables, topology, and vector space structure**:
  `Papers.arxiv_2502_09290.StackingParams`, `Papers.arxiv_2502_09290.IsPhysicalStackingParams`,
  `Papers.arxiv_2502_09290.StackingVars`, `Papers.arxiv_2502_09290.StackingVarsCoords`,
  `Papers.arxiv_2502_09290.stackingVarsEquiv`,
  `Papers.arxiv_2502_09290.stackingVarsHomeomorph`,
  `Papers.arxiv_2502_09290.stackingVarsLinearEquiv`, and coordinate continuity/linearity lemmas.
- **Value streams, market clearing, and Big-$M$ equivalence**:
  `Papers.arxiv_2502_09290.v2gRevenueAt`, `Papers.arxiv_2502_09290.etNetCostAt`,
  `Papers.arxiv_2502_09290.etMarketBalance`,
  `Papers.arxiv_2502_09290.etNetCostAt_eq_zero_of_balance`,
  `Papers.arxiv_2502_09290.IsConditionalV2XBalance`, `Papers.arxiv_2502_09290.IsBigMV2XBalance`,
  `Papers.arxiv_2502_09290.isBigMV2XBalance_implies_isConditionalV2XBalance`,
  `Papers.arxiv_2502_09290.export_mul_import_eq_zero_of_isConditional`,
  `Papers.arxiv_2502_09290.et_buy_mul_sell_eq_zero`,
  `Papers.arxiv_2502_09290.exists_bigM_of_isConditional`.
- **V2B priority coupling**:
  `Papers.arxiv_2502_09290.v2bPriorityTarget`, `Papers.arxiv_2502_09290.IsV2BPriorityCoupled`,
  `Papers.arxiv_2502_09290.IsV2BPriorityCoupled.pV2B_bounds`,
  `Papers.arxiv_2502_09290.IsV2BPriorityCoupled.pV2B_eq_zero_of_nonpos`,
  `Papers.arxiv_2502_09290.IsV2BPriorityCoupled.pV2B_eq_of_deficit`,
  `Papers.arxiv_2502_09290.IsV2BPriorityCoupled.pV2B_eq_of_surplus`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09290v2`); see `README.md#formalization-notes` for details
on the Section 4.1 formalization notes:
- Value stream of V2B (Section 4.1.1, lines 384–390, `eq9`):
  `Papers.arxiv_2502_09290.v2bPriorityTarget`, `Papers.arxiv_2502_09290.IsV2BPriorityCoupled`,
  and the deficit/surplus identities
  `Papers.arxiv_2502_09290.IsV2BPriorityCoupled.pV2B_eq_of_deficit`
  and `Papers.arxiv_2502_09290.IsV2BPriorityCoupled.pV2B_eq_of_surplus`.
- Value stream of V2G (Section 4.1.2, lines 391–401, `eq10`, $\mathbf{R}_{\text{V2G}}^t$):
  `Papers.arxiv_2502_09290.v2gRevenueAt`.
- Local energy trading market (Section 4.1.3, lines 404–414, `eq5_2`, `eq14`, `eq24`):
  `Papers.arxiv_2502_09290.etNetCostAt`, `Papers.arxiv_2502_09290.etMarketBalance`,
  `Papers.arxiv_2502_09290.etNetCostAt_eq_zero_of_balance`,
  `Papers.arxiv_2502_09290.et_buy_mul_sell_eq_zero`.
- Multiple V2X value streams and Big-$M$ linearization (Section 4.1.4, lines 416–438, `eq25`,
  `eq26`): `Papers.arxiv_2502_09290.IsConditionalV2XBalance`,
  `Papers.arxiv_2502_09290.IsBigMV2XBalance`,
  `Papers.arxiv_2502_09290.isBigMV2XBalance_implies_isConditionalV2XBalance`,
  `Papers.arxiv_2502_09290.exists_bigM_of_isConditional`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ### Parameters, physical admissibility, variables, topology, and linear structure -/

section ParamsAndVars

/-- Combined exogenous parameters for the multi-community V2X value-stacking MIQP over `I`
communities/branches, `N` EVs, and `H` time slots. -/
@[ext]
structure StackingParams (I N H : ℕ) where
  /-- Residential community, EVPL, building HVAC, and retail tariff parameters. -/
  comm : CommunityParams I N H
  /-- Linearized radial distribution feeder parameters. -/
  feeder : FeederParams I H
  /-- Maximum allowed V2B power `\overline{P}_{\mathrm{V2B}}^i` for community `i`. -/
  maxV2B : Fin I → ℝ
  /-- Maximum allowed V2G export power `\overline{P}_{\mathrm{V2G}}^i` for community `i`. -/
  maxV2G : Fin I → ℝ
  /-- Maximum allowed local-market energy selling power `\overline{P}_{\mathrm{ETs}}^i`. -/
  maxETs : Fin I → ℝ
  /-- Maximum allowed local-market energy buying power `\overline{P}_{\mathrm{ETb}}^i`. -/
  maxETb : Fin I → ℝ
  /-- Wholesale V2G selling price `\pi_{\mathrm{V2G}}^t` at slot `t`. -/
  v2gPrice : Fin H → ℝ
  /-- Local-market energy trading price `\pi_{\mathrm{ET}}^t` at slot `t`. -/
  etPrice : Fin H → ℝ
  /-- Big-$M$ constant `M` used in the mixed-integer reformulation `eq26`. -/
  bigM : ℝ

/-- Physical admissibility conditions on `StackingParams I N H`: physical community and feeder
parameters, nonnegative V2B/V2G/ET capacity bounds, and strictly positive Big-$M$ constant. -/
def IsPhysicalStackingParams {I N H : ℕ} (S : StackingParams I N H) : Prop :=
  IsPhysicalCommunityParams S.comm ∧ IsPhysicalFeederParams S.feeder ∧
  (∀ i : Fin I, 0 ≤ S.maxV2B i ∧ 0 ≤ S.maxV2G i ∧ 0 ≤ S.maxETs i ∧ 0 ≤ S.maxETb i) ∧
  0 < S.bigM

lemma isPhysicalStackingParams_def {I N H : ℕ} (S : StackingParams I N H) :
    IsPhysicalStackingParams S =
      (IsPhysicalCommunityParams S.comm ∧ IsPhysicalFeederParams S.feeder ∧
      (∀ i : Fin I, 0 ≤ S.maxV2B i ∧ 0 ≤ S.maxV2G i ∧ 0 ≤ S.maxETs i ∧ 0 ≤ S.maxETb i) ∧
      0 < S.bigM) := rfl

@[simp, grind =]
lemma isPhysicalStackingParams_iff {I N H : ℕ} (S : StackingParams I N H) :
    IsPhysicalStackingParams S ↔
      IsPhysicalCommunityParams S.comm ∧ IsPhysicalFeederParams S.feeder ∧
      (∀ i : Fin I, 0 ≤ S.maxV2B i ∧ 0 ≤ S.maxV2G i ∧ 0 ≤ S.maxETs i ∧ 0 ≤ S.maxETb i) ∧
      0 < S.bigM := Iff.rfl

section PhysicalProjections
variable {I N H : ℕ} {S : StackingParams I N H}

lemma IsPhysicalStackingParams.comm_physical (hS : IsPhysicalStackingParams S) :
    IsPhysicalCommunityParams S.comm := hS.1
lemma IsPhysicalStackingParams.feeder_physical (hS : IsPhysicalStackingParams S) :
    IsPhysicalFeederParams S.feeder := hS.2.1
lemma IsPhysicalStackingParams.maxV2B_nonneg (hS : IsPhysicalStackingParams S) (i : Fin I) :
    0 ≤ S.maxV2B i := (hS.2.2.1 i).1
lemma IsPhysicalStackingParams.maxV2G_nonneg (hS : IsPhysicalStackingParams S) (i : Fin I) :
    0 ≤ S.maxV2G i := (hS.2.2.1 i).2.1
lemma IsPhysicalStackingParams.maxETs_nonneg (hS : IsPhysicalStackingParams S) (i : Fin I) :
    0 ≤ S.maxETs i := (hS.2.2.1 i).2.2.1
lemma IsPhysicalStackingParams.maxETb_nonneg (hS : IsPhysicalStackingParams S) (i : Fin I) :
    0 ≤ S.maxETb i := (hS.2.2.1 i).2.2.2
lemma IsPhysicalStackingParams.bigM_pos (hS : IsPhysicalStackingParams S) :
    0 < S.bigM := hS.2.2.2

end PhysicalProjections

/-- Full decision variable vector for the V2X value-stacking optimization problem `S1`. -/
@[ext]
structure StackingVars (I N H : ℕ) where
  /-- Residential community, EV, and building HVAC decision variables. -/
  comm : CommunityVars I N H
  /-- Distribution network branch flows and bus voltages. -/
  feeder : FeederVars I H
  /-- V2B power `p_{\mathrm{V2B}}^{i,t}` from EVPL `i` to building `i` at slot `t`. -/
  pV2B : Fin I → Fin H → ℝ
  /-- V2G power `p_{\mathrm{V2G}}^{i,t}` exported from community `i` to the main grid. -/
  pV2G : Fin I → Fin H → ℝ
  /-- Power `p_{\mathrm{ETs}}^{i,t}` sold by community `i` to the local energy market. -/
  pETs : Fin I → Fin H → ℝ
  /-- Power `p_{\mathrm{ETb}}^{i,t}` bought by community `i` from the local energy market. -/
  pETb : Fin I → Fin H → ℝ
  /-- Big-$M$ binary indicator `y^{i,t} ∈ {0, 1}` separating net export from net import. -/
  yBin : Fin I → Fin H → ℝ

/-- Nested finite-dimensional real product space underlying `StackingVars I N H`. -/
abbrev StackingVarsCoords (I N H : ℕ) :=
  ((Fin N → Fin H → ℝ) × (Fin N → Fin H → ℝ) × (Fin N → Fin H → ℝ) × (Fin N → Fin H → ℝ)) ×
  ((Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ) ×
    (Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ)) ×
  ((Fin (I + 1) → Fin H → ℝ) × (Fin (I + 1) → Fin H → ℝ) × (Fin (I + 1) → Fin H → ℝ)) ×
  ((Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ) ×
    (Fin I → Fin H → ℝ) × (Fin I → Fin H → ℝ))

/-- Explicit coordinate bijection between `StackingVars I N H` and `StackingVarsCoords I N H`. -/
def stackingVarsEquiv (I N H : ℕ) : StackingVars I N H ≃ StackingVarsCoords I N H where
  toFun X :=
    ((X.comm.pEVc, X.comm.pEVd, X.comm.bEV, X.comm.xBin),
     (X.comm.pEVEx, X.comm.pAC, X.comm.tInB, X.comm.pRenew, X.comm.pGrid, X.comm.pRcEx),
     (X.feeder.pFlow, X.feeder.qFlow, X.feeder.voltage),
     (X.pV2B, X.pV2G, X.pETs, X.pETb, X.yBin))
  invFun c :=
    { comm :=
        { pEVc := c.1.1, pEVd := c.1.2.1, bEV := c.1.2.2.1, xBin := c.1.2.2.2,
          pEVEx := c.2.1.1, pAC := c.2.1.2.1, tInB := c.2.1.2.2.1, pRenew := c.2.1.2.2.2.1,
          pGrid := c.2.1.2.2.2.2.1, pRcEx := c.2.1.2.2.2.2.2 }
      feeder := { pFlow := c.2.2.1.1, qFlow := c.2.2.1.2.1, voltage := c.2.2.1.2.2 }
      pV2B := c.2.2.2.1, pV2G := c.2.2.2.2.1, pETs := c.2.2.2.2.2.1,
      pETb := c.2.2.2.2.2.2.1, yBin := c.2.2.2.2.2.2.2 }
  left_inv X := by
    cases X with | mk comm feeder _ _ _ _ _ => cases comm; cases feeder; rfl
  right_inv _ := rfl

lemma stackingVarsEquiv_def (I N H : ℕ) (X : StackingVars I N H) :
    stackingVarsEquiv I N H X =
      ((X.comm.pEVc, X.comm.pEVd, X.comm.bEV, X.comm.xBin),
       (X.comm.pEVEx, X.comm.pAC, X.comm.tInB, X.comm.pRenew, X.comm.pGrid, X.comm.pRcEx),
       (X.feeder.pFlow, X.feeder.qFlow, X.feeder.voltage),
       (X.pV2B, X.pV2G, X.pETs, X.pETb, X.yBin)) := rfl

@[simp, grind =]
lemma stackingVarsEquiv_apply (I N H : ℕ) (X : StackingVars I N H) :
    stackingVarsEquiv I N H X =
      ((X.comm.pEVc, X.comm.pEVd, X.comm.bEV, X.comm.xBin),
       (X.comm.pEVEx, X.comm.pAC, X.comm.tInB, X.comm.pRenew, X.comm.pGrid, X.comm.pRcEx),
       (X.feeder.pFlow, X.feeder.qFlow, X.feeder.voltage),
       (X.pV2B, X.pV2G, X.pETs, X.pETb, X.yBin)) := rfl

/-- Product topology on `StackingVars I N H` induced by `stackingVarsEquiv I N H`. -/
instance instTopologicalSpaceStackingVars (I N H : ℕ) :
    TopologicalSpace (StackingVars I N H) :=
  TopologicalSpace.induced (stackingVarsEquiv I N H) inferInstance

/-- Homeomorphism between `StackingVars I N H` and `StackingVarsCoords I N H`. -/
def stackingVarsHomeomorph (I N H : ℕ) :
    StackingVars I N H ≃ₜ StackingVarsCoords I N H where
  toEquiv := stackingVarsEquiv I N H
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    have hid : (⇑(stackingVarsEquiv I N H) ∘ (stackingVarsEquiv I N H).invFun) = id :=
      funext (stackingVarsEquiv I N H).right_inv
    rw [hid]
    exact continuous_id

lemma stackingVarsHomeomorph_def (I N H : ℕ) (X : StackingVars I N H) :
    stackingVarsHomeomorph I N H X =
      ((X.comm.pEVc, X.comm.pEVd, X.comm.bEV, X.comm.xBin),
       (X.comm.pEVEx, X.comm.pAC, X.comm.tInB, X.comm.pRenew, X.comm.pGrid, X.comm.pRcEx),
       (X.feeder.pFlow, X.feeder.qFlow, X.feeder.voltage),
       (X.pV2B, X.pV2G, X.pETs, X.pETb, X.yBin)) := rfl

@[simp, grind =]
lemma stackingVarsHomeomorph_apply (I N H : ℕ) (X : StackingVars I N H) :
    stackingVarsHomeomorph I N H X =
      ((X.comm.pEVc, X.comm.pEVd, X.comm.bEV, X.comm.xBin),
       (X.comm.pEVEx, X.comm.pAC, X.comm.tInB, X.comm.pRenew, X.comm.pGrid, X.comm.pRcEx),
       (X.feeder.pFlow, X.feeder.qFlow, X.feeder.voltage),
       (X.pV2B, X.pV2G, X.pETs, X.pETb, X.yBin)) := rfl

/-- `StackingVars I N H` is Hausdorff (`T2Space`) via `stackingVarsHomeomorph`. -/
instance instT2SpaceStackingVars (I N H : ℕ) : T2Space (StackingVars I N H) :=
  (stackingVarsHomeomorph I N H).isEmbedding.t2Space

section CoordinateContinuity
variable {I N H : ℕ}

@[continuity, fun_prop] lemma continuous_pEVc :
    Continuous fun X : StackingVars I N H ↦ X.comm.pEVc :=
  continuous_fst.comp (continuous_fst.comp (stackingVarsHomeomorph I N H).continuous)
@[continuity, fun_prop] lemma continuous_pEVd :
    Continuous fun X : StackingVars I N H ↦ X.comm.pEVd :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
    (stackingVarsHomeomorph I N H).continuous))
@[continuity, fun_prop] lemma continuous_bEV :
    Continuous fun X : StackingVars I N H ↦ X.comm.bEV :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
    (stackingVarsHomeomorph I N H).continuous)))
@[continuity, fun_prop] lemma continuous_xBin :
    Continuous fun X : StackingVars I N H ↦ X.comm.xBin :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
    (stackingVarsHomeomorph I N H).continuous)))
@[continuity, fun_prop] lemma continuous_pEVEx :
    Continuous fun X : StackingVars I N H ↦ X.comm.pEVEx :=
  continuous_fst.comp (continuous_fst.comp (continuous_snd.comp
    (stackingVarsHomeomorph I N H).continuous))
@[continuity, fun_prop] lemma continuous_pAC :
    Continuous fun X : StackingVars I N H ↦ X.comm.pAC :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp
    (stackingVarsHomeomorph I N H).continuous)))
@[continuity, fun_prop] lemma continuous_tInB :
    Continuous fun X : StackingVars I N H ↦ X.comm.tInB :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
    (continuous_snd.comp (stackingVarsHomeomorph I N H).continuous))))
@[continuity, fun_prop] lemma continuous_pRenew :
    Continuous fun X : StackingVars I N H ↦ X.comm.pRenew :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_fst.comp (continuous_snd.comp (stackingVarsHomeomorph I N H).continuous)))))
@[continuity, fun_prop] lemma continuous_pGrid :
    Continuous fun X : StackingVars I N H ↦ X.comm.pGrid :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp
      (stackingVarsHomeomorph I N H).continuous))))))
@[continuity, fun_prop] lemma continuous_pRcEx :
    Continuous fun X : StackingVars I N H ↦ X.comm.pRcEx :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp
      (stackingVarsHomeomorph I N H).continuous))))))
@[continuity, fun_prop] lemma continuous_pFlow :
    Continuous fun X : StackingVars I N H ↦ X.feeder.pFlow :=
  continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (stackingVarsHomeomorph I N H).continuous)))
@[continuity, fun_prop] lemma continuous_qFlow :
    Continuous fun X : StackingVars I N H ↦ X.feeder.qFlow :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (stackingVarsHomeomorph I N H).continuous))))
@[continuity, fun_prop] lemma continuous_voltage :
    Continuous fun X : StackingVars I N H ↦ X.feeder.voltage :=
  continuous_snd.comp (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (stackingVarsHomeomorph I N H).continuous))))
@[continuity, fun_prop] lemma continuous_pV2B :
    Continuous fun X : StackingVars I N H ↦ X.pV2B :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (stackingVarsHomeomorph I N H).continuous)))
@[continuity, fun_prop] lemma continuous_pV2G :
    Continuous fun X : StackingVars I N H ↦ X.pV2G :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (stackingVarsHomeomorph I N H).continuous))))
@[continuity, fun_prop] lemma continuous_pETs :
    Continuous fun X : StackingVars I N H ↦ X.pETs :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (stackingVarsHomeomorph I N H).continuous)))))
@[continuity, fun_prop] lemma continuous_pETb :
    Continuous fun X : StackingVars I N H ↦ X.pETb :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (stackingVarsHomeomorph I N H).continuous))))))
@[continuity, fun_prop] lemma continuous_yBin :
    Continuous fun X : StackingVars I N H ↦ X.yBin :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (stackingVarsHomeomorph I N H).continuous))))))

end CoordinateContinuity

/-- Componentwise additive commutative group structure on `StackingVars I N H`. -/
instance instAddCommGroupStackingVars (I N H : ℕ) : AddCommGroup (StackingVars I N H) :=
  fast_instance% (stackingVarsEquiv I N H).addCommGroup

/-- Componentwise real vector space structure on `StackingVars I N H`. -/
instance instModuleStackingVars (I N H : ℕ) : Module ℝ (StackingVars I N H) :=
  fast_instance% ((stackingVarsEquiv I N H).addEquiv).module ℝ

/-- Real linear equivalence between `StackingVars I N H` and `StackingVarsCoords I N H`. -/
def stackingVarsLinearEquiv (I N H : ℕ) :
    StackingVars I N H ≃ₗ[ℝ] StackingVarsCoords I N H :=
  ((stackingVarsEquiv I N H).addEquiv).linearEquiv ℝ

@[simp, grind =]
lemma stackingVarsLinearEquiv_apply (I N H : ℕ) (X : StackingVars I N H) :
    stackingVarsLinearEquiv I N H X = stackingVarsEquiv I N H X := rfl

section LinearOperations
variable {I N H : ℕ} (c : ℝ) (X Y : StackingVars I N H)

@[simp] lemma add_pEVc : (X + Y).comm.pEVc = X.comm.pEVc + Y.comm.pEVc := rfl
@[simp] lemma add_pEVd : (X + Y).comm.pEVd = X.comm.pEVd + Y.comm.pEVd := rfl
@[simp] lemma add_bEV : (X + Y).comm.bEV = X.comm.bEV + Y.comm.bEV := rfl
@[simp] lemma add_xBin : (X + Y).comm.xBin = X.comm.xBin + Y.comm.xBin := rfl
@[simp] lemma add_pEVEx : (X + Y).comm.pEVEx = X.comm.pEVEx + Y.comm.pEVEx := rfl
@[simp] lemma add_pAC : (X + Y).comm.pAC = X.comm.pAC + Y.comm.pAC := rfl
@[simp] lemma add_tInB : (X + Y).comm.tInB = X.comm.tInB + Y.comm.tInB := rfl
@[simp] lemma add_pRenew : (X + Y).comm.pRenew = X.comm.pRenew + Y.comm.pRenew := rfl
@[simp] lemma add_pGrid : (X + Y).comm.pGrid = X.comm.pGrid + Y.comm.pGrid := rfl
@[simp] lemma add_pRcEx : (X + Y).comm.pRcEx = X.comm.pRcEx + Y.comm.pRcEx := rfl
@[simp] lemma add_pFlow : (X + Y).feeder.pFlow = X.feeder.pFlow + Y.feeder.pFlow := rfl
@[simp] lemma add_qFlow : (X + Y).feeder.qFlow = X.feeder.qFlow + Y.feeder.qFlow := rfl
@[simp] lemma add_voltage : (X + Y).feeder.voltage = X.feeder.voltage + Y.feeder.voltage := rfl
@[simp] lemma add_pV2B : (X + Y).pV2B = X.pV2B + Y.pV2B := rfl
@[simp] lemma add_pV2G : (X + Y).pV2G = X.pV2G + Y.pV2G := rfl
@[simp] lemma add_pETs : (X + Y).pETs = X.pETs + Y.pETs := rfl
@[simp] lemma add_pETb : (X + Y).pETb = X.pETb + Y.pETb := rfl
@[simp] lemma add_yBin : (X + Y).yBin = X.yBin + Y.yBin := rfl

@[simp] lemma smul_pEVc : (c • X).comm.pEVc = c • X.comm.pEVc := rfl
@[simp] lemma smul_pEVd : (c • X).comm.pEVd = c • X.comm.pEVd := rfl
@[simp] lemma smul_bEV : (c • X).comm.bEV = c • X.comm.bEV := rfl
@[simp] lemma smul_xBin : (c • X).comm.xBin = c • X.comm.xBin := rfl
@[simp] lemma smul_pEVEx : (c • X).comm.pEVEx = c • X.comm.pEVEx := rfl
@[simp] lemma smul_pAC : (c • X).comm.pAC = c • X.comm.pAC := rfl
@[simp] lemma smul_tInB : (c • X).comm.tInB = c • X.comm.tInB := rfl
@[simp] lemma smul_pRenew : (c • X).comm.pRenew = c • X.comm.pRenew := rfl
@[simp] lemma smul_pGrid : (c • X).comm.pGrid = c • X.comm.pGrid := rfl
@[simp] lemma smul_pRcEx : (c • X).comm.pRcEx = c • X.comm.pRcEx := rfl
@[simp] lemma smul_pFlow : (c • X).feeder.pFlow = c • X.feeder.pFlow := rfl
@[simp] lemma smul_qFlow : (c • X).feeder.qFlow = c • X.feeder.qFlow := rfl
@[simp] lemma smul_voltage : (c • X).feeder.voltage = c • X.feeder.voltage := rfl
@[simp] lemma smul_pV2B : (c • X).pV2B = c • X.pV2B := rfl
@[simp] lemma smul_pV2G : (c • X).pV2G = c • X.pV2G := rfl
@[simp] lemma smul_pETs : (c • X).pETs = c • X.pETs := rfl
@[simp] lemma smul_pETb : (c • X).pETb = c • X.pETb := rfl
@[simp] lemma smul_yBin : (c • X).yBin = c • X.yBin := rfl

end LinearOperations

end ParamsAndVars

/-! ### Value streams, local market clearing, and Big-$M$ equivalence -/

section ValueStreams

variable {I N H : ℕ}

/-- Total V2G revenue
`\mathbf{R}_{\mathrm{V2G}}^t = \sum_i \pi_{\mathrm{V2G}}^t p_{\mathrm{V2G}}^{i,t} \Delta t`
at slot `t`. -/
def v2gRevenueAt (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) : ℝ :=
  ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt

lemma v2gRevenueAt_def (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) :
    v2gRevenueAt S X t = ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt := rfl

@[simp, grind =]
lemma v2gRevenueAt_apply (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) :
    v2gRevenueAt S X t = ∑ i : Fin I, S.v2gPrice t * X.pV2G i t * S.comm.dt := rfl

/-- System-wide net local energy trading cost `\mathbf{C}_{\mathrm{ET}}^t` at slot `t`. -/
def etNetCostAt (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) : ℝ :=
  ∑ i : Fin I, S.etPrice t * (X.pETb i t - X.pETs i t) * S.comm.dt

lemma etNetCostAt_def (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) :
    etNetCostAt S X t = ∑ i : Fin I, S.etPrice t * (X.pETb i t - X.pETs i t) * S.comm.dt := rfl

@[simp, grind =]
lemma etNetCostAt_apply (S : StackingParams I N H) (X : StackingVars I N H) (t : Fin H) :
    etNetCostAt S X t = ∑ i : Fin I, S.etPrice t * (X.pETb i t - X.pETs i t) * S.comm.dt := rfl

/-- Local energy trading market-clearing balance (`eq24`) at slot `t`:
`\sum_i p_{\mathrm{ETs}}^{i,t} = \sum_i p_{\mathrm{ETb}}^{i,t}`. -/
def etMarketBalance (X : StackingVars I N H) (t : Fin H) : Prop :=
  ∑ i : Fin I, X.pETs i t = ∑ i : Fin I, X.pETb i t

lemma etMarketBalance_def (X : StackingVars I N H) (t : Fin H) :
    etMarketBalance X t = (∑ i : Fin I, X.pETs i t = ∑ i : Fin I, X.pETb i t) := rfl

@[simp, grind =]
lemma etMarketBalance_iff (X : StackingVars I N H) (t : Fin H) :
    etMarketBalance X t ↔ ∑ i : Fin I, X.pETs i t = ∑ i : Fin I, X.pETb i t := Iff.rfl

/-- Under local market clearing (`eq24`), the system-wide net energy trading cost
`\mathbf{C}_{\mathrm{ET}}^t` is identically zero. -/
theorem etNetCostAt_eq_zero_of_balance (S : StackingParams I N H) {X : StackingVars I N H}
    {t : Fin H} (hbal : etMarketBalance X t) :
    etNetCostAt S X t = 0 := by
  rw [etNetCostAt_apply]
  calc
    ∑ i : Fin I, S.etPrice t * (X.pETb i t - X.pETs i t) * S.comm.dt
        = ∑ i : Fin I, (S.etPrice t * S.comm.dt) * (X.pETb i t - X.pETs i t) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ = (S.etPrice t * S.comm.dt) * (∑ i : Fin I, X.pETb i t - ∑ i : Fin I, X.pETs i t) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by rw [(etMarketBalance_iff X t).mp hbal, sub_self, mul_zero]

/-- Conditional V2X import/export regime constraints (`eq25`, line 418) separating net-export
(`p_{\mathrm{Rc,Ex}}^{i,t} > 0`) and net-import (`p_{\mathrm{Rc,Ex}}^{i,t} ≤ 0`) operations. -/
def IsConditionalV2XBalance (X : StackingVars I N H) : Prop :=
  ∀ i : Fin I, ∀ t : Fin H,
    (0 < X.comm.pRcEx i t →
      X.pV2G i t + X.pETs i t - X.comm.pRcEx i t = 0 ∧ X.comm.pGrid i t + X.pETb i t = 0) ∧
    (X.comm.pRcEx i t ≤ 0 →
      X.pV2G i t + X.pETs i t = 0 ∧ X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t = 0)

lemma isConditionalV2XBalance_def (X : StackingVars I N H) :
    IsConditionalV2XBalance X =
      (∀ i : Fin I, ∀ t : Fin H,
        (0 < X.comm.pRcEx i t →
          X.pV2G i t + X.pETs i t - X.comm.pRcEx i t = 0 ∧ X.comm.pGrid i t + X.pETb i t = 0) ∧
        (X.comm.pRcEx i t ≤ 0 →
          X.pV2G i t + X.pETs i t = 0 ∧
            X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t = 0)) := rfl

@[simp, grind =]
lemma isConditionalV2XBalance_iff (X : StackingVars I N H) :
    IsConditionalV2XBalance X ↔
      ∀ i : Fin I, ∀ t : Fin H,
        (0 < X.comm.pRcEx i t →
          X.pV2G i t + X.pETs i t - X.comm.pRcEx i t = 0 ∧ X.comm.pGrid i t + X.pETb i t = 0) ∧
        (X.comm.pRcEx i t ≤ 0 →
          X.pV2G i t + X.pETs i t = 0 ∧
            X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t = 0) := Iff.rfl

/-- Big-$M$ mixed-integer linearization (`eq26`, line 429) of the conditional V2X balance
constraints using binary variables `y^{i,t} ∈ {0, 1}`. -/
def IsBigMV2XBalance (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  ∀ i : Fin I, ∀ t : Fin H,
    Optimization.IsBinary (X.yBin i t) ∧
    0 ≤ X.pV2G i t + X.pETs i t - X.comm.pRcEx i t ∧
    X.pV2G i t + X.pETs i t - X.comm.pRcEx i t ≤ S.bigM * X.yBin i t ∧
    0 ≤ X.comm.pGrid i t + X.pETb i t ∧
    X.comm.pGrid i t + X.pETb i t ≤ S.bigM * X.yBin i t ∧
    0 ≤ X.pV2G i t + X.pETs i t ∧
    X.pV2G i t + X.pETs i t ≤ S.bigM * (1 - X.yBin i t) ∧
    0 ≤ X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t ∧
    X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t ≤ S.bigM * (1 - X.yBin i t)

lemma isBigMV2XBalance_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsBigMV2XBalance S X =
      (∀ i : Fin I, ∀ t : Fin H,
        Optimization.IsBinary (X.yBin i t) ∧
        0 ≤ X.pV2G i t + X.pETs i t - X.comm.pRcEx i t ∧
        X.pV2G i t + X.pETs i t - X.comm.pRcEx i t ≤ S.bigM * X.yBin i t ∧
        0 ≤ X.comm.pGrid i t + X.pETb i t ∧
        X.comm.pGrid i t + X.pETb i t ≤ S.bigM * X.yBin i t ∧
        0 ≤ X.pV2G i t + X.pETs i t ∧
        X.pV2G i t + X.pETs i t ≤ S.bigM * (1 - X.yBin i t) ∧
        0 ≤ X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t ∧
        X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t ≤ S.bigM * (1 - X.yBin i t)) := rfl

@[simp, grind =]
lemma isBigMV2XBalance_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsBigMV2XBalance S X ↔
      ∀ i : Fin I, ∀ t : Fin H,
        Optimization.IsBinary (X.yBin i t) ∧
        0 ≤ X.pV2G i t + X.pETs i t - X.comm.pRcEx i t ∧
        X.pV2G i t + X.pETs i t - X.comm.pRcEx i t ≤ S.bigM * X.yBin i t ∧
        0 ≤ X.comm.pGrid i t + X.pETb i t ∧
        X.comm.pGrid i t + X.pETb i t ≤ S.bigM * X.yBin i t ∧
        0 ≤ X.pV2G i t + X.pETs i t ∧
        X.pV2G i t + X.pETs i t ≤ S.bigM * (1 - X.yBin i t) ∧
        0 ≤ X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t ∧
        X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t ≤ S.bigM * (1 - X.yBin i t) := Iff.rfl

/-- Unconditional soundness of the Big-$M$ system `eq26`: any binary-feasible solution of `eq26`
satisfies the conditional constraints `eq25`, regardless of the value of `S.bigM`. -/
theorem isBigMV2XBalance_implies_isConditionalV2XBalance {S : StackingParams I N H}
    {X : StackingVars I N H} (h : IsBigMV2XBalance S X) :
    IsConditionalV2XBalance X := by
  intro i t
  rcases h i t with ⟨hy, h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u⟩
  rcases hy with hy0 | hy1
  · rw [hy0, mul_zero] at h1u h2u
    have heq1 : X.pV2G i t + X.pETs i t - X.comm.pRcEx i t = 0 := le_antisymm h1u h1l
    have heq2 : X.comm.pGrid i t + X.pETb i t = 0 := le_antisymm h2u h2l
    refine ⟨fun _ ↦ ⟨heq1, heq2⟩, fun hrc ↦ ?_⟩
    have hrc0 : X.comm.pRcEx i t = 0 := by linarith
    exact ⟨by linarith, by linarith⟩
  · rw [hy1, sub_self, mul_zero] at h3u h4u
    have heq3 : X.pV2G i t + X.pETs i t = 0 := le_antisymm h3u h3l
    have heq4 : X.pETb i t + X.comm.pGrid i t + X.comm.pRcEx i t = 0 := le_antisymm h4u h4l
    refine ⟨fun hpos ↦ ?_, fun _ ↦ ⟨heq3, heq4⟩⟩
    exfalso; linarith

/-- Under `IsBigMV2XBalance`, `yBin i t = 0` forces `0 ≤ X.comm.pRcEx i t` (sharp boundary
characterization replacing the strict inequality claim in line 428). -/
lemma IsBigMV2XBalance.rcEx_nonneg_of_yBin_zero {S : StackingParams I N H}
    {X : StackingVars I N H} (h : IsBigMV2XBalance S X) {i : Fin I} {t : Fin H}
    (hy : X.yBin i t = 0) : 0 ≤ X.comm.pRcEx i t := by
  rcases h i t with ⟨_, _, _, _, h2u, _, _, h4l, _⟩
  rw [hy, mul_zero] at h2u
  linarith

/-- Under `IsBigMV2XBalance`, `yBin i t = 1` forces `X.comm.pRcEx i t ≤ 0`. -/
lemma IsBigMV2XBalance.rcEx_nonpos_of_yBin_one {S : StackingParams I N H}
    {X : StackingVars I N H} (h : IsBigMV2XBalance S X) {i : Fin I} {t : Fin H}
    (hy : X.yBin i t = 1) : X.comm.pRcEx i t ≤ 0 := by
  rcases h i t with ⟨_, h1l, _, _, _, _, h3u, _, _⟩
  rw [hy, sub_self, mul_zero] at h3u
  linarith

/-- Mutual exclusion of total export (`pV2G + pETs`) and total import (`pGrid + pETb`) under
`IsConditionalV2XBalance`. -/
theorem export_mul_import_eq_zero_of_isConditional {X : StackingVars I N H}
    (h : IsConditionalV2XBalance X) (i : Fin I) (t : Fin H) :
    (X.pV2G i t + X.pETs i t) * (X.comm.pGrid i t + X.pETb i t) = 0 := by
  rcases lt_or_ge 0 (X.comm.pRcEx i t) with hpos | hnonpos
  · rw [((h i t).1 hpos).2, mul_zero]
  · rw [((h i t).2 hnonpos).1, zero_mul]

/-- Simultaneous local-market energy buying and selling exclusion (`pETs * pETb = 0`) under
`IsConditionalV2XBalance` and nonnegativity of export/import variables. -/
theorem et_buy_mul_sell_eq_zero {X : StackingVars I N H} (h : IsConditionalV2XBalance X)
    {i : Fin I} {t : Fin H} (hv2g : 0 ≤ X.pV2G i t) (hets : 0 ≤ X.pETs i t)
    (hgrid : 0 ≤ X.comm.pGrid i t) (hetb : 0 ≤ X.pETb i t) :
    X.pETs i t * X.pETb i t = 0 := by
  have hprod := export_mul_import_eq_zero_of_isConditional h i t
  have hnonneg : 0 ≤ X.pV2G i t * X.comm.pGrid i t + X.pV2G i t * X.pETb i t +
      X.pETs i t * X.comm.pGrid i t := by positivity
  have hmul : 0 ≤ X.pETs i t * X.pETb i t := mul_nonneg hets hetb
  linarith

/-- Completeness of the Big-$M$ reformulation `eq26`: whenever `X` satisfies
`IsConditionalV2XBalance X` and `S.bigM` upper-bounds `|X.comm.pRcEx i t|` everywhere (which
under `eq25` automatically bounds `pV2G + pETs` and `pGrid + pETb`), the canonical indicator
`yBin i t = 1 ↔ X.comm.pRcEx i t ≤ 0` satisfies `IsBigMV2XBalance S`. -/
theorem exists_bigM_of_isConditional {S : StackingParams I N H} {X : StackingVars I N H}
    (hcond : IsConditionalV2XBalance X) (hM : ∀ i t, |X.comm.pRcEx i t| ≤ S.bigM) :
    ∃ yBin : Fin I → Fin H → ℝ,
      IsBigMV2XBalance S { X with yBin := yBin } ∧
        ∀ i t, yBin i t = 1 ↔ X.comm.pRcEx i t ≤ 0 := by
  classical
  let yBin : Fin I → Fin H → ℝ := fun i t ↦ if X.comm.pRcEx i t ≤ 0 then 1 else 0
  refine ⟨yBin, fun i t ↦ ?_, fun i t ↦ by dsimp [yBin]; split_ifs with h <;> simp [h]⟩
  have hMi := hM i t
  by_cases hrc : X.comm.pRcEx i t ≤ 0
  · obtain ⟨hexp, himp⟩ := (hcond i t).2 hrc
    have hy : yBin i t = 1 := by simp [yBin, hrc]
    have habs : -X.comm.pRcEx i t ≤ S.bigM := by simpa [abs_of_nonpos hrc] using hMi
    refine ⟨by dsimp; rw [hy]; exact Optimization.isBinary_one, ?_⟩
    dsimp; rw [hy]
    exact ⟨by linarith, by rw [mul_one]; linarith, by linarith, by rw [mul_one]; linarith,
      by linarith, by rw [sub_self, mul_zero]; linarith, by linarith,
      by rw [sub_self, mul_zero]; linarith⟩
  · have hpos : 0 < X.comm.pRcEx i t := lt_of_not_ge hrc
    obtain ⟨hexp, himp⟩ := (hcond i t).1 hpos
    have hy : yBin i t = 0 := by simp [yBin, hrc]
    have habs : X.comm.pRcEx i t ≤ S.bigM := by simpa [abs_of_pos hpos] using hMi
    refine ⟨by dsimp; rw [hy]; exact Optimization.isBinary_zero, ?_⟩
    dsimp; rw [hy]
    exact ⟨by linarith, by rw [mul_zero]; linarith, by linarith, by rw [mul_zero]; linarith,
      by linarith, by rw [sub_zero, mul_one]; linarith, by linarith,
      by rw [sub_zero, mul_one]; linarith⟩

end ValueStreams

/-! ### V2B priority coupling -/

section V2BPriority

variable {I N H : ℕ}

/-- Priority V2B allocation target described in Section 4.1.1 (line 389): when the EVPL exports
positive power (`0 < p_{\mathrm{EV,Ex}}^{i,t}`), V2B supplies as much of the building net demand
`P_{\mathrm{Bd,load}}^{i,t} + p_{\mathrm{AC}}^{i,t} - p_{\mathrm{renew}}^{i,t}` as permitted by
`p_{\mathrm{EV,Ex}}^{i,t}` and the cap `\overline{P}_{\mathrm{V2B}}^i`; otherwise `0`. -/
noncomputable def v2bPriorityTarget (S : StackingParams I N H) (X : StackingVars I N H)
    (i : Fin I) (t : Fin H) : ℝ :=
  if 0 < X.comm.pEVEx i t then
    min (S.maxV2B i)
      (min (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t))
  else 0

lemma v2bPriorityTarget_def (S : StackingParams I N H) (X : StackingVars I N H)
    (i : Fin I) (t : Fin H) :
    v2bPriorityTarget S X i t =
      if 0 < X.comm.pEVEx i t then
        min (S.maxV2B i)
          (min (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t))
      else 0 := rfl

@[simp, grind =]
lemma v2bPriorityTarget_apply (S : StackingParams I N H) (X : StackingVars I N H)
    (i : Fin I) (t : Fin H) :
    v2bPriorityTarget S X i t =
      if 0 < X.comm.pEVEx i t then
        min (S.maxV2B i)
          (min (X.comm.pEVEx i t) (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t))
      else 0 := rfl

/-- Equivalent continuous `min`/`max` representation of `v2bPriorityTarget` when
`\overline{P}_{\mathrm{V2B}}^i ≥ 0` and building net demand is nonnegative (`eq_pv`). -/
lemma v2bPriorityTarget_eq_min_max {S : StackingParams I N H} {X : StackingVars I N H}
    {i : Fin I} {t : Fin H} (hcap : 0 ≤ S.maxV2B i)
    (hnet : 0 ≤ S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) :
    v2bPriorityTarget S X i t =
      min (S.maxV2B i) (min (max (X.comm.pEVEx i t) 0)
        (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)) := by
  rw [v2bPriorityTarget_apply]
  split_ifs with hpos
  · rw [max_eq_left hpos.le]
  · rw [max_eq_right (not_lt.mp hpos), min_eq_left hnet, min_eq_right hcap]

/-- Priority coupling predicate identifying `X.pV2B` with `v2bPriorityTarget S X`. -/
def IsV2BPriorityCoupled (S : StackingParams I N H) (X : StackingVars I N H) : Prop :=
  ∀ i : Fin I, ∀ t : Fin H, X.pV2B i t = v2bPriorityTarget S X i t

lemma isV2BPriorityCoupled_def (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2BPriorityCoupled S X =
      (∀ i : Fin I, ∀ t : Fin H, X.pV2B i t = v2bPriorityTarget S X i t) := rfl

@[simp, grind =]
lemma isV2BPriorityCoupled_iff (S : StackingParams I N H) (X : StackingVars I N H) :
    IsV2BPriorityCoupled S X ↔
      ∀ i : Fin I, ∀ t : Fin H, X.pV2B i t = v2bPriorityTarget S X i t := Iff.rfl

/-- Under `IsV2BPriorityCoupled`, nonnegative capacity `\overline{P}_{\mathrm{V2B}}^i`, and
nonnegative building net demand (`eq_pv`), `X.pV2B i t` satisfies `eq9`. -/
theorem IsV2BPriorityCoupled.pV2B_bounds {S : StackingParams I N H} {X : StackingVars I N H}
    (hcoup : IsV2BPriorityCoupled S X) {i : Fin I} {t : Fin H} (hcap : 0 ≤ S.maxV2B i)
    (hnet : 0 ≤ S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) :
    0 ≤ X.pV2B i t ∧ X.pV2B i t ≤ S.maxV2B i := by
  rw [hcoup i t, v2bPriorityTarget_apply]
  split_ifs with hpos
  · exact ⟨le_min hcap (le_min hpos.le hnet), min_le_left _ _⟩
  · exact ⟨le_rfl, hcap⟩

/-- Under `IsV2BPriorityCoupled`, `pV2B` vanishes whenever EVPL net export is nonpositive. -/
theorem IsV2BPriorityCoupled.pV2B_eq_zero_of_nonpos {S : StackingParams I N H}
    {X : StackingVars I N H} (hcoup : IsV2BPriorityCoupled S X) {i : Fin I} {t : Fin H}
    (hnonpos : X.comm.pEVEx i t ≤ 0) :
    X.pV2B i t = 0 := by
  rw [hcoup i t, v2bPriorityTarget_apply]
  simp [not_lt.mpr hnonpos]

/-- Deficit regime of line 389: when `0 < p_{\mathrm{EV,Ex}}^{i,t} ≤ bdNet` and
`p_{\mathrm{EV,Ex}}^{i,t} ≤ \overline{P}_{\mathrm{V2B}}^i`, V2B uses all EVPL export, leaving
community export `p_{\mathrm{Rc,Ex}}^{i,t} ≤ 0` and residual import equal to
`bdNet - p_{\mathrm{V2B}}^{i,t}`. -/
theorem IsV2BPriorityCoupled.pV2B_eq_of_deficit {S : StackingParams I N H}
    {X : StackingVars I N H} (hcoup : IsV2BPriorityCoupled S X)
    (hcomm : IsCommunityFeasible S.comm X.comm) (hcond : IsConditionalV2XBalance X)
    {i : Fin I} {t : Fin H} (hpos : 0 < X.comm.pEVEx i t)
    (hdef : X.comm.pEVEx i t ≤ S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t)
    (hcap : X.comm.pEVEx i t ≤ S.maxV2B i) :
    X.pV2B i t = X.comm.pEVEx i t ∧ X.comm.pRcEx i t ≤ 0 ∧
    X.comm.pGrid i t + X.pETb i t =
      (S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t) - X.pV2B i t := by
  have hpv : X.pV2B i t = X.comm.pEVEx i t := by
    rw [hcoup i t, v2bPriorityTarget_apply]; simp [hpos, min_eq_left hdef, min_eq_right hcap]
  have hrc := hcomm.rc_export_eq i t
  have hrc_nonpos : X.comm.pRcEx i t ≤ 0 := by linarith
  have himp := ((hcond i t).2 hrc_nonpos).2
  exact ⟨hpv, hrc_nonpos, by linarith⟩

/-- Surplus regime of line 389: when `0 ≤ bdNet < p_{\mathrm{EV,Ex}}^{i,t}` and
`bdNet ≤ \overline{P}_{\mathrm{V2B}}^i`, V2B fulfills the entire building net demand, leaving
positive export `0 < p_{\mathrm{Rc,Ex}}^{i,t}` and exact balance
`p_{\mathrm{V2B}}^{i,t} + p_{\mathrm{V2G}}^{i,t} + p_{\mathrm{ETs}}^{i,t} =`
`p_{\mathrm{EV,Ex}}^{i,t}`. -/
theorem IsV2BPriorityCoupled.pV2B_eq_of_surplus {S : StackingParams I N H}
    {X : StackingVars I N H} (hcoup : IsV2BPriorityCoupled S X)
    (hcomm : IsCommunityFeasible S.comm X.comm) (hcond : IsConditionalV2XBalance X)
    {i : Fin I} {t : Fin H}
    (hsur : S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t < X.comm.pEVEx i t)
    (hcap : S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t ≤ S.maxV2B i) :
    X.pV2B i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t ∧
    0 < X.comm.pRcEx i t ∧
    X.pV2B i t + X.pV2G i t + X.pETs i t = X.comm.pEVEx i t := by
  have hpos : 0 < X.comm.pEVEx i t := lt_of_le_of_lt (hcomm.pv_balance i t) hsur
  have hpv : X.pV2B i t = S.comm.bdLoad i t + X.comm.pAC i t - X.comm.pRenew i t := by
    rw [hcoup i t, v2bPriorityTarget_apply]; simp [hpos, min_eq_right hsur.le, min_eq_right hcap]
  have hrc := hcomm.rc_export_eq i t
  have hrc_pos : 0 < X.comm.pRcEx i t := by linarith
  have hexp := ((hcond i t).1 hrc_pos).1
  exact ⟨hpv, hrc_pos, by linarith⟩

end V2BPriority

end Papers.arxiv_2502_09290
