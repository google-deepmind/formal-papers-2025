module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2507_02886.FuzzyFaultTree

import Mathlib.Tactic

/-!
# Worked Fault Tree Examples, Tree-Structure Sharpness, and Benchmark Non-Vacuity

This module formalizes the concrete fault tree examples, DAG shared-child counterexamples, and
benchmark triangular probability constructions from *Fuzzy Fault Trees: the Fast and the Formal*
(`arXiv:2507.02886v2`) under standard Lean axioms:

1. **The road-trip fault tree (`roadTripFT`)**:
   tree-structured verification (`roadTripFT_isTreeStructured`), Boolean top-event structure
   function $S_T(\vec{b}) = b_u \wedge (b_v \vee b_w)$ (`roadTripFT_rootStructureFunc`),
   multilinear crisp unreliability $U_T(p_u, p_v, p_w) = p_u p_w + p_u p_v - p_u p_v p_w$
   (`roadTripFT_coe_unreliability`), crisp bottom-up calculation $p_{\mathrm{car}} = 0.46$ and
   $p_{R_T} = 0.368$ (`roadTripFT_coe_crispBottomUp_car`, `roadTripFT_coe_crispBottomUp_root`), and
   finite-support fuzzy bottom-up and membership calculation
   $\widetilde{U}_T(\vec{\mathsf{p}}) = \{0.23 \mapsto 0.7,\; 0.368 \mapsto 1\}$
   (`roadTripFT_fuzzyBottomUp_car`, `roadTripFT_coe_fuzzyUnreliability`,
   `roadTripFT_fuzzyUnreliability_eq_ofFinSupport`).
2. **Shared-child DAG fault tree (`sharedChildDAG`), sharpness, and intended-domain non-vacuity**:
   non-tree DAG structure (`sharedChildDAG_isDAGStructured`), crisp unreliability
   $U_T(p_a, p_s, p_b) = p_s + (1 - p_s) p_a p_b$ (`sharedChildDAG_coe_unreliability`), failure of
   naive crisp and fuzzy bottom-up propagation when basic event `s` is shared across two gates
   (`sharedChildDAG_crispBottomUp_ne_unreliability`,
   `sharedChildDAG_fuzzyBottomUp_ne_fuzzyUnreliability`), symmetric triangular fuzzifications
   `symTriProb` ($\triangle_{0.8q, q, 1.2q}$), joint intended-domain non-vacuity of the DAG
   $\alpha$-cut theorem (`sharedChildDAG_dagAlgo_nonvacuous`), and skewness of top-event fuzzy
   unreliability under symmetric triangular inputs (`sharedChildDAG_fuzzyUnreliability_skew`).

## Main declarations

- `Papers.arxiv_2507_02886.RoadTripNode`, `Papers.arxiv_2507_02886.roadTripFT`,
  `Papers.arxiv_2507_02886.roadTripFT_isTreeStructured`,
  `Papers.arxiv_2507_02886.roadTripFT_rootStructureFunc`,
  `Papers.arxiv_2507_02886.roadTripFT_coe_unreliability`,
  `Papers.arxiv_2507_02886.roadTripFT_coe_crispBottomUp_root`,
  `Papers.arxiv_2507_02886.roadTripFT_fuzzyBottomUp_car`,
  `Papers.arxiv_2507_02886.roadTripFT_coe_fuzzyUnreliability`
- `Papers.arxiv_2507_02886.SharedDAGNode`, `Papers.arxiv_2507_02886.sharedChildDAG`,
  `Papers.arxiv_2507_02886.sharedChildDAG_isDAGStructured`,
  `Papers.arxiv_2507_02886.sharedChildDAG_coe_unreliability`,
  `Papers.arxiv_2507_02886.sharedChildDAG_crispBottomUp_ne_unreliability`,
  `Papers.arxiv_2507_02886.sharedChildDAG_fuzzyBottomUp_ne_fuzzyUnreliability`,
  `Papers.arxiv_2507_02886.symTriProb`,
  `Papers.arxiv_2507_02886.sharedChildDAG_dagAlgo_nonvacuous`,
  `Papers.arxiv_2507_02886.sharedChildDAG_fuzzyUnreliability_skew`

## Source correspondence

- `sections/FTs.tex`, `\label{fig:FT-intro}`: `RoadTripNode`, `roadTripFT`,
  `roadTripFT_isTreeStructured`, `roadTripFT_rootStructureFunc`.
- `sections/fuzzy_unreliability.tex`, `\label{ex:fuzzy_unreliability}`:
  `roadTripFT_coe_unreliability`, `roadTripFuzzyProbs`, `roadTripFT_coe_fuzzyUnreliability`;
  `\label{fig:top_p_random}`: `sharedChildDAG_fuzzyUnreliability_skew`.
- `sections/calculation.tex`, `\label{ex:compute_probability}`: `roadTripCrispProbs`,
  `roadTripFT_coe_crispBottomUp_car`, `roadTripFT_coe_crispBottomUp_root`,
  `roadTripFT_coe_unreliability_crispProbs`;
  `\label{ex:fuzzy_unreliability_BU_calc}`: `roadTripFT_fuzzyBottomUp_car`,
  `roadTripFT_fuzzyBottomUp_root`, `roadTripFT_fuzzyUnreliability_eq_ofFinSupport`;
  lines 32–33 and 82–83: `sharedChildDAG`, `sharedChildDAG_crispBottomUp_ne_unreliability`,
  `sharedChildDAG_fuzzyBottomUp_ne_fuzzyUnreliability`.
- `sections/experiment.tex` (lines 89–91): `symTriProb`, `toRealFuzzy_symTriProb`,
  `sharedChildDAG_dagAlgo_nonvacuous`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_02886

/-! ### 1. Worked example: the road-trip fault tree -/

/-- Vertices of the road-trip fault tree: top-event `root` ("Road trip fails", `AND`), basic event
`u` ("Phone fails"), intermediate gate `car` ("Car fails", `OR`), basic event `v` ("Engine fails"),
and basic event `w` ("Battery fails"). -/
inductive RoadTripNode | root | u | car | v | w
  deriving DecidableEq, Repr

/-- Finite enumeration of `RoadTripNode`. -/
instance instFintypeRoadTripNode : Fintype RoadTripNode where
  elems := {.root, .u, .car, .v, .w}
  complete x := by cases x <;> simp

/-- Directed arcs of the road-trip fault tree (`root → u`, `root → car`, `car → v`, `car → w`). -/
def roadTripAdj : RoadTripNode → RoadTripNode → Prop
  | .root, .u | .root, .car | .car, .v | .car, .w => True
  | _, _ => False

/-- Gate assignments for the road-trip fault tree. -/
def roadTripGate : RoadTripNode → GateType
  | .root => .and
  | .car => .or
  | .u | .v | .w => .be

private def roadTripRank : RoadTripNode → ℕ
  | .root => 0
  | .u | .car => 1
  | .v | .w => 2

private lemma roadTripRank_lt_of_adj {x y : RoadTripNode} (h : roadTripAdj x y) :
    roadTripRank x < roadTripRank y := by cases x <;> cases y <;> cases h <;> decide

private lemma roadTripRank_lt_of_transGen {x y : RoadTripNode} (h : TransGen roadTripAdj x y) :
    roadTripRank x < roadTripRank y := by
  induction h with
  | single hadj => exact roadTripRank_lt_of_adj hadj
  | tail _ hadj ih => exact ih.trans (roadTripRank_lt_of_adj hadj)

/-- The road-trip fault tree `roadTripFT`. -/
def roadTripFT : FaultTree RoadTripNode where
  graph := ⟨roadTripAdj⟩
  root := .root
  gateType := roadTripGate
  isAcyclic _ hcyc := Nat.lt_irrefl _ (roadTripRank_lt_of_transGen hcyc)
  root_reaches x := by
    cases x with
    | root => exact .refl
    | u | car => exact .single trivial
    | v | w => exact @ReflTransGen.head RoadTripNode _ .root .car _ trivial (.single trivial)
  gateType_eq_be_iff x := by
    cases x with
    | root => exact ⟨(fun h ↦ nomatch h), fun hsink ↦ (hsink .u trivial).elim⟩
    | car => exact ⟨(fun h ↦ nomatch h), fun hsink ↦ (hsink .v trivial).elim⟩
    | u | v | w => exact ⟨fun _ y hy ↦ by cases y <;> exact hy, fun _ ↦ rfl⟩

/-- The road-trip fault tree `roadTripFT` is tree-structured. -/
theorem roadTripFT_isTreeStructured : roadTripFT.IsTreeStructured := by
  rw [FaultTree.isTreeStructured_iff]
  intro z x hx y hy
  change roadTripAdj x z at hx; change roadTripAdj y z at hy
  cases z <;> cases x <;> cases y <;> cases hx <;> cases hy <;> rfl

/-- Basic event `u` ("Phone fails") of `roadTripFT`. -/
def beU : roadTripFT.BasicEvent := ⟨.u, rfl⟩

/-- Basic event `v` ("Engine fails") of `roadTripFT`. -/
def beV : roadTripFT.BasicEvent := ⟨.v, rfl⟩

/-- Basic event `w` ("Battery fails") of `roadTripFT`. -/
def beW : roadTripFT.BasicEvent := ⟨.w, rfl⟩

private lemma roadTripFT_children_root : roadTripFT.children .root = {.u, .car} := by
  ext x; rw [FaultTree.mem_children_iff]; cases x <;> simp [roadTripFT, roadTripAdj]

private lemma roadTripFT_children_car : roadTripFT.children .car = {.v, .w} := by
  ext x; rw [FaultTree.mem_children_iff]; cases x <;> simp [roadTripFT, roadTripAdj]

/-- Top-event structure function of `roadTripFT`:
$$S_T(\vec{b}) = b_u \wedge (b_v \vee b_w).$$ -/
theorem roadTripFT_rootStructureFunc (b : roadTripFT.StatusVec) :
    roadTripFT.rootStructureFunc b = (b beU && (b beV || b beW)) := by
  rw [roadTripFT.rootStructureFunc_def, show roadTripFT.root = .root from rfl,
    roadTripFT.structureFunc_and (hv := rfl) b, roadTripFT_children_root,
    Finset.inf_insert, Finset.inf_singleton, roadTripFT.structureFunc_be (hv := rfl) b,
    roadTripFT.structureFunc_or (hv := rfl) b, roadTripFT_children_car,
    Finset.sup_insert, Finset.sup_singleton,
    roadTripFT.structureFunc_be (hv := rfl) b, roadTripFT.structureFunc_be (hv := rfl) b]
  rfl

/-- Exact multilinear polynomial formula for the crisp unreliability of `roadTripFT`:
$$U_T(p_u, p_v, p_w) = p_u p_w + p_u p_v - p_u p_v p_w.$$ -/
theorem roadTripFT_coe_unreliability (p : roadTripFT.ProbStatusVec) :
    (roadTripFT.unreliability p : ℝ) =
      (p beU : ℝ) * (p beW : ℝ) + (p beU : ℝ) * (p beV : ℝ) -
        (p beU : ℝ) * (p beV : ℝ) * (p beW : ℝ) := by
  rw [roadTripFT_isTreeStructured.unreliability_eq_crispBottomUp_root p,
    show roadTripFT.root = .root from rfl,
    roadTripFT.coe_crispBottomUp_and p (hv := rfl), roadTripFT_children_root,
    Finset.prod_pair (by decide), roadTripFT.crispBottomUp_be p (hv := rfl),
    roadTripFT.coe_crispBottomUp_or p (hv := rfl), roadTripFT_children_car,
    Finset.prod_pair (by decide),
    roadTripFT.crispBottomUp_be p (hv := rfl), roadTripFT.crispBottomUp_be p (hv := rfl)]
  change (p beU : ℝ) * (1 - (1 - (p beV : ℝ)) * (1 - (p beW : ℝ))) = _
  ring

/-- Crisp basic-event probabilities $p_u = 0.8$, $p_v = 0.1$, $p_w = 0.4$ on `roadTripFT`. -/
noncomputable def roadTripCrispProbs : roadTripFT.ProbStatusVec
  | ⟨.u, _⟩ => ⟨0.8, by norm_num, by norm_num⟩
  | ⟨.v, _⟩ => ⟨0.1, by norm_num, by norm_num⟩
  | ⟨.w, _⟩ => ⟨0.4, by norm_num, by norm_num⟩
  | ⟨.root, h⟩ | ⟨.car, h⟩ => nomatch h

/-- Intermediate OR-gate crisp failure probability $p_{\mathrm{car}} = 0.46$ on `roadTripFT`. -/
theorem roadTripFT_coe_crispBottomUp_car :
    (roadTripFT.crispBottomUp roadTripCrispProbs .car : ℝ) = 0.46 := by
  rw [roadTripFT.coe_crispBottomUp_or roadTripCrispProbs (hv := rfl), roadTripFT_children_car,
    Finset.prod_pair (by decide),
    roadTripFT.crispBottomUp_be roadTripCrispProbs (hv := rfl),
    roadTripFT.crispBottomUp_be roadTripCrispProbs (hv := rfl)]
  norm_num [roadTripCrispProbs]

/-- Top-level crisp bottom-up probability $p_{R_T} = 0.368$ on `roadTripFT`. -/
theorem roadTripFT_coe_crispBottomUp_root :
    (roadTripFT.crispBottomUp roadTripCrispProbs .root : ℝ) = 0.368 := by
  rw [roadTripFT.coe_crispBottomUp_and roadTripCrispProbs (hv := rfl), roadTripFT_children_root,
    Finset.prod_pair (by decide),
    roadTripFT.crispBottomUp_be roadTripCrispProbs (hv := rfl), roadTripFT_coe_crispBottomUp_car]
  norm_num [roadTripCrispProbs]

/-- System unreliability $U_T(0.8, 0.1, 0.4) = 0.368$ on `roadTripFT`. -/
theorem roadTripFT_coe_unreliability_crispProbs :
    (roadTripFT.unreliability roadTripCrispProbs : ℝ) = 0.368 := by
  rw [roadTripFT_coe_unreliability]; norm_num [roadTripCrispProbs, beU, beV, beW]

/-- Finite-support fuzzy probabilistic status vector on `roadTripFT` with
$\mathsf{p}_u = \{0.5 \mapsto 0.7, 0.8 \mapsto 1\}$, $\mathsf{p}_v = \{0.1 \mapsto 1\}$, and
$\mathsf{p}_w = \{0.4 \mapsto 1\}$. -/
noncomputable def roadTripFuzzyProbs : roadTripFT.FuzzyProbStatusVec
  | ⟨.u, _⟩ => FuzzyElem.ofFinSupport
      [(⟨0.5, by norm_num, by norm_num⟩, ⟨0.7, by norm_num, by norm_num⟩),
       (⟨0.8, by norm_num, by norm_num⟩, 1)]
  | ⟨.v, _⟩ => FuzzyElem.crisp ⟨0.1, by norm_num, by norm_num⟩
  | ⟨.w, _⟩ => FuzzyElem.crisp ⟨0.4, by norm_num, by norm_num⟩
  | ⟨.root, h⟩ | ⟨.car, h⟩ => nomatch h

/-- Intermediate OR-gate fuzzy bottom-up calculation on `roadTripFT`:
$\mathsf{p}_{\mathrm{OR}(v, w)} = \{0.46 \mapsto 1\}$. -/
theorem roadTripFT_fuzzyBottomUp_car :
    roadTripFT.fuzzyBottomUp roadTripFuzzyProbs .car =
      FuzzyElem.crisp ⟨0.46, by norm_num, by norm_num⟩ := by
  rw [roadTripFT.fuzzyBottomUp_or roadTripFuzzyProbs (hv := rfl)]
  let cv : RoadTripNode → unitInterval := fun x ↦
    if x = .v then ⟨0.9, by norm_num, by norm_num⟩ else ⟨0.6, by norm_num, by norm_num⟩
  have hch : (fun w : roadTripFT.children .car ↦
      fuzzyUnitCompl (roadTripFT.fuzzyBottomUp roadTripFuzzyProbs w.1)) =
      fun w ↦ FuzzyElem.crisp (cv w.1) := by
    funext ⟨x, hx⟩
    rw [roadTripFT_children_car] at hx
    rcases (by simpa using hx : x = .v ∨ x = .w) with rfl | rfl <;>
      · rw [roadTripFT.fuzzyBottomUp_be roadTripFuzzyProbs (hv := rfl)]
        change fuzzyUnitCompl (FuzzyElem.crisp _) = _
        rw [fuzzyUnitCompl_def, zadehExt₁_crisp]
        congr 1; ext; rw [unitInterval.coe_symm_eq]; norm_num [cv]
  rw [hch, fuzzyUnitProd_def, zadehExt_crisp, fuzzyUnitCompl_def, zadehExt₁_crisp]
  congr 1; ext; rw [unitInterval.coe_symm_eq]
  have hprod : (∏ w : roadTripFT.children .car, cv w.1) = ∏ x ∈ roadTripFT.children .car, cv x :=
    Finset.prod_attach (roadTripFT.children .car) cv
  rw [hprod, roadTripFT_children_car, Finset.prod_pair (by decide)]
  change 1 - (cv .v : ℝ) * (cv .w : ℝ) = 0.46
  norm_num [cv]

/-- Root fuzzy bottom-up evaluation on `roadTripFT` equals `roadTripFT.fuzzyUnreliability`. -/
theorem roadTripFT_fuzzyBottomUp_root :
    roadTripFT.fuzzyBottomUp roadTripFuzzyProbs .root =
      roadTripFT.fuzzyUnreliability roadTripFuzzyProbs :=
  roadTripFT_isTreeStructured.fuzzyBottomUp_root_eq_fuzzyUnreliability roadTripFuzzyProbs

/-- Exact piecewise membership degree formula for the fuzzy unreliability of `roadTripFT`:
$$\widetilde{U}_T(\vec{\mathsf{p}})[y] = \begin{cases}
  1, & \text{if } y = 0.368,\\
  0.7, & \text{if } y = 0.23,\\
  0, & \text{otherwise.}
\end{cases}$$ -/
theorem roadTripFT_coe_fuzzyUnreliability (y : unitInterval) :
    (roadTripFT.fuzzyUnreliability roadTripFuzzyProbs y : ℝ) =
      if (y : ℝ) = 0.368 then 1 else if (y : ℝ) = 0.23 then 0.7 else 0 := by
  classical
  rw [← roadTripFT_fuzzyBottomUp_root,
    roadTripFT.fuzzyBottomUp_and roadTripFuzzyProbs (hv := rfl), fuzzyUnitProd_def, zadehExt_apply]
  let cU : roadTripFT.children .root := ⟨.u, by rw [roadTripFT_children_root]; simp⟩
  let cCar : roadTripFT.children .root := ⟨.car, by rw [roadTripFT_children_root]; simp⟩
  let p05 : unitInterval := ⟨0.5, by norm_num, by norm_num⟩
  let p08 : unitInterval := ⟨0.8, by norm_num, by norm_num⟩
  let p46 : unitInterval := ⟨0.46, by norm_num, by norm_num⟩
  let d07 : unitInterval := ⟨0.7, by norm_num, by norm_num⟩
  have hchild_u : roadTripFT.fuzzyBottomUp roadTripFuzzyProbs cU.1 = roadTripFuzzyProbs beU :=
    roadTripFT.fuzzyBottomUp_be roadTripFuzzyProbs (hv := rfl)
  have hchild_car : roadTripFT.fuzzyBottomUp roadTripFuzzyProbs cCar.1 = FuzzyElem.crisp p46 :=
    roadTripFT_fuzzyBottomUp_car
  have hprod_val : ∀ v : roadTripFT.children .root → unitInterval,
      ((∏ w : roadTripFT.children .root, v w : unitInterval) : ℝ) = (v cU : ℝ) * (v cCar : ℝ) :=
    fun v ↦ by
      let g : RoadTripNode → unitInterval := fun x ↦
        if hx : x ∈ roadTripFT.children .root then v ⟨x, hx⟩ else 1
      have hg : (∏ w : roadTripFT.children .root, v w) = ∏ x ∈ roadTripFT.children .root, g x := by
        rw [← Finset.prod_attach (roadTripFT.children .root) g]
        exact Finset.prod_congr rfl fun w _ ↦ (dite_eq_left (t := fun hx ↦ v ⟨w.1, hx⟩) w.2).symm
      rw [hg, roadTripFT_children_root, Finset.prod_pair (by decide)]
      change (g .u : ℝ) * (g .car : ℝ) = _
      have hgu : g .u = v cU := dite_eq_left (t := fun hx ↦ v ⟨.u, hx⟩) cU.2
      have hgcar : g .car = v cCar := dite_eq_left (t := fun hx ↦ v ⟨.car, hx⟩) cCar.2
      rw [hgu, hgcar]
  have hnodup :
      (([(p05, d07), (p08, 1)] : List (unitInterval × unitInterval)).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, Subtype.ext_iff,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, p05, p08]
    norm_num
  have hterm_le : ∀ v : roadTripFT.children .root → unitInterval, (∏ w, v w) = y →
      (⨅ w : roadTripFT.children .root, roadTripFT.fuzzyBottomUp roadTripFuzzyProbs w.1 (v w)) ≤
        if (y : ℝ) = 0.368 then 1 else if (y : ℝ) = 0.23 then d07 else 0 := fun v hvy ↦ by
    by_cases hcar_eq : v cCar = p46
    · have hmul : (v cU : ℝ) * 0.46 = (y : ℝ) := by
        have h1 : ((∏ w, v w : unitInterval) : ℝ) = (y : ℝ) := congrArg Subtype.val hvy
        rwa [hprod_val v, hcar_eq] at h1
      refine ((iInf_le _ cU).trans_eq (by rw [hchild_u])).trans ?_
      change FuzzyElem.ofFinSupport [(p05, d07), (p08, 1)] (v cU) ≤ _
      by_cases hu08 : v cU = p08
      · have hy368 : (y : ℝ) = 0.368 := by rw [← hmul, hu08]; norm_num [p08]
        simp only [hy368, ↓reduceIte]; exact unitInterval.le_one'
      · by_cases hu05 : v cU = p05
        · have hy23 : (y : ℝ) = 0.23 := by rw [← hmul, hu05]; norm_num [p05]
          have hd07 : FuzzyElem.ofFinSupport [(p05, d07), (p08, 1)] p05 = d07 :=
            FuzzyElem.ofFinSupport_apply_of_mem hnodup (List.Mem.head _)
          rw [hu05, hd07]
          simp only [hy23]
          split_ifs with hbad
          · exfalso; norm_num at hbad
          · exact le_rfl
        · have hnot : v cU ∉ ([(p05, d07), (p08, 1)] : List _).map Prod.fst := by
            simp [hu05, hu08]
          rw [FuzzyElem.ofFinSupport_apply_of_notMem hnot]; exact unitInterval.nonneg'
    · exact ((iInf_le _ cCar).trans
        (by rw [hchild_car, FuzzyElem.crisp_of_ne hcar_eq])).trans unitInterval.nonneg'
  have hwit : ∀ (pu deg : unitInterval),
      (pu, deg) ∈ ([(p05, d07), (p08, 1)] : List (unitInterval × unitInterval)) →
      (pu : ℝ) * 0.46 = (y : ℝ) →
      deg ≤ ⨆ (v : roadTripFT.children .root → unitInterval) (_ : (∏ w, v w) = y),
        ⨅ w : roadTripFT.children .root, roadTripFT.fuzzyBottomUp roadTripFuzzyProbs w.1 (v w) := by
    intro pu deg hmem hy_eq
    let v₀ : roadTripFT.children .root → unitInterval := fun w ↦ if w.1 = .u then pu else p46
    have hv₀ : (∏ w, v₀ w) = y := by ext; rw [hprod_val v₀, ← hy_eq]; simp [v₀, cU, cCar, p46]
    refine le_iSup₂_of_le v₀ hv₀ (le_iInf fun ⟨x, hx⟩ ↦ ?_)
    rw [roadTripFT_children_root] at hx
    rcases (by simpa using hx : x = .u ∨ x = .car) with rfl | rfl
    · change deg ≤ roadTripFT.fuzzyBottomUp roadTripFuzzyProbs cU.1 pu
      rw [hchild_u]
      exact (FuzzyElem.ofFinSupport_apply_of_mem hnodup hmem).ge
    · change deg ≤ roadTripFT.fuzzyBottomUp roadTripFuzzyProbs cCar.1 p46
      rw [hchild_car, FuzzyElem.crisp_self]; exact unitInterval.le_one'
  have hsup_eq : (⨆ (v : roadTripFT.children .root → unitInterval) (_ : (∏ w, v w) = y),
      ⨅ w : roadTripFT.children .root, roadTripFT.fuzzyBottomUp roadTripFuzzyProbs w.1 (v w)) =
      if (y : ℝ) = 0.368 then 1 else if (y : ℝ) = 0.23 then d07 else 0 := by
    refine le_antisymm (iSup₂_le hterm_le) ?_
    split_ifs with hy1 hy2
    · exact hwit p08 1 (by simp) (by rw [hy1]; norm_num [p08])
    · exact hwit p05 d07 (by simp) (by rw [hy2]; norm_num [p05])
    · exact unitInterval.nonneg'
  rw [hsup_eq]; split_ifs <;> rfl

/-- Compact finite-support representation
$\widetilde{U}_T(\vec{\mathsf{p}}) = \{0.23 \mapsto 0.7, 0.368 \mapsto 1\}$ on `roadTripFT`. -/
theorem roadTripFT_fuzzyUnreliability_eq_ofFinSupport :
    roadTripFT.fuzzyUnreliability roadTripFuzzyProbs =
      FuzzyElem.ofFinSupport
        [(⟨0.23, by norm_num, by norm_num⟩, ⟨0.7, by norm_num, by norm_num⟩),
         (⟨0.368, by norm_num, by norm_num⟩, 1)] := by
  classical
  refine FuzzyElem.ext fun y ↦ Subtype.ext ?_
  rw [roadTripFT_coe_fuzzyUnreliability, FuzzyElem.ofFinSupport_cons,
    FuzzyElem.ofFinSupport_cons, FuzzyElem.ofFinSupport_nil]
  simp only [Subtype.ext_iff]
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; linarith)

/-! ### 2. Shared-child DAG fault tree: sharpness of tree structure and benchmark non-vacuity -/

/-- Vertices of the shared-child DAG-structured fault tree: top-event `root` (`AND`), intermediate
gates `g₁` (`OR`) and `g₂` (`OR`), and basic events `a`, `s` (shared child of `g₁` and `g₂`), and
`b`. -/
inductive SharedDAGNode | root | g₁ | g₂ | a | s | b
  deriving DecidableEq, Repr

/-- Finite enumeration of `SharedDAGNode`. -/
instance instFintypeSharedDAGNode : Fintype SharedDAGNode where
  elems := {.root, .g₁, .g₂, .a, .s, .b}
  complete x := by cases x <;> simp

/-- Directed arcs of `sharedChildDAG`, where `s` is shared between `g₁` and `g₂`. -/
def sharedDAGAdj : SharedDAGNode → SharedDAGNode → Prop
  | .root, .g₁ | .root, .g₂ | .g₁, .a | .g₁, .s | .g₂, .s | .g₂, .b => True
  | _, _ => False

/-- Gate assignments for `sharedChildDAG`. -/
def sharedDAGGate : SharedDAGNode → GateType
  | .root => .and
  | .g₁ | .g₂ => .or
  | .a | .s | .b => .be

private def sharedDAGRank : SharedDAGNode → ℕ
  | .root => 0
  | .g₁ | .g₂ => 1
  | .a | .s | .b => 2

private lemma sharedDAGRank_lt_of_adj {x y : SharedDAGNode} (h : sharedDAGAdj x y) :
    sharedDAGRank x < sharedDAGRank y := by cases x <;> cases y <;> cases h <;> decide

private lemma sharedDAGRank_lt_of_transGen {x y : SharedDAGNode} (h : TransGen sharedDAGAdj x y) :
    sharedDAGRank x < sharedDAGRank y := by
  induction h with
  | single hadj => exact sharedDAGRank_lt_of_adj hadj
  | tail _ hadj ih => exact ih.trans (sharedDAGRank_lt_of_adj hadj)

/-- Concrete DAG-structured fault tree `sharedChildDAG` in which basic event `s` is shared between
gates `g₁` and `g₂`. -/
def sharedChildDAG : FaultTree SharedDAGNode where
  graph := ⟨sharedDAGAdj⟩
  root := .root
  gateType := sharedDAGGate
  isAcyclic _ hcyc := Nat.lt_irrefl _ (sharedDAGRank_lt_of_transGen hcyc)
  root_reaches x := by
    cases x with
    | root => exact .refl
    | g₁ | g₂ => exact .single trivial
    | a | s => exact @ReflTransGen.head SharedDAGNode _ .root .g₁ _ trivial (.single trivial)
    | b => exact @ReflTransGen.head SharedDAGNode _ .root .g₂ _ trivial (.single trivial)
  gateType_eq_be_iff x := by
    cases x with
    | root => exact ⟨(fun h ↦ nomatch h), fun hsink ↦ (hsink .g₁ trivial).elim⟩
    | g₁ => exact ⟨(fun h ↦ nomatch h), fun hsink ↦ (hsink .a trivial).elim⟩
    | g₂ => exact ⟨(fun h ↦ nomatch h), fun hsink ↦ (hsink .s trivial).elim⟩
    | a | s | b => exact ⟨fun _ y hy ↦ by cases y <;> exact hy, fun _ ↦ rfl⟩

/-- `sharedChildDAG` is DAG-structured (`¬ sharedChildDAG.IsTreeStructured`), witnessed by the two
distinct parents `g₁` and `g₂` of shared basic event `s`. -/
theorem sharedChildDAG_isDAGStructured : sharedChildDAG.IsDAGStructured := by
  rw [sharedChildDAG.isDAGStructured_def, FaultTree.isTreeStructured_iff]; intro hT
  exact SharedDAGNode.noConfusion <|
    hT .s (by simp [sharedChildDAG, sharedDAGAdj] : SharedDAGNode.g₁ ∈ _)
      (by simp [sharedChildDAG, sharedDAGAdj] : SharedDAGNode.g₂ ∈ _)

/-- Basic event `a` of `sharedChildDAG`. -/
def dagBE_a : sharedChildDAG.BasicEvent := ⟨.a, rfl⟩

/-- Shared basic event `s` of `sharedChildDAG`. -/
def dagBE_s : sharedChildDAG.BasicEvent := ⟨.s, rfl⟩

/-- Basic event `b` of `sharedChildDAG`. -/
def dagBE_b : sharedChildDAG.BasicEvent := ⟨.b, rfl⟩

private lemma sharedChildDAG_children_root : sharedChildDAG.children .root = {.g₁, .g₂} := by
  ext x; rw [FaultTree.mem_children_iff]; cases x <;> simp [sharedChildDAG, sharedDAGAdj]

private lemma sharedChildDAG_children_g₁ : sharedChildDAG.children .g₁ = {.a, .s} := by
  ext x; rw [FaultTree.mem_children_iff]; cases x <;> simp [sharedChildDAG, sharedDAGAdj]

private lemma sharedChildDAG_children_g₂ : sharedChildDAG.children .g₂ = {.s, .b} := by
  ext x; rw [FaultTree.mem_children_iff]; cases x <;> simp [sharedChildDAG, sharedDAGAdj]

/-- Top-event structure function of `sharedChildDAG`:
$$S_T(b_a, b_s, b_b) = (b_a \vee b_s) \wedge (b_s \vee b_b).$$ -/
theorem sharedChildDAG_rootStructureFunc (x : sharedChildDAG.StatusVec) :
    sharedChildDAG.rootStructureFunc x =
      ((x dagBE_a || x dagBE_s) && (x dagBE_s || x dagBE_b)) := by
  rw [sharedChildDAG.rootStructureFunc_def, show sharedChildDAG.root = .root from rfl,
    sharedChildDAG.structureFunc_and (hv := rfl) x, sharedChildDAG_children_root,
    Finset.inf_insert, Finset.inf_singleton,
    sharedChildDAG.structureFunc_or (hv := rfl) x, sharedChildDAG_children_g₁,
    Finset.sup_insert, Finset.sup_singleton,
    sharedChildDAG.structureFunc_be (hv := rfl) x, sharedChildDAG.structureFunc_be (hv := rfl) x,
    sharedChildDAG.structureFunc_or (hv := rfl) x, sharedChildDAG_children_g₂,
    Finset.sup_insert, Finset.sup_singleton,
    sharedChildDAG.structureFunc_be (hv := rfl) x, sharedChildDAG.structureFunc_be (hv := rfl) x]
  rfl

private def boolTripleEquivDAGStatusVec : (Bool × Bool × Bool) ≃ sharedChildDAG.StatusVec where
  toFun t
    | ⟨.a, _⟩ => t.1
    | ⟨.s, _⟩ => t.2.1
    | ⟨.b, _⟩ => t.2.2
    | ⟨.root, h⟩ | ⟨.g₁, h⟩ | ⟨.g₂, h⟩ => nomatch h
  invFun x := (x dagBE_a, x dagBE_s, x dagBE_b)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv x := by funext ⟨v, hv⟩; cases v <;> first | rfl | exact nomatch hv

private lemma boolTripleEquiv_a (t : Bool × Bool × Bool) :
    boolTripleEquivDAGStatusVec t dagBE_a = t.1 := rfl
private lemma boolTripleEquiv_s (t : Bool × Bool × Bool) :
    boolTripleEquivDAGStatusVec t dagBE_s = t.2.1 := rfl
private lemma boolTripleEquiv_b (t : Bool × Bool × Bool) :
    boolTripleEquivDAGStatusVec t dagBE_b = t.2.2 := rfl

private lemma sharedChildDAG_univ_basicEvent :
    (Finset.univ : Finset sharedChildDAG.BasicEvent) = {dagBE_a, dagBE_s, dagBE_b} := by
  ext ⟨v, hv⟩
  cases v with
  | root | g₁ | g₂ => exact nomatch hv
  | a | s | b => simp [dagBE_a, dagBE_s, dagBE_b]

/-- Exact crisp unreliability formula for `sharedChildDAG`:
$$U_T(p_a, p_s, p_b) = p_s + (1 - p_s) p_a p_b.$$ -/
theorem sharedChildDAG_coe_unreliability (p : sharedChildDAG.ProbStatusVec) :
    (sharedChildDAG.unreliability p : ℝ) =
      (p dagBE_s : ℝ) + (1 - (p dagBE_s : ℝ)) * (p dagBE_a : ℝ) * (p dagBE_b : ℝ) := by
  rw [sharedChildDAG.coe_unreliability_eq_sum_cutSets_ite p, sharedChildDAG.cutSets_def,
    Finset.sum_filter, ← Equiv.sum_comp boolTripleEquivDAGStatusVec]
  have hprod : ∀ t : Bool × Bool × Bool,
      (∏ v : sharedChildDAG.BasicEvent,
        if boolTripleEquivDAGStatusVec t v then (p v : ℝ) else 1 - (p v : ℝ)) =
      (if t.1 then (p dagBE_a : ℝ) else 1 - (p dagBE_a : ℝ)) *
        ((if t.2.1 then (p dagBE_s : ℝ) else 1 - (p dagBE_s : ℝ)) *
          (if t.2.2 then (p dagBE_b : ℝ) else 1 - (p dagBE_b : ℝ))) := fun t ↦ by
    rw [sharedChildDAG_univ_basicEvent,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    rfl
  simp_rw [sharedChildDAG_rootStructureFunc, hprod,
    boolTripleEquiv_a, boolTripleEquiv_s, boolTripleEquiv_b]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.or_true, Bool.or_false, Bool.and_self,
    Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Crisp probabilities $p_a = 0$, $p_s = 1/2$, $p_b = 0$ witnessing failure of naive bottom-up
evaluation on `sharedChildDAG`. -/
noncomputable def dagSharpnessCrispProbs : sharedChildDAG.ProbStatusVec
  | ⟨.a, _⟩ | ⟨.b, _⟩ => 0
  | ⟨.s, _⟩ => ⟨1 / 2, by norm_num, by norm_num⟩
  | ⟨.root, h⟩ | ⟨.g₁, h⟩ | ⟨.g₂, h⟩ => nomatch h

/-- On `sharedChildDAG`, naive crisp bottom-up computes $1/4$ whereas the true unreliability is
$1/2$, proving `FaultTree.IsTreeStructured` is necessary for crisp bottom-up correctness. -/
theorem sharedChildDAG_crispBottomUp_ne_unreliability :
    sharedChildDAG.crispBottomUp dagSharpnessCrispProbs .root ≠
      sharedChildDAG.unreliability dagSharpnessCrispProbs := by
  have hbu : (sharedChildDAG.crispBottomUp dagSharpnessCrispProbs .root : ℝ) = 1 / 4 := by
    rw [sharedChildDAG.coe_crispBottomUp_and dagSharpnessCrispProbs (hv := rfl),
      sharedChildDAG_children_root, Finset.prod_pair (by decide),
      sharedChildDAG.coe_crispBottomUp_or dagSharpnessCrispProbs (hv := rfl),
      sharedChildDAG_children_g₁, Finset.prod_pair (by decide),
      sharedChildDAG.crispBottomUp_be dagSharpnessCrispProbs (hv := rfl),
      sharedChildDAG.crispBottomUp_be dagSharpnessCrispProbs (hv := rfl),
      sharedChildDAG.coe_crispBottomUp_or dagSharpnessCrispProbs (hv := rfl),
      sharedChildDAG_children_g₂, Finset.prod_pair (by decide),
      sharedChildDAG.crispBottomUp_be dagSharpnessCrispProbs (hv := rfl),
      sharedChildDAG.crispBottomUp_be dagSharpnessCrispProbs (hv := rfl)]
    norm_num [dagSharpnessCrispProbs]
  have hunrel : (sharedChildDAG.unreliability dagSharpnessCrispProbs : ℝ) = 1 / 2 := by
    rw [sharedChildDAG_coe_unreliability]
    norm_num [dagSharpnessCrispProbs, dagBE_a, dagBE_s, dagBE_b]
  intro hEq
  have hreal : (1 / 4 : ℝ) = 1 / 2 := hbu ▸ hunrel ▸ congrArg Subtype.val hEq
  norm_num at hreal

/-- Sharpness of `FaultTree.IsTreeStructured` for fuzzy bottom-up evaluation: on `sharedChildDAG`,
`fuzzyBottomUp` at `.root` differs from `fuzzyUnreliability`. -/
theorem sharedChildDAG_fuzzyBottomUp_ne_fuzzyUnreliability :
    sharedChildDAG.fuzzyBottomUp (fun v ↦ FuzzyElem.crisp (dagSharpnessCrispProbs v)) .root ≠
      sharedChildDAG.fuzzyUnreliability (fun v ↦ FuzzyElem.crisp (dagSharpnessCrispProbs v)) := by
  rw [sharedChildDAG.fuzzyBottomUp_crisp dagSharpnessCrispProbs .root,
    sharedChildDAG.fuzzyUnreliability_crisp dagSharpnessCrispProbs]
  intro hEq
  have hval := congrArg (fun μ : FuzzyElem unitInterval ↦
    μ (sharedChildDAG.unreliability dagSharpnessCrispProbs)) hEq
  rw [FuzzyElem.crisp_self,
    FuzzyElem.crisp_of_ne (Ne.symm sharedChildDAG_crispBottomUp_ne_unreliability)] at hval
  exact zero_ne_one hval

/-- Benchmark symmetric triangular fuzzification $\triangle_{0.8q, q, 1.2q}$ on `unitInterval`
for a baseline probability `q` with `(q : ℝ) ≤ 5 / 6` (ensuring $1.2q \le 1$). -/
noncomputable def symTriProb (q : unitInterval) (hq : (q : ℝ) ≤ 5 / 6) :
    FuzzyElem unitInterval :=
  let rEnd : unitInterval := ⟨1.2 * (q : ℝ), by linarith [q.2.1], by linarith [hq]⟩
  have hbd : (q : ℝ) ≤ (rEnd : ℝ) := by change (q : ℝ) ≤ 1.2 * (q : ℝ); linarith [q.2.1]
  (tri (0.8 * (q : ℝ)) (q : ℝ) (rEnd : ℝ) (by linarith [q.2.1]) hbd).restrictUnitInterval

/-- Extending `symTriProb q hq` to `ℝ` recovers the exact triangular fuzzy number
$\triangle_{0.8q, q, 1.2q}$ because its support $[0.8q, 1.2q]$ is contained in $[0, 1]$. -/
theorem toRealFuzzy_symTriProb (q : unitInterval) (hq : (q : ℝ) ≤ 5 / 6) :
    (symTriProb q hq).toRealFuzzy =
      tri (0.8 * (q : ℝ)) (q : ℝ) (1.2 * (q : ℝ))
        (by linarith [q.2.1]) (by linarith [q.2.1]) := by
  refine FuzzyElem.ext fun t ↦ ?_
  by_cases ht : t ∈ unitInterval
  · rw [FuzzyElem.toRealFuzzy_of_mem _ ht, symTriProb, FuzzyElem.restrictUnitInterval_apply]
  · rw [FuzzyElem.toRealFuzzy_of_notMem _ ht, tri_def]
    refine (FuzzyElem.isSupportedIn_iff.mp
      (isSupportedIn_trap (0.8 * (q : ℝ)) (q : ℝ) (q : ℝ) (1.2 * (q : ℝ))
        (by linarith [q.2.1]) le_rfl (by linarith [q.2.1])) t ?_).symm
    intro hmem
    exact ht ⟨by linarith [q.2.1, hmem.1], by linarith [hq, hmem.2]⟩

/-- Every `symTriProb q hq` defines a regular fuzzy number. -/
theorem isRegular_toRealFuzzy_symTriProb (q : unitInterval) (hq : (q : ℝ) ≤ 5 / 6) :
    (symTriProb q hq).toRealFuzzy.IsRegular := by
  rw [toRealFuzzy_symTriProb]; exact isRegular_tri _ _ _ _ _

/-- Closed-form left $\alpha$-cut endpoint $(0.8 + 0.2\alpha)q$ of `symTriProb q hq` for `0 < α`.
-/
theorem coe_unitLeftEndpoint_symTriProb (q : unitInterval) (hq : (q : ℝ) ≤ 5 / 6)
    {α : unitInterval} (hα : 0 < α) :
    ((symTriProb q hq).unitLeftEndpoint α : ℝ) = (0.8 + 0.2 * (α : ℝ)) * (q : ℝ) := by
  rw [FuzzyElem.coe_unitLeftEndpoint (isRegular_toRealFuzzy_symTriProb q hq) hα]
  have hcut : (symTriProb q hq).toRealFuzzy.alphaCut α =
      Set.Icc (((q : ℝ) - 0.8 * (q : ℝ)) * (α : ℝ) + 0.8 * (q : ℝ))
        (1.2 * (q : ℝ) - (1.2 * (q : ℝ) - (q : ℝ)) * (α : ℝ)) := by
    rw [toRealFuzzy_symTriProb]; exact tri_alphaCut _ _ _ _ _ hα
  obtain ⟨hl, _⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc
    (by nlinarith [q.2.1, α.2.1, α.2.2]) hcut
  rw [← hl]; ring

/-- Closed-form right $\alpha$-cut endpoint $(1.2 - 0.2\alpha)q$ of `symTriProb q hq` for `0 < α`.
-/
theorem coe_unitRightEndpoint_symTriProb (q : unitInterval) (hq : (q : ℝ) ≤ 5 / 6)
    {α : unitInterval} (hα : 0 < α) :
    ((symTriProb q hq).unitRightEndpoint α : ℝ) = (1.2 - 0.2 * (α : ℝ)) * (q : ℝ) := by
  rw [FuzzyElem.coe_unitRightEndpoint (isRegular_toRealFuzzy_symTriProb q hq) hα]
  have hcut : (symTriProb q hq).toRealFuzzy.alphaCut α =
      Set.Icc (((q : ℝ) - 0.8 * (q : ℝ)) * (α : ℝ) + 0.8 * (q : ℝ))
        (1.2 * (q : ℝ) - (1.2 * (q : ℝ) - (q : ℝ)) * (α : ℝ)) := by
    rw [toRealFuzzy_symTriProb]; exact tri_alphaCut _ _ _ _ _ hα
  obtain ⟨_, hr⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc
    (by nlinarith [q.2.1, α.2.1, α.2.2]) hcut
  rw [← hr]; ring

private noncomputable def probHalf : unitInterval :=
  ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

private noncomputable def probQuarter : unitInterval :=
  ⟨1 / 4, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma coe_probHalf : (probHalf : ℝ) = 1 / 2 := rfl
private lemma coe_probQuarter : (probQuarter : ℝ) = 1 / 4 := rfl

/-- Non-degenerate symmetric triangular fuzzy probabilities on `sharedChildDAG` with baseline
probabilities $q_a = 1/2$, $q_s = 1/2$, and $q_b = 1/4$. -/
noncomputable def dagFuzzyProbs : sharedChildDAG.FuzzyProbStatusVec
  | ⟨.a, _⟩ | ⟨.s, _⟩ => symTriProb probHalf (by rw [coe_probHalf]; norm_num)
  | ⟨.b, _⟩ => symTriProb probQuarter (by rw [coe_probQuarter]; norm_num)
  | ⟨.root, h⟩ | ⟨.g₁, h⟩ | ⟨.g₂, h⟩ => nomatch h

private lemma dagFuzzyProbs_a :
    dagFuzzyProbs dagBE_a = symTriProb probHalf (by rw [coe_probHalf]; norm_num) := rfl

private lemma dagFuzzyProbs_s :
    dagFuzzyProbs dagBE_s = symTriProb probHalf (by rw [coe_probHalf]; norm_num) := rfl

private lemma dagFuzzyProbs_b :
    dagFuzzyProbs dagBE_b = symTriProb probQuarter (by rw [coe_probQuarter]; norm_num) := rfl

/-- Regularity of all components of `dagFuzzyProbs`. -/
theorem isRegular_dagFuzzyProbs (v : sharedChildDAG.BasicEvent) :
    (dagFuzzyProbs v).toRealFuzzy.IsRegular := by
  have hv : v ∈ ({dagBE_a, dagBE_s, dagBE_b} : Finset sharedChildDAG.BasicEvent) :=
    sharedChildDAG_univ_basicEvent ▸ Finset.mem_univ v
  rcases (by simpa using hv : v = dagBE_a ∨ v = dagBE_s ∨ v = dagBE_b) with rfl | rfl | rfl
  · rw [dagFuzzyProbs_a]; exact isRegular_toRealFuzzy_symTriProb _ _
  · rw [dagFuzzyProbs_s]; exact isRegular_toRealFuzzy_symTriProb _ _
  · rw [dagFuzzyProbs_b]; exact isRegular_toRealFuzzy_symTriProb _ _

/-- Benchmark $\alpha$-cut level $\alpha = 1/2 \in (0, 1]$. -/
noncomputable def alphaHalf : unitInterval :=
  ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

@[simp]
theorem coe_alphaHalf : (alphaHalf : ℝ) = 1 / 2 := by rfl

private lemma alphaHalf_pos : (0 : unitInterval) < alphaHalf := by
  change (0 : ℝ) < 1 / 2; norm_num

/-- **Intended-domain joint non-vacuity of the DAG $\alpha$-cut theorem**: `sharedChildDAG` equipped
with `dagFuzzyProbs` simultaneously satisfies:
1. genuine non-tree DAG structure (`sharedChildDAG.IsDAGStructured`),
2. regularity of every basic-event fuzzy probability,
3. strict non-degeneracy (`unitLeftEndpoint < unitRightEndpoint`) on every basic event at
   $\alpha = 1/2$, and
4. the exact interval identity for `(sharedChildDAG.fuzzyUnreliability dagFuzzyProbs).alphaCut` with
   strictly separated endpoints $8091 / 16000 < 9889 / 16000$. -/
theorem sharedChildDAG_dagAlgo_nonvacuous :
    sharedChildDAG.IsDAGStructured ∧
      (∀ v : sharedChildDAG.BasicEvent, (dagFuzzyProbs v).toRealFuzzy.IsRegular) ∧
      (∀ v : sharedChildDAG.BasicEvent,
        (dagFuzzyProbs v).unitLeftEndpoint alphaHalf <
          (dagFuzzyProbs v).unitRightEndpoint alphaHalf) ∧
      (sharedChildDAG.fuzzyUnreliability dagFuzzyProbs).alphaCut alphaHalf =
        Set.Icc (sharedChildDAG.unreliability (FaultTree.leftEndpointVec dagFuzzyProbs alphaHalf))
          (sharedChildDAG.unreliability (FaultTree.rightEndpointVec dagFuzzyProbs alphaHalf)) ∧
      (sharedChildDAG.unreliability (FaultTree.leftEndpointVec dagFuzzyProbs alphaHalf) : ℝ) =
        8091 / 16000 ∧
      (sharedChildDAG.unreliability (FaultTree.rightEndpointVec dagFuzzyProbs alphaHalf) : ℝ) =
        9889 / 16000 ∧
      sharedChildDAG.unreliability (FaultTree.leftEndpointVec dagFuzzyProbs alphaHalf) <
        sharedChildDAG.unreliability (FaultTree.rightEndpointVec dagFuzzyProbs alphaHalf) := by
  have hl_unrel :
      (sharedChildDAG.unreliability (FaultTree.leftEndpointVec dagFuzzyProbs alphaHalf) : ℝ) =
        8091 / 16000 := by
    rw [sharedChildDAG_coe_unreliability, FaultTree.leftEndpointVec_apply,
      FaultTree.leftEndpointVec_apply, FaultTree.leftEndpointVec_apply,
      dagFuzzyProbs_s, dagFuzzyProbs_a, dagFuzzyProbs_b,
      coe_unitLeftEndpoint_symTriProb probHalf _ alphaHalf_pos,
      coe_unitLeftEndpoint_symTriProb probQuarter _ alphaHalf_pos,
      coe_probHalf, coe_probQuarter, coe_alphaHalf]
    norm_num
  have hr_unrel :
      (sharedChildDAG.unreliability (FaultTree.rightEndpointVec dagFuzzyProbs alphaHalf) : ℝ) =
        9889 / 16000 := by
    rw [sharedChildDAG_coe_unreliability, FaultTree.rightEndpointVec_apply,
      FaultTree.rightEndpointVec_apply, FaultTree.rightEndpointVec_apply,
      dagFuzzyProbs_s, dagFuzzyProbs_a, dagFuzzyProbs_b,
      coe_unitRightEndpoint_symTriProb probHalf _ alphaHalf_pos,
      coe_unitRightEndpoint_symTriProb probQuarter _ alphaHalf_pos,
      coe_probHalf, coe_probQuarter, coe_alphaHalf]
    norm_num
  refine ⟨sharedChildDAG_isDAGStructured, isRegular_dagFuzzyProbs, ?_,
    sharedChildDAG.fuzzyUnreliability_alphaCut_eq_Icc dagFuzzyProbs isRegular_dagFuzzyProbs
      alphaHalf_pos,
    hl_unrel, hr_unrel, ?_⟩
  · intro v
    have hv : v ∈ ({dagBE_a, dagBE_s, dagBE_b} : Finset sharedChildDAG.BasicEvent) :=
      sharedChildDAG_univ_basicEvent ▸ Finset.mem_univ v
    rcases (by simpa using hv : v = dagBE_a ∨ v = dagBE_s ∨ v = dagBE_b) with rfl | rfl | rfl
    · rw [← Subtype.coe_lt_coe, dagFuzzyProbs_a,
        coe_unitLeftEndpoint_symTriProb probHalf _ alphaHalf_pos,
        coe_unitRightEndpoint_symTriProb probHalf _ alphaHalf_pos, coe_probHalf, coe_alphaHalf]
      norm_num
    · rw [← Subtype.coe_lt_coe, dagFuzzyProbs_s,
        coe_unitLeftEndpoint_symTriProb probHalf _ alphaHalf_pos,
        coe_unitRightEndpoint_symTriProb probHalf _ alphaHalf_pos, coe_probHalf, coe_alphaHalf]
      norm_num
    · rw [← Subtype.coe_lt_coe, dagFuzzyProbs_b,
        coe_unitLeftEndpoint_symTriProb probQuarter _ alphaHalf_pos,
        coe_unitRightEndpoint_symTriProb probQuarter _ alphaHalf_pos,
        coe_probQuarter, coe_alphaHalf]
      norm_num
  · rw [← Subtype.coe_lt_coe, hl_unrel, hr_unrel]; norm_num

/-- Non-symmetry (skewness) of fuzzy unreliability under symmetric triangular inputs: although every
basic event of `sharedChildDAG` is equipped with a symmetric triangular fuzzy number
$\triangle_{0.8q_v, q_v, 1.2q_v}$, the $\alpha = 1/2$ interval of `fuzzyUnreliability` is asymmetric
around its modal value $9 / 16$ at $\alpha = 1$ ($9 / 16 - 8091 / 16000 = 909 / 16000 \ne
889 / 16000 = 9889 / 16000 - 9 / 16$). -/
theorem sharedChildDAG_fuzzyUnreliability_skew :
    let uModal :=
      (sharedChildDAG.fuzzyUnreliability dagFuzzyProbs).unitLeftEndpoint (1 : unitInterval)
    let uLeft := (sharedChildDAG.fuzzyUnreliability dagFuzzyProbs).unitLeftEndpoint alphaHalf
    let uRight := (sharedChildDAG.fuzzyUnreliability dagFuzzyProbs).unitRightEndpoint alphaHalf
    (uModal : ℝ) = 9 / 16 ∧
      (uModal : ℝ) - (uLeft : ℝ) ≠ (uRight : ℝ) - (uModal : ℝ) := by
  dsimp only
  rw [sharedChildDAG.unitLeftEndpoint_fuzzyUnreliability dagFuzzyProbs
      isRegular_dagFuzzyProbs zero_lt_one,
    sharedChildDAG.unitLeftEndpoint_fuzzyUnreliability dagFuzzyProbs
      isRegular_dagFuzzyProbs alphaHalf_pos,
    sharedChildDAG.unitRightEndpoint_fuzzyUnreliability dagFuzzyProbs
      isRegular_dagFuzzyProbs alphaHalf_pos]
  have hm : (sharedChildDAG.unreliability (FaultTree.leftEndpointVec dagFuzzyProbs 1) : ℝ) =
      9 / 16 := by
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [sharedChildDAG_coe_unreliability, FaultTree.leftEndpointVec_apply,
      FaultTree.leftEndpointVec_apply, FaultTree.leftEndpointVec_apply,
      dagFuzzyProbs_s, dagFuzzyProbs_a, dagFuzzyProbs_b,
      coe_unitLeftEndpoint_symTriProb probHalf _ zero_lt_one,
      coe_unitLeftEndpoint_symTriProb probQuarter _ zero_lt_one,
      coe_probHalf, coe_probQuarter, h1]
    norm_num
  have hlr := sharedChildDAG_dagAlgo_nonvacuous
  rw [hm, hlr.2.2.2.2.1, hlr.2.2.2.2.2.1]
  exact ⟨rfl, by norm_num⟩

end Papers.arxiv_2507_02886
