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


public import Papers.arxiv_2507_02886.AlphaCut
public import Papers.arxiv_2507_02886.CrispReliability

import Mathlib.Tactic
import Mathlib.Topology.Order.ProjIcc

/-!
# Fuzzy Fault Trees, Bottom-Up Calculation, and Alpha-Cut Algorithms

This module formalizes the core fuzzy fault tree definitions, the tree-structured bottom-up
algorithm, and the general DAG-structured $\alpha$-cut endpoint algorithm from *Fuzzy Fault Trees:
the Fast and the Formal* (`arXiv:2507.02886v2`) under standard Lean axioms:

1. **Fuzzy probabilistic status vectors, fuzzy unreliability, and fuzzy fault trees**:
   unit-interval $\alpha$-cut endpoint projections `FuzzyElem.unitLeftEndpoint` and
   `FuzzyElem.unitRightEndpoint`, `FaultTree.FuzzyProbStatusVec`, node-level and subtree-restricted
   fuzzy unreliabilities `FaultTree.fuzzyNodeUnreliability` and
   `FaultTree.restrictedFuzzyNodeUnreliability`, top-event fuzzy unreliability
   `FaultTree.fuzzyUnreliability` ($\widetilde{U}_T(\vec{\mathsf{p}})$), crisp conservative
   extension `FaultTree.fuzzyUnreliability_crisp`, and `FuzzyFaultTree`.
2. **Fuzzy bottom-up evaluation on tree-structured fault trees**:
   recursive Zadeh-extended gate propagation `FaultTree.fuzzyBottomUp`, compatibility with real
   fuzzy subtraction and product (`FaultTree.toRealFuzzy_fuzzyBottomUp_or`,
   `FaultTree.toRealFuzzy_fuzzyBottomUp_and`), crisp recovery `FaultTree.fuzzyBottomUp_crisp`, and
   unconditional exactness at the root on tree-structured fault trees
   (`FaultTree.IsTreeStructured.fuzzyBottomUp_root_eq_fuzzyUnreliability`).
3. **Discretized $\alpha$-cut grids and endpoint algorithms for general DAG-structured FTs**:
   uniform $\alpha$-cut grid `alphaCutGrid`, endpoint probability vectors
   `FaultTree.leftEndpointVec` and `FaultTree.rightEndpointVec`, level-wise $\alpha$-cut exactness
   of `FaultTree.fuzzyBottomUp` via `FaultTree.crispBottomUp` on tree-structured fault trees, exact
   endpoint interval representation of fuzzy unreliability on arbitrary fault trees
   (`FaultTree.fuzzyUnreliability_alphaCut_eq_Icc`), regularity preservation
   (`FaultTree.isRegular_toRealFuzzy_fuzzyUnreliability`), and black-box lifting of arbitrary crisp
   unreliability algorithms (`FaultTree.fuzzyUnreliability_alphaCut_of_crispAlg`).

## Main declarations

`FuzzyElem.unitLeftEndpoint`, `FuzzyElem.unitRightEndpoint`,
`zadehExt_unitInterval_alphaCut_eq_Icc_of_monotone`, `FaultTree.FuzzyProbStatusVec`,
`FaultTree.fuzzyNodeUnreliability`, `FaultTree.restrictedFuzzyNodeUnreliability`,
`FaultTree.fuzzyUnreliability`, `FuzzyFaultTree`, `FuzzyFaultTree.unreliability`,
`FaultTree.fuzzyBottomUp`, `FaultTree.toRealFuzzy_fuzzyBottomUp_or`,
`FaultTree.toRealFuzzy_fuzzyBottomUp_and`, `FaultTree.IsTreeStructured.fuzzyBottomUp_eq_restricted`,
`FaultTree.IsTreeStructured.fuzzyBottomUp_root_eq_fuzzyUnreliability`, `alphaCutGrid`,
`FaultTree.leftEndpointVec`, `FaultTree.rightEndpointVec`,
`FaultTree.IsTreeStructured.fuzzyBottomUp_alphaCut_eq_Icc`,
`FaultTree.fuzzyUnreliability_alphaCut_eq_Icc`,
`FaultTree.isRegular_toRealFuzzy_fuzzyUnreliability`,
`FaultTree.fuzzyUnreliability_alphaCut_of_crispAlg`.

## Source correspondence

- `sections/fuzzy_unreliability.tex`,
  `\label{eq:fuzzy_unreliability}`: `FaultTree.FuzzyProbStatusVec`, `FaultTree.fuzzyUnreliability`,
  `FaultTree.fuzzyUnreliability_apply`, `FuzzyFaultTree`.
- `sections/calculation.tex` & `sections/appendix.tex`:
  `FaultTree.fuzzyBottomUp`, `FaultTree.IsTreeStructured.fuzzyBottomUp_root_eq_fuzzyUnreliability`,
  `alphaCutGrid`, `FaultTree.IsTreeStructured.fuzzyBottomUp_alphaCut_eq_Icc`,
  `FaultTree.leftEndpointVec`, `FaultTree.rightEndpointVec`,
  `FaultTree.fuzzyUnreliability_alphaCut_eq_Icc`,
  `FaultTree.isRegular_toRealFuzzy_fuzzyUnreliability`,
  `FaultTree.fuzzyUnreliability_alphaCut_of_crispAlg`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_02886

/-! ### 1. Fuzzy probabilistic status vectors, fuzzy unreliability, and fuzzy fault trees -/

/-- Extending a fuzzy element of `unitInterval` by zero outside `[0, 1]` yields a fuzzy number
supported in `unitInterval`. -/
theorem isSupportedIn_toRealFuzzy (μ : FuzzyElem unitInterval) :
    μ.toRealFuzzy.IsSupportedIn unitInterval :=
  FuzzyElem.isSupportedIn_iff.mpr fun _ ht ↦ μ.toRealFuzzy_of_notMem ht

/-- Positive $\alpha$-cuts of `μ.toRealFuzzy` are the `Subtype.val` images of `μ.alphaCut α`. -/
theorem alphaCut_toRealFuzzy (μ : FuzzyElem unitInterval) {α : unitInterval} (hα : 0 < α) :
    μ.toRealFuzzy.alphaCut α = Subtype.val '' μ.alphaCut α := by
  ext t; constructor
  · intro ht
    have htI := FuzzyElem.alphaCut_subset_of_isSupportedIn (isSupportedIn_toRealFuzzy μ) hα ht
    exact ⟨⟨t, htI⟩, by simpa [FuzzyElem.mem_alphaCut_iff, FuzzyElem.toRealFuzzy_of_mem _ htI]
      using ht, rfl⟩
  · rintro ⟨x, hx, rfl⟩; simpa [FuzzyElem.mem_alphaCut_iff] using hx

/-- `μ.toRealFuzzy` is regular if and only if every positive $\alpha$-cut of `μ` is a nonempty
closed interval `Set.Icc l r` in `unitInterval` (since support in `[0, 1]` automatically satisfies
boundedness). -/
theorem toRealFuzzy_isRegular_iff (μ : FuzzyElem unitInterval) :
    μ.toRealFuzzy.IsRegular ↔
      ∀ α : unitInterval, 0 < α → ∃ l r : unitInterval, l ≤ r ∧ μ.alphaCut α = Set.Icc l r := by
  rw [FuzzyElem.isRegular_iff]; constructor
  · rintro ⟨hcuts, _⟩ α hα; obtain ⟨l, r, hlr, hEq⟩ := hcuts α hα
    have hsub : Set.Icc l r ⊆ unitInterval :=
      hEq ▸ FuzzyElem.alphaCut_subset_of_isSupportedIn (isSupportedIn_toRealFuzzy μ) hα
    refine ⟨⟨l, hsub ⟨le_rfl, hlr⟩⟩, ⟨r, hsub ⟨hlr, le_rfl⟩⟩, Subtype.mk_le_mk.mpr hlr, ?_⟩
    ext x; have hx : (x : ℝ) ∈ μ.toRealFuzzy.alphaCut α ↔ x ∈ μ.alphaCut α := by simp
    rw [← hx, hEq, Set.mem_Icc, Set.mem_Icc]; rfl
  · intro hcuts
    refine ⟨fun α hα ↦ ?_, (Metric.isBounded_Icc (0 : ℝ) 1).subset fun t ht ↦ ?_⟩
    · obtain ⟨l, r, hlr, hEq⟩ := hcuts α hα
      refine ⟨l.1, r.1, hlr, ?_⟩; rw [alphaCut_toRealFuzzy μ hα, hEq]; ext t
      exact ⟨fun ⟨x, hx, hxt⟩ ↦ hxt ▸ ⟨hx.1, hx.2⟩,
        fun ⟨hlt, htr⟩ ↦ ⟨⟨t, l.2.1.trans hlt, htr.trans r.2.2⟩, ⟨hlt, htr⟩, rfl⟩⟩
    · by_contra htI; exact ht (μ.toRealFuzzy_of_notMem htI)

/-- Left endpoint $\inf \mu^{(\alpha)}$ of the $\alpha$-cut of a fuzzy element of `unitInterval`. -/
noncomputable def FuzzyElem.unitLeftEndpoint (μ : FuzzyElem unitInterval)
    (α : unitInterval) : unitInterval := sInf (μ.alphaCut α)

/-- Right endpoint $\sup \mu^{(\alpha)}$ of the $\alpha$-cut of a fuzzy element of `unitInterval`.
-/
noncomputable def FuzzyElem.unitRightEndpoint (μ : FuzzyElem unitInterval)
    (α : unitInterval) : unitInterval := sSup (μ.alphaCut α)

/-- Real coercion of `FuzzyElem.unitLeftEndpoint` on regular fuzzy probabilities at `0 < α`. -/
theorem FuzzyElem.coe_unitLeftEndpoint {μ : FuzzyElem unitInterval}
    (hμ : μ.toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    (μ.unitLeftEndpoint α : ℝ) = μ.toRealFuzzy.leftEndpoint α := by
  obtain ⟨l, r, hlr, hEq⟩ := (toRealFuzzy_isRegular_iff μ).mp hμ α hα
  rw [FuzzyElem.unitLeftEndpoint, Set.Icc.coe_sInf zero_le_one (hEq ▸ ⟨l, le_rfl, hlr⟩),
    ← alphaCut_toRealFuzzy μ hα, FuzzyElem.leftEndpoint_def]

/-- Real coercion of `FuzzyElem.unitRightEndpoint` on regular fuzzy probabilities at `0 < α`. -/
theorem FuzzyElem.coe_unitRightEndpoint {μ : FuzzyElem unitInterval}
    (hμ : μ.toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    (μ.unitRightEndpoint α : ℝ) = μ.toRealFuzzy.rightEndpoint α := by
  obtain ⟨l, r, hlr, hEq⟩ := (toRealFuzzy_isRegular_iff μ).mp hμ α hα
  rw [FuzzyElem.unitRightEndpoint, Set.Icc.coe_sSup zero_le_one (hEq ▸ ⟨l, le_rfl, hlr⟩),
    ← alphaCut_toRealFuzzy μ hα, FuzzyElem.rightEndpoint_def]

/-- Ordering `unitLeftEndpoint ≤ unitRightEndpoint` on regular fuzzy probabilities at `0 < α`. -/
theorem FuzzyElem.unitLeftEndpoint_le_unitRightEndpoint {μ : FuzzyElem unitInterval}
    (hμ : μ.toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    μ.unitLeftEndpoint α ≤ μ.unitRightEndpoint α := by
  rw [← Subtype.coe_le_coe, FuzzyElem.coe_unitLeftEndpoint hμ hα,
    FuzzyElem.coe_unitRightEndpoint hμ hα]
  exact hμ.leftEndpoint_le_rightEndpoint hα

/-- Positive $\alpha$-cut interval formula `μ.alphaCut α = Set.Icc (μ.unitLeftEndpoint α)
(μ.unitRightEndpoint α)` on regular fuzzy probabilities. -/
theorem FuzzyElem.unitInterval_alphaCut_eq_Icc {μ : FuzzyElem unitInterval}
    (hμ : μ.toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    μ.alphaCut α = Set.Icc (μ.unitLeftEndpoint α) (μ.unitRightEndpoint α) := by
  ext x; have hx : (x : ℝ) ∈ μ.toRealFuzzy.alphaCut α ↔ x ∈ μ.alphaCut α := by simp
  rw [← hx, hμ.alphaCut_eq_Icc hα, Set.mem_Icc, Set.mem_Icc,
    ← FuzzyElem.coe_unitLeftEndpoint hμ hα, ← FuzzyElem.coe_unitRightEndpoint hμ hα]; rfl

/-- Unit-interval specialization of `zadehExt_alphaCut_eq_Icc_of_monotone` for continuous monotone
maps `U : (ι → unitInterval) → unitInterval`. -/
theorem zadehExt_unitInterval_alphaCut_eq_Icc_of_monotone {ι : Type*} [Finite ι]
    {p : ι → FuzzyElem unitInterval} (hreg : ∀ i, (p i).toRealFuzzy.IsRegular)
    {U : (ι → unitInterval) → unitInterval} (hcont : Continuous U) (hmono : Monotone U)
    {α : unitInterval} (hα : 0 < α) :
    (zadehExt U p).alphaCut α =
      Set.Icc (U fun i ↦ (p i).unitLeftEndpoint α) (U fun i ↦ (p i).unitRightEndpoint α) := by
  let f : (ι → unitInterval) → ℝ := fun v ↦ (U v : ℝ)
  have hf_cont : Continuous f := continuous_subtype_val.comp hcont
  have hsupp : ∀ i, (p i).toRealFuzzy.IsSupportedIn unitInterval :=
    fun i ↦ isSupportedIn_toRealFuzzy (p i)
  have hEq := zadehExt_alphaCut_eq_Icc_of_monotone isClosed_Icc hreg hsupp hf_cont
    (fun _ _ huv ↦ hmono huv) hα
  have hrest : (fun i ↦ (p i).toRealFuzzy.restrictSet unitInterval) = p :=
    funext fun i ↦ FuzzyElem.restrictSet_toRealFuzzy_unitInterval (p i)
  have hl : (fun i ↦ (p i).toRealFuzzy.leftEndpointIn (hreg i) (hsupp i) hα) =
      fun i ↦ (p i).unitLeftEndpoint α :=
    funext fun i ↦ Subtype.ext <|
      (FuzzyElem.coe_leftEndpointIn (hreg i) (hsupp i) hα).trans
        (FuzzyElem.coe_unitLeftEndpoint (hreg i) hα).symm
  have hr : (fun i ↦ (p i).toRealFuzzy.rightEndpointIn (hreg i) (hsupp i) hα) =
      fun i ↦ (p i).unitRightEndpoint α :=
    funext fun i ↦ Subtype.ext <|
      (FuzzyElem.coe_rightEndpointIn (hreg i) (hsupp i) hα).trans
        (FuzzyElem.coe_unitRightEndpoint (hreg i) hα).symm
  rw [hrest, hl, hr] at hEq
  ext y
  have hy : (y : ℝ) ∈ (zadehExt f p).alphaCut α ↔ y ∈ (zadehExt U p).alphaCut α := by
    simp only [FuzzyElem.mem_alphaCut_iff, zadehExt_apply, f, Subtype.ext_iff]
  rw [← hy, hEq, Set.mem_Icc, Set.mem_Icc]; rfl

private lemma iSup_eq_one_of_isRegular {μ : FuzzyElem unitInterval}
    (hμ : μ.toRealFuzzy.IsRegular) : (⨆ a : unitInterval, μ a) = 1 := by
  obtain ⟨l, r, hlr, hEq⟩ := (toRealFuzzy_isRegular_iff μ).mp hμ 1 zero_lt_one
  have hl : 1 ≤ μ l := FuzzyElem.mem_alphaCut_iff.mp (hEq ▸ Set.left_mem_Icc.mpr hlr)
  exact le_antisymm unitInterval.le_one' (hl.trans (le_iSup μ l))

namespace FaultTree

section FuzzyUnreliability
variable {V : Type*} [Fintype V]

/-- A fuzzy probabilistic status vector $\vec{\mathsf{p}} \in \mathbf{F}([0, 1])^{\mathrm{BE}_T}$
assigning a fuzzy probability on `unitInterval` to each basic event of `T`. -/
abbrev FuzzyProbStatusVec (T : FaultTree V) : Type _ := T.BasicEvent → FuzzyElem unitInterval

/-- Node-level fuzzy unreliability at vertex `v`, obtained by applying Zadeh's extension principle
to `T.nodeUnreliability v`. -/
noncomputable def fuzzyNodeUnreliability (T : FaultTree V) (v : V) (p : T.FuzzyProbStatusVec) :
    FuzzyElem unitInterval :=
  zadehExt (T.nodeUnreliability v) p

/-- Definitional unfolding of `FaultTree.fuzzyNodeUnreliability`. -/
theorem fuzzyNodeUnreliability_def (T : FaultTree V) (v : V) (p : T.FuzzyProbStatusVec) :
    T.fuzzyNodeUnreliability v p = zadehExt (T.nodeUnreliability v) p := by rfl

/-- Explicit membership formula for `FaultTree.fuzzyNodeUnreliability`. -/
@[simp, grind =]
theorem fuzzyNodeUnreliability_apply (T : FaultTree V) (v : V) (p : T.FuzzyProbStatusVec)
    (y : unitInterval) :
    T.fuzzyNodeUnreliability v p y =
      ⨆ (q : T.ProbStatusVec) (_ : T.nodeUnreliability v q = y), ⨅ u : T.BasicEvent, p u (q u) := by
  rw [fuzzyNodeUnreliability_def, zadehExt_apply]

/-- Subtree-restricted fuzzy node unreliability at `v`, applying Zadeh's extension principle to
`T.restrictedNodeUnreliability v` over descendant basic events `T.descendantBE v`. -/
noncomputable def restrictedFuzzyNodeUnreliability (T : FaultTree V) (v : V)
    (q : T.descendantBE v → FuzzyElem unitInterval) : FuzzyElem unitInterval :=
  zadehExt (T.restrictedNodeUnreliability v) q

/-- Definitional unfolding of `FaultTree.restrictedFuzzyNodeUnreliability`. -/
theorem restrictedFuzzyNodeUnreliability_def (T : FaultTree V) (v : V)
    (q : T.descendantBE v → FuzzyElem unitInterval) :
    T.restrictedFuzzyNodeUnreliability v q = zadehExt (T.restrictedNodeUnreliability v) q := by rfl

/-- Explicit membership formula for `FaultTree.restrictedFuzzyNodeUnreliability`. -/
@[simp, grind =]
theorem restrictedFuzzyNodeUnreliability_apply (T : FaultTree V) (v : V)
    (q : T.descendantBE v → FuzzyElem unitInterval) (y : unitInterval) :
    T.restrictedFuzzyNodeUnreliability v q y =
      ⨆ (r : T.descendantBE v → unitInterval) (_ : T.restrictedNodeUnreliability v r = y),
        ⨅ u : T.descendantBE v, q u (r u) := by
  rw [restrictedFuzzyNodeUnreliability_def, zadehExt_apply]

/-- Top-event fuzzy unreliability $\widetilde{U}_T(\vec{\mathsf{p}})$ of a fault tree `T`, defined
as the Zadeh extension of the crisp system unreliability `T.unreliability`. -/
noncomputable def fuzzyUnreliability (T : FaultTree V) (p : T.FuzzyProbStatusVec) :
    FuzzyElem unitInterval :=
  zadehExt T.unreliability p

/-- Definitional unfolding of `FaultTree.fuzzyUnreliability`. -/
theorem fuzzyUnreliability_def (T : FaultTree V) (p : T.FuzzyProbStatusVec) :
    T.fuzzyUnreliability p = zadehExt T.unreliability p := by rfl

/-- Explicit sup-min membership degree formula for $\widetilde{U}_T(\vec{\mathsf{p}})[y]$:
$$\widetilde{U}_T(\vec{\mathsf{p}})[y] =
  \sup \left\{ \min_{v \in \mathrm{BE}_T} \mathsf{p}_v[q_v] \;\middle|\;
    \vec{q} \in [0, 1]^{\mathrm{BE}_T},\; U_T(\vec{q}) = y \right\}.$$ -/
@[simp, grind =]
theorem fuzzyUnreliability_apply (T : FaultTree V) (p : T.FuzzyProbStatusVec) (y : unitInterval) :
    T.fuzzyUnreliability p y =
      ⨆ (q : T.ProbStatusVec) (_ : T.unreliability q = y), ⨅ v : T.BasicEvent, p v (q v) := by
  rw [fuzzyUnreliability_def, zadehExt_apply]

/-- Top-event fuzzy unreliability agrees with node-level fuzzy unreliability at `T.root`. -/
theorem fuzzyUnreliability_eq_fuzzyNodeUnreliability_root (T : FaultTree V)
    (p : T.FuzzyProbStatusVec) :
    T.fuzzyUnreliability p = T.fuzzyNodeUnreliability T.root p := by
  rw [fuzzyUnreliability_def, fuzzyNodeUnreliability_def]
  exact congrArg (fun f ↦ zadehExt f p) (funext T.unreliability_eq_nodeUnreliability_root)

/-- Conservative extension of crisp unreliability: equipping every basic event `v` with the crisp
fuzzy probability `FuzzyElem.crisp (q v)` yields `FuzzyElem.crisp (T.unreliability q)`. -/
@[simp]
theorem fuzzyUnreliability_crisp (T : FaultTree V) (q : T.ProbStatusVec) :
    T.fuzzyUnreliability (fun v ↦ FuzzyElem.crisp (q v)) = FuzzyElem.crisp (T.unreliability q) := by
  rw [fuzzyUnreliability_def, zadehExt_crisp]

/-- At `T.root`, subtree-restricted fuzzy node unreliability unconditionally equals
`T.fuzzyUnreliability p` for every fuzzy probabilistic status vector `p`, with no normalization or
regularity assumption needed because `T.descendantBE T.root` exhausts all basic events. -/
theorem restrictedFuzzyNodeUnreliability_root_eq_fuzzyUnreliability (T : FaultTree V)
    (p : T.FuzzyProbStatusVec) :
    T.restrictedFuzzyNodeUnreliability T.root (fun u ↦ p u.1) = T.fuzzyUnreliability p := by
  rw [restrictedFuzzyNodeUnreliability_def, fuzzyUnreliability_def]
  let e := T.basicEventEquivDescendantBERoot
  have hre := zadehExt_reindex e (T.restrictedNodeUnreliability T.root) (fun u ↦ p u.1)
  have hfun : (fun q : T.ProbStatusVec ↦ T.restrictedNodeUnreliability T.root (q ∘ e.symm)) =
      T.unreliability := funext fun q ↦ by
    have hq : q ∘ e.symm = fun u ↦ q u.1 :=
      funext fun u ↦ congrArg q (T.basicEventEquivDescendantBERoot_symm_apply u)
    rw [hq, ← T.nodeUnreliability_eq_restrictedNodeUnreliability T.root q,
      ← T.unreliability_eq_nodeUnreliability_root q]
  have hp : (fun b : T.BasicEvent ↦ p (e b).1) = p := funext fun b ↦
    congrArg p
      ((T.basicEventEquivDescendantBERoot_symm_apply (e b)).symm.trans (e.symm_apply_apply b))
  rw [hfun, hp] at hre
  exact hre.symm

/-- Whenever every basic event outside `T.descendantBE v` has supremum membership degree `1`,
`T.fuzzyNodeUnreliability v p` agrees with `T.restrictedFuzzyNodeUnreliability v (fun u ↦ p u.1)`.
-/
theorem fuzzyNodeUnreliability_eq_restricted_of_iSup_eq_one (T : FaultTree V) (v : V)
    {p : T.FuzzyProbStatusVec}
    (hp : ∀ w ∉ T.descendantBE v, (⨆ a : unitInterval, p w a) = 1) :
    T.fuzzyNodeUnreliability v p = T.restrictedFuzzyNodeUnreliability v (fun u ↦ p u.1) := by
  refine FuzzyElem.ext fun y ↦ le_antisymm ?_ ?_
  · rw [fuzzyNodeUnreliability_apply, restrictedFuzzyNodeUnreliability_apply]
    refine iSup₂_le fun q hq ↦ ?_
    have hq' := (T.nodeUnreliability_eq_restrictedNodeUnreliability v q).symm.trans hq
    exact le_iSup₂_of_le (fun u ↦ q u.1) hq' (le_iInf fun u ↦ iInf_le (fun w ↦ p w (q w)) u.1)
  · rw [restrictedFuzzyNodeUnreliability_apply]
    refine iSup₂_le fun r hr ↦ ?_
    set L : unitInterval := ⨅ u : T.descendantBE v, p u.1 (r u)
    set R : unitInterval := T.fuzzyNodeUnreliability v p y
    by_contra hlt; push Not at hlt
    have hRL : (R : ℝ) < (L : ℝ) := hlt
    let β : unitInterval := ⟨((R : ℝ) + (L : ℝ)) / 2,
      by linarith [R.2.1, L.2.1], by linarith [R.2.2, L.2.2]⟩
    have hRβ : R < β := by change (R : ℝ) < ((R : ℝ) + (L : ℝ)) / 2; linarith
    have hβL : β < L := by change ((R : ℝ) + (L : ℝ)) / 2 < (L : ℝ); linarith
    have hex : ∀ w : T.BasicEvent, w ∉ T.descendantBE v → ∃ a : unitInterval, β < p w a :=
      fun w hw ↦ lt_iSup_iff.mp (hp w hw ▸ hβL.trans_le unitInterval.le_one')
    choose a ha using hex
    let q : T.ProbStatusVec := fun w ↦
      @dite unitInterval (w ∈ T.descendantBE v) (Classical.dec _) (fun hw ↦ r ⟨w, hw⟩) (a w)
    have hqr : (fun u : T.descendantBE v ↦ q u.1) = r :=
      funext fun u ↦ dite_eq_left (t := fun hw ↦ r ⟨u.1, hw⟩) u.2
    have hqy : T.nodeUnreliability v q = y := by
      rw [T.nodeUnreliability_eq_restrictedNodeUnreliability v q, hqr, hr]
    have hβq : β ≤ ⨅ w : T.BasicEvent, p w (q w) := le_iInf fun w ↦ by
      by_cases hw : w ∈ T.descendantBE v
      · rw [show q w = r ⟨w, hw⟩ from dite_eq_left (t := fun h ↦ r ⟨w, h⟩) hw]
        exact hβL.le.trans (iInf_le (fun u : T.descendantBE v ↦ p u.1 (r u)) ⟨w, hw⟩)
      · rw [show q w = a w hw from dite_eq_right (e := a w) hw]
        exact (ha w hw).le
    have hleR : ⨅ w : T.BasicEvent, p w (q w) ≤ R := by
      change _ ≤ T.fuzzyNodeUnreliability v p y
      rw [fuzzyNodeUnreliability_apply]; exact le_iSup₂_of_le q hqy le_rfl
    exact not_lt_of_ge (hβq.trans hleR) hRβ

/-- When all basic-event fuzzy probabilities are regular fuzzy numbers, `T.fuzzyNodeUnreliability`
agrees with `T.restrictedFuzzyNodeUnreliability` at every node `v`. -/
theorem fuzzyNodeUnreliability_eq_restricted_of_isRegular (T : FaultTree V) (v : V)
    {p : T.FuzzyProbStatusVec} (hreg : ∀ w : T.BasicEvent, (p w).toRealFuzzy.IsRegular) :
    T.fuzzyNodeUnreliability v p = T.restrictedFuzzyNodeUnreliability v (fun u ↦ p u.1) :=
  T.fuzzyNodeUnreliability_eq_restricted_of_iSup_eq_one v
    fun w _ ↦ iSup_eq_one_of_isRegular (hreg w)

end FuzzyUnreliability
end FaultTree

/-- A fuzzy fault tree $(T, \vec{\mathsf{p}})$ on a finite vertex type `V`, bundling a static fault
tree `tree` with a fuzzy probabilistic status vector `probs`. -/
@[ext]
structure FuzzyFaultTree (V : Type*) [Fintype V] where
  /-- Underlying static fault tree. -/
  tree : FaultTree V
  /-- Assignment of a fuzzy failure probability on `unitInterval` to each basic event of `tree`. -/
  probs : tree.FuzzyProbStatusVec

namespace FuzzyFaultTree

/-- Fuzzy system unreliability $\widetilde{U}_T(\vec{\mathsf{p}})$ of a fuzzy fault tree `F`. -/
noncomputable def unreliability {V : Type*} [Fintype V] (F : FuzzyFaultTree V) :
    FuzzyElem unitInterval :=
  F.tree.fuzzyUnreliability F.probs

/-- Definitional unfolding of `FuzzyFaultTree.unreliability`. -/
theorem unreliability_def {V : Type*} [Fintype V] (F : FuzzyFaultTree V) :
    F.unreliability = F.tree.fuzzyUnreliability F.probs := by rfl

/-- Membership degree evaluation of `FuzzyFaultTree.unreliability`. -/
@[simp, grind =]
theorem unreliability_apply {V : Type*} [Fintype V] (F : FuzzyFaultTree V) (y : unitInterval) :
    F.unreliability y =
      ⨆ (q : F.tree.ProbStatusVec) (_ : F.tree.unreliability q = y),
        ⨅ v : F.tree.BasicEvent, F.probs v (q v) := by
  rw [unreliability_def, FaultTree.fuzzyUnreliability_apply]

end FuzzyFaultTree

/-! ### 2. Fuzzy bottom-up evaluation on tree-structured fault trees -/

private lemma fuzzyUnitCompl_zadehExt {ι : Type*} {X : ι → Type*}
    (f : (∀ i, X i) → unitInterval) (x : ∀ i, FuzzyElem (X i)) :
    fuzzyUnitCompl (zadehExt f x) = zadehExt (fun v ↦ unitInterval.symm (f v)) x := by
  refine FuzzyElem.ext fun z ↦ ?_
  rw [fuzzyUnitCompl_apply, zadehExt_apply, zadehExt_apply]
  refine le_antisymm
    (iSup₂_le fun v hv ↦ le_iSup₂_of_le v (by rw [hv, unitInterval.symm_symm]) le_rfl)
    (iSup₂_le fun v hv ↦ le_iSup₂_of_le v (by rw [← hv, unitInterval.symm_symm]) le_rfl)

namespace FaultTree

section FuzzyBottomUp
variable {V : Type*} [Fintype V]

/-- Recursive fuzzy bottom-up probability propagation on a fault tree `T`, assigning `p ⟨v, hv⟩` at
basic events,
$1 \;\widetilde{-}\; \widetilde{\prod}_{w \in ch(v)} (1 \;\widetilde{-}\; \mathsf{p}_w)$
at `OR` gates, and $\widetilde{\prod}_{w \in ch(v)} \mathsf{p}_w$ at `AND` gates. -/
noncomputable def fuzzyBottomUp (T : FaultTree V) (p : T.FuzzyProbStatusVec) (v : V) :
    FuzzyElem unitInterval :=
  T.wellFounded_adj_flip.fix
    (fun u rec ↦
      match hu : T.gateType u with
      | .be => p ⟨u, hu⟩
      | .or => fuzzyUnitCompl
          (fuzzyUnitProd (fun w : T.children u ↦
            fuzzyUnitCompl (rec w.1 (mem_children_iff.mp w.2))))
      | .and => fuzzyUnitProd (fun w : T.children u ↦ rec w.1 (mem_children_iff.mp w.2))) v

private lemma fuzzyBottomUp_unfold (T : FaultTree V) (p : T.FuzzyProbStatusVec) (v : V) :
    T.fuzzyBottomUp p v =
      match hv : T.gateType v with
      | .be => p ⟨v, hv⟩
      | .or => fuzzyUnitCompl
          (fuzzyUnitProd (fun w : T.children v ↦ fuzzyUnitCompl (T.fuzzyBottomUp p w.1)))
      | .and => fuzzyUnitProd (fun w : T.children v ↦ T.fuzzyBottomUp p w.1) :=
  T.wellFounded_adj_flip.fix_eq _ v

/-- At a basic event `v`, `T.fuzzyBottomUp p v` returns `p ⟨v, hv⟩`. -/
theorem fuzzyBottomUp_be (T : FaultTree V) (p : T.FuzzyProbStatusVec) {v : V}
    (hv : T.gateType v = .be) :
    T.fuzzyBottomUp p v = p ⟨v, hv⟩ := by
  rw [T.fuzzyBottomUp_unfold p v]; split <;> simp_all

/-- At an `OR` gate `v`, `T.fuzzyBottomUp p v` evaluates the Zadeh-extended complement-product
formula across `T.children v`. -/
theorem fuzzyBottomUp_or (T : FaultTree V) (p : T.FuzzyProbStatusVec) {v : V}
    (hv : T.gateType v = .or) :
    T.fuzzyBottomUp p v =
      fuzzyUnitCompl
        (fuzzyUnitProd (fun w : T.children v ↦ fuzzyUnitCompl (T.fuzzyBottomUp p w.1))) := by
  rw [T.fuzzyBottomUp_unfold p v]; split <;> simp_all

/-- At an `AND` gate `v`, `T.fuzzyBottomUp p v` evaluates the Zadeh-extended product across
`T.children v`. -/
theorem fuzzyBottomUp_and (T : FaultTree V) (p : T.FuzzyProbStatusVec) {v : V}
    (hv : T.gateType v = .and) :
    T.fuzzyBottomUp p v = fuzzyUnitProd (fun w : T.children v ↦ T.fuzzyBottomUp p w.1) := by
  rw [T.fuzzyBottomUp_unfold p v]; split <;> simp_all

/-- Compatibility of `T.fuzzyBottomUp` at an `OR` gate with `fuzzySub (FuzzyElem.crisp 1)` and
`fuzzyProd` on `FuzzyNumber`:
$$\mathsf{p}_v = 1 \;\widetilde{-}\; \widetilde{\prod}_{w \in ch(v)}
  (1 \;\widetilde{-}\; \mathsf{p}_w).$$ -/
theorem toRealFuzzy_fuzzyBottomUp_or (T : FaultTree V) (p : T.FuzzyProbStatusVec) {v : V}
    (hv : T.gateType v = .or) :
    (T.fuzzyBottomUp p v).toRealFuzzy =
      fuzzySub (FuzzyElem.crisp 1)
        (fuzzyProd (fun w : T.children v ↦
          fuzzySub (FuzzyElem.crisp 1) (T.fuzzyBottomUp p w.1).toRealFuzzy)) := by
  rw [T.fuzzyBottomUp_or p hv, toRealFuzzy_fuzzyUnitCompl, toRealFuzzy_fuzzyUnitProd]
  congr 1; congr 1; funext w
  exact toRealFuzzy_fuzzyUnitCompl (T.fuzzyBottomUp p w.1)

/-- Compatibility of `T.fuzzyBottomUp` at an `AND` gate with `fuzzyProd` on `FuzzyNumber`:
$$\mathsf{p}_v = \widetilde{\prod}_{w \in ch(v)} \mathsf{p}_w.$$ -/
theorem toRealFuzzy_fuzzyBottomUp_and (T : FaultTree V) (p : T.FuzzyProbStatusVec) {v : V}
    (hv : T.gateType v = .and) :
    (T.fuzzyBottomUp p v).toRealFuzzy =
      fuzzyProd (fun w : T.children v ↦ (T.fuzzyBottomUp p w.1).toRealFuzzy) := by
  rw [T.fuzzyBottomUp_and p hv, toRealFuzzy_fuzzyUnitProd]

/-- On crisp basic-event probabilities `q`, `T.fuzzyBottomUp` reproduces `FuzzyElem.crisp` of
`T.crispBottomUp q v` at every vertex `v` of any fault tree `T`. -/
theorem fuzzyBottomUp_crisp (T : FaultTree V) (q : T.ProbStatusVec) (v : V) :
    T.fuzzyBottomUp (fun u ↦ FuzzyElem.crisp (q u)) v =
      FuzzyElem.crisp (T.crispBottomUp q v) := by
  refine T.adj_induction
    (motive := fun u ↦ T.fuzzyBottomUp (fun b ↦ FuzzyElem.crisp (q b)) u =
      FuzzyElem.crisp (T.crispBottomUp q u)) (fun u ih ↦ ?_) v
  rcases hu : T.gateType u with _ | _ | _
  · rw [T.fuzzyBottomUp_be _ hu, T.crispBottomUp_be q hu]
  · rw [T.fuzzyBottomUp_or _ hu, T.crispBottomUp_or q hu]
    have hch : (fun w : T.children u ↦
        fuzzyUnitCompl (T.fuzzyBottomUp (fun b ↦ FuzzyElem.crisp (q b)) w.1)) =
        fun w : T.children u ↦ FuzzyElem.crisp (unitInterval.symm (T.crispBottomUp q w.1)) :=
      funext fun w ↦ by rw [ih w.1 w.2, fuzzyUnitCompl_def, zadehExt₁_crisp]
    rw [hch, fuzzyUnitProd_def, zadehExt_crisp, fuzzyUnitCompl_def, zadehExt₁_crisp]
    congr 2
    exact Finset.prod_attach (T.children u) (fun w ↦ unitInterval.symm (T.crispBottomUp q w))
  · rw [T.fuzzyBottomUp_and _ hu, T.crispBottomUp_and q hu]
    have hch : (fun w : T.children u ↦
        T.fuzzyBottomUp (fun b ↦ FuzzyElem.crisp (q b)) w.1) =
        fun w : T.children u ↦ FuzzyElem.crisp (T.crispBottomUp q w.1) :=
      funext fun w ↦ ih w.1 w.2
    rw [hch, fuzzyUnitProd_def, zadehExt_crisp]
    congr 1
    exact Finset.prod_attach (T.children u) (fun w ↦ T.crispBottomUp q w)

/-- Node-level exactness of fuzzy bottom-up on tree-structured fault trees: for every vertex `v` and
every fuzzy probabilistic status vector `p`, `T.fuzzyBottomUp p v` equals the subtree-restricted
fuzzy node unreliability `T.restrictedFuzzyNodeUnreliability v (fun u ↦ p u.1)`. -/
theorem IsTreeStructured.fuzzyBottomUp_eq_restricted {T : FaultTree V} (hT : T.IsTreeStructured)
    (p : T.FuzzyProbStatusVec) (v : V) :
    T.fuzzyBottomUp p v = T.restrictedFuzzyNodeUnreliability v (fun u ↦ p u.1) := by
  refine T.adj_induction
    (motive := fun x ↦ T.fuzzyBottomUp p x = T.restrictedFuzzyNodeUnreliability x (fun u ↦ p u.1))
    (fun x ih ↦ ?_) v
  rcases hx : T.gateType x with _ | _ | _
  · rw [T.fuzzyBottomUp_be p hx, restrictedFuzzyNodeUnreliability_def]
    let u₀ : T.descendantBE x := ⟨⟨x, hx⟩, mem_descendantBE_iff.mpr .refl⟩
    let e : Fin 1 ≃ T.descendantBE x :=
      { toFun := fun _ ↦ u₀
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun u ↦ by
          have hu : u.1 ∈ ({⟨x, hx⟩} : Finset T.BasicEvent) := T.descendantBE_be hx ▸ u.2
          exact Subtype.ext (Finset.mem_singleton.mp hu).symm }
    rw [← zadehExt_reindex e (T.restrictedNodeUnreliability x) (fun u ↦ p u.1)]
    have hfun : (fun r : Fin 1 → unitInterval ↦ T.restrictedNodeUnreliability x (r ∘ e.symm)) =
        fun r ↦ id (r 0) := funext fun r ↦ by rw [T.restrictedNodeUnreliability_be hx]; rfl
    have hp_eq : (fun i' : Fin 1 ↦ p (e i').1) = fun _ : Fin 1 ↦ p ⟨x, hx⟩ :=
      funext fun i' ↦ by fin_cases i'; rfl
    rw [hfun, hp_eq, ← zadehExt₁_eq_zadehExt id (p ⟨x, hx⟩)]
    exact (FuzzyElem.ext fun y ↦
      zadehExt₁_apply_of_injective Function.injective_id (p ⟨x, hx⟩) y).symm
  · rw [T.fuzzyBottomUp_or p hx, restrictedFuzzyNodeUnreliability_def]
    have hx_ne : T.gateType x ≠ .be := by simp [hx]
    let e := hT.sigmaChildrenDescendantEquiv hx_ne
    have hchild : (fun w : T.children x ↦ fuzzyUnitCompl (T.fuzzyBottomUp p w.1)) =
        fun w : T.children x ↦
          zadehExt (fun rw ↦ unitInterval.symm (T.restrictedNodeUnreliability w.1 rw))
            (fun u ↦ p (e ⟨w, u⟩).1) := funext fun w ↦ by
      rw [ih w.1 w.2, restrictedFuzzyNodeUnreliability_def, fuzzyUnitCompl_zadehExt]
      congr 1; funext u
      exact congrArg p (hT.sigmaChildrenDescendantEquiv_coe hx_ne ⟨w, u⟩).symm
    rw [hchild, fuzzyUnitProd_def,
      zadehExt_comp_partition e
        (fun w rw ↦ unitInterval.symm (T.restrictedNodeUnreliability w.1 rw))
        (fun y : T.children x → unitInterval ↦ ∏ w, y w)
        (fun b : T.descendantBE x ↦ p b.1),
      fuzzyUnitCompl_zadehExt]
    exact congrArg (fun f ↦ zadehExt f (fun b : T.descendantBE x ↦ p b.1))
      (funext fun r ↦ (hT.restrictedNodeUnreliability_or hx r).symm)
  · rw [T.fuzzyBottomUp_and p hx, restrictedFuzzyNodeUnreliability_def]
    have hx_ne : T.gateType x ≠ .be := by simp [hx]
    let e := hT.sigmaChildrenDescendantEquiv hx_ne
    have hchild : (fun w : T.children x ↦ T.fuzzyBottomUp p w.1) =
        fun w : T.children x ↦
          zadehExt (T.restrictedNodeUnreliability w.1) (fun u ↦ p (e ⟨w, u⟩).1) := funext fun w ↦ by
      rw [ih w.1 w.2, restrictedFuzzyNodeUnreliability_def]
      congr 1; funext u
      exact congrArg p (hT.sigmaChildrenDescendantEquiv_coe hx_ne ⟨w, u⟩).symm
    rw [hchild, fuzzyUnitProd_def,
      zadehExt_comp_partition e
        (fun w ↦ T.restrictedNodeUnreliability w.1)
        (fun y : T.children x → unitInterval ↦ ∏ w, y w)
        (fun b : T.descendantBE x ↦ p b.1)]
    exact congrArg (fun f ↦ zadehExt f (fun b : T.descendantBE x ↦ p b.1))
      (funext fun r ↦ (hT.restrictedNodeUnreliability_and hx r).symm)

/-- **Fuzzy bottom-up correctness**: on any tree-structured fault tree `T` and for any fuzzy
probabilistic status vector `p`, the bottom-up fuzzy evaluation at `T.root` equals the fuzzy
unreliability $\widetilde{U}_T(\vec{\mathsf{p}})$. -/
theorem IsTreeStructured.fuzzyBottomUp_root_eq_fuzzyUnreliability {T : FaultTree V}
    (hT : T.IsTreeStructured) (p : T.FuzzyProbStatusVec) :
    T.fuzzyBottomUp p T.root = T.fuzzyUnreliability p :=
  (hT.fuzzyBottomUp_eq_restricted p T.root).trans
    (T.restrictedFuzzyNodeUnreliability_root_eq_fuzzyUnreliability p)

end FuzzyBottomUp
end FaultTree

/-! ### 3. Alpha-cut discretization and general DAG-structured fuzzy unreliability -/

/-- Uniform positive $\alpha$-cut discretization grid
$\alpha_k = \frac{k + 1}{n_{\mathrm{cuts}}} \in (0, 1]$ for
$k \in \{0, \dots, n_{\mathrm{cuts}} - 1\}$ when $0 < n_{\mathrm{cuts}}$. -/
noncomputable def alphaCutGrid (nCuts : ℕ) (hn : 0 < nCuts) (k : Fin nCuts) : unitInterval :=
  ⟨((k : ℝ) + 1) / (nCuts : ℝ),
    div_nonneg (by positivity) (Nat.cast_pos.mpr hn).le,
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast Nat.succ_le_of_lt k.isLt)⟩

/-- Real coercion of `alphaCutGrid nCuts hn k`. -/
@[simp]
theorem coe_alphaCutGrid (nCuts : ℕ) (hn : 0 < nCuts) (k : Fin nCuts) :
    (alphaCutGrid nCuts hn k : ℝ) = ((k : ℝ) + 1) / (nCuts : ℝ) := by rfl

/-- Every grid level `alphaCutGrid nCuts hn k` lies strictly above `0`. -/
theorem alphaCutGrid_pos (nCuts : ℕ) (hn : 0 < nCuts) (k : Fin nCuts) :
    0 < alphaCutGrid nCuts hn k := by
  change (0 : ℝ) < ((k : ℝ) + 1) / (nCuts : ℝ)
  exact div_pos (by positivity) (Nat.cast_pos.mpr hn)

/-- The top grid level $k = n_{\mathrm{cuts}} - 1$ equals `1`. -/
theorem alphaCutGrid_last (nCuts : ℕ) (hn : 0 < nCuts) :
    alphaCutGrid nCuts hn ⟨nCuts - 1, Nat.sub_lt hn zero_lt_one⟩ = 1 := by
  ext; rw [coe_alphaCutGrid]
  have hcast : ((nCuts - 1 : ℕ) : ℝ) + 1 = (nCuts : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [hcast, div_self (Nat.cast_pos.mpr hn).ne']; rfl

/-- `alphaCutGrid nCuts hn` is strictly increasing in `k`. -/
theorem alphaCutGrid_strictMono (nCuts : ℕ) (hn : 0 < nCuts) :
    StrictMono (alphaCutGrid nCuts hn) := by
  intro i j hij
  change (((i : ℝ) + 1) / (nCuts : ℝ)) < (((j : ℝ) + 1) / (nCuts : ℝ))
  refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr hn)
  have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
  linarith

namespace FaultTree

section AlphaCutAlgorithms
variable {V : Type*} [Fintype V]

/-- Left $\alpha$-cut endpoint probabilistic status vector
$\vec{\mathsf{p}}^{(\alpha, l)} = (\mathsf{p}_v^{(\alpha, l)})_{v \in \mathrm{BE}_T}$. -/
noncomputable def leftEndpointVec {T : FaultTree V} (p : T.FuzzyProbStatusVec)
    (α : unitInterval) : T.ProbStatusVec :=
  fun v ↦ (p v).unitLeftEndpoint α

/-- Definitional unfolding of `FaultTree.leftEndpointVec`. -/
theorem leftEndpointVec_def {T : FaultTree V} (p : T.FuzzyProbStatusVec) (α : unitInterval) :
    FaultTree.leftEndpointVec p α = fun v ↦ (p v).unitLeftEndpoint α := by rfl

/-- Evaluation of `FaultTree.leftEndpointVec` at a basic event `v`. -/
@[simp, grind =]
theorem leftEndpointVec_apply {T : FaultTree V} (p : T.FuzzyProbStatusVec) (α : unitInterval)
    (v : T.BasicEvent) :
    FaultTree.leftEndpointVec p α v = (p v).unitLeftEndpoint α := by rfl

/-- Right $\alpha$-cut endpoint probabilistic status vector
$\vec{\mathsf{p}}^{(\alpha, r)} = (\mathsf{p}_v^{(\alpha, r)})_{v \in \mathrm{BE}_T}$. -/
noncomputable def rightEndpointVec {T : FaultTree V} (p : T.FuzzyProbStatusVec)
    (α : unitInterval) : T.ProbStatusVec :=
  fun v ↦ (p v).unitRightEndpoint α

/-- Definitional unfolding of `FaultTree.rightEndpointVec`. -/
theorem rightEndpointVec_def {T : FaultTree V} (p : T.FuzzyProbStatusVec) (α : unitInterval) :
    FaultTree.rightEndpointVec p α = fun v ↦ (p v).unitRightEndpoint α := by rfl

/-- Evaluation of `FaultTree.rightEndpointVec` at a basic event `v`. -/
@[simp, grind =]
theorem rightEndpointVec_apply {T : FaultTree V} (p : T.FuzzyProbStatusVec) (α : unitInterval)
    (v : T.BasicEvent) :
    FaultTree.rightEndpointVec p α v = (p v).unitRightEndpoint α := by rfl

/-- Pointwise order `leftEndpointVec p α ≤ rightEndpointVec p α` for regular fuzzy probabilities at
positive level `0 < α`. -/
theorem leftEndpointVec_le_rightEndpointVec {T : FaultTree V} (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    FaultTree.leftEndpointVec p α ≤ FaultTree.rightEndpointVec p α :=
  fun v ↦ (p v).unitLeftEndpoint_le_unitRightEndpoint (hreg v) hα

/-- Level-wise $\alpha$-cut identity for `T.fuzzyBottomUp` on a tree-structured fault tree in terms
of `T.restrictedNodeUnreliability` at every node `v`. -/
theorem IsTreeStructured.fuzzyBottomUp_alphaCut_eq_restricted_Icc {T : FaultTree V}
    (hT : T.IsTreeStructured) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ u : T.BasicEvent, (p u).toRealFuzzy.IsRegular) (v : V)
    {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyBottomUp p v).alphaCut α =
      Set.Icc (T.restrictedNodeUnreliability v fun u ↦ FaultTree.leftEndpointVec p α u.1)
        (T.restrictedNodeUnreliability v fun u ↦ FaultTree.rightEndpointVec p α u.1) := by
  rw [hT.fuzzyBottomUp_eq_restricted p v, restrictedFuzzyNodeUnreliability_def]
  exact zadehExt_unitInterval_alphaCut_eq_Icc_of_monotone
    (fun u ↦ hreg u.1) (T.continuous_restrictedNodeUnreliability v)
    (T.restrictedNodeUnreliability_mono v) hα

/-- Level-wise $\alpha$-cut bottom-up exactness on tree-structured fault trees: for regular fuzzy
probabilities and `0 < α`, the $\alpha$-cut of `T.fuzzyBottomUp p v` at every vertex `v` is the
closed interval bounded by the crisp bottom-up evaluations on `leftEndpointVec p α` and
`rightEndpointVec p α`. -/
theorem IsTreeStructured.fuzzyBottomUp_alphaCut_eq_Icc {T : FaultTree V}
    (hT : T.IsTreeStructured) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ u : T.BasicEvent, (p u).toRealFuzzy.IsRegular) (v : V)
    {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyBottomUp p v).alphaCut α =
      Set.Icc (T.crispBottomUp (FaultTree.leftEndpointVec p α) v)
        (T.crispBottomUp (FaultTree.rightEndpointVec p α) v) := by
  rw [hT.fuzzyBottomUp_alphaCut_eq_restricted_Icc p hreg v hα,
    ← T.nodeUnreliability_eq_restrictedNodeUnreliability v (FaultTree.leftEndpointVec p α),
    ← T.nodeUnreliability_eq_restrictedNodeUnreliability v (FaultTree.rightEndpointVec p α),
    hT.nodeUnreliability_eq_crispBottomUp (FaultTree.leftEndpointVec p α) v,
    hT.nodeUnreliability_eq_crispBottomUp (FaultTree.rightEndpointVec p α) v]

/-- Grid-discretized level-wise $\alpha$-cut bottom-up identity on `alphaCutGrid nCuts hn k`. -/
theorem IsTreeStructured.fuzzyBottomUp_alphaCutGrid_eq_Icc {T : FaultTree V}
    (hT : T.IsTreeStructured) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ u : T.BasicEvent, (p u).toRealFuzzy.IsRegular)
    (nCuts : ℕ) (hn : 0 < nCuts) (k : Fin nCuts) (v : V) :
    (T.fuzzyBottomUp p v).alphaCut (alphaCutGrid nCuts hn k) =
      Set.Icc (T.crispBottomUp (FaultTree.leftEndpointVec p (alphaCutGrid nCuts hn k)) v)
        (T.crispBottomUp (FaultTree.rightEndpointVec p (alphaCutGrid nCuts hn k)) v) :=
  hT.fuzzyBottomUp_alphaCut_eq_Icc p hreg v (alphaCutGrid_pos nCuts hn k)

/-- **Alpha-cut interval characterization of fuzzy unreliability on general fault trees**: for any
(possibly DAG-structured) fault tree `T`, any fuzzy probabilistic status vector `p` whose components
are regular fuzzy numbers, and any $\alpha \in (0, 1]$,
$$\widetilde{U}_T(\vec{\mathsf{p}})^{(\alpha)} =
  \left[U_T\left(\vec{\mathsf{p}}^{(\alpha, l)}\right),\;
    U_T\left(\vec{\mathsf{p}}^{(\alpha, r)}\right)\right].$$ -/
theorem fuzzyUnreliability_alphaCut_eq_Icc (T : FaultTree V) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyUnreliability p).alphaCut α =
      Set.Icc (T.unreliability (FaultTree.leftEndpointVec p α))
        (T.unreliability (FaultTree.rightEndpointVec p α)) := by
  rw [T.fuzzyUnreliability_def]
  exact zadehExt_unitInterval_alphaCut_eq_Icc_of_monotone
    hreg T.continuous_unreliability T.unreliability_mono hα

/-- Real-fuzzy interval corollary for the $\alpha$-cuts of `(T.fuzzyUnreliability p).toRealFuzzy`.
-/
theorem toRealFuzzy_fuzzyUnreliability_alphaCut_eq_Icc (T : FaultTree V)
    (p : T.FuzzyProbStatusVec) (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyUnreliability p).toRealFuzzy.alphaCut α =
      Set.Icc (T.unreliability (FaultTree.leftEndpointVec p α) : ℝ)
        (T.unreliability (FaultTree.rightEndpointVec p α) : ℝ) := by
  rw [alphaCut_toRealFuzzy (T.fuzzyUnreliability p) hα,
    T.fuzzyUnreliability_alphaCut_eq_Icc p hreg hα]
  ext t; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx.1, hx.2⟩
  · rintro ⟨hlt, htr⟩
    exact ⟨⟨t, (T.unreliability (FaultTree.leftEndpointVec p α)).2.1.trans hlt,
      htr.trans (T.unreliability (FaultTree.rightEndpointVec p α)).2.2⟩, ⟨hlt, htr⟩, rfl⟩

/-- Fuzzy unreliability preserves regularity: if every basic event has a regular fuzzy probability,
then `(T.fuzzyUnreliability p).toRealFuzzy` is a regular fuzzy number. -/
theorem isRegular_toRealFuzzy_fuzzyUnreliability (T : FaultTree V) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular) :
    (T.fuzzyUnreliability p).toRealFuzzy.IsRegular := by
  rw [toRealFuzzy_isRegular_iff]; intro α hα
  exact ⟨T.unreliability (FaultTree.leftEndpointVec p α),
    T.unreliability (FaultTree.rightEndpointVec p α),
    T.unreliability_mono (FaultTree.leftEndpointVec_le_rightEndpointVec p hreg hα),
    T.fuzzyUnreliability_alphaCut_eq_Icc p hreg hα⟩

/-- Left $\alpha$-cut endpoint of `T.fuzzyUnreliability p` at positive level `0 < α`. -/
theorem unitLeftEndpoint_fuzzyUnreliability (T : FaultTree V) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyUnreliability p).unitLeftEndpoint α =
      T.unreliability (FaultTree.leftEndpointVec p α) := by
  have hregU := T.isRegular_toRealFuzzy_fuzzyUnreliability p hreg
  have hlr : (T.unreliability (FaultTree.leftEndpointVec p α) : ℝ) ≤
      (T.unreliability (FaultTree.rightEndpointVec p α) : ℝ) :=
    T.unreliability_mono (FaultTree.leftEndpointVec_le_rightEndpointVec p hreg hα)
  obtain ⟨hl, _⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc hlr
    (T.toRealFuzzy_fuzzyUnreliability_alphaCut_eq_Icc p hreg hα)
  exact Subtype.ext ((FuzzyElem.coe_unitLeftEndpoint hregU hα).trans hl.symm)

/-- Right $\alpha$-cut endpoint of `T.fuzzyUnreliability p` at positive level `0 < α`. -/
theorem unitRightEndpoint_fuzzyUnreliability (T : FaultTree V) (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular) {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyUnreliability p).unitRightEndpoint α =
      T.unreliability (FaultTree.rightEndpointVec p α) := by
  have hregU := T.isRegular_toRealFuzzy_fuzzyUnreliability p hreg
  have hlr : (T.unreliability (FaultTree.leftEndpointVec p α) : ℝ) ≤
      (T.unreliability (FaultTree.rightEndpointVec p α) : ℝ) :=
    T.unreliability_mono (FaultTree.leftEndpointVec_le_rightEndpointVec p hreg hα)
  obtain ⟨_, hr⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc hlr
    (T.toRealFuzzy_fuzzyUnreliability_alphaCut_eq_Icc p hreg hα)
  exact Subtype.ext ((FuzzyElem.coe_unitRightEndpoint hregU hα).trans hr.symm)

/-- **Black-box crisp algorithm lifting**: any crisp unreliability algorithm
`alg : T.ProbStatusVec → unitInterval` computing `T.unreliability` (such as a BDD-based solver)
computes the exact $\alpha$-cuts of `T.fuzzyUnreliability p` via two evaluations at
`leftEndpointVec p α` and `rightEndpointVec p α`. -/
theorem fuzzyUnreliability_alphaCut_of_crispAlg (T : FaultTree V)
    (alg : T.ProbStatusVec → unitInterval)
    (halg : ∀ q : T.ProbStatusVec, alg q = T.unreliability q)
    (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    (T.fuzzyUnreliability p).alphaCut α =
      Set.Icc (alg (FaultTree.leftEndpointVec p α)) (alg (FaultTree.rightEndpointVec p α)) := by
  rw [halg, halg]; exact T.fuzzyUnreliability_alphaCut_eq_Icc p hreg hα

/-- Grid specialization of black-box crisp algorithm lifting across `alphaCutGrid nCuts hn`. -/
theorem fuzzyUnreliability_alphaCutGrid_of_crispAlg (T : FaultTree V)
    (alg : T.ProbStatusVec → unitInterval)
    (halg : ∀ q : T.ProbStatusVec, alg q = T.unreliability q)
    (p : T.FuzzyProbStatusVec)
    (hreg : ∀ v : T.BasicEvent, (p v).toRealFuzzy.IsRegular)
    (nCuts : ℕ) (hn : 0 < nCuts) (k : Fin nCuts) :
    (T.fuzzyUnreliability p).alphaCut (alphaCutGrid nCuts hn k) =
      Set.Icc (alg (FaultTree.leftEndpointVec p (alphaCutGrid nCuts hn k)))
        (alg (FaultTree.rightEndpointVec p (alphaCutGrid nCuts hn k))) :=
  T.fuzzyUnreliability_alphaCut_of_crispAlg alg halg p hreg (alphaCutGrid_pos nCuts hn k)

end AlphaCutAlgorithms
end FaultTree

end Papers.arxiv_2507_02886
