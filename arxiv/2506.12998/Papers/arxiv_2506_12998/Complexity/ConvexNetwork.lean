module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2506_12998.Complexity.CornerPoly
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformFlow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.Turing
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow Network Construction and Polynomial-Time Min-Cut Evaluation for Convex `SWAMP(r)`

Constructs Zhou et al.'s (2022) `s`-`t` flow network `convexNetwork k r inst` for monotonic
discrete convex rewards `r`, proves the discrete convex hinge identity, establishes all
arc-capacity and node-indexing accessors, and proves that `convexMinCutVal k r` and
`scaledTotalRewardExec k r` are computable in polynomial time via
`Cslib.Algorithms.WordRAM.EdmondsKarp.exists_edmondsKarp_program` and the Word-RAM-to-Turing
simulation theorem.

## Main definitions

* `Papers.arxiv_2506_12998.convexNetwork`: `Network (Fin (convexNetSize k inst))`.
* `Papers.arxiv_2506_12998.convexMinCutVal`: exact minimum `s`-`t` cut capacity.
* `Papers.arxiv_2506_12998.scaledTotalRewardExec`: table-backed executable scaled total reward.

## Main results

* `Papers.arxiv_2506_12998.convex_cut_hinge_identity`: complementary hinge identity for
  discrete convex scaled rewards.
* `Papers.arxiv_2506_12998.computableInPolyTime_convexMinCutVal`: polynomial-time computation
  of `convexMinCutVal k r` in `encSwampInstance → encNat`.
-/

public section

namespace Papers.arxiv_2506_12998

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity
open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.WordRAM.EdmondsKarp
open Cslib.Algorithms.WordRAM.Karger

/-! ### Hinge decomposition for discrete convex rewards in `ℕ` -/

/-- First-order integer slope `δ₁ = r_ℕ(1)` (or `0` if `k = 0`). -/
def convexSlope1 (k : ℕ) (r : ℕ → ℚ) : ℕ :=
  if 1 ≤ k then scaledRewardNat k r 1 else 0

/-- Second-order integer difference `Δ₂(t) = (r_ℕ(t + 1) - r_ℕ(t)) - (r_ℕ(t) - r_ℕ(t - 1))`. -/
def convexDiff2 (k : ℕ) (r : ℕ → ℚ) (t : ℕ) : ℕ :=
  (scaledRewardNat k r (t + 1) - scaledRewardNat k r t) -
    (scaledRewardNat k r t - scaledRewardNat k r (t - 1))

private theorem sum_convexDiff2 (k : ℕ) {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    (hconv : IsConvexRewardQ k r) {x : ℕ} (hx : x + 1 ≤ k) :
    convexSlope1 k r + ∑ t ∈ Finset.Ico 1 (x + 1), convexDiff2 k r t =
      scaledRewardNat k r (x + 1) - scaledRewardNat k r x := by
  induction x with
  | zero =>
    simp [convexSlope1, hx, scaledRewardNat_zero hr]
  | succ x ih =>
    have hsplit : Finset.Ico 1 (x + 2) = insert (x + 1) (Finset.Ico 1 (x + 1)) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : x + 1 ∉ Finset.Ico 1 (x + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc, add_comm (convexSlope1 k r),
      add_assoc, ih (by omega)]
    unfold convexDiff2
    have hle := scaledRewardNat_convex hr hconv (i := x + 1) (by omega) hx
    simp only [Nat.add_sub_cancel] at hle ⊢
    omega

private theorem convex_hinge_decomp (k : ℕ) {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    (hconv : IsConvexRewardQ k r) {x m : ℕ} (hxm : x ≤ m) (hmk : m ≤ k) :
    scaledRewardNat k r x =
      convexSlope1 k r * x + ∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * (x - t) := by
  induction x with
  | zero => simp [scaledRewardNat_zero hr]
  | succ x ih =>
    have hprev := ih (by omega)
    have hmono : scaledRewardNat k r x ≤ scaledRewardNat k r (x + 1) :=
      scaledRewardNat_mono hr (Nat.le_succ x) (by omega)
    have hstep : ∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * (x + 1 - t) =
        (∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * (x - t)) +
        ∑ t ∈ Finset.Ico 1 (x + 1), convexDiff2 k r t := by
      have hsum_ind : ∑ t ∈ Finset.Ico 1 (x + 1), convexDiff2 k r t =
          ∑ t ∈ Finset.Ico 1 m, if t ≤ x then convexDiff2 k r t else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext t
        simp only [Finset.mem_Ico, Finset.mem_filter]
        omega
      rw [hsum_ind, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      by_cases htx : t ≤ x
      · simp only [htx, ↓reduceIte]
        have hsub1 : x + 1 - t = (x - t) + 1 := by omega
        rw [hsub1, mul_add, mul_one]
      · simp only [htx, ↓reduceIte, add_zero]
        have h1 : x + 1 - t = 0 := by omega
        have h2 : x - t = 0 := by omega
        rw [h1, h2]
    change scaledRewardNat k r (x + 1) =
      convexSlope1 k r * (x + 1) + ∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * (x + 1 - t)
    rw [hstep, mul_add, mul_one]
    have hdiff := sum_convexDiff2 k hr hconv (x := x) (by omega)
    omega

/-- Complementary cut-form hinge identity (no subtraction on LHS):
`r_ℕ(x) + (δ₁ (m - x) + ∑_{t=1}^{m-1} Δ₂(t) · min(m - t, m - x)) = r_ℕ(m)`. -/
theorem convex_cut_hinge_identity (k : ℕ) {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    (hconv : IsConvexRewardQ k r) {x m : ℕ} (hxm : x ≤ m) (hmk : m ≤ k) :
    scaledRewardNat k r x +
      (convexSlope1 k r * (m - x) +
        ∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * min (m - t) (m - x)) =
      scaledRewardNat k r m := by
  rw [convex_hinge_decomp k hr hconv hxm hmk, convex_hinge_decomp k hr hconv le_rfl hmk]
  have h1 : convexSlope1 k r * x + convexSlope1 k r * (m - x) = convexSlope1 k r * m := by
    rw [← mul_add, Nat.add_sub_of_le hxm]
  have h2 : (∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * (x - t)) +
      (∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * min (m - t) (m - x)) =
      ∑ t ∈ Finset.Ico 1 m, convexDiff2 k r t * (m - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_add]
    congr 1
    omega
  linarith

/-! ### Zhou et al. (2022) flow network construction and node/capacity accessors -/

/-- Cleaned edges `(weight, cleanEdgeVerts)` of `inst`. -/
def cleanedEdges (inst : SwampInstance) : List (ℕ × List ℕ) :=
  inst.edges.map fun e ↦ (e.1, inst.cleanEdgeVerts e.2)

theorem length_cleanedEdges (inst : SwampInstance) :
    (cleanedEdges inst).length = inst.edges.length := by
  simp [cleanedEdges]

theorem cleanedEdges_eq_map (inst : SwampInstance) :
    cleanedEdges inst = inst.edges.map fun e ↦ (e.1, inst.cleanEdgeVerts e.2) := by
  rfl

private theorem getElem_cleanedEdges (inst : SwampInstance) (e : Fin (cleanedEdges inst).length) :
    (cleanedEdges inst)[e] =
      (inst.edges[e.1]'(by simpa [length_cleanedEdges] using e.2) |>.1,
        inst.cleanEdgeVerts (inst.edges[e.1]'(by simpa [length_cleanedEdges] using e.2)).2) := by
  change (inst.edges.map fun a ↦ (a.1, inst.cleanEdgeVerts a.2))[e.1]'(by
    simpa [cleanedEdges] using e.2) = _
  rw [List.getElem_map]

theorem nodup_cleanedEdge (inst : SwampInstance) (e : Fin (cleanedEdges inst).length) :
    (cleanedEdges inst)[e].2.Nodup := by
  rw [getElem_cleanedEdges]
  exact inst.nodup_cleanEdgeVerts _

theorem mem_cleanedEdge_mem_distinctVertices (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) {v : ℕ} (hv : v ∈ (cleanedEdges inst)[e].2) :
    v ∈ inst.distinctVertices := by
  rw [getElem_cleanedEdges] at hv
  exact inst.mem_distinctVertices.mpr (inst.mem_cleanEdgeVerts.mp hv).2

theorem length_cleanedEdge_le {k : ℕ} {inst : SwampInstance}
    (hmax : inst.MaxEdgeSizeLe k) (e : Fin (cleanedEdges inst).length) :
    (cleanedEdges inst)[e].2.length ≤ k := by
  rw [getElem_cleanedEdges, inst.length_cleanEdgeVerts]
  exact hmax.card_le _ (List.getElem_mem _)

/-- Number of nodes in the convex-SWAMP flow network:
source `0`, sink `1`, `nV` vertex nodes, and `m · k` auxiliary nodes. -/
def convexNetSize (k : ℕ) (inst : SwampInstance) : ℕ :=
  2 + inst.distinctVertices.length + inst.edges.length * k

/-- Integer scale factor `(nV + 1) · q` multiplying reward capacities. -/
def convexScale (inst : SwampInstance) : ℕ :=
  (inst.distinctVertices.length + 1) * inst.thresholdDen

theorem convexScale_eq (inst : SwampInstance) :
    convexScale inst = (inst.distinctVertices.length + 1) * inst.thresholdDen := by
  rfl

/-- Integer sink capacity `(nV + 1) · D · p - 1` attached to every vertex node. -/
def convexAlphaInt (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : ℕ :=
  (inst.distinctVertices.length + 1) * rewardCommonDen k r * inst.thresholdNum - 1

theorem convexAlphaInt_eq (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) :
    convexAlphaInt k r inst =
      (inst.distinctVertices.length + 1) * rewardCommonDen k r * inst.thresholdNum - 1 := by
  rfl

/-- Scaled total reward `F(V) = (nV + 1) · q · ∑_e w(e) · r_ℕ(|e|)` of the full vertex set. -/
def scaledTotalReward (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : ℕ :=
  convexScale inst *
    ((cleanedEdges inst).map fun e ↦ e.1 * scaledRewardNat k r e.2.length).sum

theorem scaledTotalReward_eq_fin_sum (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) :
    scaledTotalReward k r inst =
      ∑ e : Fin (cleanedEdges inst).length,
        convexScale inst * (cleanedEdges inst)[e].1 *
          scaledRewardNat k r (cleanedEdges inst)[e].2.length := by
  unfold scaledTotalReward
  rw [list_sum_map_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Precomputed table `[Δ₂(0), ..., Δ₂(k - 1)]` for constant-time polynomial-time lookup. -/
def convexDiff2Table (k : ℕ) (r : ℕ → ℚ) : List ℕ :=
  (List.range k).map (convexDiff2 k r)

private theorem getD_convexDiff2Table (k : ℕ) (r : ℕ → ℚ) {t : ℕ} (ht : t < k) :
    (convexDiff2Table k r).getD t 0 = convexDiff2 k r t := by
  unfold convexDiff2Table
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  simp

/-- Arc capacity function `(i, j) ↦ cap(i, j)` of the Zhou et al. flow network. -/
def convexCap (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) (i j : ℕ) : ℕ :=
  let V := inst.distinctVertices
  let nV := V.length
  let E := cleanedEdges inst
  let m := E.length
  let C := convexScale inst
  if i = 0 then
    if 2 ≤ j ∧ j < 2 + nV then
      let u := V.getD (j - 2) 0
      C * convexSlope1 k r * ((E.filter fun e ↦ decide (u ∈ e.2)).map Prod.fst).sum
    else if 2 + nV ≤ j ∧ j < 2 + nV + m * k then
      let idx := j - (2 + nV)
      let eIdx := idx / k
      let t := idx % k
      let e := E.getD eIdx (0, [])
      if 1 ≤ t ∧ t < e.2.length then
        C * e.1 * (convexDiff2Table k r).getD t 0 * (e.2.length - t)
      else 0
    else 0
  else if 2 ≤ i ∧ i < 2 + nV then
    if j = 1 then convexAlphaInt k r inst else 0
  else if 2 + nV ≤ i ∧ i < 2 + nV + m * k then
    if 2 ≤ j ∧ j < 2 + nV then
      let idx := i - (2 + nV)
      let eIdx := idx / k
      let t := idx % k
      let e := E.getD eIdx (0, [])
      let u := V.getD (j - 2) 0
      if 1 ≤ t ∧ t < e.2.length ∧ u ∈ e.2 then
        C * e.1 * (convexDiff2Table k r).getD t 0
      else 0
    else 0
  else 0

/-- The Zhou et al. `s`-`t` flow network `Network (Fin (convexNetSize k inst))`. -/
def convexNetwork (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) :
    Network (Fin (convexNetSize k inst)) where
  cap i j := convexCap k r inst i.1 j.1
  s := ⟨0, by unfold convexNetSize; omega⟩
  t := ⟨1, by unfold convexNetSize; omega⟩

theorem convexNetwork_s_ne_t (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) :
    (convexNetwork k r inst).s ≠ (convexNetwork k r inst).t := by
  intro h
  have := congrArg Fin.val h
  simp [convexNetwork] at this

/-- Vertex node index `2 + u` in `Fin (convexNetSize k inst)`. -/
def convexVNode (k : ℕ) (inst : SwampInstance) (u : Fin inst.distinctVertices.length) :
    Fin (convexNetSize k inst) :=
  ⟨2 + u.1, by unfold convexNetSize; omega⟩

/-- Auxiliary edge-threshold node index `2 + nV + e · k + t` in `Fin (convexNetSize k inst)`. -/
def convexZNode (k : ℕ) (inst : SwampInstance) (e : Fin (cleanedEdges inst).length) (t : Fin k) :
    Fin (convexNetSize k inst) :=
  ⟨2 + inst.distinctVertices.length + e.1 * k + t.1, by
    unfold convexNetSize
    have hm : (cleanedEdges inst).length = inst.edges.length := length_cleanedEdges inst
    have hlt : e.1 * k + t.1 < inst.edges.length * k := by
      calc e.1 * k + t.1 < e.1 * k + k := by omega
        _ = (e.1 + 1) * k := by ring
        _ ≤ inst.edges.length * k := Nat.mul_le_mul_right k (by omega)
    omega⟩

theorem convexVNode_injective (k : ℕ) (inst : SwampInstance) :
    Function.Injective (convexVNode k inst) := by
  intro u₁ u₂ h
  have hv := congrArg Fin.val h
  unfold convexVNode at hv
  dsimp only at hv
  exact Fin.ext (by omega)

theorem convexZNode_injective (k : ℕ) (inst : SwampInstance) :
    Function.Injective (fun p : Fin (cleanedEdges inst).length × Fin k ↦
      convexZNode k inst p.1 p.2) := by
  intro p₁ p₂ h
  have hv := congrArg Fin.val h
  unfold convexZNode at hv
  dsimp only at hv
  have heq : p₁.1.1 * k + p₁.2.1 = p₂.1.1 * k + p₂.2.1 := by omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by have := p₁.2.2; omega)
  have hdiv : p₁.1.1 = p₂.1.1 := by
    have h1 := Nat.mul_add_div hkpos p₁.1.1 p₁.2.1
    have h2 := Nat.mul_add_div hkpos p₂.1.1 p₂.2.1
    rw [Nat.div_eq_of_lt p₁.2.2, add_zero] at h1
    rw [Nat.div_eq_of_lt p₂.2.2, add_zero] at h2
    rw [← h1, ← h2, mul_comm k p₁.1.1, mul_comm k p₂.1.1, heq]
  have hmod : p₁.2.1 = p₂.2.1 := by
    have : p₁.1.1 * k = p₂.1.1 * k := by rw [hdiv]
    omega
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

theorem convexVNode_ne_s (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (u : Fin inst.distinctVertices.length) :
    convexVNode k inst u ≠ (convexNetwork k r inst).s := by
  intro h
  have := congrArg Fin.val h
  simp [convexVNode, convexNetwork] at this

theorem convexVNode_ne_t (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (u : Fin inst.distinctVertices.length) :
    convexVNode k inst u ≠ (convexNetwork k r inst).t := by
  intro h
  have hv := congrArg Fin.val h
  unfold convexVNode convexNetwork at hv
  dsimp only at hv
  omega

theorem convexZNode_ne_s (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) (t : Fin k) :
    convexZNode k inst e t ≠ (convexNetwork k r inst).s := by
  intro h
  have := congrArg Fin.val h
  simp [convexZNode, convexNetwork] at this

theorem convexZNode_ne_t (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) (t : Fin k) :
    convexZNode k inst e t ≠ (convexNetwork k r inst).t := by
  intro h
  have := congrArg Fin.val h
  unfold convexZNode convexNetwork at this
  dsimp only at this
  omega

theorem convexVNode_ne_zNode (k : ℕ) (inst : SwampInstance)
    (u : Fin inst.distinctVertices.length) (e : Fin (cleanedEdges inst).length) (t : Fin k) :
    convexVNode k inst u ≠ convexZNode k inst e t := by
  intro h
  have := congrArg Fin.val h
  unfold convexVNode convexZNode at this
  dsimp only at this
  omega

/-- Every node in `Fin (convexNetSize k inst)` is `s`, `t`, a vertex node, or an auxiliary node. -/
theorem convexNetwork_node_cases (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (x : Fin (convexNetSize k inst)) :
    x = (convexNetwork k r inst).s ∨ x = (convexNetwork k r inst).t ∨
      (∃ u, x = convexVNode k inst u) ∨ (∃ e t, x = convexZNode k inst e t) := by
  by_cases h0 : x.1 = 0
  · exact Or.inl (Fin.ext (by simpa [convexNetwork] using h0))
  · by_cases h1 : x.1 = 1
    · exact Or.inr (Or.inl (Fin.ext (by simpa [convexNetwork] using h1)))
    · by_cases h2 : x.1 < 2 + inst.distinctVertices.length
      · right; right; left
        exact ⟨⟨x.1 - 2, by omega⟩, Fin.ext (by unfold convexVNode; dsimp only; omega)⟩
      · right; right; right
        have hxlt : x.1 < 2 + inst.distinctVertices.length + inst.edges.length * k := by
          have := x.2; unfold convexNetSize at this; exact this
        have hkpos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'; omega
        let idx := x.1 - (2 + inst.distinctVertices.length)
        have hidx_lt : idx < inst.edges.length * k := by omega
        refine ⟨⟨idx / k, by
          rw [length_cleanedEdges]
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
          ⟨idx % k, Nat.mod_lt idx hkpos⟩, ?_⟩
        apply Fin.ext
        unfold convexZNode
        dsimp only
        have hdm := Nat.div_add_mod idx k
        rw [mul_comm k (idx / k)] at hdm
        omega

private theorem zNode_div_mod (k : ℕ) (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) (t : Fin k) :
    let nV := inst.distinctVertices.length
    let z := (convexZNode k inst e t).1
    2 + nV ≤ z ∧ z < 2 + nV + (cleanedEdges inst).length * k ∧
      (z - (2 + nV)) / k = e.1 ∧ (z - (2 + nV)) % k = t.1 := by
  intro nV z
  have hz : z = 2 + nV + e.1 * k + t.1 := rfl
  have hlt : e.1 * k + t.1 < (cleanedEdges inst).length * k := by
    calc e.1 * k + t.1 < e.1 * k + k := by omega
      _ = (e.1 + 1) * k := by ring
      _ ≤ (cleanedEdges inst).length * k := Nat.mul_le_mul_right k e.2
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by have := t.2; omega)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show z - (2 + nV) = t.1 + k * e.1 by rw [hz]; ring_nf; omega,
      Nat.add_mul_div_left _ _ hkpos, Nat.div_eq_of_lt t.2, zero_add]
  · rw [show z - (2 + nV) = t.1 + k * e.1 by rw [hz]; ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.2]

theorem convexNetwork_cap_s_t (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) :
    (convexNetwork k r inst).cap (convexNetwork k r inst).s (convexNetwork k r inst).t = 0 := by
  change convexCap k r inst 0 1 = 0
  unfold convexCap; dsimp only
  have h2 : ¬ (2 + inst.distinctVertices.length ≤ 1 ∧
      1 < 2 + inst.distinctVertices.length + (cleanedEdges inst).length * k) := by omega
  simp [h2]

theorem convexNetwork_cap_s_vNode (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (u : Fin inst.distinctVertices.length) :
    (convexNetwork k r inst).cap (convexNetwork k r inst).s (convexVNode k inst u) =
      ∑ e : Fin (cleanedEdges inst).length,
        if inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 then
          convexScale inst * (cleanedEdges inst)[e].1 * convexSlope1 k r
        else 0 := by
  change convexCap k r inst 0 (2 + u.1) = _
  unfold convexCap; dsimp only
  have h2 : 2 ≤ 2 + u.1 ∧ 2 + u.1 < 2 + inst.distinctVertices.length := ⟨by omega, by omega⟩
  simp only [↓reduceIte, h2, and_self, Nat.add_sub_cancel_left]
  have hget : inst.distinctVertices.getD u.1 0 = inst.distinctVertices[u] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u.2]; rfl
  rw [hget, list_sum_map_filter_eq (cleanedEdges inst)
      (fun e ↦ decide (inst.distinctVertices[u] ∈ e.2)) Prod.fst,
    list_sum_map_eq_fin_sum (cleanedEdges inst)
      (fun a ↦ if decide (inst.distinctVertices[u] ∈ a.2) then a.1 else 0),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases hmem : inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2
    · simp only [hmem, decide_true, ↓reduceIte]; ring
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]

theorem convexNetwork_cap_s_zNode (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) (t : Fin k) :
    (convexNetwork k r inst).cap (convexNetwork k r inst).s (convexZNode k inst e t) =
      if 1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length then
        convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1 *
          ((cleanedEdges inst)[e].2.length - t.1)
      else 0 := by
  change convexCap k r inst 0 (convexZNode k inst e t).1 = _
  unfold convexCap; dsimp only
  have ⟨hr1, hr2, hdiv, hmod⟩ := zNode_div_mod k inst e t
  have hnotU : ¬ (2 ≤ (convexZNode k inst e t).1 ∧
      (convexZNode k inst e t).1 < 2 + inst.distinctVertices.length) := by omega
  have hgetE : (cleanedEdges inst).getD e.1 (0, []) = (cleanedEdges inst)[e] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]; rfl
  simp only [↓reduceIte, hnotU, hr1, hr2, and_self, hdiv, hmod, hgetE,
    getD_convexDiff2Table k r t.2]

theorem convexNetwork_cap_vNode_t (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (u : Fin inst.distinctVertices.length) :
    (convexNetwork k r inst).cap (convexVNode k inst u) (convexNetwork k r inst).t =
      convexAlphaInt k r inst := by
  change convexCap k r inst (2 + u.1) 1 = _
  unfold convexCap; dsimp only
  have h2 : 2 ≤ 2 + u.1 ∧ 2 + u.1 < 2 + inst.distinctVertices.length := ⟨by omega, by omega⟩
  simp [h2]

theorem convexNetwork_cap_vNode_of_ne_t (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (u : Fin inst.distinctVertices.length) {j : Fin (convexNetSize k inst)}
    (hj : j ≠ (convexNetwork k r inst).t) :
    (convexNetwork k r inst).cap (convexVNode k inst u) j = 0 := by
  change convexCap k r inst (2 + u.1) j.1 = 0
  unfold convexCap; dsimp only
  have h2 : 2 ≤ 2 + u.1 ∧ 2 + u.1 < 2 + inst.distinctVertices.length := ⟨by omega, by omega⟩
  have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext (by simpa [convexNetwork] using h))
  simp [h2, hj1]

theorem convexNetwork_cap_zNode_vNode (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) (t : Fin k)
    (u : Fin inst.distinctVertices.length) :
    (convexNetwork k r inst).cap (convexZNode k inst e t) (convexVNode k inst u) =
      if 1 ≤ t.1 ∧ t.1 < (cleanedEdges inst)[e].2.length ∧
          inst.distinctVertices[u] ∈ (cleanedEdges inst)[e].2 then
        convexScale inst * (cleanedEdges inst)[e].1 * convexDiff2 k r t.1
      else 0 := by
  change convexCap k r inst (convexZNode k inst e t).1 (2 + u.1) = _
  unfold convexCap; dsimp only
  have ⟨hr1, hr2, hdiv, hmod⟩ := zNode_div_mod k inst e t
  have hne0 : (convexZNode k inst e t).1 ≠ 0 := by omega
  have hnotU : ¬ (2 ≤ (convexZNode k inst e t).1 ∧
      (convexZNode k inst e t).1 < 2 + inst.distinctVertices.length) := by omega
  have hjU : 2 ≤ 2 + u.1 ∧ 2 + u.1 < 2 + inst.distinctVertices.length := ⟨by omega, by omega⟩
  have hgetE : (cleanedEdges inst).getD e.1 (0, []) = (cleanedEdges inst)[e] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]; rfl
  have hgetV : inst.distinctVertices.getD u.1 0 = inst.distinctVertices[u] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u.2]; rfl
  simp only [hne0, ↓reduceIte, hnotU, hr1, hr2, and_self, hjU, hdiv, hmod, hgetE,
    Nat.add_sub_cancel_left, hgetV, getD_convexDiff2Table k r t.2]

theorem convexNetwork_cap_zNode_of_not_vNode (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance)
    (e : Fin (cleanedEdges inst).length) (t : Fin k) {j : Fin (convexNetSize k inst)}
    (hj : ∀ u, j ≠ convexVNode k inst u) :
    (convexNetwork k r inst).cap (convexZNode k inst e t) j = 0 := by
  change convexCap k r inst (convexZNode k inst e t).1 j.1 = 0
  unfold convexCap; dsimp only
  have ⟨hr1, hr2, _, _⟩ := zNode_div_mod k inst e t
  have hne0 : (convexZNode k inst e t).1 ≠ 0 := by omega
  have hnotU : ¬ (2 ≤ (convexZNode k inst e t).1 ∧
      (convexZNode k inst e t).1 < 2 + inst.distinctVertices.length) := by omega
  have hjnotU : ¬ (2 ≤ j.1 ∧ j.1 < 2 + inst.distinctVertices.length) := by
    rintro ⟨h1, h2⟩
    exact hj ⟨j.1 - 2, by omega⟩ (Fin.ext (by unfold convexVNode; dsimp only; omega))
  simp [hne0, hnotU, hr1, hr2, hjnotU]

/-! ### Polynomial-time flow-list encoding and Edmonds–Karp evaluation -/

/-- Exact value of the minimum `s`-`t` cut capacity of `convexNetwork k r inst`. -/
noncomputable def convexMinCutVal (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : ℕ :=
  (convexNetwork k r inst).cutCapacity
    ((convexNetwork k r inst).exists_maxFlow_eq_minCut
      (convexNetwork_s_ne_t k r inst)).choose_spec.choose

theorem convexMinCutVal_spec (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) :
    ∃ C_cut, (convexNetwork k r inst).IsMinCut C_cut ∧
      convexMinCutVal k r inst = (convexNetwork k r inst).cutCapacity C_cut := by
  have h := ((convexNetwork k r inst).exists_maxFlow_eq_minCut
    (convexNetwork_s_ne_t k r inst)).choose_spec.choose_spec
  exact ⟨_, h.2.1, rfl⟩

theorem cutCapacity_eq_convexMinCutVal {k : ℕ} {r : ℕ → ℚ} {inst : SwampInstance}
    {C_cut : Finset (Fin (convexNetSize k inst))}
    (hmin : (convexNetwork k r inst).IsMinCut C_cut) :
    (convexNetwork k r inst).cutCapacity C_cut = convexMinCutVal k r inst := by
  obtain ⟨C₀, hC₀, heq⟩ := convexMinCutVal_spec k r inst
  rw [heq]
  exact le_antisymm (hmin.2 C₀ hC₀.1) (hC₀.2 C_cut hmin.1)

/-- Executable polynomial-time list encoding matching `encodeFlowInput (convexNetwork k r inst)`. -/
def encodeConvexFlowList (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : List ℕ :=
  let n := convexNetSize k inst
  n :: 0 :: 1 :: (List.range (n * n)).map fun idx ↦ convexCap k r inst (idx / n) (idx % n)

private theorem encodeConvexFlowList_eq_encodeFlowInput (k : ℕ) (r : ℕ → ℚ)
    (inst : SwampInstance) :
    encodeConvexFlowList k r inst = encodeFlowInput (convexNetwork k r inst) := by
  unfold encodeConvexFlowList encodeFlowInput flattenMatrix convexNetwork
  dsimp only
  congr 3
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_cleanedEdges :
    ComputableInPolyTime cleanedEdges encSwampInstance
      (encList (encPair encNat (encList encNat))) := by
  unfold cleanedEdges
  have hfn : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × List ℕ) ↦ (p.2.1, p.1.cleanEdgeVerts p.2.2))
      (encPair encSwampInstance (encPair encNat (encList encNat)))
      (encPair encNat (encList encNat)) := by
    have h1 : ComputableInPolyTime
        (fun p : SwampInstance × (ℕ × List ℕ) ↦ p.2.1)
        (encPair encSwampInstance (encPair encNat (encList encNat))) encNat :=
      ComputableInPolyTime.id'.snd'.fst'
    have h2 : ComputableInPolyTime
        (fun p : SwampInstance × (ℕ × List ℕ) ↦ p.1.cleanEdgeVerts p.2.2)
        (encPair encSwampInstance (encPair encNat (encList encNat))) (encList encNat) :=
      SwampInstance.computableInPolyTime_cleanEdgeVerts.comp
        (ComputableInPolyTime.id'.fst'.pair ComputableInPolyTime.id'.snd'.snd')
    exact h1.pair h2
  exact ComputableInPolyTime.mapWith hfn ComputableInPolyTime.id'
    SwampInstance.computableInPolyTime_edges

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_convexNetSize (k : ℕ) :
    ComputableInPolyTime (convexNetSize k) encSwampInstance encUnary := by
  unfold convexNetSize
  have hnV : ComputableInPolyTime (fun inst : SwampInstance ↦ inst.distinctVertices.length)
      encSwampInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      SwampInstance.computableInPolyTime_distinctVertices
  have hm : ComputableInPolyTime (fun inst : SwampInstance ↦ inst.edges.length)
      encSwampInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encList encNat))).comp
      SwampInstance.computableInPolyTime_edges
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hnV)
    (ComputableInPolyTime.unary_mul' hm (ComputableInPolyTime.const k))

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_convexScale :
    ComputableInPolyTime convexScale encSwampInstance encNat := by
  unfold convexScale
  have hnV0 : ComputableInPolyTime (fun inst : SwampInstance ↦ inst.distinctVertices.length)
      encSwampInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      SwampInstance.computableInPolyTime_distinctVertices
  have hnV : ComputableInPolyTime (fun inst : SwampInstance ↦ inst.distinctVertices.length + 1)
      encSwampInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hnV0 (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.binary_mul.comp
    (hnV.pair SwampInstance.computableInPolyTime_thresholdDen)

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_convexAlphaInt (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (convexAlphaInt k r) encSwampInstance encNat := by
  unfold convexAlphaInt
  have hnV0 : ComputableInPolyTime (fun inst : SwampInstance ↦ inst.distinctVertices.length)
      encSwampInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      SwampInstance.computableInPolyTime_distinctVertices
  have hnV : ComputableInPolyTime (fun inst : SwampInstance ↦ inst.distinctVertices.length + 1)
      encSwampInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hnV0 (ComputableInPolyTime.const 1))
  have hD : ComputableInPolyTime (fun _ : SwampInstance ↦ rewardCommonDen k r)
      encSwampInstance encNat := ComputableInPolyTime.const (rewardCommonDen k r)
  have hmul1 := ComputableInPolyTime.binary_mul.comp (hnV.pair hD)
  have hmul2 := ComputableInPolyTime.binary_mul.comp
    (hmul1.pair SwampInstance.computableInPolyTime_thresholdNum)
  exact ComputableInPolyTime.binary_sub' hmul2 (ComputableInPolyTime.const 1)

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_convexCap (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ convexCap k r p.1 p.2.1 p.2.2)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat := by
  unfold convexCap
  have hV : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ p.1.distinctVertices)
      (encPair encSwampInstance (encPair encUnary encUnary)) (encList encNat) :=
    SwampInstance.computableInPolyTime_distinctVertices.comp ComputableInPolyTime.id'.fst'
  have hnV : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ p.1.distinctVertices.length)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hE : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ cleanedEdges p.1)
      (encPair encSwampInstance (encPair encUnary encUnary))
      (encList (encPair encNat (encList encNat))) :=
    computableInPolyTime_cleanedEdges.comp ComputableInPolyTime.id'.fst'
  have hm : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ (cleanedEdges p.1).length)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat (encList encNat))).comp hE
  have hC : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ convexScale p.1)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
    computableInPolyTime_convexScale.comp ComputableInPolyTime.id'.fst'
  have hi : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ p.2.1)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hj : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ p.2.2)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.id'.snd'.snd'
  have ule : ∀ {f g : SwampInstance × (ℕ × ℕ) → ℕ},
      ComputableInPolyTime f (encPair encSwampInstance (encPair encUnary encUnary)) encUnary →
      ComputableInPolyTime g (encPair encSwampInstance (encPair encUnary encUnary)) encUnary →
      ComputableInPolyTime (fun p ↦ decide (f p ≤ g p))
        (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    intro f g hf hg
    have hlt : ComputableInPolyTime (fun p ↦ decide (f p < g p + 1))
        (encPair encSwampInstance (encPair encUnary encUnary)) encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hf)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hg (ComputableInPolyTime.const 1)))
    convert hlt using 1
    funext p; simp only [Nat.lt_succ_iff]
  have ult : ∀ {f g : SwampInstance × (ℕ × ℕ) → ℕ},
      ComputableInPolyTime f (encPair encSwampInstance (encPair encUnary encUnary)) encUnary →
      ComputableInPolyTime g (encPair encSwampInstance (encPair encUnary encUnary)) encUnary →
      ComputableInPolyTime (fun p ↦ decide (f p < g p))
        (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    intro f g hf hg
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp hg)
  have h2nV : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦ 2 + p.1.distinctVertices.length)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hnV
  have h2nVmk : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        2 + p.1.distinctVertices.length + (cleanedEdges p.1).length * k)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    ComputableInPolyTime.unary_add' h2nV
      (ComputableInPolyTime.unary_mul' hm (ComputableInPolyTime.const k))
  -- Branch 1: i = 0, j ∈ [2, 2 + nV)
  have h_uJ : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦ p.1.distinctVertices.getD (p.2.2 - 2) 0)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput hV
      (ComputableInPolyTime.unary_sub' hj (ComputableInPolyTime.const 2)) 0
  have h_b1 : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        convexScale p.1 * convexSlope1 k r *
          (((cleanedEdges p.1).filter fun e ↦
            decide (p.1.distinctVertices.getD (p.2.2 - 2) 0 ∈ e.2)).map Prod.fst).sum)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat := by
    have hpred : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List ℕ) ↦ decide (q.1 ∈ q.2.2))
        (encPair encNat (encPair encNat (encList encNat))) encBool :=
      ComputableInPolyTime.decide_mem ComputableInPolyTime.id'.snd'.snd'
        ComputableInPolyTime.id'.fst'
    have hfilt := ComputableInPolyTime.filterWith hpred h_uJ hE
    have hmapFn : ComputableInPolyTime (fun q : Unit × (ℕ × List ℕ) ↦ q.2.1)
        (encPair encUnit (encPair encNat (encList encNat))) encNat :=
      ComputableInPolyTime.id'.snd'.fst'
    have hmap := ComputableInPolyTime.mapWith hmapFn (ComputableInPolyTime.const ()) hfilt
    have hsum := ComputableInPolyTime.binary_sum.comp hmap
    have hs1 : ComputableInPolyTime (fun _ : SwampInstance × (ℕ × ℕ) ↦ convexSlope1 k r)
        (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
      ComputableInPolyTime.const (convexSlope1 k r)
    exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mul.comp (hC.pair hs1)).pair hsum)
  -- Branch 2: i = 0, j ∈ [2 + nV, 2 + nV + m * k)
  have h_idxJ := ComputableInPolyTime.unary_sub' hj h2nV
  have h_eIdxJ := ComputableInPolyTime.unary_div' h_idxJ (ComputableInPolyTime.const k)
  have h_tJ := ComputableInPolyTime.unary_mod' h_idxJ (ComputableInPolyTime.const k)
  have h_eJ : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        (cleanedEdges p.1).getD ((p.2.2 - (2 + p.1.distinctVertices.length)) / k) (0, []))
      (encPair encSwampInstance (encPair encUnary encUnary)) (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.listGetDWithInput hE h_eIdxJ (0, [])
  have h_d2J : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        (convexDiff2Table k r).getD ((p.2.2 - (2 + p.1.distinctVertices.length)) % k) 0)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const (convexDiff2Table k r))
      h_tJ 0
  have h_eJlen : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        ((cleanedEdges p.1).getD
          ((p.2.2 - (2 + p.1.distinctVertices.length)) / k) (0, [])).2.length)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp h_eJ.snd'
  have h_b2_val : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        convexScale p.1 *
          ((cleanedEdges p.1).getD ((p.2.2 - (2 + p.1.distinctVertices.length)) / k) (0, [])).1 *
          (convexDiff2Table k r).getD ((p.2.2 - (2 + p.1.distinctVertices.length)) % k) 0 *
          (((cleanedEdges p.1).getD
              ((p.2.2 - (2 + p.1.distinctVertices.length)) / k) (0, [])).2.length -
            (p.2.2 - (2 + p.1.distinctVertices.length)) % k))
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat := by
    have hm1 := ComputableInPolyTime.binary_mul.comp (hC.pair h_eJ.fst')
    have hm2 := ComputableInPolyTime.binary_mul.comp (hm1.pair h_d2J)
    have hsub := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_sub' h_eJlen h_tJ)
    exact ComputableInPolyTime.binary_mul.comp (hm2.pair hsub)
  have h_b2_cond : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        decide (1 ≤ (p.2.2 - (2 + p.1.distinctVertices.length)) % k ∧
          (p.2.2 - (2 + p.1.distinctVertices.length)) % k <
            ((cleanedEdges p.1).getD
              ((p.2.2 - (2 + p.1.distinctVertices.length)) / k) (0, [])).2.length))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.bool_and.comp
      ((ule (ComputableInPolyTime.const 1) h_tJ).pair (ult h_tJ h_eJlen))
    convert h using 1; funext p; simp
  -- Branch 3: i ∈ [2, 2 + nV), j = 1
  have h_b3_val : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦ convexAlphaInt k r p.1)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
    (computableInPolyTime_convexAlphaInt k r).comp ComputableInPolyTime.id'.fst'
  have h_j1 : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ decide (p.2.2 = 1))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.unary_beq hj (ComputableInPolyTime.const 1)
    convert h using 1
  -- Branch 4: i ∈ [2 + nV, 2 + nV + m * k), j ∈ [2, 2 + nV)
  have h_idxI := ComputableInPolyTime.unary_sub' hi h2nV
  have h_eIdxI := ComputableInPolyTime.unary_div' h_idxI (ComputableInPolyTime.const k)
  have h_tI := ComputableInPolyTime.unary_mod' h_idxI (ComputableInPolyTime.const k)
  have h_eI : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        (cleanedEdges p.1).getD ((p.2.1 - (2 + p.1.distinctVertices.length)) / k) (0, []))
      (encPair encSwampInstance (encPair encUnary encUnary)) (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.listGetDWithInput hE h_eIdxI (0, [])
  have h_d2I : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        (convexDiff2Table k r).getD ((p.2.1 - (2 + p.1.distinctVertices.length)) % k) 0)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const (convexDiff2Table k r))
      h_tI 0
  have h_eIlen : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        ((cleanedEdges p.1).getD
          ((p.2.1 - (2 + p.1.distinctVertices.length)) / k) (0, [])).2.length)
      (encPair encSwampInstance (encPair encUnary encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp h_eI.snd'
  have h_b4_val : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        convexScale p.1 *
          ((cleanedEdges p.1).getD ((p.2.1 - (2 + p.1.distinctVertices.length)) / k) (0, [])).1 *
          (convexDiff2Table k r).getD ((p.2.1 - (2 + p.1.distinctVertices.length)) % k) 0)
      (encPair encSwampInstance (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_mul.comp (hC.pair h_eI.fst')).pair h_d2I)
  have h_b4_cond : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        decide (1 ≤ (p.2.1 - (2 + p.1.distinctVertices.length)) % k ∧
          (p.2.1 - (2 + p.1.distinctVertices.length)) % k <
            ((cleanedEdges p.1).getD
              ((p.2.1 - (2 + p.1.distinctVertices.length)) / k) (0, [])).2.length ∧
          p.1.distinctVertices.getD (p.2.2 - 2) 0 ∈
            ((cleanedEdges p.1).getD
              ((p.2.1 - (2 + p.1.distinctVertices.length)) / k) (0, [])).2))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have hmem := ComputableInPolyTime.decide_mem h_eI.snd' h_uJ
    have h := ComputableInPolyTime.bool_and.comp
      ((ule (ComputableInPolyTime.const 1) h_tI).pair
        (ComputableInPolyTime.bool_and.comp ((ult h_tI h_eIlen).pair hmem)))
    convert h using 1; funext p; simp
  have h_i0 : ComputableInPolyTime (fun p : SwampInstance × (ℕ × ℕ) ↦ decide (p.2.1 = 0))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.unary_beq hi (ComputableInPolyTime.const 0)
    convert h using 1
  have h_jU : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        decide (2 ≤ p.2.2 ∧ p.2.2 < 2 + p.1.distinctVertices.length))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.bool_and.comp
      ((ule (ComputableInPolyTime.const 2) hj).pair (ult hj h2nV))
    convert h using 1; funext p; simp
  have h_jZ : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        decide (2 + p.1.distinctVertices.length ≤ p.2.2 ∧
          p.2.2 < 2 + p.1.distinctVertices.length + (cleanedEdges p.1).length * k))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.bool_and.comp ((ule h2nV hj).pair (ult hj h2nVmk))
    convert h using 1; funext p; simp
  have h_iU : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        decide (2 ≤ p.2.1 ∧ p.2.1 < 2 + p.1.distinctVertices.length))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.bool_and.comp
      ((ule (ComputableInPolyTime.const 2) hi).pair (ult hi h2nV))
    convert h using 1; funext p; simp
  have h_iZ : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × ℕ) ↦
        decide (2 + p.1.distinctVertices.length ≤ p.2.1 ∧
          p.2.1 < 2 + p.1.distinctVertices.length + (cleanedEdges p.1).length * k))
      (encPair encSwampInstance (encPair encUnary encUnary)) encBool := by
    have h := ComputableInPolyTime.bool_and.comp ((ule h2nV hi).pair (ult hi h2nVmk))
    convert h using 1; funext p; simp
  have hbr2 := ComputableInPolyTime.ite' h_b2_cond h_b2_val (ComputableInPolyTime.const 0)
  have hbr0 := ComputableInPolyTime.ite' h_jU h_b1
    (ComputableInPolyTime.ite' h_jZ hbr2 (ComputableInPolyTime.const 0))
  have hbr3 := ComputableInPolyTime.ite' h_j1 h_b3_val (ComputableInPolyTime.const 0)
  have hbr4 := ComputableInPolyTime.ite' h_jU
    (ComputableInPolyTime.ite' h_b4_cond h_b4_val (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0)
  have hall := ComputableInPolyTime.ite' h_i0 hbr0
    (ComputableInPolyTime.ite' h_iU hbr3
      (ComputableInPolyTime.ite' h_iZ hbr4 (ComputableInPolyTime.const 0)))
  convert hall using 1
  funext p
  simp only [decide_eq_true_eq]

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_encodeConvexFlowList (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (encodeConvexFlowList k r) encSwampInstance (encList encNat) := by
  unfold encodeConvexFlowList
  have hn : ComputableInPolyTime (convexNetSize k) encSwampInstance encUnary :=
    computableInPolyTime_convexNetSize k
  have hnsq : ComputableInPolyTime (fun inst ↦ convexNetSize k inst * convexNetSize k inst)
      encSwampInstance encUnary := ComputableInPolyTime.unary_mul' hn hn
  have hrange : ComputableInPolyTime
      (fun inst ↦ List.range (convexNetSize k inst * convexNetSize k inst))
      encSwampInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hnsq
  have hfn : ComputableInPolyTime
      (fun p : SwampInstance × ℕ ↦
        convexCap k r p.1 (p.2 / convexNetSize k p.1) (p.2 % convexNetSize k p.1))
      (encPair encSwampInstance encUnary) encNat := by
    have hdiv := ComputableInPolyTime.unary_div' ComputableInPolyTime.id'.snd'
      (hn.comp ComputableInPolyTime.id'.fst')
    have hmod := ComputableInPolyTime.unary_mod' ComputableInPolyTime.id'.snd'
      (hn.comp ComputableInPolyTime.id'.fst')
    have hdm : ComputableInPolyTime
        (fun p : SwampInstance × ℕ ↦ (p.2 / convexNetSize k p.1, p.2 % convexNetSize k p.1))
        (encPair encSwampInstance encUnary) (encPair encUnary encUnary) :=
      hdiv.pair hmod
    exact (computableInPolyTime_convexCap k r).comp (ComputableInPolyTime.id'.fst'.pair hdm)
  have hmat := ComputableInPolyTime.mapWith hfn ComputableInPolyTime.id' hrange
  have hn_bin := ComputableInPolyTime.unary_to_binary.comp hn
  have hc1 : ComputableInPolyTime (fun _ : SwampInstance ↦ (1 : ℕ)) encSwampInstance encNat :=
    ComputableInPolyTime.const 1
  have hc0 : ComputableInPolyTime (fun _ : SwampInstance ↦ (0 : ℕ)) encSwampInstance encNat :=
    ComputableInPolyTime.const 0
  have h1 := (ComputableInPolyTime.cons encNat).comp (hc1.pair hmat)
  have h2 := (ComputableInPolyTime.cons encNat).comp (hc0.pair h1)
  exact (ComputableInPolyTime.cons encNat).comp (hn_bin.pair h2)

private theorem lt_two_pow_length_encNat (a : ℕ) : a < 2 ^ (encNat a).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mp le_rfl

/-- Polynomial-time computability of `convexMinCutVal k r` via `exists_edmondsKarp_program`
and the Word-RAM-to-Turing-machine simulation theorem. -/
theorem computableInPolyTime_convexMinCutVal (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (convexMinCutVal k r) encSwampInstance encNat := by
  obtain ⟨R, C, pc, hCpos, prog, hprog⟩ := exists_edmondsKarp_program
  let M : ℕ := convexSlope1 k r +
    ((convexDiff2Table k r).foldl max 0) + rewardCommonDen k r + k + 2
  let capB : SwampInstance → ℕ := fun inst ↦
    let L := (encSwampInstance inst).length
    (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1)
  have hcap_le : ∀ (inst : SwampInstance) (u v : Fin (convexNetSize k inst)),
      (convexNetwork k r inst).cap u v ≤ capB inst := by
    intro inst u v
    set L := (encSwampInstance inst).length
    have hnV : inst.distinctVertices.length ≤ L := inst.length_distinctVertices_le_enc
    have hm : (cleanedEdges inst).length ≤ L := by
      rw [length_cleanedEdges]; exact inst.length_edges_le_enc
    have hnum_lt : inst.thresholdNum < 2 ^ L := by
      have h1 := inst.length_encNat_thresholdNum_le_enc
      exact Nat.lt_of_lt_of_le (lt_two_pow_length_encNat _) (Nat.pow_le_pow_right (by omega) h1)
    have hden_lt : inst.thresholdDen < 2 ^ L := by
      have h1 := inst.length_encNat_thresholdDen_le_enc
      exact Nat.lt_of_lt_of_le (lt_two_pow_length_encNat _) (Nat.pow_le_pow_right (by omega) h1)
    have hw_lt : ∀ e ∈ cleanedEdges inst, e.1 < 2 ^ L := by
      intro e he
      unfold cleanedEdges at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have h1 := inst.length_encNat_weight_le_enc he₀
      exact Nat.lt_of_lt_of_le (lt_two_pow_length_encNat _) (Nat.pow_le_pow_right (by omega) h1)
    have hsum_w : ((cleanedEdges inst).map Prod.fst).sum ≤ L * 2 ^ L := by
      have h1 : ((cleanedEdges inst).map Prod.fst).sum ≤ (cleanedEdges inst).length * 2 ^ L := by
        have : ∀ l : List (ℕ × List ℕ), (∀ e ∈ l, e.1 ≤ 2 ^ L) →
            (l.map Prod.fst).sum ≤ l.length * 2 ^ L := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have ha := hl a (by simp)
            have hl' := ih (fun e he ↦ hl e (by simp [he]))
            omega
        exact this _ (fun e he ↦ (hw_lt e he).le)
      exact h1.trans (Nat.mul_le_mul_right _ hm)
    have hd2_le : ∀ t, (convexDiff2Table k r).getD t 0 ≤ M := by
      intro t
      have hfold : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons x l ih =>
          intro a
          simp only [List.foldl_cons]
          have h1 := ih (max a x)
          refine ⟨(le_max_left a x).trans h1.1, fun y hy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact (le_max_right a y).trans h1.1
          · exact h1.2 y hy'
      by_cases hlt : t < (convexDiff2Table k r).length
      · have hmem : (convexDiff2Table k r).getD t 0 ∈ convexDiff2Table k r := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        exact ((hfold _ 0).2 _ hmem).trans (by dsimp only [M]; omega)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        exact Nat.zero_le M
    have hC_le : convexScale inst ≤ (L + 2) * (2 ^ L + 1) := by
      unfold convexScale
      exact Nat.mul_le_mul (by omega) (by omega)
    have helen_le : ∀ e ∈ cleanedEdges inst, e.2.length ≤ L := by
      intro e he
      unfold cleanedEdges at he
      obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
      rw [inst.length_cleanEdgeVerts]
      have hsub : e₀.2.toFinset.filter (· ∈ inst.vertices) ⊆ inst.vertices.toFinset := by
        intro x hx; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      exact (Finset.card_le_card hsub).trans
        (inst.vertices.toFinset_card_le.trans inst.length_vertices_le_enc)
    have hgetE_le : ∀ idx, ((cleanedEdges inst).getD idx (0, [])).1 ≤ 2 ^ L ∧
        ((cleanedEdges inst).getD idx (0, [])).2.length ≤ L := by
      intro idx
      by_cases hlt : idx < (cleanedEdges inst).length
      · have hmem : (cleanedEdges inst).getD idx (0, []) ∈ cleanedEdges inst := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        exact ⟨(hw_lt _ hmem).le, helen_le _ hmem⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        simp
    change convexCap k r inst u.1 v.1 ≤ capB inst
    unfold convexCap
    dsimp only
    split_ifs
    · have hfilt_le : (((cleanedEdges inst).filter fun e ↦
          decide (inst.distinctVertices.getD (v.1 - 2) 0 ∈ e.2)).map Prod.fst).sum ≤
          L * 2 ^ L := by
        have hsub : ∀ (l : List (ℕ × List ℕ)) (p : ℕ × List ℕ → Bool),
            ((l.filter p).map Prod.fst).sum ≤ (l.map Prod.fst).sum := by
          intro l p
          induction l with
          | nil => simp
          | cons a l ih => cases hp : p a <;> simp [hp] <;> omega
        exact (hsub _ _).trans hsum_w
      have hs1 : convexSlope1 k r ≤ M := by dsimp only [M]; omega
      have h1 : convexScale inst * convexSlope1 k r *
          (((cleanedEdges inst).filter fun e ↦
            decide (inst.distinctVertices.getD (v.1 - 2) 0 ∈ e.2)).map Prod.fst).sum ≤
          ((L + 2) * (2 ^ L + 1)) * (M + 1) * ((L + 2) * (2 ^ L + 1)) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul hC_le (by omega)) ?_
        calc _ ≤ L * 2 ^ L := hfilt_le
          _ ≤ (L + 2) * (2 ^ L + 1) := Nat.mul_le_mul (by omega) (by omega)
      change _ ≤ (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1)
      have hM1 : 1 ≤ M + 1 := by omega
      calc _ ≤ ((L + 2) * (2 ^ L + 1)) * (M + 1) * ((L + 2) * (2 ^ L + 1)) := h1
        _ ≤ ((L + 2) * (2 ^ L + 1)) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1) := by
          have : ((L + 2) * (2 ^ L + 1)) * (M + 1) * ((L + 2) * (2 ^ L + 1)) * 1 ≤
              ((L + 2) * (2 ^ L + 1)) * (M + 1) * ((L + 2) * (2 ^ L + 1)) * (M + 1) :=
            Nat.mul_le_mul_left _ hM1
          linarith
    · set eIdx := (v.1 - (2 + inst.distinctVertices.length)) / k
      set tIdx := (v.1 - (2 + inst.distinctVertices.length)) % k
      have he := hgetE_le eIdx
      have hd2 := hd2_le tIdx
      have hsub_le : ((cleanedEdges inst).getD eIdx (0, [])).2.length - tIdx ≤ L + 2 :=
        (Nat.sub_le _ _).trans (he.2.trans (by omega))
      change _ ≤ (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1)
      have h1 : convexScale inst * ((cleanedEdges inst).getD eIdx (0, [])).1 *
          (convexDiff2Table k r).getD tIdx 0 *
            (((cleanedEdges inst).getD eIdx (0, [])).2.length - tIdx) ≤
          (L + 2) * (2 ^ L + 1) * (2 ^ L + 1) * (M + 1) * (L + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hC_le (by omega)) (by omega)) hsub_le
      have hM1 : 1 ≤ M + 1 := by omega
      have h2 : (L + 2) * (2 ^ L + 1) * (2 ^ L + 1) * (M + 1) * (L + 2) * 1 ≤
          (L + 2) * (2 ^ L + 1) * (2 ^ L + 1) * (M + 1) * (L + 2) * (M + 1) :=
        Nat.mul_le_mul_left _ hM1
      linarith
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · unfold convexAlphaInt
      refine (Nat.sub_le _ _).trans ?_
      have h1 : (inst.distinctVertices.length + 1) * rewardCommonDen k r * inst.thresholdNum ≤
          (L + 2) * (M + 1) * (2 ^ L + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by dsimp only [M]; omega)) (by omega)
      change _ ≤ (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1)
      have hp : 1 ≤ (2 ^ L + 1) * (M + 1) * (L + 2) := by
        have : 1 ≤ 2 ^ L + 1 := by omega
        have : 1 ≤ M + 1 := by omega
        have : 1 ≤ L + 2 := by omega
        nlinarith
      have h2 : (L + 2) * (M + 1) * (2 ^ L + 1) * 1 ≤
          (L + 2) * (M + 1) * (2 ^ L + 1) * ((2 ^ L + 1) * (M + 1) * (L + 2)) :=
        Nat.mul_le_mul_left _ hp
      linarith
    · exact Nat.zero_le _
    · set eIdx := (u.1 - (2 + inst.distinctVertices.length)) / k
      set tIdx := (u.1 - (2 + inst.distinctVertices.length)) % k
      have he := hgetE_le eIdx
      have hd2 := hd2_le tIdx
      change _ ≤ (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1)
      have h1 : convexScale inst * ((cleanedEdges inst).getD eIdx (0, [])).1 *
          (convexDiff2Table k r).getD tIdx 0 ≤
          (L + 2) * (2 ^ L + 1) * (2 ^ L + 1) * (M + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hC_le (by omega)) (by omega)
      have hp : 1 ≤ (M + 1) * (L + 2) := by
        have : 1 ≤ M + 1 := by omega
        have : 1 ≤ L + 2 := by omega
        nlinarith
      have h2 : (L + 2) * (2 ^ L + 1) * (2 ^ L + 1) * (M + 1) * 1 ≤
          (L + 2) * (2 ^ L + 1) * (2 ^ L + 1) * (M + 1) * ((M + 1) * (L + 2)) :=
        Nat.mul_le_mul_left _ hp
      linarith
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  let allowed : SwampInstance → ℕ → Prop := fun inst w ↦
    Cslib.WordRAM.Fits w (ekWorkspace (convexNetSize k inst)) ∧
    Cslib.WordRAM.Fits w (ekBound (convexNetSize k inst) (capB inst))
  have hcomp : prog.ComputesInTime
      (fun _ inst ↦ encodeConvexFlowList k r inst)
      (fun inst _ ↦ C * (convexNetSize k inst + 1) ^ 5)
      allowed (convexMinCutVal k r) := by
    intro inst w hall _
    dsimp only
    rw [encodeConvexFlowList_eq_encodeFlowInput]
    obtain ⟨y, steps, res, f, hruns, hhalt, hsteps, _, _, hmin, _, _, hres⟩ :=
      hprog (convexNetwork k r inst) (capB inst) w (convexNetwork_s_ne_t k r inst)
        (hcap_le inst) hall.1 hall.2
    refine ⟨steps + 1, ?_, hsteps⟩
    rw [← cutCapacity_eq_convexMinCutVal hmin, ← hres]
    exact ⟨⟨pc, y⟩, steps, hruns, hhalt, rfl⟩
  have hN_le : ∀ inst, convexNetSize k inst ≤ (k + 1) * (encSwampInstance inst).length + 2 := by
    intro inst
    unfold convexNetSize
    have h1 := inst.length_distinctVertices_le_enc
    have h2 := inst.length_edges_le_enc
    nlinarith
  let W0 : ℕ := 20 + 6 * (M + 1) + 6 * (k + 2)
  let width : SwampInstance → ℕ := fun inst ↦
    W0 + 10 * (encSwampInstance inst).length +
      (encList encNat (encodeConvexFlowList k r inst)).length
  have hwidth_poly : ComputableInPolyTime width encSwampInstance encUnary := by
    have hL : ComputableInPolyTime (fun inst ↦ (encSwampInstance inst).length)
        encSwampInstance encUnary :=
      ComputableInPolyTime.encoding_length encSwampInstance
    have hencLen : ComputableInPolyTime
        (fun inst ↦ (encList encNat (encodeConvexFlowList k r inst)).length)
        encSwampInstance encUnary :=
      (ComputableInPolyTime.encoding_length (encList encNat)).comp
        (computableInPolyTime_encodeConvexFlowList k r)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const W0)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 10) hL))
      hencLen
  have hlt_pow : ∀ n : ℕ, n < 2 ^ n := fun _ ↦ Nat.lt_two_pow_self
  have hall_width : ∀ inst, allowed inst (width inst) := by
    intro inst
    set L := (encSwampInstance inst).length
    set n := convexNetSize k inst
    have hn : n ≤ (k + 1) * L + 2 := hN_le inst
    have hw_ge : W0 + 10 * L ≤ width inst := Nat.le_add_right _ _
    have hpow_mono : 2 ^ (W0 + 10 * L) ≤ 2 ^ width inst :=
      Nat.pow_le_pow_right (by omega) hw_ge
    have hL2 : L + 2 < 2 ^ (L + 2) := hlt_pow (L + 2)
    have hM1 : M + 1 < 2 ^ (M + 1) := hlt_pow (M + 1)
    have hk2 : k + 2 < 2 ^ (k + 2) := hlt_pow (k + 2)
    have h2L1 : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hn_lt : n + 1 < 2 ^ (L + k + 4) := by
      calc n + 1 ≤ (k + 2) * (L + 2) := by nlinarith
        _ < 2 ^ (k + 2) * 2 ^ (L + 2) := Nat.mul_lt_mul'' hk2 hL2
        _ = 2 ^ (L + k + 4) := by rw [← pow_add]; congr 1; omega
    have hB_lt : capB inst + 1 < 2 ^ (4 * L + 2 * M + 10) := by
      have hcapB_eq : capB inst = (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) *
          (L + 2) * (2 ^ L + 1) := rfl
      rw [hcapB_eq]
      have h1 : (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) * (2 ^ L + 1) <
          2 ^ (L + 2) * 2 ^ (L + 1) * 2 ^ (M + 1) * 2 ^ (M + 1) * 2 ^ (L + 2) * 2 ^ (L + 1) := by
        have hp1 : (L + 2) * (2 ^ L + 1) < 2 ^ (L + 2) * 2 ^ (L + 1) :=
          Nat.mul_lt_mul_of_lt_of_le' hL2 h2L1 (by positivity)
        have hp2 : (L + 2) * (2 ^ L + 1) * (M + 1) < 2 ^ (L + 2) * 2 ^ (L + 1) * 2 ^ (M + 1) :=
          Nat.mul_lt_mul'' hp1 hM1
        have hp3 : (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) <
            2 ^ (L + 2) * 2 ^ (L + 1) * 2 ^ (M + 1) * 2 ^ (M + 1) :=
          Nat.mul_lt_mul'' hp2 hM1
        have hp4 : (L + 2) * (2 ^ L + 1) * (M + 1) * (M + 1) * (L + 2) <
            2 ^ (L + 2) * 2 ^ (L + 1) * 2 ^ (M + 1) * 2 ^ (M + 1) * 2 ^ (L + 2) :=
          Nat.mul_lt_mul'' hp3 hL2
        exact Nat.mul_lt_mul_of_lt_of_le' hp4 h2L1 (by positivity)
      have h2 : 2 ^ (L + 2) * 2 ^ (L + 1) * 2 ^ (M + 1) * 2 ^ (M + 1) * 2 ^ (L + 2) *
          2 ^ (L + 1) = 2 ^ (4 * L + 2 * M + 8) := by
        simp only [← pow_add]; congr 1; omega
      have h3 : 2 ^ (4 * L + 2 * M + 8) + 1 ≤ 2 ^ (4 * L + 2 * M + 10) := by
        have hpow : 2 ^ (4 * L + 2 * M + 10) = 2 ^ (4 * L + 2 * M + 8) * 4 := by
          rw [show 4 * L + 2 * M + 10 = (4 * L + 2 * M + 8) + 2 by omega, pow_add]; norm_num
        have hpos : 1 ≤ 2 ^ (4 * L + 2 * M + 8) := Nat.one_le_two_pow
        omega
      omega
    constructor
    · change ekWorkspace n < 2 ^ width inst
      unfold ekWorkspace
      have hws : 4 + 2 * (n * n) + 2 * n ≤ 4 * (n + 1) * (n + 1) := by nlinarith
      have h4 : 4 * (n + 1) * (n + 1) < 2 ^ 2 * 2 ^ (L + k + 4) * 2 ^ (L + k + 4) := by
        have := Nat.mul_lt_mul'' hn_lt hn_lt
        have : 4 = 2 ^ 2 := by norm_num
        nlinarith
      have heq : 2 ^ 2 * 2 ^ (L + k + 4) * 2 ^ (L + k + 4) = 2 ^ (2 * L + 2 * k + 10) := by
        simp only [← pow_add]; congr 1; omega
      have hle_exp : 2 * L + 2 * k + 10 ≤ W0 + 10 * L := by dsimp only [W0]; omega
      exact lt_of_le_of_lt hws
        (lt_of_lt_of_le (h4.trans_eq heq)
          ((Nat.pow_le_pow_right (by omega) hle_exp).trans hpow_mono))
    · change ekBound n (capB inst) < 2 ^ width inst
      unfold ekBound
      have hn3_le : n * n * n ≤ (n + 1) * (n + 1) * (n + 1) := by nlinarith
      have hn2_le : n * n ≤ (n + 1) * (n + 1) * (n + 1) := by nlinarith
      have h1_le : 1 ≤ (n + 1) * (n + 1) * (n + 1) := by nlinarith
      have heb : n * n * n + n * n * capB inst + 3 * capB inst + 1 ≤
          4 * ((n + 1) * (n + 1) * (n + 1)) * (capB inst + 1) := by nlinarith
      have hn3 : (n + 1) * (n + 1) * (n + 1) <
          2 ^ (L + k + 4) * 2 ^ (L + k + 4) * 2 ^ (L + k + 4) :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hn_lt hn_lt) hn_lt
      have htot : 4 * ((n + 1) * (n + 1) * (n + 1)) * (capB inst + 1) <
          2 ^ 2 * (2 ^ (L + k + 4) * 2 ^ (L + k + 4) * 2 ^ (L + k + 4)) *
            2 ^ (4 * L + 2 * M + 10) := by
        have hmul := Nat.mul_lt_mul'' hn3 hB_lt
        have : 4 = 2 ^ 2 := by norm_num
        nlinarith
      have heq : 2 ^ 2 * (2 ^ (L + k + 4) * 2 ^ (L + k + 4) * 2 ^ (L + k + 4)) *
          2 ^ (4 * L + 2 * M + 10) = 2 ^ (7 * L + 3 * k + 2 * M + 24) := by
        simp only [← pow_add]; congr 1; omega
      have hle_exp : 7 * L + 3 * k + 2 * M + 24 ≤ W0 + 10 * L := by dsimp only [W0]; omega
      exact lt_of_le_of_lt heb
        (lt_of_lt_of_le (htot.trans_eq heq)
          ((Nat.pow_le_pow_right (by omega) hle_exp).trans hpow_mono))
  have hfits : ∀ inst, Cslib.WordRAM.InputFits (width inst) (encodeConvexFlowList k r inst) :=
    fun _ ↦ Cslib.WordRAM.inputFits_of_length_encList_le (Nat.le_add_left _ _)
  have htime : PolyBounded (fun inst ↦ (encSwampInstance inst).length)
      (fun inst ↦ C * (convexNetSize k inst + 1) ^ 5) := by
    have hn1 : ComputableInPolyTime (fun inst ↦ convexNetSize k inst + 1)
        encSwampInstance encUnary :=
      ComputableInPolyTime.unary_add' (computableInPolyTime_convexNetSize k)
        (ComputableInPolyTime.const 1)
    have hn2 := ComputableInPolyTime.unary_mul' hn1 hn1
    have hn4 := ComputableInPolyTime.unary_mul' hn2 hn2
    have hn5 := ComputableInPolyTime.unary_mul' hn4 hn1
    have hfn : ComputableInPolyTime (fun inst ↦ C * (convexNetSize k inst + 1) ^ 5)
        encSwampInstance encUnary := by
      have h := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C) hn5
      convert h using 1
      funext inst; ring
    exact hfn.polyBounded
  exact hcomp.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedExactOp_polyTime hwidth_poly
    hall_width hfits (computableInPolyTime_encodeConvexFlowList k r) htime

/-- Table `[r_ℕ(0), ..., r_ℕ(k)]` for polynomial-time evaluation of `scaledTotalReward`. -/
def scaledRewardTable (k : ℕ) (r : ℕ → ℚ) : List ℕ :=
  (List.range (k + 1)).map (scaledRewardNat k r)

private theorem getD_scaledRewardTable (k : ℕ) (r : ℕ → ℚ) {i : ℕ} (hi : i ≤ k) :
    (scaledRewardTable k r).getD i 0 = scaledRewardNat k r i := by
  unfold scaledRewardTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp

/-- Executable polynomial-time version of `scaledTotalReward` using `scaledRewardTable`. -/
def scaledTotalRewardExec (k : ℕ) (r : ℕ → ℚ) (inst : SwampInstance) : ℕ :=
  convexScale inst *
    ((cleanedEdges inst).map fun e ↦ e.1 * (scaledRewardTable k r).getD e.2.length 0).sum

theorem scaledTotalRewardExec_eq {k : ℕ} {r : ℕ → ℚ} {inst : SwampInstance}
    (hmax : inst.MaxEdgeSizeLe k) :
    scaledTotalRewardExec k r inst = scaledTotalReward k r inst := by
  unfold scaledTotalRewardExec scaledTotalReward
  congr 2
  refine List.map_congr_left fun e he ↦ ?_
  unfold cleanedEdges at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  have hlen : (inst.cleanEdgeVerts e₀.2).length ≤ k := by
    rw [inst.length_cleanEdgeVerts]; exact hmax.card_le e₀ he₀
  rw [getD_scaledRewardTable k r hlen]

attribute [local irreducible] ComputableInPolyTime in
theorem computableInPolyTime_scaledTotalRewardExec (k : ℕ) (r : ℕ → ℚ) :
    ComputableInPolyTime (scaledTotalRewardExec k r) encSwampInstance encNat := by
  unfold scaledTotalRewardExec
  have hfn : ComputableInPolyTime
      (fun q : Unit × (ℕ × List ℕ) ↦
        q.2.1 * (scaledRewardTable k r).getD q.2.2.length 0)
      (encPair encUnit (encPair encNat (encList encNat))) encNat := by
    have hlen : ComputableInPolyTime
        (fun q : Unit × (ℕ × List ℕ) ↦ q.2.2.length)
        (encPair encUnit (encPair encNat (encList encNat))) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp ComputableInPolyTime.id'.snd'.snd'
    have htab : ComputableInPolyTime
        (fun q : Unit × (ℕ × List ℕ) ↦ (scaledRewardTable k r).getD q.2.2.length 0)
        (encPair encUnit (encPair encNat (encList encNat))) encNat :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const (scaledRewardTable k r))
        hlen 0
    exact ComputableInPolyTime.binary_mul.comp (ComputableInPolyTime.id'.snd'.fst'.pair htab)
  have hmap := ComputableInPolyTime.mapWith hfn (ComputableInPolyTime.const ())
    computableInPolyTime_cleanedEdges
  exact ComputableInPolyTime.binary_mul.comp
    (computableInPolyTime_convexScale.pair (ComputableInPolyTime.binary_sum.comp hmap))

end Papers.arxiv_2506_12998
