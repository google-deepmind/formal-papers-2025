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

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2506_12998.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Encoded Decision Problem `SWAMP(r)` (Section 2 & Section 3)

Defines the binary-encoded decision problem `SWAMP(r)` (`SwampInstance`, `encSwampInstance`,
and `SwampDecision k r`) shared by both the polynomial-time algorithm for convex rewards
(Theorem `thr:poly`) and the NP-hardness reduction for non-convex non-corner rewards
(Theorem `prop:nphard`) of `arXiv:2506.12998`.

## Main definitions

* `Papers.arxiv_2506_12998.SwampInstance`: finite integer-weighted hypergraph `(V, E, w)`
  together with a rational density threshold `thresholdNum / thresholdDen`.
* `Papers.arxiv_2506_12998.encSwampInstance`: canonical bitstring encoding of
  `SwampInstance` via `encPair`, `encList`, and `encNat`.
* `Papers.arxiv_2506_12998.SwampInstance.distinctVertices`: deduplicated declared vertex list.
* `Papers.arxiv_2506_12998.SwampInstance.toHypergraph`: interpretation of a valid
  `SwampInstance` as a `SwampHypergraph`.
* `Papers.arxiv_2506_12998.SwampDecision`: the decision language `SWAMP(r)` asking whether
  there exists a nonempty subset `S ⊆ V` with density at least `thresholdNum / thresholdDen`.

## Main results

* `Papers.arxiv_2506_12998.mem_swampDecision_iff_exists_density_ge`: exact 1-to-1 bridge
  between `inst ∈ SwampDecision k r` and `SwampHypergraph.density` on `inst.toHypergraph`.
* `Papers.arxiv_2506_12998.SwampInstance.computableInPolyTime_*`: polynomial-time field
  projections, constructors, and deduplication certificates.
* `Papers.arxiv_2506_12998.SwampInstance.length_*_le_enc`: linear bit-length bounds
  relating vertex/edge counts and binary weights to `(encSwampInstance inst).length`.
-/

public section

namespace Papers.arxiv_2506_12998

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### `SwampInstance` and its canonical bitstring encoding -/

/-- A binary-encoded decision instance of `SWAMP(r)`: declared vertices `vertices`, weighted
hyperedges `(weight, members)` in `edges`, and a rational density threshold
`thresholdNum / thresholdDen`. -/
@[ext]
structure SwampInstance where
  /-- Declared vertices of the hypergraph (possibly with repetitions). -/
  vertices : List ℕ
  /-- Weighted hyperedges `(weight, memberList)`. -/
  edges : List (ℕ × List ℕ)
  /-- Numerator of the rational density threshold. -/
  thresholdNum : ℕ
  /-- Denominator of the rational density threshold (`0` is rejected as invalid). -/
  thresholdDen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation used to define `encSwampInstance`. -/
def SwampInstance.toTuple (inst : SwampInstance) :
    (List ℕ × List (ℕ × List ℕ)) × (ℕ × ℕ) :=
  ((inst.vertices, inst.edges), (inst.thresholdNum, inst.thresholdDen))

/-- Inverse of `SwampInstance.toTuple`. -/
def SwampInstance.ofTuple (t : (List ℕ × List (ℕ × List ℕ)) × (ℕ × ℕ)) : SwampInstance :=
  ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩

/-- Equivalence between `SwampInstance` and its nested tuple representation. -/
def SwampInstance.tupleEquiv :
    SwampInstance ≃ (List ℕ × List (ℕ × List ℕ)) × (ℕ × ℕ) where
  toFun := SwampInstance.toTuple
  invFun := SwampInstance.ofTuple
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bitstring encoding of `SwampInstance` via framed lists and binary naturals. -/
def encSwampInstance : SwampInstance ↪ List Bool :=
  SwampInstance.tupleEquiv.toEmbedding.trans
    (encPair (encPair (encList encNat) (encList (encPair encNat (encList encNat))))
      (encPair encNat encNat))

private abbrev encSwampTuple :
    (List ℕ × List (ℕ × List ℕ)) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair (encList encNat) (encList (encPair encNat (encList encNat))))
    (encPair encNat encNat)

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime SwampInstance.toTuple encSwampInstance encSwampTuple :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_ofTuple :
    ComputableInPolyTime SwampInstance.ofTuple encSwampTuple encSwampInstance :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

namespace SwampInstance

/-! ### Polynomial-time projections and constructor -/

/-- Projecting `vertices` from an encoded `SwampInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vertices :
    ComputableInPolyTime SwampInstance.vertices encSwampInstance (encList encNat) :=
  (computableInPolyTime_toTuple.fst').fst'

/-- Projecting `edges` from an encoded `SwampInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_edges :
    ComputableInPolyTime SwampInstance.edges encSwampInstance
      (encList (encPair encNat (encList encNat))) :=
  (computableInPolyTime_toTuple.fst').snd'

/-- Projecting `thresholdNum` from an encoded `SwampInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdNum :
    ComputableInPolyTime SwampInstance.thresholdNum encSwampInstance encNat :=
  (computableInPolyTime_toTuple.snd').fst'

/-- Projecting `thresholdDen` from an encoded `SwampInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdDen :
    ComputableInPolyTime SwampInstance.thresholdDen encSwampInstance encNat :=
  (computableInPolyTime_toTuple.snd').snd'

attribute [local irreducible] ComputableInPolyTime in
/-- Constructing a `SwampInstance` from polynomial-time components is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_mk {α : Type} {enc : α ↪ List Bool}
    {vs : α → List ℕ} {es : α → List (ℕ × List ℕ)} {num den : α → ℕ}
    (hvs : ComputableInPolyTime vs enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList (encPair encNat (encList encNat))))
    (hnum : ComputableInPolyTime num enc encNat)
    (hden : ComputableInPolyTime den enc encNat) :
    ComputableInPolyTime (fun a ↦ SwampInstance.mk (vs a) (es a) (num a) (den a))
      enc encSwampInstance := by
  have hp1 : ComputableInPolyTime (fun a ↦ (vs a, es a)) enc
      (encPair (encList encNat) (encList (encPair encNat (encList encNat)))) :=
    ComputableInPolyTime.pair hvs hes
  have hp2 : ComputableInPolyTime (fun a ↦ (num a, den a)) enc (encPair encNat encNat) :=
    ComputableInPolyTime.pair hnum hden
  have hp : ComputableInPolyTime (fun a ↦ ((vs a, es a), (num a, den a))) enc encSwampTuple :=
    ComputableInPolyTime.pair hp1 hp2
  exact computableInPolyTime_ofTuple.comp hp

/-! ### Deduplicated vertices and cleaned hyperedges -/

/-- The distinct declared vertices of `inst`, preserving first occurrence. -/
def distinctVertices (inst : SwampInstance) : List ℕ :=
  selectDistinct inst.vertices (List.replicate inst.vertices.length true)

theorem mem_distinctVertices {inst : SwampInstance} {v : ℕ} :
    v ∈ inst.distinctVertices ↔ v ∈ inst.vertices := by
  unfold distinctVertices
  exact mem_selectDistinct_replicate

theorem nodup_distinctVertices (inst : SwampInstance) : inst.distinctVertices.Nodup := by
  unfold distinctVertices
  exact nodup_selectDistinct _ _

theorem length_distinctVertices (inst : SwampInstance) :
    inst.distinctVertices.length = inst.vertices.toFinset.card := by
  unfold distinctVertices
  exact length_selectDistinct_replicate inst.vertices

/-- Deduplicated member list of a hyperedge restricted to declared vertices of `inst`. -/
def cleanEdgeVerts (inst : SwampInstance) (vs : List ℕ) : List ℕ :=
  let filt := vs.filter (fun v ↦ decide (v ∈ inst.vertices))
  selectDistinct filt (List.replicate filt.length true)

theorem mem_cleanEdgeVerts {inst : SwampInstance} {vs : List ℕ} {v : ℕ} :
    v ∈ inst.cleanEdgeVerts vs ↔ v ∈ vs ∧ v ∈ inst.vertices := by
  unfold cleanEdgeVerts
  dsimp only
  rw [mem_selectDistinct_replicate, List.mem_filter, decide_eq_true_eq]

theorem nodup_cleanEdgeVerts (inst : SwampInstance) (vs : List ℕ) :
    (inst.cleanEdgeVerts vs).Nodup := by
  unfold cleanEdgeVerts
  dsimp only
  exact nodup_selectDistinct _ _

theorem length_cleanEdgeVerts (inst : SwampInstance) (vs : List ℕ) :
    (inst.cleanEdgeVerts vs).length = (vs.toFinset.filter (· ∈ inst.vertices)).card := by
  have hto : (inst.cleanEdgeVerts vs).toFinset = vs.toFinset.filter (· ∈ inst.vertices) := by
    ext v
    simp only [List.mem_toFinset, mem_cleanEdgeVerts, Finset.mem_filter]
  rw [← hto, List.toFinset_card_of_nodup (inst.nodup_cleanEdgeVerts vs)]

/-- Maximum hyperedge size condition: every hyperedge contains at most `k` distinct declared
vertices. -/
structure MaxEdgeSizeLe (inst : SwampInstance) (k : ℕ) : Prop where
  /-- Every hyperedge has at most `k` distinct declared vertices. -/
  card_le : ∀ e ∈ inst.edges, (e.2.toFinset.filter (· ∈ inst.vertices)).card ≤ k

/-- Executable polynomial-time checker for `MaxEdgeSizeLe inst k`. -/
def maxEdgeSizeCheck (k : ℕ) (inst : SwampInstance) : Bool :=
  inst.edges.all (fun e ↦ decide ((inst.cleanEdgeVerts e.2).length ≤ k))

theorem maxEdgeSizeCheck_eq_true_iff (k : ℕ) (inst : SwampInstance) :
    inst.maxEdgeSizeCheck k = true ↔ inst.MaxEdgeSizeLe k := by
  unfold maxEdgeSizeCheck
  simp only [List.all_eq_true, decide_eq_true_eq, length_cleanEdgeVerts]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.card_le⟩

/-- Listing distinct vertices of a `SwampInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_distinctVertices :
    ComputableInPolyTime SwampInstance.distinctVertices encSwampInstance (encList encNat) := by
  unfold distinctVertices
  fun_prop

/-- Computing `cleanEdgeVerts` is polynomial-time in `(inst, vs)`. -/
@[fun_prop]
theorem computableInPolyTime_cleanEdgeVerts :
    ComputableInPolyTime (fun p : SwampInstance × List ℕ ↦ p.1.cleanEdgeVerts p.2)
      (encPair encSwampInstance (encList encNat)) (encList encNat) := by
  unfold cleanEdgeVerts
  fun_prop

/-- Checking `maxEdgeSizeCheck k` is polynomial-time for fixed `k`. -/
@[fun_prop]
theorem computableInPolyTime_maxEdgeSizeCheck (k : ℕ) :
    ComputableInPolyTime (SwampInstance.maxEdgeSizeCheck k) encSwampInstance encBool := by
  unfold maxEdgeSizeCheck
  have htest : ComputableInPolyTime
      (fun p : SwampInstance × (ℕ × List ℕ) ↦ decide ((p.1.cleanEdgeVerts p.2.2).length ≤ k))
      (encPair encSwampInstance (encPair encNat (encList encNat))) encBool := by
    have hlt : ComputableInPolyTime
        (fun p : SwampInstance × (ℕ × List ℕ) ↦
          decide ((p.1.cleanEdgeVerts p.2.2).length < k + 1))
        (encPair encSwampInstance (encPair encNat (encList encNat))) encBool := by
      have hlen : ComputableInPolyTime
          (fun p : SwampInstance × (ℕ × List ℕ) ↦ (p.1.cleanEdgeVerts p.2.2).length)
          (encPair encSwampInstance (encPair encNat (encList encNat))) encUnary := by
        fun_prop
      exact ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hlen)
        (ComputableInPolyTime.const (k + 1))
    convert hlt using 1
    funext p
    simp only [Nat.lt_succ_iff]
  exact ComputableInPolyTime.allWith htest ComputableInPolyTime.id' computableInPolyTime_edges

/-! ### Encoding length bounds -/

private theorem length_le_encList {α : Type} {enc : α ↪ List Bool} (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem encSwampInstance_length (inst : SwampInstance) :
    (encSwampInstance inst).length =
      2 * (2 * (encList encNat inst.vertices).length + 1 +
          (encList (encPair encNat (encList encNat)) inst.edges).length) + 1 +
        (2 * (encNat inst.thresholdNum).length + 1 + (encNat inst.thresholdDen).length) := by
  change (encPair (encPair (encList encNat) (encList (encPair encNat (encList encNat))))
      (encPair encNat encNat)
      ((inst.vertices, inst.edges), (inst.thresholdNum, inst.thresholdDen))).length = _
  simp only [length_encPair]

theorem length_vertices_le_enc (inst : SwampInstance) :
    inst.vertices.length ≤ (encSwampInstance inst).length := by
  have h1 := length_le_encList (enc := encNat) inst.vertices
  have h2 := encSwampInstance_length inst
  omega

theorem length_distinctVertices_le_enc (inst : SwampInstance) :
    inst.distinctVertices.length ≤ (encSwampInstance inst).length := by
  rw [length_distinctVertices]
  exact inst.vertices.toFinset_card_le.trans inst.length_vertices_le_enc

theorem length_edges_le_enc (inst : SwampInstance) :
    inst.edges.length ≤ (encSwampInstance inst).length := by
  have h1 := length_le_encList (enc := encPair encNat (encList encNat)) inst.edges
  have h2 := encSwampInstance_length inst
  omega

theorem length_encNat_thresholdNum_le_enc (inst : SwampInstance) :
    (encNat inst.thresholdNum).length ≤ (encSwampInstance inst).length := by
  have h2 := encSwampInstance_length inst
  omega

theorem length_encNat_thresholdDen_le_enc (inst : SwampInstance) :
    (encNat inst.thresholdDen).length ≤ (encSwampInstance inst).length := by
  have h2 := encSwampInstance_length inst
  omega

theorem length_encNat_weight_le_enc (inst : SwampInstance) {e : ℕ × List ℕ}
    (he : e ∈ inst.edges) :
    (encNat e.1).length ≤ (encSwampInstance inst).length := by
  have hmem : (encPair encNat (encList encNat) e).length ≤
      (inst.edges.map fun a ↦ (encPair encNat (encList encNat) a).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hsum := sum_length_le_length_encList (enc := encPair encNat (encList encNat)) inst.edges
  have hpair : (encPair encNat (encList encNat) e).length =
      2 * (encNat e.1).length + 1 + (encList encNat e.2).length := length_encPair e
  have h2 := encSwampInstance_length inst
  omega

/-! ### Mathematical semantics as a `SwampHypergraph` -/

/-- Interpret a valid `SwampInstance` as a `SwampHypergraph` on the declared vertices
`{v : ℕ // v ∈ inst.vertices}` with uniform rational reward `r`. -/
def toHypergraph (inst : SwampInstance) (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (hmax : inst.MaxEdgeSizeLe k) :
    SwampHypergraph {v : ℕ // v ∈ inst.vertices} (Fin inst.edges.length) where
  edge i := (inst.edges[i].2.toFinset).subtype (fun v ↦ v ∈ inst.vertices)
  weight i := (inst.edges[i].1 : ℝ)
  weight_nonneg _ := Nat.cast_nonneg _
  reward _ m := (r m : ℝ)
  reward_zero _ := by simp [hr.zero]
  reward_mono i a b hab hbc := by
    have hcard : ((inst.edges[i].2.toFinset).subtype (fun v ↦ v ∈ inst.vertices)).card ≤ k := by
      rw [Finset.card_subtype]
      exact hmax.card_le inst.edges[i] (List.getElem_mem i.2)
    exact hr.toReal.mono a b hab (hbc.trans hcard)

/-- `inst.toHypergraph` has maximum edge size at most `k`. -/
theorem hasMaxEdgeSize_toHypergraph (inst : SwampInstance) (k : ℕ) (r : ℕ → ℚ)
    (hr : IsMonotoneRewardQ k r) (hmax : inst.MaxEdgeSizeLe k) :
    (inst.toHypergraph k r hr hmax).HasMaxEdgeSize k := by
  refine ⟨fun i ↦ ?_⟩
  change ((inst.edges[i].2.toFinset).subtype (fun v ↦ v ∈ inst.vertices)).card ≤ k
  rw [Finset.card_subtype]
  exact hmax.card_le inst.edges[i] (List.getElem_mem i.2)

/-- `inst.toHypergraph` uses the uniform reward function `r`. -/
theorem hasUniformReward_toHypergraph (inst : SwampInstance) (k : ℕ) (r : ℕ → ℚ)
    (hr : IsMonotoneRewardQ k r) (hmax : inst.MaxEdgeSizeLe k) :
    (inst.toHypergraph k r hr hmax).HasUniformReward (fun i ↦ (r i : ℝ)) :=
  ⟨fun _ _ _ ↦ rfl⟩

end SwampInstance

/-! ### The decision language `SWAMP(r)` -/

/-- The decision problem `SWAMP(r)` for a fixed maximum edge size `k` and rational reward
function `r : ℕ → ℚ`: asks whether `inst` is a valid hypergraph with edge sizes at most `k`
and positive denominator `thresholdDen`, admitting a nonempty vertex subset `S ⊆ V` whose
SWAMP density `Γ(S)` is at least `thresholdNum / thresholdDen`. -/
def SwampDecision (k : ℕ) (r : ℕ → ℚ) : Set SwampInstance :=
  { inst | 0 < inst.thresholdDen ∧ inst.MaxEdgeSizeLe k ∧
      ∃ S : Finset ℕ, S.Nonempty ∧ (∀ v ∈ S, v ∈ inst.vertices) ∧
        (inst.thresholdNum : ℚ) * (S.card : ℚ) ≤
          (inst.thresholdDen : ℚ) *
            (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum }

/-- Membership characterization for `SwampDecision k r`. -/
theorem mem_swampDecision_iff {k : ℕ} {r : ℕ → ℚ} {inst : SwampInstance} :
    inst ∈ SwampDecision k r ↔
      0 < inst.thresholdDen ∧ inst.MaxEdgeSizeLe k ∧
      ∃ S : Finset ℕ, S.Nonempty ∧ (∀ v ∈ S, v ∈ inst.vertices) ∧
        (inst.thresholdNum : ℚ) * (S.card : ℚ) ≤
          (inst.thresholdDen : ℚ) *
            (inst.edges.map fun e ↦ (e.1 : ℚ) * r (e.2.toFinset ∩ S).card).sum :=
  Iff.rfl

private theorem list_map_sum_eq_fin_sum {α : Type*} {β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

/-- Exact score formula for `inst.toHypergraph` on any subset `S` of declared vertices. -/
theorem SwampInstance.score_toHypergraph (inst : SwampInstance) (k : ℕ) (r : ℕ → ℚ)
    (hr : IsMonotoneRewardQ k r) (hmax : inst.MaxEdgeSizeLe k)
    (S : Finset {v : ℕ // v ∈ inst.vertices}) :
    (inst.toHypergraph k r hr hmax).score S =
      (((inst.edges.map fun e ↦
        (e.1 : ℚ) * r (e.2.toFinset ∩ S.map (Function.Embedding.subtype _)).card).sum : ℚ) :
          ℝ) := by
  rw [(inst.toHypergraph k r hr hmax).score_eq_sum,
    list_map_sum_eq_fin_sum inst.edges _, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Rat.cast_mul, Rat.cast_natCast]
  change (inst.edges[i].1 : ℝ) * (r (((inst.edges[i].2.toFinset).subtype
      (fun v ↦ v ∈ inst.vertices)) ∩ S).card : ℝ) = _
  congr 2
  have heq : (((inst.edges[i].2.toFinset).subtype (fun v ↦ v ∈ inst.vertices)) ∩ S).map
      (Function.Embedding.subtype _) =
      inst.edges[i].2.toFinset ∩ S.map (Function.Embedding.subtype _) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_subtype,
      Function.Embedding.subtype_apply, Subtype.exists]
    constructor
    · rintro ⟨w, hw, ⟨hwe, hwS⟩, rfl⟩
      exact ⟨hwe, w, hw, hwS, rfl⟩
    · rintro ⟨hve, w, hw, hwS, rfl⟩
      exact ⟨w, hw, ⟨hve, hwS⟩, rfl⟩
  rw [← heq, Finset.card_map]

/-- Exact 1-to-1 bridge between `SwampDecision k r` and the `SwampHypergraph.density` objective
on `inst.toHypergraph`. -/
theorem mem_swampDecision_iff_exists_density_ge {k : ℕ} {r : ℕ → ℚ}
    (hr : IsMonotoneRewardQ k r) (inst : SwampInstance) :
    inst ∈ SwampDecision k r ↔
      ∃ (_ : 0 < inst.thresholdDen) (hmax : inst.MaxEdgeSizeLe k),
        let H := inst.toHypergraph k r hr hmax
        ∃ S : Finset {v : ℕ // v ∈ inst.vertices},
          S.Nonempty ∧
          (inst.thresholdNum : ℝ) / (inst.thresholdDen : ℝ) ≤ H.density S := by
  have hsum_eq := fun hmax S ↦ inst.score_toHypergraph k r hr hmax S
  constructor
  · rintro ⟨hden, hmax, S, hSne, hSV, hineq⟩
    refine ⟨hden, hmax, S.subtype (fun v ↦ v ∈ inst.vertices), ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hSne
      exact ⟨⟨v, hSV v hv⟩, Finset.mem_subtype.mpr hv⟩
    · set S' := S.subtype (fun v ↦ v ∈ inst.vertices)
      have hmap : S'.map (Function.Embedding.subtype _) = S := by
        ext v
        simp only [S', Finset.mem_map, Finset.mem_subtype,
          Function.Embedding.subtype_apply, Subtype.exists]
        exact ⟨fun ⟨_, _, hvS, h⟩ ↦ h ▸ hvS, fun hvS ↦ ⟨v, hSV v hvS, hvS, rfl⟩⟩
      have hcard : S'.card = S.card := by
        rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (hcard ▸ hSne.card_pos)
      rw [SwampHypergraph.le_density_iff _ hS'ne, hsum_eq hmax S', hmap, hcard]
      have hden_pos : (0 : ℝ) < (inst.thresholdDen : ℝ) := Nat.cast_pos.mpr hden
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos, mul_comm _ (inst.thresholdDen : ℝ)]
      exact_mod_cast hineq
  · rintro ⟨hden, hmax, S', hS'ne, hdens⟩
    set S := S'.map (Function.Embedding.subtype _)
    refine ⟨hden, hmax, S, hS'ne.map, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
      exact w.2
    · rw [SwampHypergraph.le_density_iff _ hS'ne, hsum_eq hmax S'] at hdens
      have hcard : S.card = S'.card := Finset.card_map _
      have hden_pos : (0 : ℝ) < (inst.thresholdDen : ℝ) := Nat.cast_pos.mpr hden
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos, mul_comm _ (inst.thresholdDen : ℝ),
        ← hcard] at hdens
      exact_mod_cast hdens

end Papers.arxiv_2506_12998
