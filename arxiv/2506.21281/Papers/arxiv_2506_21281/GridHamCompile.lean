module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GridHamPlanar
public import Papers.arxiv_2506_21281.GridHamSplice
import CslibFrontier.Computability.Geometry.Orthogonal.Subdivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Macrocell Compiler from Connected Planar 3SAT-3 to Maximum-Degree-3 Unit Grid Graphs

This module implements the polynomial-time compiler `toUnitGrid : CNF ℕ → UnitGridGraph` that
maps any CNF formula via `toConnectedPlanarThreeSAT`, `bfsSpanningTree`, and `subdivideWithin`
into a `24 × 24`-macrocell `UnitGridGraph`, and proves native polynomial-time computability
(`computableInPolyTime_toUnitGrid`).

## Main definitions

* `Papers.arxiv_2506_21281.unitStepDir`: cardinal direction of a unit grid step.
* `Papers.arxiv_2506_21281.chooseCore`: finite selector assigning `(CoreKind, baseRot)`.
* `Papers.arxiv_2506_21281.compiledEdges`, `Papers.arxiv_2506_21281.toUnitGrid`:
  the full `UnitGridGraph` macrocell compiler.

## Main results

* `Papers.arxiv_2506_21281.chooseCore_ok`: verified finite specification of `chooseCore`.
* `Papers.arxiv_2506_21281.computableInPolyTime_toUnitGrid`: native polynomial-time bound.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### Section 1: Unit-Step Directions and Core Template Selection -/

/-- Cardinal direction `Fin 4` (`0=E, 1=N, 2=W, 3=S`) from `p` to a unit neighbor `q`. -/
@[expose] def unitStepDir (p q : ℤ × ℤ) : Fin 4 :=
  if p.1 < q.1 then 0 else if p.2 < q.2 then 1 else if q.1 < p.1 then 2 else 3

/-- Numeric version of `unitStepDir` returning `0..3` for polytime combinators. -/
@[expose] def unitStepDirNat (p q : ℤ × ℤ) : ℕ :=
  (unitStepDir p q).1

/-- For a unit-adjacent pair `(p, q)`, `q = ptAdd p (dirVec (unitStepDir p q))`. -/
theorem ptAdd_unitStepDir {p q : ℤ × ℤ} (h : intGridGraph.Adj p q) :
    q = ptAdd p (dirVec (unitStepDir p q)) := by
  change (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 at h
  unfold unitStepDir
  split_ifs <;>
    (simp only [ptAdd_eq, dirVec_zero, dirVec_one, dirVec_two, dirVec_three]
     exact Prod.ext (by omega) (by omega))

/-- Reversing a unit-adjacent step flips `unitStepDir` to `oppSide`. -/
theorem unitStepDir_symm {p q : ℤ × ℤ} (h : intGridGraph.Adj p q) :
    unitStepDir q p = oppSide (unitStepDir p q) := by
  change (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 at h
  unfold unitStepDir
  split_ifs <;>
    first | (simp only [oppSide_zero, oppSide_one, oppSide_two, oppSide_three]; done) | omega

/-- If two unit neighbors of `p` share the same `unitStepDir`, they are equal. -/
theorem eq_of_unitStepDir_eq {p q1 q2 : ℤ × ℤ}
    (h1 : intGridGraph.Adj p q1) (h2 : intGridGraph.Adj p q2)
    (hdir : unitStepDir p q1 = unitStepDir p q2) : q1 = q2 := by
  rw [ptAdd_unitStepDir h1, ptAdd_unitStepDir h2, hdir]

/-- Finite selector choosing `(CoreKind, baseRot)` from `isVar` and active/polarity masks. -/
@[expose] def chooseCore (isVar : Bool) (act pol : Fin 4 → Bool) : CoreKind × Fin 4 :=
  let sides := ([0, 1, 2, 3] : List (Fin 4)).filter act
  match sides with
  | [s0] => (if isVar then .pureVar else .c1, s0)
  | [s0, s1] =>
    let isOpp := (s1.1 - s0.1) == 2
    let baseRot : Fin 4 := if s0.1 == 0 && s1.1 == 3 then 3 else s0
    if !isVar then (if isOpp then .c2Opp else .c2Adj, baseRot)
    else if pol s0 == pol s1 then (.pureVar, baseRot)
    else (if isOpp then .vpmOpp else .vpmAdj, baseRot)
  | [_, _, _] =>
    let missing := (([0, 1, 2, 3] : List (Fin 4)).filter fun s => !act s).headD 3
    let baseRot := addRot missing 1
    let p0 := pol baseRot
    let p1 := pol (addRot baseRot 1)
    let p2 := pol (addRot baseRot 2)
    if !isVar then (.c3, baseRot)
    else if p0 == p1 && p1 == p2 then (.pureVar, baseRot)
    else if p0 != p1 && p0 != p2 then (.vppm0, baseRot)
    else if p1 != p0 && p1 != p2 then (.vppm1, baseRot)
    else (.vppm2, baseRot)
  | _ => (.pureVar, 0)

private def maskBit (m : Fin 16) (s : Fin 4) : Bool := (m.1 / 2 ^ s.1) % 2 == 1

private def chooseCoreCheck (isVar : Bool) (am pm : Fin 16) : Bool :=
  let act := maskBit am
  let pol := maskBit pm
  let cnt := (([0, 1, 2, 3] : List (Fin 4)).filter act).length
  if !(1 ≤ cnt && cnt ≤ 3) then true
  else
    let (k, r) := chooseCore isVar act pol
    (k.isVar == isVar) &&
    (if k == .pureVar then
      ([0, 1, 2, 3] : List (Fin 4)).all (fun s1 =>
        ([0, 1, 2, 3] : List (Fin 4)).all (fun s2 =>
          !(act s1 && act s2) || (pol s1 == pol s2)))
    else
      ([0, 1, 2, 3] : List (Fin 4)).all (fun s =>
        act s == (k.canonSides.map (addRot r)).contains s) &&
      (match k with
       | .vpmAdj => pol (addRot r 0) != pol (addRot r 1)
       | .vpmOpp => pol (addRot r 0) != pol (addRot r 2)
       | .vppm0 => pol (addRot r 0) != pol (addRot r 1) && pol (addRot r 1) == pol (addRot r 2)
       | .vppm1 => pol (addRot r 1) != pol (addRot r 0) && pol (addRot r 0) == pol (addRot r 2)
       | .vppm2 => pol (addRot r 2) != pol (addRot r 0) && pol (addRot r 0) == pol (addRot r 1)
       | _ => true))

private theorem chooseCoreCheck_ok :
    ∀ (isVar : Bool) (am pm : Fin 16), chooseCoreCheck isVar am pm = true := by
  decide

private theorem exists_maskBit (f : Fin 4 → Bool) : ∃ m : Fin 16, maskBit m = f := by
  let n : ℕ := (if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
    (if f 2 then 4 else 0) + (if f 3 then 8 else 0)
  have hlt : n < 16 := by dsimp only [n]; split_ifs <;> omega
  refine ⟨⟨n, hlt⟩, ?_⟩
  funext s
  change ((n / 2 ^ s.1) % 2 == 1) = f s
  dsimp only [n]
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;>
    fin_cases s <;> simp [h0, h1, h2, h3]

/-- Verified specification of `chooseCore`: whenever `1 ≤ |act| ≤ 3`, `(k, r) := chooseCore`
matches `isVar`, matches `act` on all non-pure cores, and reflects variable polarities. -/
theorem chooseCore_ok (isVar : Bool) (act pol : Fin 4 → Bool)
    (h1 : 1 ≤ (([0, 1, 2, 3] : List (Fin 4)).filter act).length)
    (h3 : (([0, 1, 2, 3] : List (Fin 4)).filter act).length ≤ 3) :
    let (k, r) := chooseCore isVar act pol
    k.isVar = isVar ∧
    (k = .pureVar → ∀ s1 s2 : Fin 4, act s1 = true → act s2 = true → pol s1 = pol s2) ∧
    (k ≠ .pureVar →
      (∀ s : Fin 4, act s = (k.canonSides.map (addRot r)).contains s) ∧
      (k = .vpmAdj → pol (addRot r 0) ≠ pol (addRot r 1)) ∧
      (k = .vpmOpp → pol (addRot r 0) ≠ pol (addRot r 2)) ∧
      (k = .vppm0 →
        pol (addRot r 0) ≠ pol (addRot r 1) ∧ pol (addRot r 1) = pol (addRot r 2)) ∧
      (k = .vppm1 →
        pol (addRot r 1) ≠ pol (addRot r 0) ∧ pol (addRot r 0) = pol (addRot r 2)) ∧
      (k = .vppm2 →
        pol (addRot r 2) ≠ pol (addRot r 0) ∧ pol (addRot r 0) = pol (addRot r 1))) := by
  obtain ⟨am, ham⟩ := exists_maskBit act
  obtain ⟨pm, hpm⟩ := exists_maskBit pol
  have hc := chooseCoreCheck_ok isVar am pm
  rw [chooseCoreCheck, ham, hpm] at hc
  have hguard : (!(decide (1 ≤ (([0, 1, 2, 3] : List (Fin 4)).filter act).length) &&
      decide ((([0, 1, 2, 3] : List (Fin 4)).filter act).length ≤ 3))) = false := by
    simp [h1, h3]
  simp only [hguard, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hkr : chooseCore isVar act pol with ⟨k, r⟩
  rw [hkr] at hc
  dsimp only at hc ⊢
  refine ⟨hc.1, ?_, ?_⟩
  · intro hk s1 s2 hs1 hs2
    have h2 := hc.2
    simp only [hk, ↓reduceIte, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq] at h2
    have hm1 : s1 ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases s1 <;> decide
    have hm2 : s2 ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases s2 <;> decide
    rcases h2 s1 hm1 s2 hm2 with (hf | hf) | heq
    · rw [hs1] at hf; exact Bool.noConfusion hf
    · rw [hs2] at hf; exact Bool.noConfusion hf
    · exact heq
  · intro hne
    have h2 := hc.2
    simp only [hne, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h2
    refine ⟨fun s => h2.1 s (by fin_cases s <;> decide), ?_, ?_, ?_, ?_, ?_⟩
    · intro hk; have := h2.2; subst hk; simpa using this
    · intro hk; have := h2.2; subst hk; simpa using this
    · intro hk; have := h2.2; subst hk
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using this
    · intro hk; have := h2.2; subst hk
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using this
    · intro hk; have := h2.2; subst hk
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using this

/-! ### Section 2: Compiler Definition `toUnitGrid` -/

/-- Explicit linear unary step budget sufficient to subdivide every orthogonal route segment of
`toConnectedPlanarThreeSAT φ`. -/
@[expose] def routeBudget (φ : CNF ℕ) : ℕ :=
  let φc := connectCNF φ
  2 * 13440 * (φc.length + φc.vars.length + 1) + 1

/-- Linear formula for `routeBudget φ`. -/
theorem routeBudget_eq (φ : CNF ℕ) :
    routeBudget φ = 2 * 13440 * ((connectCNF φ).length + (connectCNF φ).vars.length + 1) + 1 :=
  rfl

/-- Compile every incidence edge of `toConnectedPlanarThreeSAT φ` into a flat record
`((u, c), (pol, inTree, orientedSubdividedRoute))`. -/
@[expose] def compiledEdges (φ : CNF ℕ) : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))) :=
  let inst := toConnectedPlanarThreeSAT φ
  let ψ := inst.formula
  let G := SAT.incidenceGraph ψ
  let d := inst.drawing
  let tree := (bfsSpanningTree G).2
  let B := routeBudget φ
  let occs := Cslib.Logic.PL.occurrences ψ
  G.edges.zipIdx.map fun ((u, c), i) =>
    let posU := Graph.drawingPosition G d u
    let raw := subdivideWithin B (d.2.getD i [])
    let rt := if raw.head? == some posU then raw else raw.reverse
    let pol := (occs.getD i ⟨0, 0, (0, false)⟩).lit.2
    let inT := tree.contains i
    ((u, c), (pol, inT, rt))

/-- Length of `compiledEdges φ` equals the number of incidence edges. -/
theorem compiledEdges_length_eq (φ : CNF ℕ) :
    (compiledEdges φ).length =
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
  simp [compiledEdges]

/-- Element formula for `(compiledEdges φ)[i]`. -/
theorem compiledEdges_getElem (φ : CNF ℕ) {i : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    let e := G.edges[i]'hi
    let raw := subdivideWithin (routeBudget φ) (d.2.getD i [])
    let rt := if raw.head? == some (Graph.drawingPosition G d e.1) then raw else raw.reverse
    (compiledEdges φ)[i]'(by rw [compiledEdges_length_eq]; exact hi) =
      (e, ((Cslib.Logic.PL.occurrences ψ).getD i ⟨0, 0, (0, false)⟩).lit.2,
        (bfsSpanningTree G).2.contains i, rt) := by
  simp only [compiledEdges, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]

/-- Check whether edge record `e` is incident to vertex `v` (`isVar = true` checks `u = v`,
`isVar = false` checks `c = v`) on cardinal side `s : Fin 4`. -/
@[expose] def edgeAtSide (isVar : Bool) (v : ℕ) (s : Fin 4)
    (e : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))) : Bool :=
  let ((u, c), (_, _, rt)) := e
  if isVar then
    (u == v) && decide (2 ≤ rt.length) &&
      (unitStepDir (rt.getD 0 (0, 0)) (rt.getD 1 (0, 0)) == s)
  else
    (c == v) && decide (2 ≤ rt.length) &&
      (unitStepDir (rt.getD (rt.length - 1) (0, 0)) (rt.getD (rt.length - 2) (0, 0)) == s)

/-- Characterization of `edgeAtSide true v s e = true`. -/
theorem edgeAtSide_true_iff (v : ℕ) (s : Fin 4)
    (e : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))) :
    edgeAtSide true v s e = true ↔
      (e.1.1 = v ∧ 2 ≤ e.2.2.2.length) ∧
      unitStepDir (e.2.2.2.getD 0 (0, 0)) (e.2.2.2.getD 1 (0, 0)) = s := by
  simp [edgeAtSide]

/-- Characterization of `edgeAtSide false v s e = true`. -/
theorem edgeAtSide_false_iff (v : ℕ) (s : Fin 4)
    (e : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))) :
    edgeAtSide false v s e = true ↔
      (e.1.2 = v ∧ 2 ≤ e.2.2.2.length) ∧
      unitStepDir (e.2.2.2.getD (e.2.2.2.length - 1) (0, 0))
        (e.2.2.2.getD (e.2.2.2.length - 2) (0, 0)) = s := by
  simp [edgeAtSide]

/-- Active-side indicator for vertex `v` computed from `edgeData`. -/
@[expose] def vertexActSide (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (isVar : Bool) (v : ℕ) (s : Fin 4) : Bool :=
  edgeData.any (edgeAtSide isVar v s)

/-- Tree-side indicator for vertex `v` computed from `edgeData`. -/
@[expose] def vertexTreeSide (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (isVar : Bool) (v : ℕ) (s : Fin 4) : Bool :=
  edgeData.any fun e => edgeAtSide isVar v s e && e.2.2.1

/-- Characterization of `vertexTreeSide edgeData isVar v s = true`. -/
theorem vertexTreeSide_eq_true_iff (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (isVar : Bool) (v : ℕ) (s : Fin 4) :
    vertexTreeSide edgeData isVar v s = true ↔
      ∃ e ∈ edgeData, edgeAtSide isVar v s e = true ∧ e.2.2.1 = true := by
  simp [vertexTreeSide]

/-- Literal-polarity indicator for vertex `v` on side `s` computed from `edgeData`. -/
@[expose] def vertexPolSide (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (isVar : Bool) (v : ℕ) (s : Fin 4) : Bool :=
  edgeData.any fun e => edgeAtSide isVar v s e && e.2.1

/-- Characterization of `vertexPolSide edgeData isVar v s = true`. -/
theorem vertexPolSide_eq_true_iff (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (isVar : Bool) (v : ℕ) (s : Fin 4) :
    vertexPolSide edgeData isVar v s = true ↔
      ∃ e ∈ edgeData, edgeAtSide isVar v s e = true ∧ e.2.1 = true := by
  simp [vertexPolSide]

/-- Emit shifted vertices of the vertex macrocell for vertex `v`. -/
@[expose] def emitVertexTileVerts (G : Graph) (d : Graph.OrthogonalDrawing)
    (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (numVars : ℕ) (v : ℕ) : List (ℤ × ℤ) :=
  let isVar := decide (v < numVars)
  let act := vertexActSide edgeData isVar v
  let tr := vertexTreeSide edgeData isVar v
  let pol := vertexPolSide edgeData isVar v
  let (k, r) := chooseCore isVar act pol
  let cell := Graph.drawingPosition G d v
  (vertexTileVerts k r act tr).map (shiftCell cell)

/-- Shifted-map formula for `emitVertexTileVerts`. -/
theorem emitVertexTileVerts_eq_map (G : Graph) (d : Graph.OrthogonalDrawing)
    (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (numVars v : ℕ) :
    let isVar := decide (v < numVars)
    let act := vertexActSide edgeData isVar v
    let tr := vertexTreeSide edgeData isVar v
    let kr := chooseCore isVar act (vertexPolSide edgeData isVar v)
    emitVertexTileVerts G d edgeData numVars v =
      (vertexTileVerts kr.1 kr.2 act tr).map (shiftCell (Graph.drawingPosition G d v)) := rfl

/-- Emit shifted edges of the vertex macrocell for vertex `v`. -/
@[expose] def emitVertexTileEdges (G : Graph) (d : Graph.OrthogonalDrawing)
    (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))))
    (numVars : ℕ) (v : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let isVar := decide (v < numVars)
  let act := vertexActSide edgeData isVar v
  let tr := vertexTreeSide edgeData isVar v
  let pol := vertexPolSide edgeData isVar v
  let (k, r) := chooseCore isVar act pol
  let cell := Graph.drawingPosition G d v
  (vertexTileEdges k r act tr).map (shiftEdge cell)

/-- Shifted-map formula for `emitVertexTileEdges`. -/
theorem emitVertexTileEdges_eq_map (G : Graph) (d : Graph.OrthogonalDrawing)
    (edgeData : List ((ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ)))) (numVars v : ℕ) :
    let isVar := decide (v < numVars)
    let act := vertexActSide edgeData isVar v
    let tr := vertexTreeSide edgeData isVar v
    let kr := chooseCore isVar act (vertexPolSide edgeData isVar v)
    emitVertexTileEdges G d edgeData numVars v =
      (vertexTileEdges kr.1 kr.2 act tr).map (shiftEdge (Graph.drawingPosition G d v)) := rfl

/-- Emit shifted vertices of all interior route macrocells along an oriented subdivided route. -/
@[expose] def emitRouteVerts (inTree : Bool) (rt : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  ((rt.zip rt.tail).zip rt.tail.tail).flatMap fun ((prev, curr), next) =>
    (routeTileVerts (unitStepDir curr prev) (unitStepDir curr next) inTree).map (shiftCell curr)

/-- FlatMap formula for `emitRouteVerts`. -/
theorem emitRouteVerts_eq_flatMap (inTree : Bool) (rt : List (ℤ × ℤ)) :
    emitRouteVerts inTree rt =
      ((rt.zip rt.tail).zip rt.tail.tail).flatMap fun ((prev, curr), next) =>
        (routeTileVerts (unitStepDir curr prev) (unitStepDir curr next) inTree).map
          (shiftCell curr) := rfl

/-- Emit shifted edges of all interior route macrocells along an oriented subdivided route. -/
@[expose] def emitRouteEdges (inTree : Bool) (rt : List (ℤ × ℤ)) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((rt.zip rt.tail).zip rt.tail.tail).flatMap fun ((prev, curr), next) =>
    (routeTileEdges (unitStepDir curr prev) (unitStepDir curr next) inTree).map (shiftEdge curr)

/-- FlatMap formula for `emitRouteEdges`. -/
theorem emitRouteEdges_eq_flatMap (inTree : Bool) (rt : List (ℤ × ℤ)) :
    emitRouteEdges inTree rt =
      ((rt.zip rt.tail).zip rt.tail.tail).flatMap fun ((prev, curr), next) =>
        (routeTileEdges (unitStepDir curr prev) (unitStepDir curr next) inTree).map
          (shiftEdge curr) := rfl

/-- Emit all inter-cell seam edges along an oriented subdivided route. -/
@[expose] def emitRouteSeams (inTree : Bool) (rt : List (ℤ × ℤ)) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (rt.zip rt.tail).flatMap fun (p, q) => seamEdges p (unitStepDir p q) inTree

/-- FlatMap formula for `emitRouteSeams`. -/
theorem emitRouteSeams_eq_flatMap (inTree : Bool) (rt : List (ℤ × ℤ)) :
    emitRouteSeams inTree rt =
      (rt.zip rt.tail).flatMap fun (p, q) => seamEdges p (unitStepDir p q) inTree := rfl

/-- Full polynomial-time compiler from `CNF ℕ` to a maximum-degree-3 `UnitGridGraph`. -/
@[expose] def toUnitGrid (φ : CNF ℕ) : UnitGridGraph :=
  let inst := toConnectedPlanarThreeSAT φ
  let ψ := inst.formula
  let G := SAT.incidenceGraph ψ
  let d := inst.drawing
  let numVars := ψ.distinctVars.length
  let edgeData := compiledEdges φ
  let vVerts := G.vertices.flatMap (emitVertexTileVerts G d edgeData numVars)
  let rVerts := edgeData.flatMap fun e => emitRouteVerts e.2.2.1 e.2.2.2
  let vEdges := G.vertices.flatMap (emitVertexTileEdges G d edgeData numVars)
  let rEdges := edgeData.flatMap fun e => emitRouteEdges e.2.2.1 e.2.2.2
  let sEdges := edgeData.flatMap fun e => emitRouteSeams e.2.2.1 e.2.2.2
  ⟨vVerts ++ rVerts, vEdges ++ rEdges ++ sEdges⟩

/-- Vertex list decomposition of `toUnitGrid φ`. -/
theorem toUnitGrid_verts_eq (φ : CNF ℕ) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    (toUnitGrid φ).verts =
      G.vertices.flatMap (emitVertexTileVerts G inst.drawing (compiledEdges φ)
        inst.formula.distinctVars.length) ++
      (compiledEdges φ).flatMap fun e => emitRouteVerts e.2.2.1 e.2.2.2 := rfl

/-- Edge list decomposition of `toUnitGrid φ`. -/
theorem toUnitGrid_edges_eq (φ : CNF ℕ) :
    let inst := toConnectedPlanarThreeSAT φ
    let G := SAT.incidenceGraph inst.formula
    (toUnitGrid φ).edges =
      G.vertices.flatMap (emitVertexTileEdges G inst.drawing (compiledEdges φ)
        inst.formula.distinctVars.length) ++
      ((compiledEdges φ).flatMap fun e => emitRouteEdges e.2.2.1 e.2.2.2) ++
      (compiledEdges φ).flatMap fun e => emitRouteSeams e.2.2.1 e.2.2.2 := rfl

/-! ### Section 3: Native Polynomial-Time Certificate for `toUnitGrid` -/

private abbrev EdgeRec := (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))

private def encEdgeRec : EdgeRec ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encBool (encPair encBool encRoute))

private theorem computableInPolyTime_unitStepDirNat :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => unitStepDirNat p.1 p.2)
      (encPair encPoint encPoint) encUnary := by
  have heq : (fun p : (ℤ × ℤ) × (ℤ × ℤ) => unitStepDirNat p.1 p.2) =
      fun p => if p.1.1 < p.2.1 then 0 else if p.1.2 < p.2.2 then 1
        else if p.2.1 < p.1.1 then 2 else 3 := by
    funext ⟨p, q⟩; unfold unitStepDirNat unitStepDir; split_ifs <;> rfl
  rw [heq]; unfold encPoint; fun_prop

private theorem computableInPolyTime_shiftListVerts (L : List (ℤ × ℤ)) :
    ComputableInPolyTime (fun cell : ℤ × ℤ => L.map (shiftCell cell))
      encPoint (encList encPoint) := by
  induction L with
  | nil => exact .const []
  | cons a t ih =>
    have hhd : ComputableInPolyTime (fun cell : ℤ × ℤ => shiftCell cell a) encPoint encPoint := by
      simp only [shiftCell_eq]; unfold encPoint; fun_prop
    simpa only [List.map_cons] using ComputableInPolyTime.cons' hhd ih

private theorem computableInPolyTime_shiftListEdges (L : List ((ℤ × ℤ) × (ℤ × ℤ))) :
    ComputableInPolyTime (fun cell : ℤ × ℤ => L.map (shiftEdge cell))
      encPoint (encList (encPair encPoint encPoint)) := by
  induction L with
  | nil => exact .const []
  | cons e t ih =>
    have hhd : ComputableInPolyTime (fun cell : ℤ × ℤ => shiftEdge cell e)
        encPoint (encPair encPoint encPoint) := by
      simp only [shiftEdge_eq, shiftCell_eq]; unfold encPoint; fun_prop
    simpa only [List.map_cons] using ComputableInPolyTime.cons' hhd ih

private theorem computableInPolyTime_fin4Table {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : Fin 4 → α → β) (hf : ∀ s : Fin 4, ComputableInPolyTime (f s) encA encB)
    {g : α → Fin 4} (hg : ComputableInPolyTime (fun x => (g x).1) encA encUnary) :
    ComputableInPolyTime (fun x => f (g x) x) encA encB := by
  have heq : (fun x => f (g x) x) = fun x =>
      if (g x).1 == 0 then f 0 x else if (g x).1 == 1 then f 1 x
      else if (g x).1 == 2 then f 2 x else f 3 x := by
    funext x
    rcases hgx : g x with ⟨n, hn⟩
    interval_cases n <;> simp
  rw [heq]
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  fun_prop

private theorem computableInPolyTime_bool3Table {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : Bool → Bool → Bool → α → β)
    (hf : ∀ b1 b2 b3 : Bool, ComputableInPolyTime (f b1 b2 b3) encA encB)
    {g1 g2 g3 : α → Bool}
    (h1 : ComputableInPolyTime g1 encA encBool)
    (h2 : ComputableInPolyTime g2 encA encBool)
    (h3 : ComputableInPolyTime g3 encA encBool) :
    ComputableInPolyTime (fun x => f (g1 x) (g2 x) (g3 x) x) encA encB := by
  have h12 : ∀ b1 b2 : Bool,
      ComputableInPolyTime (fun x => f b1 b2 (g3 x) x) encA encB := fun b1 b2 => by
    have heq : (fun x => f b1 b2 (g3 x) x) =
        fun x => if g3 x then f b1 b2 true x else f b1 b2 false x := by
      funext x; cases g3 x <;> rfl
    rw [heq]; exact ComputableInPolyTime.ite h3 (hf b1 b2 true) (hf b1 b2 false)
  have h1' : ∀ b1 : Bool,
      ComputableInPolyTime (fun x => f b1 (g2 x) (g3 x) x) encA encB := fun b1 => by
    have heq : (fun x => f b1 (g2 x) (g3 x) x) =
        fun x => if g2 x then f b1 true (g3 x) x else f b1 false (g3 x) x := by
      funext x; cases g2 x <;> rfl
    rw [heq]; exact ComputableInPolyTime.ite h2 (h12 b1 true) (h12 b1 false)
  have heq : (fun x => f (g1 x) (g2 x) (g3 x) x) =
      fun x => if g1 x then f true (g2 x) (g3 x) x else f false (g2 x) (g3 x) x := by
    funext x; cases g1 x <;> rfl
  rw [heq]; exact ComputableInPolyTime.ite h1 (h1' true) (h1' false)

private theorem computableInPolyTime_routeTileVerts_shift :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool =>
        (routeTileVerts (unitStepDir p.1.2 p.1.1) (unitStepDir p.1.2 p.2.1) p.2.2).map
          (shiftCell p.1.2))
      (encPair (encPair encPoint encPoint) (encPair encPoint encBool))
      (encList encPoint) := by
  let enc := encPair (encPair encPoint encPoint) (encPair encPoint encBool)
  have hcell : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => p.1.2)
      enc encPoint := by fun_prop
  have hp1 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (p.1.2, p.1.1))
      enc (encPair encPoint encPoint) := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (p.1.2, p.2.1))
      enc (encPair encPoint encPoint) := by fun_prop
  have hs1 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (unitStepDir p.1.2 p.1.1).1)
      enc encUnary := computableInPolyTime_unitStepDirNat.comp hp1
  have hs2 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (unitStepDir p.1.2 p.2.1).1)
      enc encUnary := computableInPolyTime_unitStepDirNat.comp hp2
  refine computableInPolyTime_fin4Table (f := fun s1 p =>
      (routeTileVerts s1 (unitStepDir p.1.2 p.2.1) p.2.2).map (shiftCell p.1.2)) ?_ hs1
  intro s1
  refine computableInPolyTime_fin4Table (f := fun s2 p =>
      (routeTileVerts s1 s2 p.2.2).map (shiftCell p.1.2)) ?_ hs2
  intro s2
  have hb : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => p.2.2)
      enc encBool := by fun_prop
  have ht := (computableInPolyTime_shiftListVerts (routeTileVerts s1 s2 true)).comp hcell
  have hf := (computableInPolyTime_shiftListVerts (routeTileVerts s1 s2 false)).comp hcell
  have heq : (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool =>
        (routeTileVerts s1 s2 p.2.2).map (shiftCell p.1.2)) =
      fun p => if p.2.2 then (routeTileVerts s1 s2 true).map (shiftCell p.1.2)
        else (routeTileVerts s1 s2 false).map (shiftCell p.1.2) := by
    funext p; cases p.2.2 <;> rfl
  rw [heq]; exact ComputableInPolyTime.ite hb ht hf

private theorem computableInPolyTime_routeTileEdges_shift :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool =>
        (routeTileEdges (unitStepDir p.1.2 p.1.1) (unitStepDir p.1.2 p.2.1) p.2.2).map
          (shiftEdge p.1.2))
      (encPair (encPair encPoint encPoint) (encPair encPoint encBool))
      (encList (encPair encPoint encPoint)) := by
  let enc := encPair (encPair encPoint encPoint) (encPair encPoint encBool)
  have hcell : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => p.1.2)
      enc encPoint := by fun_prop
  have hp1 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (p.1.2, p.1.1))
      enc (encPair encPoint encPoint) := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (p.1.2, p.2.1))
      enc (encPair encPoint encPoint) := by fun_prop
  have hs1 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (unitStepDir p.1.2 p.1.1).1)
      enc encUnary := computableInPolyTime_unitStepDirNat.comp hp1
  have hs2 : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => (unitStepDir p.1.2 p.2.1).1)
      enc encUnary := computableInPolyTime_unitStepDirNat.comp hp2
  refine computableInPolyTime_fin4Table (f := fun s1 p =>
      (routeTileEdges s1 (unitStepDir p.1.2 p.2.1) p.2.2).map (shiftEdge p.1.2)) ?_ hs1
  intro s1
  refine computableInPolyTime_fin4Table (f := fun s2 p =>
      (routeTileEdges s1 s2 p.2.2).map (shiftEdge p.1.2)) ?_ hs2
  intro s2
  have hb : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool => p.2.2)
      enc encBool := by fun_prop
  have ht := (computableInPolyTime_shiftListEdges (routeTileEdges s1 s2 true)).comp hcell
  have hf := (computableInPolyTime_shiftListEdges (routeTileEdges s1 s2 false)).comp hcell
  have heq : (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) × Bool =>
        (routeTileEdges s1 s2 p.2.2).map (shiftEdge p.1.2)) =
      fun p => if p.2.2 then (routeTileEdges s1 s2 true).map (shiftEdge p.1.2)
        else (routeTileEdges s1 s2 false).map (shiftEdge p.1.2) := by
    funext p; cases p.2.2 <;> rfl
  rw [heq]; exact ComputableInPolyTime.ite hb ht hf

private theorem computableInPolyTime_seamEdges_step :
    ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool => seamEdges p.1.1 (unitStepDir p.1.1 p.1.2) p.2)
      (encPair (encPair encPoint encPoint) encBool)
      (encList (encPair encPoint encPoint)) := by
  let enc := encPair (encPair encPoint encPoint) encBool
  have hs : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool =>
      (unitStepDir p.1.1 p.1.2).1) enc encUnary :=
    computableInPolyTime_unitStepDirNat.comp (by fun_prop)
  refine computableInPolyTime_fin4Table (f := fun s p => seamEdges p.1.1 s p.2) ?_ hs
  intro s
  have hcell : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool => p.1.1)
      enc encPoint := by fun_prop
  have hseam_const : ∀ inTree : Bool,
      ComputableInPolyTime (fun c : ℤ × ℤ => seamEdges c s inTree)
        encPoint (encList (encPair encPoint encPoint)) := by
    intro inTree
    simp only [seamEdges_eq_map, ptAdd_eq, shiftCell_eq]; unfold encPoint
    cases inTree <;> simp only [routeLanes_true, routeLanes_false, List.map_cons, List.map_nil] <;>
      fun_prop
  have hb : ComputableInPolyTime (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool => p.2) enc encBool := by
    fun_prop
  have heq : (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool => seamEdges p.1.1 s p.2) =
      fun p => if p.2 then seamEdges p.1.1 s true else seamEdges p.1.1 s false := by
    funext p; cases p.2 <;> rfl
  rw [heq]
  exact ComputableInPolyTime.ite hb ((hseam_const true).comp hcell) ((hseam_const false).comp hcell)

private def coreCode : CoreKind → ℕ
  | .pureVar => 0 | .c1 => 1 | .c2Adj => 2 | .c2Opp => 3 | .c3 => 4
  | .vpmAdj => 5 | .vpmOpp => 6 | .vppm0 => 7 | .vppm1 => 8 | .vppm2 => 9

private theorem coreKind_isVar_iff_code (k : CoreKind) :
    k.isVar = (coreCode k == 0 || decide (5 ≤ coreCode k)) := by
  cases k <;> rfl

private theorem computableInPolyTime_chooseCore_code_rot {α : Type} {enc : α ↪ List Bool}
    {isVar : α → Bool} {act pol : α → Fin 4 → Bool}
    (hisVar : ComputableInPolyTime isVar enc encBool)
    (hact : ∀ s : Fin 4, ComputableInPolyTime (fun x => act x s) enc encBool)
    (hpol : ∀ s : Fin 4, ComputableInPolyTime (fun x => pol x s) enc encBool) :
    ComputableInPolyTime
      (fun x => (coreCode (chooseCore (isVar x) (act x) (pol x)).1,
        (chooseCore (isVar x) (act x) (pol x)).2.1))
      enc (encPair encUnary encUnary) := by
  let sList (x : α) : List ℕ :=
    (if act x 0 then [0] else []) ++ (if act x 1 then [1] else []) ++
    (if act x 2 then [2] else []) ++ (if act x 3 then [3] else [])
  let mList (x : α) : List ℕ :=
    (if !act x 0 then [0] else []) ++ (if !act x 1 then [1] else []) ++
    (if !act x 2 then [2] else []) ++ (if !act x 3 then [3] else [])
  let polN (x : α) (n : ℕ) : Bool :=
    if n == 0 then pol x 0 else if n == 1 then pol x 1
    else if n == 2 then pol x 2 else pol x 3
  let inc4 (n : ℕ) : ℕ := if n == 3 then 0 else n + 1
  let computeKR (x : α) : ℕ × ℕ :=
    let s := sList x
    if s.length == 1 then
      (if isVar x then 0 else 1, s.getD 0 0)
    else if s.length == 2 then
      let s0 := s.getD 0 0
      let s1 := s.getD 1 0
      let isOpp := (s1 - s0) == 2
      let r := if s0 == 0 && s1 == 3 then 3 else s0
      if !isVar x then (if isOpp then 3 else 2, r)
      else if polN x s0 == polN x s1 then (0, r)
      else (if isOpp then 6 else 5, r)
    else if s.length == 3 then
      let r := inc4 ((mList x).getD 0 3)
      let p0 := polN x r
      let p1 := polN x (inc4 r)
      let p2 := polN x (inc4 (inc4 r))
      if !isVar x then (4, r)
      else if p0 == p1 && p1 == p2 then (0, r)
      else if p0 != p1 && p0 != p2 then (7, r)
      else if p1 != p0 && p1 != p2 then (8, r)
      else (9, r)
    else (0, 0)
  have hcomp : ComputableInPolyTime computeKR enc (encPair encUnary encUnary) := by
    have ha0 := hact 0; have ha1 := hact 1; have ha2 := hact 2; have ha3 := hact 3
    have hp0 := hpol 0; have hp1 := hpol 1; have hp2 := hpol 2; have hp3 := hpol 3
    have hpolAt : ∀ {g : α → ℕ}, ComputableInPolyTime g enc encUnary →
        ComputableInPolyTime (fun x => polN x (g x)) enc encBool := by
      intro g hg; dsimp only [polN]; fun_prop
    have hinc4 : ∀ {g : α → ℕ}, ComputableInPolyTime g enc encUnary →
        ComputableInPolyTime (fun x => inc4 (g x)) enc encUnary := by
      intro g hg; dsimp only [inc4]; fun_prop
    have hsL : ComputableInPolyTime sList enc (encList encUnary) := by
      dsimp only [sList]; fun_prop
    have hmL : ComputableInPolyTime mList enc (encList encUnary) := by
      dsimp only [mList]; fun_prop
    have hs0 : ComputableInPolyTime (fun x => (sList x).getD 0 0) enc encUnary :=
      ComputableInPolyTime.listGetDWithInput hsL (.const 0) 0
    have hs1 : ComputableInPolyTime (fun x => (sList x).getD 1 0) enc encUnary :=
      ComputableInPolyTime.listGetDWithInput hsL (.const 1) 0
    have hm0 : ComputableInPolyTime (fun x => (mList x).getD 0 3) enc encUnary :=
      ComputableInPolyTime.listGetDWithInput hmL (.const 0) 3
    have hr3 := hinc4 hm0
    have hr31 := hinc4 hr3
    have hr32 := hinc4 hr31
    have hps0 := hpolAt hs0; have hps1 := hpolAt hs1
    have hpr0 := hpolAt hr3; have hpr1 := hpolAt hr31; have hpr2 := hpolAt hr32
    have hbeqB : ∀ {a b : α → Bool}, ComputableInPolyTime a enc encBool →
        ComputableInPolyTime b enc encBool →
        ComputableInPolyTime (fun x => a x == b x) enc encBool := by
      intro a b ha hb
      have heq : (fun x => a x == b x) = fun x => if a x then b x else !b x := by
        funext x; cases a x <;> cases b x <;> rfl
      rw [heq]; exact ComputableInPolyTime.ite ha hb (ComputableInPolyTime.bool_not.comp hb)
    have hbneB : ∀ {a b : α → Bool}, ComputableInPolyTime a enc encBool →
        ComputableInPolyTime b enc encBool →
        ComputableInPolyTime (fun x => a x != b x) enc encBool := by
      intro a b ha hb
      have heq : (fun x => a x != b x) = fun x => !(a x == b x) := by
        funext x; cases a x <;> cases b x <;> rfl
      rw [heq]; exact ComputableInPolyTime.bool_not.comp (hbeqB ha hb)
    have handB : ∀ {a b : α → Bool}, ComputableInPolyTime a enc encBool →
        ComputableInPolyTime b enc encBool →
        ComputableInPolyTime (fun x => a x && b x) enc encBool := fun ha hb =>
      ComputableInPolyTime.bool_and.comp (ha.prod hb)
    have hlen : ComputableInPolyTime (fun x => (sList x).length) enc encUnary :=
      (ComputableInPolyTime.length (enc := encUnary)).comp hsL
    have hl1 : ComputableInPolyTime (fun x => (sList x).length == 1) enc encBool := by fun_prop
    have hl2 : ComputableInPolyTime (fun x => (sList x).length == 2) enc encBool := by fun_prop
    have hl3 : ComputableInPolyTime (fun x => (sList x).length == 3) enc encBool := by fun_prop
    have hbr1 : ComputableInPolyTime
        (fun x => (if isVar x then 0 else 1, (sList x).getD 0 0))
        enc (encPair encUnary encUnary) :=
      (ComputableInPolyTime.ite hisVar (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 1)).prod hs0
    have hbr2 : ComputableInPolyTime (fun x =>
        let s0 := (sList x).getD 0 0; let s1 := (sList x).getD 1 0
        let isOpp := (s1 - s0) == 2
        let r := if s0 == 0 && s1 == 3 then 3 else s0
        if !isVar x then (if isOpp then 3 else 2, r)
        else if polN x s0 == polN x s1 then (0, r)
        else (if isOpp then 6 else 5, r)) enc (encPair encUnary encUnary) := by
      have hisOpp : ComputableInPolyTime
          (fun x => ((sList x).getD 1 0 - (sList x).getD 0 0) == 2) enc encBool := by fun_prop
      have hr2 : ComputableInPolyTime
          (fun x => if (sList x).getD 0 0 == 0 && (sList x).getD 1 0 == 3 then 3
            else (sList x).getD 0 0) enc encUnary := by fun_prop
      have hpeq := hbeqB hps0 hps1
      have hc1 : ComputableInPolyTime
          (fun x => if ((sList x).getD 1 0 - (sList x).getD 0 0) == 2 then 3 else 2)
          enc encUnary :=
        ComputableInPolyTime.ite hisOpp (ComputableInPolyTime.const 3)
          (ComputableInPolyTime.const 2)
      have hc2 : ComputableInPolyTime
          (fun x => if ((sList x).getD 1 0 - (sList x).getD 0 0) == 2 then 6 else 5)
          enc encUnary :=
        ComputableInPolyTime.ite hisOpp (ComputableInPolyTime.const 6)
          (ComputableInPolyTime.const 5)
      exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hisVar)
        (hc1.prod hr2)
        (ComputableInPolyTime.ite hpeq ((ComputableInPolyTime.const 0).prod hr2) (hc2.prod hr2))
    have hbr3 : ComputableInPolyTime (fun x =>
        let r := inc4 ((mList x).getD 0 3)
        let p0 := polN x r; let p1 := polN x (inc4 r); let p2 := polN x (inc4 (inc4 r))
        if !isVar x then (4, r)
        else if p0 == p1 && p1 == p2 then (0, r)
        else if p0 != p1 && p0 != p2 then (7, r)
        else if p1 != p0 && p1 != p2 then (8, r)
        else (9, r)) enc (encPair encUnary encUnary) := by
      have hcA := handB (hbeqB hpr0 hpr1) (hbeqB hpr1 hpr2)
      have hcB := handB (hbneB hpr0 hpr1) (hbneB hpr0 hpr2)
      have hcC := handB (hbneB hpr1 hpr0) (hbneB hpr1 hpr2)
      exact ComputableInPolyTime.ite (ComputableInPolyTime.bool_not.comp hisVar)
        ((ComputableInPolyTime.const 4).prod hr3)
        (ComputableInPolyTime.ite hcA ((ComputableInPolyTime.const 0).prod hr3)
          (ComputableInPolyTime.ite hcB ((ComputableInPolyTime.const 7).prod hr3)
            (ComputableInPolyTime.ite hcC ((ComputableInPolyTime.const 8).prod hr3)
              ((ComputableInPolyTime.const 9).prod hr3))))
    exact ComputableInPolyTime.ite hl1 hbr1
      (ComputableInPolyTime.ite hl2 hbr2
        (ComputableInPolyTime.ite hl3 hbr3 (ComputableInPolyTime.const (0, 0))))
  have heq : (fun x => (coreCode (chooseCore (isVar x) (act x) (pol x)).1,
        (chooseCore (isVar x) (act x) (pol x)).2.1)) = computeKR := by
    funext x
    obtain ⟨am, ham⟩ := exists_maskBit (act x)
    obtain ⟨pm, hpm⟩ := exists_maskBit (pol x)
    have hmatch : ∀ (b : Bool) (a m : Fin 16),
        let aa := maskBit a; let pp := maskBit m
        let s : List ℕ := (if aa 0 then [0] else []) ++ (if aa 1 then [1] else []) ++
          (if aa 2 then [2] else []) ++ (if aa 3 then [3] else [])
        let ml : List ℕ := (if !aa 0 then [0] else []) ++ (if !aa 1 then [1] else []) ++
          (if !aa 2 then [2] else []) ++ (if !aa 3 then [3] else [])
        let pN (n : ℕ) : Bool := if n == 0 then pp 0 else if n == 1 then pp 1
          else if n == 2 then pp 2 else pp 3
        let rhs : ℕ × ℕ :=
          if s.length == 1 then (if b then 0 else 1, s.getD 0 0)
          else if s.length == 2 then
            let s0 := s.getD 0 0; let s1 := s.getD 1 0
            let isOpp := (s1 - s0) == 2
            let r := if s0 == 0 && s1 == 3 then 3 else s0
            if !b then (if isOpp then 3 else 2, r)
            else if pN s0 == pN s1 then (0, r)
            else (if isOpp then 6 else 5, r)
          else if s.length == 3 then
            let r := inc4 (ml.getD 0 3)
            let p0 := pN r; let p1 := pN (inc4 r); let p2 := pN (inc4 (inc4 r))
            if !b then (4, r)
            else if p0 == p1 && p1 == p2 then (0, r)
            else if p0 != p1 && p0 != p2 then (7, r)
            else if p1 != p0 && p1 != p2 then (8, r)
            else (9, r)
          else (0, 0)
        (coreCode (chooseCore b aa pp).1, (chooseCore b aa pp).2.1) = rhs := by decide
    have := hmatch (isVar x) am pm
    rwa [ham, hpm] at this
  rw [heq]; exact hcomp

private theorem computableInPolyTime_coreTable {α β : Type}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : CoreKind → Fin 4 → α → β)
    (hf : ∀ (k : CoreKind) (r : Fin 4), ComputableInPolyTime (f k r) enc encB)
    {isVar : α → Bool} {act pol : α → Fin 4 → Bool}
    (hisVar : ComputableInPolyTime isVar enc encBool)
    (hact : ∀ s : Fin 4, ComputableInPolyTime (fun x => act x s) enc encBool)
    (hpol : ∀ s : Fin 4, ComputableInPolyTime (fun x => pol x s) enc encBool) :
    ComputableInPolyTime (fun x =>
      let kr := chooseCore (isVar x) (act x) (pol x)
      f kr.1 kr.2 x) enc encB := by
  have hkr := computableInPolyTime_chooseCore_code_rot hisVar hact hpol
  have hrot_pt : ComputableInPolyTime
      (fun x => (chooseCore (isVar x) (act x) (pol x)).2.1) enc encUnary :=
    (ComputableInPolyTime.snd _ _).comp hkr
  have hk_pt : ComputableInPolyTime
      (fun x => coreCode (chooseCore (isVar x) (act x) (pol x)).1) enc encUnary :=
    (ComputableInPolyTime.fst _ _).comp hkr
  refine computableInPolyTime_fin4Table
    (f := fun r x => f (chooseCore (isVar x) (act x) (pol x)).1 r x) ?_ hrot_pt
  intro r
  have hdisp : ComputableInPolyTime (fun x =>
      let c := coreCode (chooseCore (isVar x) (act x) (pol x)).1
      if c == 0 then f .pureVar r x
      else if c == 1 then f .c1 r x
      else if c == 2 then f .c2Adj r x
      else if c == 3 then f .c2Opp r x
      else if c == 4 then f .c3 r x
      else if c == 5 then f .vpmAdj r x
      else if c == 6 then f .vpmOpp r x
      else if c == 7 then f .vppm0 r x
      else if c == 8 then f .vppm1 r x
      else f .vppm2 r x) enc encB := by
    have h0 := hf .pureVar r; have h1 := hf .c1 r; have h2 := hf .c2Adj r
    have h3 := hf .c2Opp r; have h4 := hf .c3 r; have h5 := hf .vpmAdj r
    have h6 := hf .vpmOpp r; have h7 := hf .vppm0 r; have h8 := hf .vppm1 r
    have h9 := hf .vppm2 r
    dsimp only; fun_prop
  have heq : (fun x => f (chooseCore (isVar x) (act x) (pol x)).1 r x) =
      fun x =>
        let c := coreCode (chooseCore (isVar x) (act x) (pol x)).1
        if c == 0 then f .pureVar r x
        else if c == 1 then f .c1 r x
        else if c == 2 then f .c2Adj r x
        else if c == 3 then f .c2Opp r x
        else if c == 4 then f .c3 r x
        else if c == 5 then f .vpmAdj r x
        else if c == 6 then f .vpmOpp r x
        else if c == 7 then f .vppm0 r x
        else if c == 8 then f .vppm1 r x
        else f .vppm2 r x := by
    funext x; cases (chooseCore (isVar x) (act x) (pol x)).1 <;> rfl
  rw [heq]; exact hdisp

private theorem computableInPolyTime_vertexTileVerts_of_bools {α : Type} {enc : α ↪ List Bool}
    {cell : α → ℤ × ℤ} {isVar : α → Bool} {act pol tr : α → Fin 4 → Bool}
    (hcell : ComputableInPolyTime cell enc encPoint)
    (hisVar : ComputableInPolyTime isVar enc encBool)
    (hact : ∀ s : Fin 4, ComputableInPolyTime (fun x => act x s) enc encBool)
    (hpol : ∀ s : Fin 4, ComputableInPolyTime (fun x => pol x s) enc encBool)
    (htr : ∀ s : Fin 4, ComputableInPolyTime (fun x => tr x s) enc encBool) :
    ComputableInPolyTime (fun x =>
      let (k, r) := chooseCore (isVar x) (act x) (pol x)
      (vertexTileVerts k r (act x) (tr x)).map (shiftCell (cell x)))
      enc (encList encPoint) := by
  have hk_isVar : ComputableInPolyTime
      (fun x => (chooseCore (isVar x) (act x) (pol x)).1.isVar) enc encBool := by
    have hk_pt := (ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_chooseCore_code_rot hisVar hact hpol)
    have heq : (fun x => (chooseCore (isVar x) (act x) (pol x)).1.isVar) =
        fun x =>
          let c := coreCode (chooseCore (isVar x) (act x) (pol x)).1
          c == 0 || decide (5 ≤ c) := by
      funext x; exact coreKind_isVar_iff_code _
    rw [heq]; dsimp only; fun_prop
  have hring : ComputableInPolyTime (fun x => ringVerts.map (shiftCell (cell x)))
      enc (encList encPoint) :=
    (computableInPolyTime_shiftListVerts ringVerts).comp hcell
  have hside : ∀ s : Fin 4, ComputableInPolyTime
      (fun x => ((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
          (act x s) (tr x s)).map (rotCell s)).map (shiftCell (cell x)))
      enc (encList encPoint) := fun s =>
    computableInPolyTime_bool3Table
      (f := fun b1 b2 b3 x => ((sideBandVerts b1 b2 b3).map (rotCell s)).map (shiftCell (cell x)))
      (fun b1 b2 b3 =>
        (computableInPolyTime_shiftListVerts ((sideBandVerts b1 b2 b3).map (rotCell s))).comp hcell)
      hk_isVar (hact s) (htr s)
  have hcore : ComputableInPolyTime (fun x =>
      let kr := chooseCore (isVar x) (act x) (pol x)
      ((coreVerts kr.1).map (rotCell kr.2)).map (shiftCell (cell x)))
      enc (encList encPoint) :=
    computableInPolyTime_coreTable
      (f := fun k r x => ((coreVerts k).map (rotCell r)).map (shiftCell (cell x)))
      (fun k r => (computableInPolyTime_shiftListVerts ((coreVerts k).map (rotCell r))).comp hcell)
      hisVar hact hpol
  have hcomb : ComputableInPolyTime (fun x =>
      (ringVerts.map (shiftCell (cell x)) ++
        ((((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 0) (tr x 0)).map (rotCell 0)).map (shiftCell (cell x)) ++
          ((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 1) (tr x 1)).map (rotCell 1)).map (shiftCell (cell x))) ++
         (((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 2) (tr x 2)).map (rotCell 2)).map (shiftCell (cell x)) ++
          ((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 3) (tr x 3)).map (rotCell 3)).map (shiftCell (cell x))))) ++
      ((coreVerts (chooseCore (isVar x) (act x) (pol x)).1).map
        (rotCell (chooseCore (isVar x) (act x) (pol x)).2)).map (shiftCell (cell x)))
      enc (encList encPoint) := by
    have hs0 := hside 0; have hs1 := hside 1; have hs2 := hside 2; have hs3 := hside 3
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hring
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hs0 hs1)
          (ComputableInPolyTime.listAppend' hs2 hs3)))
      hcore
  have heq : (fun x =>
        let (k, r) := chooseCore (isVar x) (act x) (pol x)
        (vertexTileVerts k r (act x) (tr x)).map (shiftCell (cell x))) =
      fun x =>
        (ringVerts.map (shiftCell (cell x)) ++
          ((((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 0) (tr x 0)).map (rotCell 0)).map (shiftCell (cell x)) ++
            ((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 1) (tr x 1)).map (rotCell 1)).map (shiftCell (cell x))) ++
           (((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 2) (tr x 2)).map (rotCell 2)).map (shiftCell (cell x)) ++
            ((sideBandVerts (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 3) (tr x 3)).map (rotCell 3)).map (shiftCell (cell x))))) ++
        ((coreVerts (chooseCore (isVar x) (act x) (pol x)).1).map
          (rotCell (chooseCore (isVar x) (act x) (pol x)).2)).map (shiftCell (cell x)) := by
    funext x
    rcases chooseCore (isVar x) (act x) (pol x) with ⟨k, r⟩
    simp [vertexTileVerts_eq_append, vertexOuterVerts_eq_append, List.map_append, List.append_assoc]
  rw [heq]; exact hcomb

private theorem computableInPolyTime_vertexTileEdges_of_bools {α : Type} {enc : α ↪ List Bool}
    {cell : α → ℤ × ℤ} {isVar : α → Bool} {act pol tr : α → Fin 4 → Bool}
    (hcell : ComputableInPolyTime cell enc encPoint)
    (hisVar : ComputableInPolyTime isVar enc encBool)
    (hact : ∀ s : Fin 4, ComputableInPolyTime (fun x => act x s) enc encBool)
    (hpol : ∀ s : Fin 4, ComputableInPolyTime (fun x => pol x s) enc encBool)
    (htr : ∀ s : Fin 4, ComputableInPolyTime (fun x => tr x s) enc encBool) :
    ComputableInPolyTime (fun x =>
      let (k, r) := chooseCore (isVar x) (act x) (pol x)
      (vertexTileEdges k r (act x) (tr x)).map (shiftEdge (cell x)))
      enc (encList (encPair encPoint encPoint)) := by
  have hk_isVar : ComputableInPolyTime
      (fun x => (chooseCore (isVar x) (act x) (pol x)).1.isVar) enc encBool := by
    have hk_pt := (ComputableInPolyTime.fst _ _).comp
      (computableInPolyTime_chooseCore_code_rot hisVar hact hpol)
    have heq : (fun x => (chooseCore (isVar x) (act x) (pol x)).1.isVar) =
        fun x =>
          let c := coreCode (chooseCore (isVar x) (act x) (pol x)).1
          c == 0 || decide (5 ≤ c) := by
      funext x; exact coreKind_isVar_iff_code _
    rw [heq]; dsimp only; fun_prop
  have hside : ∀ s : Fin 4, ComputableInPolyTime
      (fun x => ((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
          (act x s) (tr x s)).map (rotEdge s)).map (shiftEdge (cell x)))
      enc (encList (encPair encPoint encPoint)) := fun s =>
    computableInPolyTime_bool3Table
      (f := fun b1 b2 b3 x =>
        ((sideOuterEdges b1 b2 b3).map (rotEdge s)).map (shiftEdge (cell x)))
      (fun b1 b2 b3 =>
        (computableInPolyTime_shiftListEdges
          ((sideOuterEdges b1 b2 b3).map (rotEdge s))).comp hcell)
      hk_isVar (hact s) (htr s)
  have hcore : ComputableInPolyTime (fun x =>
      let kr := chooseCore (isVar x) (act x) (pol x)
      ((coreEdges kr.1).map (rotEdge kr.2)).map (shiftEdge (cell x)))
      enc (encList (encPair encPoint encPoint)) :=
    computableInPolyTime_coreTable
      (f := fun k r x => ((coreEdges k).map (rotEdge r)).map (shiftEdge (cell x)))
      (fun k r => (computableInPolyTime_shiftListEdges ((coreEdges k).map (rotEdge r))).comp hcell)
      hisVar hact hpol
  have hcomb : ComputableInPolyTime (fun x =>
      ((((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 0) (tr x 0)).map (rotEdge 0)).map (shiftEdge (cell x)) ++
          ((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 1) (tr x 1)).map (rotEdge 1)).map (shiftEdge (cell x))) ++
         (((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 2) (tr x 2)).map (rotEdge 2)).map (shiftEdge (cell x)) ++
          ((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
            (act x 3) (tr x 3)).map (rotEdge 3)).map (shiftEdge (cell x)))) ++
      ((coreEdges (chooseCore (isVar x) (act x) (pol x)).1).map
        (rotEdge (chooseCore (isVar x) (act x) (pol x)).2)).map (shiftEdge (cell x)))
      enc (encList (encPair encPoint encPoint)) := by
    have hs0 := hside 0; have hs1 := hside 1; have hs2 := hside 2; have hs3 := hside 3
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hs0 hs1)
        (ComputableInPolyTime.listAppend' hs2 hs3))
      hcore
  have heq : (fun x =>
        let (k, r) := chooseCore (isVar x) (act x) (pol x)
        (vertexTileEdges k r (act x) (tr x)).map (shiftEdge (cell x))) =
      fun x =>
        ((((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 0) (tr x 0)).map (rotEdge 0)).map (shiftEdge (cell x)) ++
            ((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 1) (tr x 1)).map (rotEdge 1)).map (shiftEdge (cell x))) ++
           (((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 2) (tr x 2)).map (rotEdge 2)).map (shiftEdge (cell x)) ++
            ((sideOuterEdges (chooseCore (isVar x) (act x) (pol x)).1.isVar
              (act x 3) (tr x 3)).map (rotEdge 3)).map (shiftEdge (cell x)))) ++
        ((coreEdges (chooseCore (isVar x) (act x) (pol x)).1).map
          (rotEdge (chooseCore (isVar x) (act x) (pol x)).2)).map (shiftEdge (cell x)) := by
    funext x
    rcases chooseCore (isVar x) (act x) (pol x) with ⟨k, r⟩
    simp [vertexTileEdges_eq_append, vertexOuterEdges_eq_flatMap, List.map_append,
      List.append_assoc]
  rw [heq]; exact hcomb

private theorem computableInPolyTime_routeBudget :
    ComputableInPolyTime routeBudget encCNF encUnary := by
  have hc : ComputableInPolyTime connectCNF encCNF encCNF := computableInPolyTime_connectCNF
  have hlen : ComputableInPolyTime (fun φ => (connectCNF φ).length) encCNF encUnary := by
    have hc' : ComputableInPolyTime connectCNF encCNF (encList (encClause encNat)) := hc
    exact (ComputableInPolyTime.length (enc := encClause encNat)).comp hc'
  have hvars : ComputableInPolyTime (fun φ => (connectCNF φ).vars.length) encCNF encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp
      ((CNF.computableInPolyTime_vars encNat).comp hc)
  unfold routeBudget
  fun_prop

private theorem computableInPolyTime_drawingPos {α : Type} {enc : α ↪ List Bool}
    {g : α → Graph} {d : α → Graph.OrthogonalDrawing} {v : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hd : ComputableInPolyTime d enc Graph.encOrthogonalDrawing)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => Graph.drawingPosition (g x) (d x) (v x)) enc encPoint := by
  have hverts : ComputableInPolyTime (fun x => (g x).vertices) enc (encList encNat) :=
    encGraph_vertices_polyTime hg
  have hidx : ComputableInPolyTime (fun x => (g x).vertices.idxOf (v x)) enc encUnary :=
    ComputableInPolyTime.idxOfWithInput hverts hv
  have hpos : ComputableInPolyTime (fun x => (d x).1) enc (encList encPoint) :=
    (ComputableInPolyTime.fst encRoute (encList encRoute)).comp hd
  exact ComputableInPolyTime.listGetDWithInput hpos hidx (0, 0)

private abbrev EdgeZipElem := (ℕ × ℕ) × ℕ

private def encEdgeZipElem : EdgeZipElem ↪ List Bool :=
  encPair (encPair encNat encNat) encUnary

private abbrev CompileCtx := DrawnPlanarThreeSATThreeInstance × ℕ

private def encCompileCtx : CompileCtx ↪ List Bool :=
  encPair encDrawnPlanarThreeSATThree encUnary

private def compileEdgeRec (ctx : CompileCtx) (x : EdgeZipElem) : EdgeRec :=
  let inst := ctx.1
  let B := ctx.2
  let ψ := inst.formula
  let G := SAT.incidenceGraph ψ
  let d := inst.drawing
  let raw := subdivideWithin B (d.2.getD x.2 [])
  let rt := if raw.head? == some (Graph.drawingPosition G d x.1.1) then raw else raw.reverse
  let pol := ((Cslib.Logic.PL.occurrences ψ).getD x.2 ⟨0, 0, (0, false)⟩).lit.2
  let inT := (bfsSpanningTree G).2.contains x.2
  (x.1, (pol, inT, rt))

private def compileEdgesOf (ctx : CompileCtx) : List EdgeRec :=
  (SAT.incidenceGraph ctx.1.formula).edges.zipIdx.map (compileEdgeRec ctx)

private theorem computableInPolyTime_compileEdgeRec :
    ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => compileEdgeRec p.1 p.2)
      (encPair encCompileCtx encEdgeZipElem) encEdgeRec := by
  let encIn := encPair encCompileCtx encEdgeZipElem
  have hinst : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.1.1)
      encIn encDrawnPlanarThreeSATThree :=
    (ComputableInPolyTime.fst encDrawnPlanarThreeSATThree encUnary).comp
      (ComputableInPolyTime.fst encCompileCtx encEdgeZipElem)
  have hB : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encDrawnPlanarThreeSATThree encUnary).comp
      (ComputableInPolyTime.fst encCompileCtx encEdgeZipElem)
  have hψ : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.1.1.formula)
      encIn encCNF := encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hG : ComputableInPolyTime
      (fun p : CompileCtx × EdgeZipElem => SAT.incidenceGraph p.1.1.formula)
      encIn encGraph := (SAT.computableInPolyTime_incidenceGraph encNat).comp hψ
  have hd : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.1.1.drawing)
      encIn Graph.encOrthogonalDrawing := encDrawnPlanarThreeSATThree_drawing_polyTime hinst
  have hsnd : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.2)
      encIn encEdgeZipElem := ComputableInPolyTime.snd encCompileCtx encEdgeZipElem
  have huv : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.2.1)
      encIn (encPair encNat encNat) :=
    (ComputableInPolyTime.fst (encPair encNat encNat) encUnary).comp hsnd
  have hu : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.2.1.1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp huv
  have hi : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd (encPair encNat encNat) encUnary).comp hsnd
  have hposU := computableInPolyTime_drawingPos hG hd hu
  have hd2 : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem => p.1.1.drawing.2)
      encIn (encList encRoute) := (ComputableInPolyTime.snd encRoute (encList encRoute)).comp hd
  have hraw : ComputableInPolyTime
      (fun p : CompileCtx × EdgeZipElem => subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 []))
      encIn encRoute :=
    computableInPolyTime_subdivideWithin.comp
      (hB.prod (ComputableInPolyTime.listGetDWithInput hd2 hi []))
  have hrawL : ComputableInPolyTime
      (fun p : CompileCtx × EdgeZipElem => subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 []))
      encIn (encList encPoint) := hraw
  have hhead_eq : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem =>
      (subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 [])).head? ==
      some (Graph.drawingPosition (SAT.incidenceGraph p.1.1.formula) p.1.1.drawing p.2.1.1))
      encIn encBool := by
    have hhd := (ComputableInPolyTime.head? encPoint).comp hrawL
    have hsome := (ComputableInPolyTime.optionSome encPoint).comp hposU
    have heq : (fun p : CompileCtx × EdgeZipElem =>
          (subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 [])).head? ==
          some (Graph.drawingPosition (SAT.incidenceGraph p.1.1.formula)
            p.1.1.drawing p.2.1.1)) =
        fun p => decide ((subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 [])).head? =
          some (Graph.drawingPosition (SAT.incidenceGraph p.1.1.formula)
            p.1.1.drawing p.2.1.1)) := by
      funext p; exact Bool.eq_iff_iff.mpr (by simp)
    rw [heq]; exact ComputableInPolyTime.decide_eq' hhd hsome
  have hrevL : ComputableInPolyTime
      (fun p : CompileCtx × EdgeZipElem =>
        (subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 [])).reverse)
      encIn (encList encPoint) := (ComputableInPolyTime.listReverse encPoint).comp hrawL
  have hrt : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem =>
      let raw := subdivideWithin p.1.2 (p.1.1.drawing.2.getD p.2.2 [])
      if raw.head? == some (Graph.drawingPosition (SAT.incidenceGraph p.1.1.formula)
          p.1.1.drawing p.2.1.1)
      then raw else raw.reverse) encIn encRoute :=
    ComputableInPolyTime.ite hhead_eq hrawL hrevL
  have hoccs := (Cslib.Logic.PL.computableInPolyTime_occurrences encNat).comp hψ
  have hpol : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem =>
      ((Cslib.Logic.PL.occurrences p.1.1.formula).getD p.2.2 ⟨0, 0, (0, false)⟩).lit.2)
      encIn encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp
      (encOccurrence_lit_polyTime encNat
        (ComputableInPolyTime.listGetDWithInput hoccs hi ⟨0, 0, (0, false)⟩))
  have htree : ComputableInPolyTime (fun p : CompileCtx × EdgeZipElem =>
      (bfsSpanningTree (SAT.incidenceGraph p.1.1.formula)).2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
      (computableInPolyTime_bfsSpanningTree.comp hG)
  have hinT := ComputableInPolyTime.contains htree (ComputableInPolyTime.unary_to_binary.comp hi)
  exact huv.prod (hpol.prod (hinT.prod hrt))

private theorem computableInPolyTime_compiledEdges :
    ComputableInPolyTime compiledEdges encCNF (encList encEdgeRec) := by
  have hψ : ComputableInPolyTime (fun ctx : CompileCtx => ctx.1.formula)
      encCompileCtx encCNF :=
    encDrawnPlanarThreeSATThree_formula_polyTime
      (ComputableInPolyTime.fst encDrawnPlanarThreeSATThree encUnary)
  have hG : ComputableInPolyTime (fun ctx : CompileCtx => SAT.incidenceGraph ctx.1.formula)
      encCompileCtx encGraph := (SAT.computableInPolyTime_incidenceGraph encNat).comp hψ
  have hzip : ComputableInPolyTime
      (fun ctx : CompileCtx => (SAT.incidenceGraph ctx.1.formula).edges.zipIdx)
      encCompileCtx (encList encEdgeZipElem) :=
    (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp (encGraph_edges_polyTime hG)
  have hof : ComputableInPolyTime compileEdgesOf encCompileCtx (encList encEdgeRec) :=
    ComputableInPolyTime.mapWithInput (f := compileEdgeRec) hzip computableInPolyTime_compileEdgeRec
  have hctx : ComputableInPolyTime (fun φ => (toConnectedPlanarThreeSAT φ, routeBudget φ))
      encCNF encCompileCtx :=
    computableInPolyTime_toConnectedPlanarThreeSAT.prod computableInPolyTime_routeBudget
  have heq : compiledEdges = fun φ =>
      compileEdgesOf (toConnectedPlanarThreeSAT φ, routeBudget φ) := by
    funext φ
    unfold compiledEdges compileEdgesOf
    apply List.map_congr_left
    rintro ⟨⟨u, c⟩, i⟩ _
    rfl
  rw [heq]
  exact hof.comp hctx

private theorem computableInPolyTime_edgeAtSide (s : Fin 4) :
    ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => edgeAtSide p.1.1 p.1.2 s p.2)
      (encPair (encPair encBool encNat) encEdgeRec) encBool := by
  let enc := encPair (encPair encBool encNat) encEdgeRec
  have hisV : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.1.1) enc encBool :=
    (ComputableInPolyTime.fst encBool encNat).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.1.2) enc encNat :=
    (ComputableInPolyTime.snd encBool encNat).comp (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) _).comp (ComputableInPolyTime.snd _ _))
  have hc : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.1.2) enc encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) _).comp (ComputableInPolyTime.snd _ _))
  have hrt : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2) enc encRoute :=
    (ComputableInPolyTime.snd encBool encRoute).comp
      ((ComputableInPolyTime.snd encBool (encPair encBool encRoute)).comp
        ((ComputableInPolyTime.snd (encPair encNat encNat) _).comp
          (ComputableInPolyTime.snd _ _)))
  have hlen : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2.length)
      enc encUnary := by
    have hrt' : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2)
        enc (encList encPoint) := hrt
    exact (ComputableInPolyTime.length (enc := encPoint)).comp hrt'
  have hp0 : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2.getD 0 (0, 0))
      enc encPoint := ComputableInPolyTime.listGetDWithInput hrt (.const 0) (0, 0)
  have hp1 : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2.getD 1 (0, 0))
      enc encPoint := ComputableInPolyTime.listGetDWithInput hrt (.const 1) (0, 0)
  have hpl1 : ComputableInPolyTime
      (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2.getD (p.2.2.2.2.length - 1) (0, 0))
      enc encPoint :=
    ComputableInPolyTime.listGetDWithInput hrt (by fun_prop) (0, 0)
  have hpl2 : ComputableInPolyTime
      (fun p : (Bool × ℕ) × EdgeRec => p.2.2.2.2.getD (p.2.2.2.2.length - 2) (0, 0))
      enc encPoint :=
    ComputableInPolyTime.listGetDWithInput hrt (by fun_prop) (0, 0)
  have hdV : ComputableInPolyTime
      (fun p : (Bool × ℕ) × EdgeRec =>
        unitStepDirNat (p.2.2.2.2.getD 0 (0, 0)) (p.2.2.2.2.getD 1 (0, 0))) enc encUnary :=
    computableInPolyTime_unitStepDirNat.comp (hp0.prod hp1)
  have hdC : ComputableInPolyTime
      (fun p : (Bool × ℕ) × EdgeRec =>
        unitStepDirNat (p.2.2.2.2.getD (p.2.2.2.2.length - 1) (0, 0))
          (p.2.2.2.2.getD (p.2.2.2.2.length - 2) (0, 0))) enc encUnary :=
    computableInPolyTime_unitStepDirNat.comp (hpl1.prod hpl2)
  have hfin_beq : ∀ a b : Fin 4, (a == b) = (a.1 == b.1) := fun a b => by
    cases a; cases b; rfl
  have heq : (fun p : (Bool × ℕ) × EdgeRec => edgeAtSide p.1.1 p.1.2 s p.2) =
      fun p => if p.1.1 then
        (p.2.1.1 == p.1.2) && decide (2 ≤ p.2.2.2.2.length) &&
          (unitStepDirNat (p.2.2.2.2.getD 0 (0, 0)) (p.2.2.2.2.getD 1 (0, 0)) == s.1)
      else
        (p.2.1.2 == p.1.2) && decide (2 ≤ p.2.2.2.2.length) &&
          (unitStepDirNat (p.2.2.2.2.getD (p.2.2.2.2.length - 1) (0, 0))
            (p.2.2.2.2.getD (p.2.2.2.2.length - 2) (0, 0)) == s.1) := by
    funext ⟨⟨b, v⟩, ⟨⟨u, c⟩, ⟨pol, inT, rt⟩⟩⟩
    unfold edgeAtSide unitStepDirNat
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, hfin_beq]
  rw [heq]
  have hbeqV : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.1.1 == p.1.2)
      enc encBool := by
    have h := ComputableInPolyTime.decide_eq' hu hv
    have he : (fun p : (Bool × ℕ) × EdgeRec => p.2.1.1 == p.1.2) =
        fun p => decide (p.2.1.1 = p.1.2) := by
      funext p; exact Bool.eq_iff_iff.mpr (by simp)
    rw [he]; exact h
  have hbeqC : ComputableInPolyTime (fun p : (Bool × ℕ) × EdgeRec => p.2.1.2 == p.1.2)
      enc encBool := by
    have h := ComputableInPolyTime.decide_eq' hc hv
    have he : (fun p : (Bool × ℕ) × EdgeRec => p.2.1.2 == p.1.2) =
        fun p => decide (p.2.1.2 = p.1.2) := by
      funext p; exact Bool.eq_iff_iff.mpr (by simp)
    rw [he]; exact h
  fun_prop

private theorem computableInPolyTime_edgeRec_rt :
    ComputableInPolyTime (fun e : EdgeRec => e.2.2.2) encEdgeRec encRoute :=
  (ComputableInPolyTime.snd encBool encRoute).comp
    ((ComputableInPolyTime.snd encBool (encPair encBool encRoute)).comp
      (ComputableInPolyTime.snd (encPair encNat encNat) _))

private theorem computableInPolyTime_edgeRec_inT :
    ComputableInPolyTime (fun e : EdgeRec => e.2.2.1) encEdgeRec encBool :=
  (ComputableInPolyTime.fst encBool encRoute).comp
    ((ComputableInPolyTime.snd encBool (encPair encBool encRoute)).comp
      (ComputableInPolyTime.snd (encPair encNat encNat) _))

private theorem computableInPolyTime_edgeRec_tail :
    ComputableInPolyTime (fun e : EdgeRec => e.2.2.2.tail) encEdgeRec encRoute := by
  have h := ComputableInPolyTime.listDropWithInput computableInPolyTime_edgeRec_rt (.const 1)
  have heq : (fun e : EdgeRec => e.2.2.2.tail) = fun e => e.2.2.2.drop 1 := by
    funext e; cases e.2.2.2 <;> rfl
  rw [heq]; exact h

private theorem computableInPolyTime_edgeRec_triples :
    ComputableInPolyTime (fun e : EdgeRec => (e.2.2.2.zip e.2.2.2.tail).zip e.2.2.2.tail.tail)
      encEdgeRec (encList (encPair (encPair encPoint encPoint) encPoint)) := by
  have htail2 : ComputableInPolyTime (fun e : EdgeRec => e.2.2.2.tail.tail)
      encEdgeRec encRoute := by
    have h := ComputableInPolyTime.listDropWithInput computableInPolyTime_edgeRec_tail (.const 1)
    have heq : (fun e : EdgeRec => e.2.2.2.tail.tail) = fun e => e.2.2.2.tail.drop 1 := by
      funext e; cases e.2.2.2.tail <;> rfl
    rw [heq]; exact h
  exact (ComputableInPolyTime.zip (encPair encPoint encPoint) encPoint).comp
    (((ComputableInPolyTime.zip encPoint encPoint).comp
      (computableInPolyTime_edgeRec_rt.prod computableInPolyTime_edgeRec_tail)).prod htail2)

private theorem computableInPolyTime_edgeRec_tripleArg :
    ComputableInPolyTime
      (fun q : EdgeRec × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) => (q.2.1, (q.2.2, q.1.2.2.1)))
      (encPair encEdgeRec (encPair (encPair encPoint encPoint) encPoint))
      (encPair (encPair encPoint encPoint) (encPair encPoint encBool)) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (computableInPolyTime_edgeRec_inT.comp (ComputableInPolyTime.fst _ _)))

private theorem computableInPolyTime_emitRouteVerts :
    ComputableInPolyTime (fun e : EdgeRec => emitRouteVerts e.2.2.1 e.2.2.2)
      encEdgeRec (encList encPoint) :=
  ComputableInPolyTime.flatMapWithInput computableInPolyTime_edgeRec_triples
    (computableInPolyTime_routeTileVerts_shift.comp computableInPolyTime_edgeRec_tripleArg)

private theorem computableInPolyTime_emitRouteEdges :
    ComputableInPolyTime (fun e : EdgeRec => emitRouteEdges e.2.2.1 e.2.2.2)
      encEdgeRec (encList (encPair encPoint encPoint)) :=
  ComputableInPolyTime.flatMapWithInput computableInPolyTime_edgeRec_triples
    (computableInPolyTime_routeTileEdges_shift.comp computableInPolyTime_edgeRec_tripleArg)

private theorem computableInPolyTime_emitRouteSeams :
    ComputableInPolyTime (fun e : EdgeRec => emitRouteSeams e.2.2.1 e.2.2.2)
      encEdgeRec (encList (encPair encPoint encPoint)) := by
  have hpairs : ComputableInPolyTime (fun e : EdgeRec => e.2.2.2.zip e.2.2.2.tail)
      encEdgeRec (encList (encPair encPoint encPoint)) :=
    (ComputableInPolyTime.zip encPoint encPoint).comp
      (computableInPolyTime_edgeRec_rt.prod computableInPolyTime_edgeRec_tail)
  exact ComputableInPolyTime.flatMapWithInput hpairs
    (computableInPolyTime_seamEdges_step.comp
      ((ComputableInPolyTime.snd _ _).prod
        (computableInPolyTime_edgeRec_inT.comp (ComputableInPolyTime.fst _ _))))

private abbrev GridCtx := DrawnPlanarThreeSATThreeInstance × List EdgeRec

private def encGridCtx : GridCtx ↪ List Bool :=
  encPair encDrawnPlanarThreeSATThree (encList encEdgeRec)

private def emitVertexVertsCtx (ctx : GridCtx) (v : ℕ) : List (ℤ × ℤ) :=
  emitVertexTileVerts (SAT.incidenceGraph ctx.1.formula) ctx.1.drawing ctx.2
    ctx.1.formula.distinctVars.length v

private def emitVertexEdgesCtx (ctx : GridCtx) (v : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  emitVertexTileEdges (SAT.incidenceGraph ctx.1.formula) ctx.1.drawing ctx.2
    ctx.1.formula.distinctVars.length v

private theorem computableInPolyTime_ctxIsVar :
    ComputableInPolyTime
      (fun p : GridCtx × ℕ => decide (p.2 < p.1.1.formula.distinctVars.length))
      (encPair encGridCtx encNat) encBool := by
  have hinst : ComputableInPolyTime (fun p : GridCtx × ℕ => p.1.1)
      (encPair encGridCtx encNat) encDrawnPlanarThreeSATThree :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encGridCtx encNat)
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hnumVarsBin : ComputableInPolyTime
      (fun p : GridCtx × ℕ => p.1.1.formula.distinctVars.length)
      (encPair encGridCtx encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp
        ((CNF.computableInPolyTime_distinctVars encNat).comp hψ))
  exact ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.snd encGridCtx encNat).prod hnumVarsBin)

private theorem computableInPolyTime_ctxCell :
    ComputableInPolyTime
      (fun p : GridCtx × ℕ =>
        Graph.drawingPosition (SAT.incidenceGraph p.1.1.formula) p.1.1.drawing p.2)
      (encPair encGridCtx encNat) encPoint := by
  have hinst : ComputableInPolyTime (fun p : GridCtx × ℕ => p.1.1)
      (encPair encGridCtx encNat) encDrawnPlanarThreeSATThree :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encGridCtx encNat)
  have hG := (SAT.computableInPolyTime_incidenceGraph encNat).comp
    (encDrawnPlanarThreeSATThree_formula_polyTime hinst)
  have hd := encDrawnPlanarThreeSATThree_drawing_polyTime hinst
  exact computableInPolyTime_drawingPos hG hd (ComputableInPolyTime.snd encGridCtx encNat)

private theorem computableInPolyTime_ctxSidePred (s : Fin 4) :
    ComputableInPolyTime (fun q : (GridCtx × ℕ) × EdgeRec =>
      edgeAtSide (decide (q.1.2 < q.1.1.1.formula.distinctVars.length)) q.1.2 s q.2)
      (encPair (encPair encGridCtx encNat) encEdgeRec) encBool :=
  (computableInPolyTime_edgeAtSide s).comp
    (((computableInPolyTime_ctxIsVar.comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.snd encGridCtx encNat).comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_ctxAct (s : Fin 4) :
    ComputableInPolyTime (fun p : GridCtx × ℕ =>
      vertexActSide p.1.2 (decide (p.2 < p.1.1.formula.distinctVars.length)) p.2 s)
      (encPair encGridCtx encNat) encBool :=
  ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd encDrawnPlanarThreeSATThree (encList encEdgeRec)).comp
      (ComputableInPolyTime.fst encGridCtx encNat))
    (computableInPolyTime_ctxSidePred s)

private theorem computableInPolyTime_ctxTree (s : Fin 4) :
    ComputableInPolyTime (fun p : GridCtx × ℕ =>
      vertexTreeSide p.1.2 (decide (p.2 < p.1.1.formula.distinctVars.length)) p.2 s)
      (encPair encGridCtx encNat) encBool :=
  ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd encDrawnPlanarThreeSATThree (encList encEdgeRec)).comp
      (ComputableInPolyTime.fst encGridCtx encNat))
    (ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_ctxSidePred s).prod
        ((ComputableInPolyTime.fst encBool encRoute).comp
          ((ComputableInPolyTime.snd encBool (encPair encBool encRoute)).comp
            ((ComputableInPolyTime.snd (encPair encNat encNat) _).comp
              (ComputableInPolyTime.snd (encPair encGridCtx encNat) encEdgeRec))))))

private theorem computableInPolyTime_ctxPol (s : Fin 4) :
    ComputableInPolyTime (fun p : GridCtx × ℕ =>
      vertexPolSide p.1.2 (decide (p.2 < p.1.1.formula.distinctVars.length)) p.2 s)
      (encPair encGridCtx encNat) encBool :=
  ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd encDrawnPlanarThreeSATThree (encList encEdgeRec)).comp
      (ComputableInPolyTime.fst encGridCtx encNat))
    (ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_ctxSidePred s).prod
        ((ComputableInPolyTime.fst encBool (encPair encBool encRoute)).comp
          ((ComputableInPolyTime.snd (encPair encNat encNat) _).comp
            (ComputableInPolyTime.snd (encPair encGridCtx encNat) encEdgeRec)))))

private theorem computableInPolyTime_allVertexVertsCtx :
    ComputableInPolyTime
      (fun ctx : GridCtx =>
        (SAT.incidenceGraph ctx.1.formula).vertices.flatMap (emitVertexVertsCtx ctx))
      encGridCtx (encList encPoint) := by
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime
    (ComputableInPolyTime.fst encDrawnPlanarThreeSATThree (encList encEdgeRec))
  have hverts := encGraph_vertices_polyTime
    ((SAT.computableInPolyTime_incidenceGraph encNat).comp hψ)
  have hbody : ComputableInPolyTime (fun p : GridCtx × ℕ => emitVertexVertsCtx p.1 p.2)
      (encPair encGridCtx encNat) (encList encPoint) :=
    computableInPolyTime_vertexTileVerts_of_bools
      computableInPolyTime_ctxCell computableInPolyTime_ctxIsVar
      computableInPolyTime_ctxAct computableInPolyTime_ctxPol computableInPolyTime_ctxTree
  exact ComputableInPolyTime.flatMapWithInput (f := emitVertexVertsCtx) hverts hbody

private theorem computableInPolyTime_allVertexEdgesCtx :
    ComputableInPolyTime
      (fun ctx : GridCtx =>
        (SAT.incidenceGraph ctx.1.formula).vertices.flatMap (emitVertexEdgesCtx ctx))
      encGridCtx (encList (encPair encPoint encPoint)) := by
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime
    (ComputableInPolyTime.fst encDrawnPlanarThreeSATThree (encList encEdgeRec))
  have hverts := encGraph_vertices_polyTime
    ((SAT.computableInPolyTime_incidenceGraph encNat).comp hψ)
  have hbody : ComputableInPolyTime (fun p : GridCtx × ℕ => emitVertexEdgesCtx p.1 p.2)
      (encPair encGridCtx encNat) (encList (encPair encPoint encPoint)) :=
    computableInPolyTime_vertexTileEdges_of_bools
      computableInPolyTime_ctxCell computableInPolyTime_ctxIsVar
      computableInPolyTime_ctxAct computableInPolyTime_ctxPol computableInPolyTime_ctxTree
  exact ComputableInPolyTime.flatMapWithInput (f := emitVertexEdgesCtx) hverts hbody

/-- `toUnitGrid` is natively polynomial-time computable from `encCNF` to `encUnitGridGraph`. -/
@[fun_prop]
theorem computableInPolyTime_toUnitGrid :
    ComputableInPolyTime toUnitGrid encCNF encUnitGridGraph := by
  have hed := computableInPolyTime_compiledEdges
  have hctx : ComputableInPolyTime (fun φ => (toConnectedPlanarThreeSAT φ, compiledEdges φ))
      encCNF encGridCtx :=
    computableInPolyTime_toConnectedPlanarThreeSAT.prod hed
  have hvVerts := computableInPolyTime_allVertexVertsCtx.comp hctx
  have hvEdges := computableInPolyTime_allVertexEdgesCtx.comp hctx
  have hrVerts : ComputableInPolyTime
      (fun φ => (compiledEdges φ).flatMap fun e => emitRouteVerts e.2.2.1 e.2.2.2)
      encCNF (encList encPoint) :=
    ComputableInPolyTime.flatMapWithInput hed
      (computableInPolyTime_emitRouteVerts.comp (ComputableInPolyTime.snd _ _))
  have hrEdges : ComputableInPolyTime
      (fun φ => (compiledEdges φ).flatMap fun e => emitRouteEdges e.2.2.1 e.2.2.2)
      encCNF (encList (encPair encPoint encPoint)) :=
    ComputableInPolyTime.flatMapWithInput hed
      (computableInPolyTime_emitRouteEdges.comp (ComputableInPolyTime.snd _ _))
  have hsEdges : ComputableInPolyTime
      (fun φ => (compiledEdges φ).flatMap fun e => emitRouteSeams e.2.2.1 e.2.2.2)
      encCNF (encList (encPair encPoint encPoint)) :=
    ComputableInPolyTime.flatMapWithInput hed
      (computableInPolyTime_emitRouteSeams.comp (ComputableInPolyTime.snd _ _))
  have hpair : ComputableInPolyTime
      (fun φ =>
        ((SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices.flatMap
            (emitVertexVertsCtx (toConnectedPlanarThreeSAT φ, compiledEdges φ)) ++
          (compiledEdges φ).flatMap (fun e => emitRouteVerts e.2.2.1 e.2.2.2),
         ((SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices.flatMap
            (emitVertexEdgesCtx (toConnectedPlanarThreeSAT φ, compiledEdges φ)) ++
          (compiledEdges φ).flatMap (fun e => emitRouteEdges e.2.2.1 e.2.2.2)) ++
          (compiledEdges φ).flatMap (fun e => emitRouteSeams e.2.2.1 e.2.2.2)))
      encCNF (encPair (encList encPoint) (encList (encPair encPoint encPoint))) :=
    ComputableInPolyTime.pair
      (ComputableInPolyTime.listAppend' hvVerts hrVerts)
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hvEdges hrEdges) hsEdges)
  have hmk := (ComputableInPolyTime.of_eq
      (f := fun p : List (ℤ × ℤ) × List ((ℤ × ℤ) × (ℤ × ℤ)) => UnitGridGraph.mk p.1 p.2)
      (encIn := encPair (encList encPoint) (encList (encPair encPoint encPoint)))
      (encOut := encUnitGridGraph) (fun _ => rfl)).comp hpair
  have heq : toUnitGrid = fun φ =>
      UnitGridGraph.mk
        ((SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices.flatMap
            (emitVertexVertsCtx (toConnectedPlanarThreeSAT φ, compiledEdges φ)) ++
          (compiledEdges φ).flatMap (fun e => emitRouteVerts e.2.2.1 e.2.2.2))
        (((SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices.flatMap
            (emitVertexEdgesCtx (toConnectedPlanarThreeSAT φ, compiledEdges φ)) ++
          (compiledEdges φ).flatMap (fun e => emitRouteEdges e.2.2.1 e.2.2.2)) ++
          (compiledEdges φ).flatMap (fun e => emitRouteSeams e.2.2.1 e.2.2.2)) := by
    funext φ; rfl
  rw [heq]; exact hmk

end Papers.arxiv_2506_21281
