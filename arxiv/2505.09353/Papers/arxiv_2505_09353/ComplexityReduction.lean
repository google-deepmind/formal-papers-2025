module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2505.09353,
   https://arxiv.org/abs/2505.09353. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09353.ComplexityGadgetForward
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Polynomial-Time Reduction from Vertex Cover and NP-Completeness (Section 7)

This module proves **Theorem `thm:np-complete`** of Keerthan, Srivathsan, Venkatesh, and Verma,
*"Deterministic Suffix-reading Automata"* (`arXiv:2505.09353`):

- `vcToDSAMin`: polynomial-time Karp reduction from `Cslib.Complexity.VertexCover` to
  `DSAMinimization` via a universal-apex-plus-two-leaves gadget on `|V| + 3` vertices.
- `computableInPolyTime_vcToDSAMin`: proof that `vcToDSAMin` is `ComputableInPolyTime`.
- `vcToDSAMin_mem_iff`: exact soundness (`x ∈ VertexCover ↔ vcToDSAMin x ∈ DSAMinimization`).
- `polyTimeReducible_VertexCover_DSAMinimization`, `DSAMinimization_npHard`, and
  `DSAMinimization_npComplete`: full NP-completeness of `DSAMinimization`.
- `DSAMinimization_yes_no_witness`: concrete non-degenerate YES (`k = 6`) and NO (`k = 5`)
  instances for the 2-state complete DFA recognizing `Σ* a` over a 2-letter alphabet.
-/

public section

namespace Papers.arxiv_2505_09353

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Reduction Construction -/

/-- Trivial NO-instance of `DSAMinimization` (budget `k = 0`, whereas every DSA has `|Q| ≥ 1`). -/
public def noDSAMinInstance : DSAMinInstance :=
  ⟨0, 0, [], [], 0⟩

public theorem noDSAMinInstance_not_mem : noDSAMinInstance ∉ DSAMinimization := by
  rw [mem_DSAMinimization_iff]
  rintro ⟨Q, _, A, _, hsz⟩
  have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.2 ⟨A.init⟩
  rw [DSA.totalSize_eq] at hsz
  dsimp only [noDSAMinInstance] at hsz
  omega

/-- Edge list of the connected `(|V| + 3)`-vertex gadget graph `G'` built from `G`:
original edges between distinct vertex indices `0..n₀-1`, star edges `(i, n₀)` to apex `n₀`,
and two leaf edges `(n₀, n₀ + 1)` and `(n₀, n₀ + 2)`. -/
public def vcGadgetEdges (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n₀ := vs.length
  let origEdges : List (ℕ × ℕ) :=
    (List.range n₀).flatMap fun i =>
      ((List.range n₀).filter fun j =>
        decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)
  let starEdges : List (ℕ × ℕ) := (List.range n₀).map fun i => (i, n₀)
  origEdges ++ starEdges ++ [(n₀, n₀ + 1), (n₀, n₀ + 2)]

/-- Karp reduction from `Cslib.Complexity.VertexCover` to `DSAMinimization`. When `x.k > |V|`,
returns `noDSAMinInstance`; otherwise returns
`gadgetDFAInstance (|V| + 3) (vcGadgetEdges x.graph) (x.k + 1)`. -/
public def vcToDSAMin (x : VertexCoverInstance) : DSAMinInstance :=
  let n₀ := x.graph.distinctVertices.length
  let kCap := min n₀ x.k
  if decide (kCap = x.k) then
    gadgetDFAInstance (n₀ + 3) (vcGadgetEdges x.graph) (kCap + 1)
  else
    noDSAMinInstance

/-! ### Polynomial-Time Computability of `vcToDSAMin` -/

private theorem computableInPolyTime_vcOrigInner :
    ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0)).map
          fun j => (p.2, j))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn₀ : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hvs
  have hrange : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) := range.comp hn₀
  have hrangeP : ComputableInPolyTime
      (fun p : Graph × ℕ => List.range p.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) :=
    hrange.comp (fst encGraph encUnary)
  have hlt : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    unary_lt' ((snd encGraph encUnary).comp (fst _ _)) (snd _ _)
  have hvsQ : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
    hvs.comp ((fst encGraph encUnary).comp (fst _ _))
  have hu : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hvsQ ((snd encGraph encUnary).comp (fst _ _)) 0
  have hv : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    listGetDWithInput hvsQ (snd _ _) 0
  have hadj : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0) (q.1.1.distinctVertices.getD q.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    Graph.computableInPolyTime_adjBool_comp ((fst encGraph encUnary).comp (fst _ _)) hu hv
  have hinnerFilter : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) :=
    filterWithInput (encA := encUnary)
      (test := fun p j => decide (p.2 < j) &&
        p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      hrangeP (bool_and' hlt hadj)
  have hpair_ij : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => (q.1.2, q.2))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encUnary encUnary) :=
    ((snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)).prod
      (snd (encPair encGraph encUnary) encUnary)
  exact mapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
    (f := fun p j => (p.2, j)) hinnerFilter hpair_ij

private theorem computableInPolyTime_vcGadgetEdges :
    ComputableInPolyTime vcGadgetEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn₀ : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hvs
  have hrange : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) := range.comp hn₀
  have horig : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          ((List.range G.distinctVertices.length).filter fun j =>
            decide (i < j) &&
              G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
            fun j => (i, j))
      encGraph (encList (encPair encUnary encUnary)) :=
    flatMapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
      (f := fun G i =>
        ((List.range G.distinctVertices.length).filter fun j =>
          decide (i < j) &&
            G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
          fun j => (i, j))
      hrange computableInPolyTime_vcOrigInner
  -- Step 2: `starEdges`.
  have hstar : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).map
        fun i => (i, G.distinctVertices.length))
      encGraph (encList (encPair encUnary encUnary)) :=
    mapWithInput (encA := encUnary) (encB := encPair encUnary encUnary)
      (f := fun G i => (i, G.distinctVertices.length)) hrange
      ((snd encGraph encUnary).prod (hn₀.comp (fst encGraph encUnary)))
  -- Step 3: leaf edges `[(n₀, n₀ + 1), (n₀, n₀ + 2)]`.
  have hleaf1 : ComputableInPolyTime
      (fun G : Graph => (G.distinctVertices.length, G.distinctVertices.length + 1))
      encGraph (encPair encUnary encUnary) :=
    hn₀.prod (unary_add.comp (hn₀.prod (const 1)))
  have hleaf2 : ComputableInPolyTime
      (fun G : Graph => (G.distinctVertices.length, G.distinctVertices.length + 2))
      encGraph (encPair encUnary encUnary) :=
    hn₀.prod (unary_add.comp (hn₀.prod (const 2)))
  have hleaves : ComputableInPolyTime
      (fun G : Graph => [(G.distinctVertices.length, G.distinctVertices.length + 1),
        (G.distinctVertices.length, G.distinctVertices.length + 2)])
      encGraph (encList (encPair encUnary encUnary)) :=
    (cons _).comp (hleaf1.prod ((cons _).comp (hleaf2.prod (const []))))
  have h12 : ComputableInPolyTime
      (fun G : Graph =>
        ((List.range G.distinctVertices.length).flatMap fun i =>
          ((List.range G.distinctVertices.length).filter fun j =>
            decide (i < j) &&
              G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
            fun j => (i, j)) ++
        ((List.range G.distinctVertices.length).map fun i => (i, G.distinctVertices.length)))
      encGraph (encList (encPair encUnary encUnary)) :=
    (listAppend _).comp (horig.prod hstar)
  have htot : ComputableInPolyTime
      (fun G : Graph =>
        ((List.range G.distinctVertices.length).flatMap fun i =>
          ((List.range G.distinctVertices.length).filter fun j =>
            decide (i < j) &&
              G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
            fun j => (i, j)) ++
        ((List.range G.distinctVertices.length).map fun i => (i, G.distinctVertices.length)) ++
        [(G.distinctVertices.length, G.distinctVertices.length + 1),
         (G.distinctVertices.length, G.distinctVertices.length + 2)])
      encGraph (encList (encPair encUnary encUnary)) :=
    (listAppend _).comp (h12.prod hleaves)
  have hEq : vcGadgetEdges = fun G : Graph =>
      ((List.range G.distinctVertices.length).flatMap fun i =>
        ((List.range G.distinctVertices.length).filter fun j =>
          decide (i < j) &&
            G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
          fun j => (i, j)) ++
      ((List.range G.distinctVertices.length).map fun i => (i, G.distinctVertices.length)) ++
      [(G.distinctVertices.length, G.distinctVertices.length + 1),
       (G.distinctVertices.length, G.distinctVertices.length + 2)] := by
    funext G; rfl
  rw [hEq]
  exact htot

private theorem computableInPolyTime_gadgetTheta :
    ComputableInPolyTime (fun p : ℕ × ℕ => gadgetTheta p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have h : (fun p : ℕ × ℕ => gadgetTheta p.1 p.2) = fun p =>
      (p.1 + 3) + 3 * ((p.1 + 1) * (p.1 + p.2 + 1) + p.1 * (p.1 + p.2 + 1 + p.2 * p.2)) + 1 := by
    funext p; exact gadgetTheta_eq p.1 p.2
  rw [h]
  fun_prop

private theorem computableInPolyTime_gadgetRow :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => gadgetRow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      (encList encUnary) := by
  let encP := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  let encPA := encPair encP encUnary
  have hn_P : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hedges_P : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
      encP (encList (encPair encUnary encUnary)) := (snd _ _).comp (fst _ _)
  have hm_P : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.length)
      encP encUnary := (length_list _).comp hedges_P
  have htheta_P : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => gadgetTheta p.1.1 p.1.2.length) encP encUnary :=
    computableInPolyTime_gadgetTheta.comp (hn_P.prod hm_P)
  have halpha_P : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        p.1.1 + p.1.2.length + 1 + gadgetTheta p.1.1 p.1.2.length) encP encUnary :=
    unary_add.comp ((unary_add.comp ((unary_add.comp (hn_P.prod hm_P)).prod (const 1))).prod
      htheta_P)
  have hrange_P : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        List.range (p.1.1 + p.1.2.length + 1 + gadgetTheta p.1.1 p.1.2.length))
      encP (encList encUnary) := range.comp halpha_P
  -- Cell function on `((n, edges), q), a`.
  have hn_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.1)
      encPA encUnary := hn_P.comp (fst encP encUnary)
  have hedges_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.2)
      encPA (encList (encPair encUnary encUnary)) := hedges_P.comp (fst encP encUnary)
  have hm_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.2.length)
      encPA encUnary := hm_P.comp (fst encP encUnary)
  have hq_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.2)
      encPA encUnary := (snd _ _).comp (fst encP encUnary)
  have ha_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.2)
      encPA encUnary := snd encP encUnary
  have hsink_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.1 + 2)
      encPA encUnary := unary_add.comp (hn_PA.prod (const 2))
  have hacc_PA : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.1 + 1)
      encPA encUnary := unary_add.comp (hn_PA.prod (const 1))
  have hnm_PA : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.1 + x.1.1.2.length)
      encPA encUnary := unary_add.comp (hn_PA.prod hm_PA)
  have hedge_PA : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1.2.getD (x.2 - x.1.1.1) (0, 0))
      encPA (encPair encUnary encUnary) :=
    listGetDWithInput hedges_PA (unary_sub.comp (ha_PA.prod hn_PA)) (0, 0)
  have he1_PA : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1)
      encPA encUnary := (fst encUnary encUnary).comp hedge_PA
  have he2_PA : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2)
      encPA encUnary := (snd encUnary encUnary).comp hedge_PA
  have hedgeBranch : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        if decide ((x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1 = x.1.2) then
          (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2
        else if decide ((x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2 = x.1.2) then
          (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1
        else x.1.1.1 + 2) encPA encUnary :=
    (decide_eq' he1_PA hq_PA).ite he2_PA ((decide_eq' he2_PA hq_PA).ite he1_PA hsink_PA)
  have hdollarBranch : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        if decide (x.2 = x.1.1.1 + x.1.1.2.length) then x.1.1.1 + 1 else x.1.1.1 + 2)
      encPA encUnary :=
    (decide_eq' ha_PA hnm_PA).ite hacc_PA hsink_PA
  have hvtxBranch : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        if decide (x.2 < x.1.1.1) then x.1.1.1 + 2
        else if decide (x.2 < x.1.1.1 + x.1.1.2.length) then
          if decide ((x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1 = x.1.2) then
            (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2
          else if decide ((x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2 = x.1.2) then
            (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1
          else x.1.1.1 + 2
        else if decide (x.2 = x.1.1.1 + x.1.1.2.length) then x.1.1.1 + 1 else x.1.1.1 + 2)
      encPA encUnary :=
    (unary_lt' ha_PA hn_PA).ite hsink_PA ((unary_lt' ha_PA hnm_PA).ite hedgeBranch hdollarBranch)
  have hinitBranch : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        if decide (x.2 < x.1.1.1) then x.2 else x.1.1.1 + 2)
      encPA encUnary :=
    (unary_lt' ha_PA hn_PA).ite ha_PA hsink_PA
  have hcell : ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        if decide (x.1.2 < x.1.1.1) then
          if decide (x.2 < x.1.1.1) then x.1.1.1 + 2
          else if decide (x.2 < x.1.1.1 + x.1.1.2.length) then
            if decide ((x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1 = x.1.2) then
              (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2
            else if decide ((x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).2 = x.1.2) then
              (x.1.1.2.getD (x.2 - x.1.1.1) (0, 0)).1
            else x.1.1.1 + 2
          else if decide (x.2 = x.1.1.1 + x.1.1.2.length) then x.1.1.1 + 1 else x.1.1.1 + 2
        else if decide (x.1.2 = x.1.1.1) then
          if decide (x.2 < x.1.1.1) then x.2 else x.1.1.1 + 2
        else x.1.1.1 + 2)
      encPA encUnary :=
    (unary_lt' hq_PA hn_PA).ite hvtxBranch ((decide_eq' hq_PA hn_PA).ite hinitBranch hsink_PA)
  have hmap := mapWithInput (encA := encUnary) (encB := encUnary)
    (f := fun (p : (ℕ × List (ℕ × ℕ)) × ℕ) (a : ℕ) =>
      if decide (p.2 < p.1.1) then
        if decide (a < p.1.1) then p.1.1 + 2
        else if decide (a < p.1.1 + p.1.2.length) then
          if decide ((p.1.2.getD (a - p.1.1) (0, 0)).1 = p.2) then
            (p.1.2.getD (a - p.1.1) (0, 0)).2
          else if decide ((p.1.2.getD (a - p.1.1) (0, 0)).2 = p.2) then
            (p.1.2.getD (a - p.1.1) (0, 0)).1
          else p.1.1 + 2
        else if decide (a = p.1.1 + p.1.2.length) then p.1.1 + 1 else p.1.1 + 2
      else if decide (p.2 = p.1.1) then
        if decide (a < p.1.1) then a else p.1.1 + 2
      else p.1.1 + 2) hrange_P hcell
  convert hmap using 1
  funext p
  rw [gadgetRow_eq]
  congr 1; funext a; simp only [decide_eq_true_eq]

private theorem computableInPolyTime_gadgetDFAInstance :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => gadgetDFAInstance p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encDSAMinInstance := by
  let encP := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
      encP (encList (encPair encUnary encUnary)) := (snd _ _).comp (fst _ _)
  have hk' : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.2) encP encUnary :=
    snd _ _
  have hm : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.length) encP encUnary :=
    (length_list _).comp hedges
  have htheta : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => gadgetTheta p.1.1 p.1.2.length) encP encUnary :=
    computableInPolyTime_gadgetTheta.comp (hn.prod hm)
  have hnumAlpha : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        p.1.1 + p.1.2.length + 1 + gadgetTheta p.1.1 p.1.2.length) encP encUnary :=
    unary_add.comp ((unary_add.comp ((unary_add.comp (hn.prod hm)).prod (const 1))).prod htheta)
  have hstatesRange : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => List.range (p.1.1 + 3)) encP (encList encUnary) :=
    range.comp (unary_add.comp (hn.prod (const 3)))
  have haccList : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range (p.1.1 + 3)).map fun q => decide (q = p.1.1 + 1))
      encP (encList encBool) :=
    mapWithInput (encA := encUnary) (encB := encBool)
      (f := fun p q => decide (q = p.1.1 + 1)) hstatesRange
      (decide_eq' (snd encP encUnary)
        (unary_add.comp ((hn.comp (fst encP encUnary)).prod (const 1))))
  have hacc : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range (p.1.1 + 3)).map fun q => decide (q = p.1.1 + 1))
      encP encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp haccList
  have hrow_p : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => gadgetRow q.1.1.1 q.1.1.2 q.2)
      (encPair encP encUnary) (encList encUnary) :=
    computableInPolyTime_gadgetRow.comp
      (((fst _ _).comp (fst encP encUnary)).prod (snd encP encUnary))
  have htab : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range (p.1.1 + 3)).map fun q => gadgetRow p.1.1 p.1.2 q)
      encP (encList (encList encUnary)) :=
    mapWithInput (encA := encUnary) (encB := encList encUnary)
      (f := fun p q => gadgetRow p.1.1 p.1.2 q) hstatesRange hrow_p
  have h2t : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => 2 * gadgetTheta p.1.1 p.1.2.length) encP encUnary :=
    unary_mul.comp ((const 2).prod htheta)
  have hk_unary : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (p.2 + 1) * (2 * gadgetTheta p.1.1 p.1.2.length) +
          (2 * gadgetTheta p.1.1 p.1.2.length - 1)) encP encUnary :=
    unary_add.comp
      ((unary_mul.comp ((unary_add.comp (hk'.prod (const 1))).prod h2t)).prod
        (unary_sub.comp (h2t.prod (const 1))))
  have hk_bin : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (p.2 + 1) * (2 * gadgetTheta p.1.1 p.1.2.length) +
          (2 * gadgetTheta p.1.1 p.1.2.length - 1)) encP encNat :=
    unary_to_binary.comp hk_unary
  have hEq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => gadgetDFAInstance p.1.1 p.1.2 p.2) =
      fun p =>
        { numAlpha := p.1.1 + p.1.2.length + 1 + gadgetTheta p.1.1 p.1.2.length
          start := p.1.1
          accept := (List.range (p.1.1 + 3)).map fun q => decide (q = p.1.1 + 1)
          table := (List.range (p.1.1 + 3)).map fun q => gadgetRow p.1.1 p.1.2 q
          k := (p.2 + 1) * (2 * gadgetTheta p.1.1 p.1.2.length) +
            (2 * gadgetTheta p.1.1 p.1.2.length - 1) } := by
    funext p; exact gadgetDFAInstance_eq p.1.1 p.1.2 p.2
  rw [hEq]
  exact computableInPolyTime_DSAMinInstance_mk hnumAlpha hn hacc htab hk_bin

public theorem computableInPolyTime_vcToDSAMin :
    ComputableInPolyTime vcToDSAMin encVertexCoverInstance encDSAMinInstance := by
  have hG : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by
    fun_prop
  have hk : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat := by
    fun_prop
  have hn₀ : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hkCap : ComputableInPolyTime
      (fun x : VertexCoverInstance => min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn₀ hk
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hkCap) hk
  have hthen : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        gadgetDFAInstance (x.graph.distinctVertices.length + 3) (vcGadgetEdges x.graph)
          (min x.graph.distinctVertices.length x.k + 1))
      encVertexCoverInstance encDSAMinInstance :=
    computableInPolyTime_gadgetDFAInstance.comp
      (((unary_add.comp (hn₀.prod (const 3))).prod
          (computableInPolyTime_vcGadgetEdges.comp hG)).prod
        (unary_add.comp (hkCap.prod (const 1))))
  have hEq : vcToDSAMin = fun x : VertexCoverInstance =>
      if decide (min x.graph.distinctVertices.length x.k = x.k) then
        gadgetDFAInstance (x.graph.distinctVertices.length + 3) (vcGadgetEdges x.graph)
          (min x.graph.distinctVertices.length x.k + 1)
      else
        noDSAMinInstance := by
    funext x; rfl
  rw [hEq]
  exact hcond.ite hthen (const noDSAMinInstance)

/-! ### Graph Equivalence and Full NP-Completeness -/

private theorem vcGadgetEdges_wf (G : Graph) :
    ∀ e ∈ vcGadgetEdges G, e.1 < e.2 ∧ e.2 < G.distinctVertices.length + 3 := by
  intro e he
  simp only [vcGadgetEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with (⟨i, hi, j, ⟨hj, hlt, _⟩, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl) <;>
    exact ⟨by omega, by omega⟩

private theorem vcGadgetEdges_star (G : Graph) :
    let n := G.distinctVertices.length + 3
    (∀ i < n - 3, (i, n - 3) ∈ vcGadgetEdges G) ∧
      (n - 3, n - 2) ∈ vcGadgetEdges G ∧ (n - 3, n - 1) ∈ vcGadgetEdges G := by
  dsimp only
  have h1 : G.distinctVertices.length + 3 - 3 = G.distinctVertices.length := by omega
  have h2 : G.distinctVertices.length + 3 - 2 = G.distinctVertices.length + 1 := by omega
  have h3 : G.distinctVertices.length + 3 - 1 = G.distinctVertices.length + 2 := by omega
  rw [h1, h2, h3]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · simp only [vcGadgetEdges, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  · simp only [vcGadgetEdges, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl trivial)
  · simp only [vcGadgetEdges, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr (Or.inl trivial))

/-- Exact equivalence between `VertexCover` and `DSAMinimization` under `vcToDSAMin`. -/
public theorem vcToDSAMin_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vcToDSAMin x ∈ DSAMinimization := by
  classical
  set n₀ := x.graph.distinctVertices.length
  by_cases hkle : x.k ≤ n₀
  · have hmin : min n₀ x.k = x.k := min_eq_right hkle
    have hred : vcToDSAMin x = gadgetDFAInstance (n₀ + 3) (vcGadgetEdges x.graph) (x.k + 1) := by
      simp [vcToDSAMin, n₀, hmin]
    rw [hred, gadgetDFAInstance_mem_iff (by omega) (vcGadgetEdges_wf x.graph)
      (vcGadgetEdges_star x.graph)]
    rw [mem_VertexCover_iff_exists_card_le]
    have hcard_eq : x.graph.vertices.toFinset.card = n₀ := x.graph.length_distinctVertices.symm
    rw [hcard_eq]
    simp only [hkle, true_and]
    constructor
    · rintro ⟨S, hSV, hScov, hScard⟩
      let C₀ : Finset (Fin n₀) := Finset.univ.filter fun i => (x.graph.vertexEquiv i : ℕ) ∈ S
      let emb : Fin n₀ ↪ Fin (n₀ + 3) := Fin.castLEEmb (by omega)
      let apex : Fin (n₀ + 3) := ⟨n₀, by omega⟩
      let C : Finset (Fin (n₀ + 3)) := C₀.map emb ∪ {apex}
      refine ⟨C, ?_, ?_⟩
      · intro e he
        simp only [vcGadgetEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with (⟨i, hi, j, ⟨hj, _, hadj⟩, rfl⟩ | ⟨i, _, rfl⟩) | (rfl | rfl)
        · let iF : Fin n₀ := ⟨i, hi⟩
          let jF : Fin n₀ := ⟨j, hj⟩
          have hadj' : x.graph.toSimpleGraph.Adj (x.graph.vertexEquiv iF : ℕ)
              (x.graph.vertexEquiv jF : ℕ) := by
            rw [x.graph.vertexEquiv_apply, x.graph.vertexEquiv_apply, ← Graph.adjBool_eq_true_iff]
            exact hadj
          rcases hScov _ (x.graph.vertexEquiv iF).2 _ (x.graph.vertexEquiv jF).2 hadj' with h1 | h2
          · left; refine ⟨emb iF, Finset.mem_union_left _ (Finset.mem_map.2 ⟨iF, ?_, rfl⟩), rfl⟩
            simp [C₀, h1]
          · right; refine ⟨emb jF, Finset.mem_union_left _ (Finset.mem_map.2 ⟨jF, ?_, rfl⟩), rfl⟩
            simp [C₀, h2]
        · right; exact ⟨apex, Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩
        · left; exact ⟨apex, Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩
        · left; exact ⟨apex, Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩
      · have hC₀_le : C₀.card ≤ S.card := by
          have hinj : Function.Injective (fun i : Fin n₀ => (x.graph.vertexEquiv i : ℕ)) :=
            Subtype.val_injective.comp x.graph.vertexEquiv.injective
          exact Finset.card_le_card_of_injOn (fun i => (x.graph.vertexEquiv i : ℕ))
            (fun i hi => (Finset.mem_filter.1 hi).2) hinj.injOn
        calc C.card ≤ (C₀.map emb).card + ({apex} : Finset _).card := Finset.card_union_le _ _
          _ = C₀.card + 1 := by rw [Finset.card_map, Finset.card_singleton]
          _ ≤ x.k + 1 := by omega
    · rintro ⟨C, hCcov, hCcard⟩
      let C₀ : Finset (Fin n₀) := Finset.univ.filter fun i => (⟨i.val, by omega⟩ : Fin (n₀ + 3)) ∈ C
      let S : Finset ℕ := C₀.image fun i => (x.graph.vertexEquiv i : ℕ)
      refine ⟨S, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
        exact (x.graph.vertexEquiv i).2
      · intro u hu v hv hadj
        let iF : Fin n₀ := x.graph.vertexEquiv.symm ⟨u, hu⟩
        let jF : Fin n₀ := x.graph.vertexEquiv.symm ⟨v, hv⟩
        have hui : (x.graph.vertexEquiv iF : ℕ) = u := by simp [iF]
        have hvj : (x.graph.vertexEquiv jF : ℕ) = v := by simp [jF]
        have hij : iF ≠ jF := fun h => hadj.ne (by rw [← hui, ← hvj, h])
        have horig_mem : ∀ a b : Fin n₀, a.val < b.val →
            x.graph.toSimpleGraph.Adj (x.graph.vertexEquiv a : ℕ) (x.graph.vertexEquiv b : ℕ) →
            (a.val, b.val) ∈ vcGadgetEdges x.graph := by
          intro a b hab hadj_ab
          simp only [vcGadgetEdges, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
            List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
          left; left
          refine ⟨a.val, a.isLt, b.val, ⟨b.isLt, hab, ?_⟩, rfl⟩
          rw [← x.graph.vertexEquiv_apply a, ← x.graph.vertexEquiv_apply b,
            Graph.adjBool_eq_true_iff]
          exact hadj_ab
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
        · have he := horig_mem iF jF hlt (by rwa [hui, hvj])
          rcases hCcov _ he with ⟨w, hwC, hw⟩ | ⟨w, hwC, hw⟩
          · left; refine Finset.mem_image.2 ⟨iF, ?_, hui⟩
            simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [show (⟨iF.val, by omega⟩ : Fin (n₀ + 3)) = w from Fin.ext hw.symm]
          · right; refine Finset.mem_image.2 ⟨jF, ?_, hvj⟩
            simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [show (⟨jF.val, by omega⟩ : Fin (n₀ + 3)) = w from Fin.ext hw.symm]
        · have he := horig_mem jF iF hgt (by rw [hui, hvj]; exact hadj.symm)
          rcases hCcov _ he with ⟨w, hwC, hw⟩ | ⟨w, hwC, hw⟩
          · right; refine Finset.mem_image.2 ⟨jF, ?_, hvj⟩
            simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [show (⟨jF.val, by omega⟩ : Fin (n₀ + 3)) = w from Fin.ext hw.symm]
          · left; refine Finset.mem_image.2 ⟨iF, ?_, hui⟩
            simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [show (⟨iF.val, by omega⟩ : Fin (n₀ + 3)) = w from Fin.ext hw.symm]
      · let emb : Fin n₀ ↪ Fin (n₀ + 3) := Fin.castLEEmb (by omega)
        have hS_le : S.card ≤ C₀.card := Finset.card_image_le
        have hex_outside : ∃ w ∈ C, n₀ ≤ w.val := by
          have hstar := vcGadgetEdges_star x.graph
          have he1 : (n₀, n₀ + 1) ∈ vcGadgetEdges x.graph := by
            have h := hstar.2.1
            have h1 : x.graph.distinctVertices.length + 3 - 3 = n₀ := by omega
            have h2 : x.graph.distinctVertices.length + 3 - 2 = n₀ + 1 := by omega
            rwa [h1, h2] at h
          rcases hCcov _ he1 with ⟨w, hwC, hw⟩ | ⟨w, hwC, hw⟩
          · exact ⟨w, hwC, by omega⟩
          · exact ⟨w, hwC, by omega⟩
        obtain ⟨w, hwC, hw_ge⟩ := hex_outside
        have hsub : C₀.map emb ⊆ C.erase w := by
          intro y hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
          refine Finset.mem_erase.2 ⟨fun heq => by
              have := congrArg Fin.val heq
              simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at this
              omega,
            (Finset.mem_filter.1 hi).2⟩
        have hcard_er := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_erase_of_mem hwC] at hcard_er
        omega
  · -- `x.k > n₀`: both sides are false!
    have hneq : min n₀ x.k ≠ x.k := by omega
    have hred : vcToDSAMin x = noDSAMinInstance := by simp [vcToDSAMin, n₀, hneq]
    rw [hred]
    constructor
    · intro hx
      rw [mem_VertexCover_iff_exists_card_le, x.graph.length_distinctVertices.symm] at hx
      exact absurd hx.1 hkle
    · intro h; exact absurd h noDSAMinInstance_not_mem

/-- `VertexCover` polynomial-time reduces to `DSAMinimization`. -/
public theorem polyTimeReducible_VertexCover_DSAMinimization :
    PolyTimeReducible encVertexCoverInstance encDSAMinInstance VertexCover DSAMinimization :=
  ⟨vcToDSAMin, computableInPolyTime_vcToDSAMin, vcToDSAMin_mem_iff⟩

/-- **Theorem `thm:np-complete` (Lower Bound)**: `DSAMinimization` is NP-hard. -/
public theorem DSAMinimization_npHard :
    NPHard encDSAMinInstance DSAMinimization :=
  VertexCover_npComplete.2.trans polyTimeReducible_VertexCover_DSAMinimization

/-- **Theorem `thm:np-complete`**: Given a complete DFA `M` and integer `k`, deciding whether
there exists a language-equivalent DSA of total size `≤ k` is NP-complete. -/
public theorem DSAMinimization_npComplete :
    NPComplete encDSAMinInstance DSAMinimization :=
  ⟨DSAMinimization_mem_NP, DSAMinimization_npHard⟩

/-! ### Non-Degenerate YES / NO Instances of `DSAMinimization` -/

/-- Non-degenerate 2-state, 2-letter complete DFA recognizing `Σ* · 1` (words ending in `1`)
with threshold `k`. -/
public def sigStarADSAMinInstance (k : ℕ) : DSAMinInstance :=
  ⟨2, 0, [false, true], [[0, 1], [0, 1]], k⟩

/-- Sharp non-vacuity witness for `DSAMinimization`: the 2-state complete DFA for `Σ* · 1` has
an equivalent DSA of total size `6`, and no equivalent DSA of total size `≤ 5`. -/
public theorem DSAMinimization_yes_no_witness :
    sigStarADSAMinInstance 6 ∈ DSAMinimization ∧
    sigStarADSAMinInstance 5 ∉ DSAMinimization := by
  let inst : ℕ → DSAMinInstance := fun k => ⟨2, 0, [false, true], [[0, 1], [0, 1]], k⟩
  have hdef : ∀ k, sigStarADSAMinInstance k = inst k := fun _ => rfl
  rw [hdef 6, hdef 5]
  have hnumS : ∀ k, (inst k).numStates = 2 := fun k => by
    rw [DSAMinInstance.numStates_eq]; rfl
  have hacc_lang : ∀ k (w : List (Fin 2)),
      w ∈ (inst k).toDFA.accepts ↔
        ∃ pre : List (Fin 2), w = pre ++ [1] := by
    intro k w
    have hstep : ∀ (q : Fin (inst k).numStates) (a : Fin 2),
        ((inst k).toDFA.step q a).val = a.val := by
      intro q a
      rw [DSAMinInstance.toDFA_step]
      dsimp only
      rw [DSAMinInstance.stepClamped_eq]
      simp only [hnumS k]
      have hq : q.val < 2 := by rw [← hnumS k]; exact q.isLt
      fin_cases a <;>
        (rcases (by omega : q.val = 0 ∨ q.val = 1) with hq | hq <;>
          simp [inst, hq])
    cases w using List.reverseRecOn with
    | nil =>
      rw [DFA.mem_accepts, DFA.eval_nil, DSAMinInstance.mem_toDFA_accept,
        DSAMinInstance.toDFA_start]
      dsimp only
      rw [DSAMinInstance.startClamped_eq, hnumS k]
      simp [inst]
    | append_singleton pre a =>
      rw [DFA.mem_accepts, DFA.eval_append_singleton, DSAMinInstance.mem_toDFA_accept, hstep]
      constructor
      · intro h
        fin_cases a
        · simp [inst] at h
        · exact ⟨pre, rfl⟩
      · rintro ⟨pre', hEq⟩
        have ha : a = 1 := (List.append_inj_right' hEq rfl |> fun h => by injection h)
        subst ha; simp [inst]
  constructor
  · -- YES witness (`k = 6`): 2-state, 2-transition DSA (`0 --[1]--> 1`, `1 --[1]--> 1`).
    rw [mem_DSAMinimization_iff]
    let t01 : Transition (Fin 2) (Fin 2) := ⟨0, [1], 1⟩
    let t11 : Transition (Fin 2) (Fin 2) := ⟨1, [1], 1⟩
    let A : DSA (Fin 2) (Fin 2) :=
      { init := 0
        accept := {1}
        transitions := {t01, t11}
        nonempty_label := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> simp [t01, t11]
        deterministic := by
          intro t₁ ht₁ t₂ ht₂ _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
          rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> rfl }
    have hout : ∀ q : Fin 2, A.out q = {[1]} := by
      intro q; ext l; rw [DSA.mem_out, Set.mem_singleton_iff]
      fin_cases q <;> simp [A, t01, t11]
    have hmv_one : ∀ (q : Fin 2) (p : List (Fin 2)), (∀ x ∈ p, x = 0) →
        A.IsMove ⟨q, [1], 1⟩ (p ++ [1]) := by
      intro q p hp0
      have hmem : (⟨q, [1], 1⟩ : Transition (Fin 2) (Fin 2)) ∈ A.transitions := by
        fin_cases q <;> simp [A, t01, t11]
      refine ⟨hmem, ⟨by rw [hout]; rfl, ⟨p, rfl⟩, fun l hl _ => by
          rw [hout] at hl; simp only [Set.mem_singleton_iff] at hl; rw [hl]⟩,
        fun u hu hne l hl hlu => ?_⟩
      rw [hout] at hl; simp only [Set.mem_singleton_iff] at hl; subst hl
      have hulen : u.length ≤ p.length := by
        have := hu.length_le; simp at this
        by_contra hgt; push Not at hgt
        exact hne (eq_of_isPrefix_of_length_eq hu (List.prefix_refl _) (by simp; omega))
      have hup := isPrefix_of_isPrefix_of_length_le hu (List.prefix_append p [1]) hulen
      have h1mem : (1 : Fin 2) ∈ p := hup.subset (hlu.subset (by simp))
      have := hp0 1 h1mem; cases this
    have hsplit_aux : ∀ (u : List (Fin 2)), (1 : Fin 2) ∈ u →
        ∃ p₁ p₂ : List (Fin 2), u = (p₁ ++ [1]) ++ p₂ ∧ ∀ x ∈ p₁, x = 0 := by
      intro u hu
      induction u with
      | nil => simp at hu
      | cons d ds ihu =>
        fin_cases d
        · have h1ds : (1 : Fin 2) ∈ ds :=
            (List.mem_cons.1 hu).resolve_left (by decide)
          obtain ⟨p₁, p₂, heq, hp0⟩ := ihu h1ds
          exact ⟨0 :: p₁, p₂, by simpa using congrArg (List.cons 0) heq, fun x hx =>
            (List.mem_cons.1 hx).elim id (hp0 x)⟩
        · exact ⟨[], ds, rfl, by simp⟩
    have hrun : ∀ (q : Fin 2) (w : List (Fin 2)),
        w ∈ A.AcceptsFrom q ↔ (w = [] ∧ q = 1) ∨ ∃ pre : List (Fin 2), w = pre ++ [1] := by
      intro q w
      induction hlen : w.length using Nat.strong_induction_on generalizing q w with
      | ind n ih =>
        by_cases hhas1 : (1 : Fin 2) ∈ w
        · obtain ⟨p₁, p₂, hw_eq, hp0⟩ := hsplit_aux w hhas1
          rw [hw_eq, DSA.mem_acceptsFrom_of_isMove (t := ⟨q, [1], 1⟩) rfl (hmv_one q p₁ hp0)]
          have hlt : p₂.length < n := by
            have := congrArg List.length hw_eq; simp at this hlen; omega
          rw [ih p₂.length hlt 1 p₂ rfl]
          cases p₂ with
          | nil =>
            simp only [and_self, true_or, List.append_nil, true_iff]
            exact Or.inr ⟨p₁, rfl⟩
          | cons c cs =>
            simp only [List.cons_ne_nil, false_and, false_or]
            constructor
            · rintro ⟨pre, hEq⟩
              exact Or.inr ⟨p₁ ++ 1 :: pre, by rw [hEq]; simp [List.append_assoc]⟩
            · rintro (⟨hnil, _⟩ | ⟨pre, hEq⟩)
              · simp at hnil
              · have hlast := congrArg (fun l => l.getLast?) hEq
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs),
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 1 [])] at hlast
                simp only [List.getLast?_singleton] at hlast
                have hlast_eq : (c :: cs).getLast (List.cons_ne_nil c cs) = 1 := by
                  rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil c cs)] at hlast
                  exact Option.some.inj hlast
                exact ⟨(c :: cs).dropLast, by
                  rw [← hlast_eq, List.dropLast_append_getLast (List.cons_ne_nil c cs)]⟩
        · have hstop : A.HasNoMovePrefix q w := by
            rw [DSA.hasNoMovePrefix_iff]
            intro p hp l hl hlp
            rw [hout] at hl; simp only [Set.mem_singleton_iff] at hl; subst hl
            exact hhas1 (hp.subset (hlp.subset (by simp)))
          rw [DSA.mem_acceptsFrom_of_hasNoMovePrefix hstop]
          constructor
          · rintro ⟨rfl, hacc⟩; exact Or.inl ⟨rfl, hacc⟩
          · rintro (⟨rfl, rfl⟩ | ⟨pre, rfl⟩)
            · exact ⟨rfl, rfl⟩
            · exact absurd (by simp) hhas1
    refine ⟨Fin 2, inferInstance, A, ?_, ?_⟩
    · ext w
      rw [DSA.language_eq_acceptsFrom_init, hacc_lang 6 w]
      change w ∈ A.AcceptsFrom 0 ↔ _
      rw [hrun 0 w]
      simp
    · rw [DSA.totalSize_eq, Fintype.card_fin]
      have hne : t01 ≠ t11 := fun h => by
        have := congrArg Transition.src h; simp [t01, t11] at this
      have hcard : A.transitions.card = 2 := by
        change ({t01, t11} : Finset _).card = 2
        rw [Finset.card_pair hne]
      have hsum : ∑ t ∈ A.transitions, t.label.length = 2 := by
        change ∑ t ∈ ({t01, t11} : Finset _), t.label.length = 2
        rw [Finset.sum_pair hne]; rfl
      rw [hcard, hsum]
  · -- NO witness (`k = 5`): any equivalent DSA has ≥ 2 states and ≥ 1 transition from each of two
    -- distinct states (`A.init ∉ accept` and an accepting state reached on `[1]`),
    -- so totalSize ≥ 6.
    rw [mem_DSAMinimization_iff]
    rintro ⟨Q, _, A, hlang, hsz⟩
    have hex_tr_of_nonempty : ∀ {q q' : Q} {w : List (Fin 2)}, w ≠ [] → A.RunFrom q w q' [] →
        ∃ t ∈ A.transitions, t.src = q := by
      intro q q' w hw hr
      cases hr with
      | stop _ => exact absurd rfl hw
      | step hsrc _ hmv _ => exact ⟨_, hmv.mem_transitions, hsrc⟩
    have hcomb_aux : ∀ {q₀ q₁' : Q} {u r : List (Fin 2)}, A.RunFrom q₀ u q₁' r → r = [] →
        ∀ {v q₂' rem₂'}, A.RunFrom q₁' v q₂' rem₂' →
          A.RunFrom q₀ (u ++ v) q₂' rem₂' := by
      intro q₀ q₁' u r hr
      induction hr with
      | stop _ =>
        rintro rfl v q₂' rem₂' h2; simpa using h2
      | step hsrc hdst hmv _ ih =>
        intro hrem v q₂' rem₂' h2
        rw [List.append_assoc]
        exact DSA.RunFrom.step hsrc hdst hmv (ih hrem h2)
    have hnil_not : ([] : List (Fin 2)) ∉ A.language := by
      rw [hlang, hacc_lang 5]; rintro ⟨pre, h⟩; cases pre <;> cases h
    have hone_mem : ([1] : List (Fin 2)) ∈ A.language := by
      rw [hlang, hacc_lang 5]; exact ⟨[], rfl⟩
    have hinit_not_acc : A.init ∉ A.accept := fun h =>
      hnil_not (by rw [DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_nil]; exact h)
    rw [DSA.language_eq_acceptsFrom_init, DSA.mem_acceptsFrom_iff] at hone_mem
    obtain ⟨q₁, hq₁_acc, hrun₁⟩ := hone_mem
    have hq₁_ne : q₁ ≠ A.init := fun h => hinit_not_acc (h ▸ hq₁_acc)
    have hex_tr_init : ∃ t ∈ A.transitions, t.src = A.init :=
      hex_tr_of_nonempty (List.cons_ne_nil _ _) hrun₁
    have htwo_mem : ([1, 1] : List (Fin 2)) ∈ A.language := by
      rw [hlang, hacc_lang 5]; exact ⟨[1], rfl⟩
    have hq₁_one : ([1] : List (Fin 2)) ∈ A.AcceptsFrom q₁ := by
      rw [DSA.mem_acceptsFrom_iff]
      obtain ⟨qEnd, hqEnd, hrun2⟩ :=
        DSA.mem_acceptsFrom_iff.1 (by rwa [← DSA.language_eq_acceptsFrom_init])
      obtain ⟨⟨q₂, rem₂⟩, h2, _⟩ := A.existsUnique_runFrom q₁ [1]
      have hcomb : A.RunFrom A.init ([1] ++ [1]) q₂ rem₂ := hcomb_aux hrun₁ rfl h2
      obtain ⟨rfl, rfl⟩ := hrun2.unique hcomb
      exact ⟨qEnd, hqEnd, h2⟩
    have hex_tr_q₁ : ∃ t ∈ A.transitions, t.src = q₁ := by
      obtain ⟨_, _, hrun_q₁⟩ := DSA.mem_acceptsFrom_iff.1 hq₁_one
      exact hex_tr_of_nonempty (List.cons_ne_nil _ _) hrun_q₁
    obtain ⟨t₀, ht₀, ht₀_src⟩ := hex_tr_init
    obtain ⟨t₁, ht₁, ht₁_src⟩ := hex_tr_q₁
    have ht_ne : t₀ ≠ t₁ := fun h => hq₁_ne (ht₁_src.symm.trans (h ▸ ht₀_src))
    have hcard_Q : 2 ≤ Fintype.card Q := by
      classical
      have hsub : ({A.init, q₁} : Finset Q) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hq₁_ne.symm, Finset.card_univ] at this
      exact this
    have hcard_tr : 2 ≤ A.transitions.card := by
      classical
      have hsub : ({t₀, t₁} : Finset (Transition (Fin 2) Q)) ⊆ A.transitions := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ht₀
        · exact ht₁
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair ht_ne] at this
    have hsum_tr : A.transitions.card ≤ ∑ t ∈ A.transitions, t.label.length := by
      calc A.transitions.card = ∑ _ ∈ A.transitions, 1 := by simp
        _ ≤ ∑ t ∈ A.transitions, t.label.length :=
          Finset.sum_le_sum fun t ht => List.length_pos_iff.2 (A.nonempty_label t ht)
    have htotal_ge : 6 ≤ Fintype.card Q + A.transitions.card +
        ∑ t ∈ A.transitions, t.label.length :=
      Nat.le_trans (by decide : 6 ≤ 2 + 2 + 2)
        (Nat.add_le_add (Nat.add_le_add hcard_Q hcard_tr) (Nat.le_trans hcard_tr hsum_tr))
    rw [DSA.totalSize_eq] at hsz
    exact absurd (Nat.le_trans htotal_ge hsz) (by decide)

end Papers.arxiv_2505_09353
