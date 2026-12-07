module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.FactorCore
public import Papers.arxiv_2511_23093.IntervalEqv
public import Papers.arxiv_2511_23093.SubgraphNPC
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Fixed-Parameter Tractability of `H₀`-Factor Homomorphisms (Theorem 4) and Witnesses

Formalizes Section 5 Theorem 4 (`thm:H0FPT`, `main.tex:430-432`) of Čertík, Feldmann, Nešetřil,
and Rzążewski, *On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`),
the compiling source-note counterexamples `thm_H0FPT_requires_factor_source` and
`thm_H0FPT_no_universal_factor_core`, and non-degenerate joint-hypothesis witnesses for the
headline problems.

## Main results

* `factorHom_decidableInExpTime_one`, `factorHom_mem_FPT`: **Theorem 4 (`thm:H0FPT`)**.
* `thm_H0FPT_requires_factor_source`, `thm_H0FPT_no_universal_factor_core`: compiling
  counterexamples showing `G` must be an `H₀`-factor for the unique minimal `H₀`-factor reduction.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time certificates and Theorem 4 (`thm:H0FPT`) -/

@[fun_prop]
private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : OrderedGraph × List Bool => reachStep p.1 p.2)
      (encPair encOrderedGraph encBits) encBits := by
  simp only [reachStep_eq_mkRel]
  refine computableInPolyTime_mkRel (encOrderedGraph_numVertices_polyTime (fst _ _)) ?_
  have h1 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ => decide (q.1.2 = q.2))
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool :=
    (unary_beq ((snd _ _).comp (fst _ _)) (snd _ _)).of_enc_eq fun _ => by simp [beq_eq_decide]
  refine bool_or' (bool_or' (bool_or' h1
    (computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
    (OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop))) ?_
  refine anyWithInput (by fun_prop) (bool_and'
    (computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))

@[fun_prop]
private theorem computableInPolyTime_reachEqv :
    ComputableInPolyTime reachEqv encOrderedGraph encBits := by
  have hfn : reachEqv = fun G =>
      (reachStep G)^[G.numVertices * G.numVertices] (initEqv G.numVertices) :=
    funext reachEqv_eq_iterate
  rw [hfn]
  have hbound : PolyBounded (fun G : OrderedGraph => (encOrderedGraph G).length)
      (fun G : OrderedGraph => G.numVertices * G.numVertices) :=
    (PolyBounded.self.mono OrderedGraph.numVertices_le_enc).mul
      (PolyBounded.self.mono OrderedGraph.numVertices_le_enc)
  exact iterateWith id'
    (unary_mul' (encOrderedGraph_numVertices_polyTime id')
      (encOrderedGraph_numVertices_polyTime id'))
    (computableInPolyTime_initEqv.comp (encOrderedGraph_numVertices_polyTime id'))
    computableInPolyTime_reachStep hbound (fun G k _ => by
      simp [length_iterate_reachStep])

private theorem unary_eq' {γ : Type} {enc : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool :=
  (unary_beq hf hg).of_enc_eq fun _ => by simp [beq_eq_decide]

private theorem computableInPolyTime_compGet {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → OrderedGraph} {reach : γ → List Bool} {u k : γ → ℕ}
    (hG : ComputableInPolyTime G enc encOrderedGraph)
    (hr : ComputableInPolyTime reach enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x =>
      ((List.range (G x).numVertices).filter fun v =>
        eqvGet (G x).numVertices (reach x) (u x) v).getD (k x) (G x).numVertices)
      enc encUnary := by
  have hfilt : ComputableInPolyTime (fun x =>
      (List.range (G x).numVertices).filter fun v => eqvGet (G x).numVertices (reach x) (u x) v)
      enc (encList encUnary) :=
    filterWithInput (range.comp (encOrderedGraph_numVertices_polyTime hG))
      (computableInPolyTime_eqvGet_comp
        (encOrderedGraph_numVertices_polyTime (hG.comp (fst _ _)))
        (hr.comp (fst _ _)) (hu.comp (fst _ _)) (snd _ _))
  exact (optionGetDWithInput (getElem? hfilt hk)
    (encOrderedGraph_numVertices_polyTime hG)).of_enc_eq fun x => by
      simp [List.getD_eq_getElem?_getD]

@[fun_prop]
private theorem computableInPolyTime_isFactorBool (H₀ : OrderedGraph) :
    ComputableInPolyTime (isFactorBool H₀) encOrderedGraph encBool := by
  have hfn : isFactorBool H₀ = fun G =>
      (List.range G.numVertices).all fun u =>
        let comp :=
          (List.range G.numVertices).filter fun v => eqvGet G.numVertices (reachEqv G) u v
        decide (comp.length = H₀.numVertices) &&
          (List.range H₀.numVertices).all fun a =>
            (List.range H₀.numVertices).all fun b =>
              H₀.adjBool a b == G.adjBool (comp.getD a 0) (comp.getD b 0) :=
    funext (isFactorBool_eq_all H₀)
  rw [hfn]
  have hpair : ComputableInPolyTime (fun G : OrderedGraph => (G, reachEqv G))
      encOrderedGraph (encPair encOrderedGraph encBits) :=
    id'.prod computableInPolyTime_reachEqv
  have hcheck : ComputableInPolyTime
      (fun p : OrderedGraph × List Bool =>
        (List.range p.1.numVertices).all fun u =>
          let comp := (List.range p.1.numVertices).filter fun v => eqvGet p.1.numVertices p.2 u v
          decide (comp.length = H₀.numVertices) &&
            (List.range H₀.numVertices).all fun a =>
              (List.range H₀.numVertices).all fun b =>
                H₀.adjBool a b == p.1.adjBool (comp.getD a 0) (comp.getD b 0))
      (encPair encOrderedGraph encBits) encBool := by
    refine allWithInput (by fun_prop) ?_
    have hcomp : ComputableInPolyTime
        (fun q : (OrderedGraph × List Bool) × ℕ =>
          (List.range q.1.1.numVertices).filter fun v => eqvGet q.1.1.numVertices q.1.2 q.2 v)
        (encPair (encPair encOrderedGraph encBits) encUnary) (encList encUnary) :=
      filterWithInput (by fun_prop)
        (computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    have hqpair : ComputableInPolyTime
        (fun q : (OrderedGraph × List Bool) × ℕ =>
          (q.1.1, (List.range q.1.1.numVertices).filter fun v =>
            eqvGet q.1.1.numVertices q.1.2 q.2 v))
        (encPair (encPair encOrderedGraph encBits) encUnary)
        (encPair encOrderedGraph (encList encUnary)) :=
      ((fst _ _).comp (fst _ _)).prod hcomp
    have hbody : ComputableInPolyTime
        (fun s : OrderedGraph × List ℕ =>
          decide (s.2.length = H₀.numVertices) &&
            (List.range H₀.numVertices).all fun a =>
              (List.range H₀.numVertices).all fun b =>
                H₀.adjBool a b == s.1.adjBool (s.2.getD a 0) (s.2.getD b 0))
        (encPair encOrderedGraph (encList encUnary)) encBool := by
      have hlen : ComputableInPolyTime
          (fun s : OrderedGraph × List ℕ => decide (s.2.length = H₀.numVertices))
          (encPair encOrderedGraph (encList encUnary)) encBool :=
        unary_eq' ((length_list encUnary).comp (snd _ _)) (const H₀.numVertices)
      have hr1 : ComputableInPolyTime
          (fun _ : OrderedGraph × List ℕ => List.range H₀.numVertices)
          (encPair encOrderedGraph (encList encUnary)) (encList encUnary) :=
        const (List.range H₀.numVertices)
      have hr2 : ComputableInPolyTime
          (fun _ : (OrderedGraph × List ℕ) × ℕ => List.range H₀.numVertices)
          (encPair (encPair encOrderedGraph (encList encUnary)) encUnary) (encList encUnary) :=
        const (List.range H₀.numVertices)
      have hc0 : ComputableInPolyTime
          (fun _ : ((OrderedGraph × List ℕ) × ℕ) × ℕ => (0 : ℕ))
          (encPair (encPair (encPair encOrderedGraph (encList encUnary)) encUnary) encUnary)
          encUnary := const 0
      have hinner : ComputableInPolyTime
          (fun r : ((OrderedGraph × List ℕ) × ℕ) × ℕ =>
            H₀.adjBool r.1.2 r.2 == r.1.1.1.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
          (encPair (encPair (encPair encOrderedGraph (encList encUnary)) encUnary) encUnary)
          encBool :=
        ComputableInPolyTime.beq
          (OrderedGraph.computableInPolyTime_adjBool_unary
            (const H₀) ((snd _ _).comp (fst _ _)) (snd _ _))
          (OrderedGraph.computableInPolyTime_adjBool_unary
            ((fst _ _).comp ((fst _ _).comp (fst _ _)))
            ((optionGetDWithInput
              (getElem? ((snd _ _).comp ((fst _ _).comp (fst _ _)))
                ((snd _ _).comp (fst _ _))) hc0).of_enc_eq fun _ => by
              simp [List.getD_eq_getElem?_getD])
            ((optionGetDWithInput
              (getElem? ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _))
              hc0).of_enc_eq fun _ => by simp [List.getD_eq_getElem?_getD]))
      have hall2 : ComputableInPolyTime
          (fun q : (OrderedGraph × List ℕ) × ℕ =>
            (List.range H₀.numVertices).all fun b =>
              H₀.adjBool q.2 b == q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD b 0))
          (encPair (encPair encOrderedGraph (encList encUnary)) encUnary) encBool :=
        allWithInput hr2 hinner
      have hall : ComputableInPolyTime
          (fun s : OrderedGraph × List ℕ =>
            (List.range H₀.numVertices).all fun a =>
              (List.range H₀.numVertices).all fun b =>
                H₀.adjBool a b == s.1.adjBool (s.2.getD a 0) (s.2.getD b 0))
          (encPair encOrderedGraph (encList encUnary)) encBool :=
        allWithInput hr1 hall2
      exact bool_and' hlen hall
    exact (hbody.comp hqpair).of_enc_eq fun _ => rfl
  exact (hcheck.comp hpair).of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_isFactorCollapsibleBlockBool (H₀ : OrderedGraph) :
    ComputableInPolyTime
      (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ =>
        isFactorCollapsibleBlockBool H₀ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool := by
  simp only [isFactorCollapsibleBlockBool_eq_and]
  let E0 := encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary
  let E1 := encPair E0 encUnary
  let E2 := encPair E1 encUnary
  let E3 := encPair E2 encUnary
  let E4 := encPair E3 encUnary
  let E5 := encPair E4 encUnary
  -- Outer 4 guards on `E0`:
  have p0G : ComputableInPolyTime (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ => p.1.1.1)
      E0 encOrderedGraph := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have p0R : ComputableInPolyTime (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ => p.1.1.2)
      E0 encBits := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have p0i : ComputableInPolyTime (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ => p.1.2)
      E0 encUnary := (snd _ _).comp (fst _ _)
  have p0j : ComputableInPolyTime (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ => p.2)
      E0 encUnary := snd _ _
  have p0n := encOrderedGraph_numVertices_polyTime p0G
  have hg1 := unary_le' p0i p0j
  have hg2 := unary_lt' p0j p0n
  have hg3 := unary_eq' (computableInPolyTime_compGet p0G p0R p0i (const 0)) p0i
  have hg4 := unary_eq' (computableInPolyTime_compGet p0G p0R p0j (const 0)) p0j
  -- Inner `w`-loop on `E5`:
  have p5G : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.1) E5 encOrderedGraph :=
    p0G.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
  have p5R : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.2) E5 encBits :=
    p0R.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
  have p5i : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.2) E5 encUnary :=
    p0i.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
  have p5j : ComputableInPolyTime (fun p => p.1.1.1.1.1.2) E5 encUnary :=
    p0j.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
  have p5k : ComputableInPolyTime (fun p => p.1.1.1.1.2) E5 encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p5y : ComputableInPolyTime (fun p => p.1.2) E5 encUnary := (snd _ _).comp (fst _ _)
  have p5w : ComputableInPolyTime (fun p => p.2) E5 encUnary := snd _ _
  have hw_body : ComputableInPolyTime
      (fun p : ((((((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        decide (((List.range p.1.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.1.2 p.2 v).getD 0
            p.1.1.1.1.1.1.1.1.numVertices = p.2) &&
        decide (p.1.1.1.1.1.1.2 ≤ p.2) && decide (p.2 ≤ p.1.1.1.1.1.2) &&
        decide (((List.range p.1.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.1.2 p.2 v).getD
            p.1.1.1.1.2 p.1.1.1.1.1.1.1.1.numVertices = p.1.2))
      E5 encBool :=
    bool_and' (bool_and' (bool_and'
      (unary_eq' (computableInPolyTime_compGet p5G p5R p5w (const 0)) p5w)
      (unary_le' p5i p5w)) (unary_le' p5w p5j))
      (unary_eq' (computableInPolyTime_compGet p5G p5R p5w p5k) p5y)
  -- `E4` body:
  have p4G : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1) E4 encOrderedGraph :=
    p0G.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p4R : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.2) E4 encBits :=
    p0R.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p4i : ComputableInPolyTime (fun p => p.1.1.1.1.1.2) E4 encUnary :=
    p0i.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p4j : ComputableInPolyTime (fun p => p.1.1.1.1.2) E4 encUnary :=
    p0j.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p4k : ComputableInPolyTime (fun p => p.1.1.1.2) E4 encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have p4x : ComputableInPolyTime (fun p => p.1.1.2) E4 encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have p4z : ComputableInPolyTime (fun p => p.1.2) E4 encUnary := (snd _ _).comp (fst _ _)
  have p4y : ComputableInPolyTime (fun p => p.2) E4 encUnary := snd _ _
  have hany_w : ComputableInPolyTime
      (fun p : (((((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        (List.range p.1.1.1.1.1.1.1.numVertices).any fun w =>
          decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 w v).getD 0
              p.1.1.1.1.1.1.1.numVertices = w) &&
          decide (p.1.1.1.1.1.2 ≤ w) && decide (w ≤ p.1.1.1.1.2) &&
          decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 w v).getD
              p.1.1.1.2 p.1.1.1.1.1.1.1.numVertices = p.2))
      E4 encBool :=
    anyWithInput (range.comp (encOrderedGraph_numVertices_polyTime p4G)) hw_body
  have hcond_y : ComputableInPolyTime
      (fun p : (((((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.1.2 v).getD 0
            p.1.1.1.1.1.1.1.numVertices = p.1.1.2) &&
        decide (p.1.1.1.1.1.2 ≤ p.1.1.2) && decide (p.1.1.2 ≤ p.1.1.1.1.2) &&
        decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.2 v).getD 0
            p.1.1.1.1.1.1.1.numVertices = p.1.2) &&
        decide (p.1.1.1.1.1.2 ≤ p.1.2) && decide (p.1.2 ≤ p.1.1.1.1.2) &&
        decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.1.2 v).getD
            p.1.1.1.2 p.1.1.1.1.1.1.1.numVertices ≤ p.2) &&
        decide (p.2 ≤ ((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.2 v).getD
            p.1.1.1.2 p.1.1.1.1.1.1.1.numVertices))
      E4 encBool :=
    bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
      (unary_eq' (computableInPolyTime_compGet p4G p4R p4x (const 0)) p4x)
      (unary_le' p4i p4x)) (unary_le' p4x p4j))
      (unary_eq' (computableInPolyTime_compGet p4G p4R p4z (const 0)) p4z))
      (unary_le' p4i p4z)) (unary_le' p4z p4j))
      (unary_le' (computableInPolyTime_compGet p4G p4R p4x p4k) p4y))
      (unary_le' p4y (computableInPolyTime_compGet p4G p4R p4z p4k))
  have hy_body : ComputableInPolyTime
      (fun p : (((((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        !(decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.1.2 v).getD 0
            p.1.1.1.1.1.1.1.numVertices = p.1.1.2) &&
        decide (p.1.1.1.1.1.2 ≤ p.1.1.2) && decide (p.1.1.2 ≤ p.1.1.1.1.2) &&
        decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.2 v).getD 0
            p.1.1.1.1.1.1.1.numVertices = p.1.2) &&
        decide (p.1.1.1.1.1.2 ≤ p.1.2) && decide (p.1.2 ≤ p.1.1.1.1.2) &&
        decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.1.2 v).getD
            p.1.1.1.2 p.1.1.1.1.1.1.1.numVertices ≤ p.2) &&
        decide (p.2 ≤ ((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
          eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 p.1.2 v).getD
            p.1.1.1.2 p.1.1.1.1.1.1.1.numVertices)) ||
        (List.range p.1.1.1.1.1.1.1.numVertices).any fun w =>
          decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 w v).getD 0
              p.1.1.1.1.1.1.1.numVertices = w) &&
          decide (p.1.1.1.1.1.2 ≤ w) && decide (w ≤ p.1.1.1.1.2) &&
          decide (((List.range p.1.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.1.numVertices p.1.1.1.1.1.1.2 w v).getD
              p.1.1.1.2 p.1.1.1.1.1.1.1.numVertices = p.2))
      E4 encBool :=
    bool_or' (bool_not.comp hcond_y) hany_w
  have hry : ComputableInPolyTime
      (fun p : ((((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        List.range p.1.1.1.1.1.1.numVertices) E3 (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime
      (p0G.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
  have hall_y : ComputableInPolyTime
      (fun p : ((((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        (List.range p.1.1.1.1.1.1.numVertices).all fun y =>
          !(decide (((List.range p.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.numVertices p.1.1.1.1.1.2 p.1.2 v).getD 0
              p.1.1.1.1.1.1.numVertices = p.1.2) &&
          decide (p.1.1.1.1.2 ≤ p.1.2) && decide (p.1.2 ≤ p.1.1.1.2) &&
          decide (((List.range p.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.numVertices p.1.1.1.1.1.2 p.2 v).getD 0
              p.1.1.1.1.1.1.numVertices = p.2) &&
          decide (p.1.1.1.1.2 ≤ p.2) && decide (p.2 ≤ p.1.1.1.2) &&
          decide (((List.range p.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.numVertices p.1.1.1.1.1.2 p.1.2 v).getD
              p.1.1.2 p.1.1.1.1.1.1.numVertices ≤ y) &&
          decide (y ≤ ((List.range p.1.1.1.1.1.1.numVertices).filter fun v =>
            eqvGet p.1.1.1.1.1.1.numVertices p.1.1.1.1.1.2 p.2 v).getD
              p.1.1.2 p.1.1.1.1.1.1.numVertices)) ||
          (List.range p.1.1.1.1.1.1.numVertices).any fun w =>
            decide (((List.range p.1.1.1.1.1.1.numVertices).filter fun v =>
              eqvGet p.1.1.1.1.1.1.numVertices p.1.1.1.1.1.2 w v).getD 0
                p.1.1.1.1.1.1.numVertices = w) &&
            decide (p.1.1.1.1.2 ≤ w) && decide (w ≤ p.1.1.1.2) &&
            decide (((List.range p.1.1.1.1.1.1.numVertices).filter fun v =>
              eqvGet p.1.1.1.1.1.1.numVertices p.1.1.1.1.1.2 w v).getD
                p.1.1.2 p.1.1.1.1.1.1.numVertices = y))
      E3 encBool :=
    allWithInput hry hy_body
  have hrz : ComputableInPolyTime
      (fun p : (((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) =>
        List.range p.1.1.1.1.1.numVertices) E2 (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime (p0G.comp ((fst _ _).comp (fst _ _))))
  have hall_z : ComputableInPolyTime
      (fun p : (((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) =>
        (List.range p.1.1.1.1.1.numVertices).all fun z =>
          (List.range p.1.1.1.1.1.numVertices).all fun y =>
            !(decide (((List.range p.1.1.1.1.1.numVertices).filter fun v =>
              eqvGet p.1.1.1.1.1.numVertices p.1.1.1.1.2 p.2 v).getD 0
                p.1.1.1.1.1.numVertices = p.2) &&
            decide (p.1.1.1.2 ≤ p.2) && decide (p.2 ≤ p.1.1.2) &&
            decide (((List.range p.1.1.1.1.1.numVertices).filter fun v =>
              eqvGet p.1.1.1.1.1.numVertices p.1.1.1.1.2 z v).getD 0
                p.1.1.1.1.1.numVertices = z) &&
            decide (p.1.1.1.2 ≤ z) && decide (z ≤ p.1.1.2) &&
            decide (((List.range p.1.1.1.1.1.numVertices).filter fun v =>
              eqvGet p.1.1.1.1.1.numVertices p.1.1.1.1.2 p.2 v).getD
                p.1.2 p.1.1.1.1.1.numVertices ≤ y) &&
            decide (y ≤ ((List.range p.1.1.1.1.1.numVertices).filter fun v =>
              eqvGet p.1.1.1.1.1.numVertices p.1.1.1.1.2 z v).getD
                p.1.2 p.1.1.1.1.1.numVertices)) ||
            (List.range p.1.1.1.1.1.numVertices).any fun w =>
              decide (((List.range p.1.1.1.1.1.numVertices).filter fun v =>
                eqvGet p.1.1.1.1.1.numVertices p.1.1.1.1.2 w v).getD 0
                  p.1.1.1.1.1.numVertices = w) &&
              decide (p.1.1.1.2 ≤ w) && decide (w ≤ p.1.1.2) &&
              decide (((List.range p.1.1.1.1.1.numVertices).filter fun v =>
                eqvGet p.1.1.1.1.1.numVertices p.1.1.1.1.2 w v).getD
                  p.1.2 p.1.1.1.1.1.numVertices = y))
      E2 encBool :=
    allWithInput hrz hall_y
  have hrx : ComputableInPolyTime
      (fun p : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) =>
        List.range p.1.1.1.1.numVertices) E1 (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime (p0G.comp (fst _ _)))
  have hall_x : ComputableInPolyTime
      (fun p : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) =>
        (List.range p.1.1.1.1.numVertices).all fun x =>
          (List.range p.1.1.1.1.numVertices).all fun z =>
            (List.range p.1.1.1.1.numVertices).all fun y =>
              !(decide (((List.range p.1.1.1.1.numVertices).filter fun v =>
                eqvGet p.1.1.1.1.numVertices p.1.1.1.2 x v).getD 0
                  p.1.1.1.1.numVertices = x) &&
              decide (p.1.1.2 ≤ x) && decide (x ≤ p.1.2) &&
              decide (((List.range p.1.1.1.1.numVertices).filter fun v =>
                eqvGet p.1.1.1.1.numVertices p.1.1.1.2 z v).getD 0
                  p.1.1.1.1.numVertices = z) &&
              decide (p.1.1.2 ≤ z) && decide (z ≤ p.1.2) &&
              decide (((List.range p.1.1.1.1.numVertices).filter fun v =>
                eqvGet p.1.1.1.1.numVertices p.1.1.1.2 x v).getD
                  p.2 p.1.1.1.1.numVertices ≤ y) &&
              decide (y ≤ ((List.range p.1.1.1.1.numVertices).filter fun v =>
                eqvGet p.1.1.1.1.numVertices p.1.1.1.2 z v).getD
                  p.2 p.1.1.1.1.numVertices)) ||
              (List.range p.1.1.1.1.numVertices).any fun w =>
                decide (((List.range p.1.1.1.1.numVertices).filter fun v =>
                  eqvGet p.1.1.1.1.numVertices p.1.1.1.2 w v).getD 0
                    p.1.1.1.1.numVertices = w) &&
                decide (p.1.1.2 ≤ w) && decide (w ≤ p.1.2) &&
                decide (((List.range p.1.1.1.1.numVertices).filter fun v =>
                  eqvGet p.1.1.1.1.numVertices p.1.1.1.2 w v).getD
                    p.2 p.1.1.1.1.numVertices = y))
      E1 encBool :=
    allWithInput hrx hall_z
  have hr_k : ComputableInPolyTime
      (fun _ : ((OrderedGraph × List Bool) × ℕ) × ℕ => List.range H₀.numVertices)
      E0 (encList encUnary) :=
    const (List.range H₀.numVertices)
  exact bool_and' (bool_and' (bool_and' (bool_and' hg1 hg2) hg3) hg4)
    (allWithInput hr_k hall_x)

private def factorCoreGuards (G : OrderedGraph) (reach : List Bool) (u v i j : ℕ) : Bool :=
  decide (i ≤ ((List.range G.numVertices).filter fun w =>
    eqvGet G.numVertices reach u w).getD 0 G.numVertices) &&
  decide (((List.range G.numVertices).filter fun w =>
    eqvGet G.numVertices reach u w).getD 0 G.numVertices ≤ j) &&
  decide (i ≤ ((List.range G.numVertices).filter fun w =>
    eqvGet G.numVertices reach v w).getD 0 G.numVertices) &&
  decide (((List.range G.numVertices).filter fun w =>
    eqvGet G.numVertices reach v w).getD 0 G.numVertices ≤ j)

private theorem computableInPolyTime_factorCoreGuards :
    ComputableInPolyTime
      (fun p : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
        factorCoreGuards p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits)
        encUnary) encUnary) encUnary) encUnary) encBool := by
  unfold factorCoreGuards
  let B0 := encPair encOrderedGraph encBits
  let B1 := encPair B0 encUnary
  let B2 := encPair B1 encUnary
  let B3 := encPair B2 encUnary
  let B4 := encPair B3 encUnary
  have p4G : ComputableInPolyTime (fun p => p.1.1.1.1.1) B4 encOrderedGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p4R : ComputableInPolyTime (fun p => p.1.1.1.1.2) B4 encBits :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have p4u : ComputableInPolyTime (fun p => p.1.1.1.2) B4 encUnary :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have p4v : ComputableInPolyTime (fun p => p.1.1.2) B4 encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have p4i : ComputableInPolyTime (fun p => p.1.2) B4 encUnary := (snd _ _).comp (fst _ _)
  have p4j : ComputableInPolyTime (fun p => p.2) B4 encUnary := snd _ _
  have hu0 := computableInPolyTime_compGet p4G p4R p4u (const 0)
  have hv0 := computableInPolyTime_compGet p4G p4R p4v (const 0)
  exact bool_and' (bool_and' (bool_and' (unary_le' p4i hu0) (unary_le' hu0 p4j))
    (unary_le' p4i hv0)) (unary_le' hv0 p4j)

private theorem computableInPolyTime_drop_uv
    {α β γ δ ε ζ : Type} {eα : α ↪ List Bool} {eβ : β ↪ List Bool}
    {eγ : γ ↪ List Bool} {eδ : δ ↪ List Bool} {eε : ε ↪ List Bool} {eζ : ζ ↪ List Bool}
    {F : α → β → ε → ζ → Bool}
    (hF : ComputableInPolyTime (fun p : ((α × β) × ε) × ζ => F p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair eα eβ) eε) eζ) encBool) :
    ComputableInPolyTime
      (fun p : ((((α × β) × γ) × δ) × ε) × ζ => F p.1.1.1.1.1 p.1.1.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair eα eβ) eγ) eδ) eε) eζ) encBool := by
  let B0 := encPair eα eβ
  let B2 := encPair (encPair B0 eγ) eδ
  let B3 := encPair B2 eε
  let B4 := encPair B3 eζ
  have pαβ : ComputableInPolyTime
      (fun p : ((((α × β) × γ) × δ) × ε) × ζ => p.1.1.1.1) B4 B0 :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have pε : ComputableInPolyTime
      (fun p : ((((α × β) × γ) × δ) × ε) × ζ => p.1.2) B4 eε :=
    (snd _ _).comp (fst _ _)
  have pζ : ComputableInPolyTime
      (fun p : ((((α × β) × γ) × δ) × ε) × ζ => p.2) B4 eζ :=
    snd _ _
  exact hF.comp ((pαβ.prod pε).prod pζ)

private theorem computableInPolyTime_factorCoreBlockBool (H₀ : OrderedGraph) :
    ComputableInPolyTime
      (fun p : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
        isFactorCollapsibleBlockBool H₀ p.1.1.1.1.1 p.1.1.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits)
        encUnary) encUnary) encUnary) encUnary) encBool :=
  @computableInPolyTime_drop_uv OrderedGraph (List Bool) ℕ ℕ ℕ ℕ
    encOrderedGraph encBits encUnary encUnary encUnary encUnary
    (isFactorCollapsibleBlockBool H₀)
    (computableInPolyTime_isFactorCollapsibleBlockBool H₀)

private def factorCoreBlockCond (H₀ G : OrderedGraph) (reach : List Bool) (u v i j : ℕ) : Bool :=
  factorCoreGuards G reach u v i j && isFactorCollapsibleBlockBool H₀ G reach i j

private theorem computableInPolyTime_factorCoreBlockCond (H₀ : OrderedGraph) :
    ComputableInPolyTime
      (fun p : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
        factorCoreBlockCond H₀ p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits)
        encUnary) encUnary) encUnary) encUnary) encBool :=
  bool_and' computableInPolyTime_factorCoreGuards (computableInPolyTime_factorCoreBlockBool H₀)

private def factorCoreBlockAny (H₀ G : OrderedGraph) (reach : List Bool) (u v : ℕ) : Bool :=
  (List.range G.numVertices).any fun i =>
    (List.range G.numVertices).any fun j =>
      factorCoreBlockCond H₀ G reach u v i j

private theorem computableInPolyTime_factorCoreBlockAny (H₀ : OrderedGraph) :
    ComputableInPolyTime
      (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ =>
        factorCoreBlockAny H₀ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool := by
  unfold factorCoreBlockAny
  let B0 := encPair encOrderedGraph encBits
  let B1 := encPair B0 encUnary
  let B2 := encPair B1 encUnary
  let B3 := encPair B2 encUnary
  have hrj : ComputableInPolyTime
      (fun p : (((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ =>
        List.range p.1.1.1.1.numVertices) B3 (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime
      ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))))
  have hany_j : ComputableInPolyTime
      (fun p : (((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.1.numVertices).any fun j =>
          factorCoreBlockCond H₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 j)
      B3 encBool :=
    anyWithInput hrj (computableInPolyTime_factorCoreBlockCond H₀)
  have hri : ComputableInPolyTime
      (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ => List.range p.1.1.1.numVertices)
      B2 (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  exact anyWithInput hri hany_j

private def factorCorePairPred (H₀ G : OrderedGraph) (reach : List Bool) (u v : ℕ) : Bool :=
  (List.range H₀.numVertices).any fun k =>
    decide (((List.range G.numVertices).filter fun w =>
      eqvGet G.numVertices reach u w).getD k G.numVertices = u) &&
    decide (((List.range G.numVertices).filter fun w =>
      eqvGet G.numVertices reach v w).getD k G.numVertices = v) &&
    factorCoreBlockAny H₀ G reach u v

private theorem computableInPolyTime_factorCorePairPred (H₀ : OrderedGraph) :
    ComputableInPolyTime
      (fun p : ((OrderedGraph × List Bool) × ℕ) × ℕ =>
        factorCorePairPred H₀ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool := by
  let B0 := encPair encOrderedGraph encBits
  let B1 := encPair B0 encUnary
  let B2 := encPair B1 encUnary
  let B3 := encPair B2 encUnary
  have p3G : ComputableInPolyTime (fun p => p.1.1.1.1) B3 encOrderedGraph :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have p3R : ComputableInPolyTime (fun p => p.1.1.1.2) B3 encBits :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have p3u : ComputableInPolyTime (fun p => p.1.1.2) B3 encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have p3v : ComputableInPolyTime (fun p => p.1.2) B3 encUnary := (snd _ _).comp (fst _ _)
  have p3k : ComputableInPolyTime (fun p => p.2) B3 encUnary := snd _ _
  have hany_i : ComputableInPolyTime
      (fun p : (((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ =>
        factorCoreBlockAny H₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)
      B3 encBool :=
    (computableInPolyTime_factorCoreBlockAny H₀).comp (fst _ _)
  have hk_body : ComputableInPolyTime
      (fun p : (((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ =>
        decide (((List.range p.1.1.1.1.numVertices).filter fun w =>
          eqvGet p.1.1.1.1.numVertices p.1.1.1.2 p.1.1.2 w).getD p.2
            p.1.1.1.1.numVertices = p.1.1.2) &&
        decide (((List.range p.1.1.1.1.numVertices).filter fun w =>
          eqvGet p.1.1.1.1.numVertices p.1.1.1.2 p.1.2 w).getD p.2
            p.1.1.1.1.numVertices = p.1.2) &&
        factorCoreBlockAny H₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)
      B3 encBool :=
    bool_and' (bool_and'
      (unary_eq' (computableInPolyTime_compGet p3G p3R p3u p3k) p3u)
      (unary_eq' (computableInPolyTime_compGet p3G p3R p3v p3k) p3v))
      hany_i
  have hr_k : ComputableInPolyTime
      (fun _ : ((OrderedGraph × List Bool) × ℕ) × ℕ => List.range H₀.numVertices)
      B2 (encList encUnary) :=
    const (List.range H₀.numVertices)
  exact anyWithInput hr_k hk_body

@[fun_prop]
private theorem computableInPolyTime_factorCoreEqv (H₀ : OrderedGraph) :
    ComputableInPolyTime (factorCoreEqv H₀) encOrderedGraph encBits := by
  have hpair : ComputableInPolyTime (fun G : OrderedGraph => (G, reachEqv G))
      encOrderedGraph (encPair encOrderedGraph encBits) :=
    id'.prod computableInPolyTime_reachEqv
  have hmk : ComputableInPolyTime
      (fun p : OrderedGraph × List Bool =>
        mkRel p.1.numVertices (factorCorePairPred H₀ p.1 p.2))
      (encPair encOrderedGraph encBits) encBits :=
    computableInPolyTime_mkRel (encOrderedGraph_numVertices_polyTime (fst _ _))
      (computableInPolyTime_factorCorePairPred H₀)
  exact (hmk.comp hpair).of_enc_eq fun G => by
    apply congrArg encBits
    rw [factorCoreEqv_eq_mkRel]
    apply congrArg (mkRel G.numVertices)
    funext u v
    dsimp only [factorCorePairPred, factorCoreBlockAny, factorCoreBlockCond, factorCoreGuards]

/-- Candidate mask check for `FactorHom H₀`. -/
@[expose]
def checkFactorHomMask (H₀ : OrderedGraph) (p : (OrderedGraph × OrderedGraph) × ℕ) : Bool :=
  let G := p.1.1
  let H := p.1.2
  let r := p.2
  isFactorBool H₀ G && isFactorBool H₀ H &&
    let G' := quotientGraph G (factorCoreEqv H₀ G)
    let idxs := (List.range H.numVertices).filter fun j => r.testBit j
    decide (idxs.length = G'.numVertices) &&
      (List.range G'.numVertices).all fun u =>
        (List.range G'.numVertices).all fun v =>
          !G'.adjBool u v || H.adjBool (idxs.getD u 0) (idxs.getD v 0)

@[fun_prop]
private theorem computableInPolyTime_checkFactorHomMask (H₀ : OrderedGraph) :
    ComputableInPolyTime (checkFactorHomMask H₀)
      (encPair encOrderedGraphPair encNat) encBool := by
  unfold checkFactorHomMask
  have hfG : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ => isFactorBool H₀ p.1.1)
      (encPair encOrderedGraphPair encNat) encBool :=
    (computableInPolyTime_isFactorBool H₀).comp ((fst _ _).comp (fst _ _))
  have hfH : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ => isFactorBool H₀ p.1.2)
      (encPair encOrderedGraphPair encNat) encBool :=
    (computableInPolyTime_isFactorBool H₀).comp ((snd _ _).comp (fst _ _))
  have pG : ComputableInPolyTime (fun p : (OrderedGraph × OrderedGraph) × ℕ => p.1.1)
      (encPair encOrderedGraphPair encNat) encOrderedGraph := (fst _ _).comp (fst _ _)
  have hG' : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ => quotientGraph p.1.1 (factorCoreEqv H₀ p.1.1))
      (encPair encOrderedGraphPair encNat) encOrderedGraph := by
    have h := computableInPolyTime_quotientGraph.comp
      (pG.prod ((computableInPolyTime_factorCoreEqv H₀).comp pG))
    exact h
  have hidxs : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ =>
        (List.range p.1.2.numVertices).filter fun j => p.2.testBit j)
      (encPair encOrderedGraphPair encNat) (encList encUnary) :=
    filterWithInput (by fun_prop) (binary_testBit (by fun_prop) (snd _ _))
  have htriple : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ =>
        ((p.1.2, quotientGraph p.1.1 (factorCoreEqv H₀ p.1.1)),
          (List.range p.1.2.numVertices).filter fun j => p.2.testBit j))
      (encPair encOrderedGraphPair encNat)
      (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary)) :=
    (((snd _ _).comp (fst _ _)).prod hG').prod hidxs
  have hcheck : ComputableInPolyTime
      (fun s : (OrderedGraph × OrderedGraph) × List ℕ =>
        decide (s.2.length = s.1.2.numVertices) &&
          (List.range s.1.2.numVertices).all fun u =>
            (List.range s.1.2.numVertices).all fun v =>
              !s.1.2.adjBool u v || s.1.1.adjBool (s.2.getD u 0) (s.2.getD v 0))
      (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary)) encBool := by
    refine bool_and'
      (unary_eq' ((length_list encUnary).comp (snd _ _))
        (encOrderedGraph_numVertices_polyTime ((snd _ _).comp (fst _ _))))
      (allWithInput (by fun_prop) (allWithInput (by fun_prop) ?_))
    exact bool_or'
      (bool_not.comp (OrderedGraph.computableInPolyTime_adjBool_unary
        (by fun_prop) (by fun_prop) (by fun_prop)))
      (OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop))
  have hcomp : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ =>
        let G' := quotientGraph p.1.1 (factorCoreEqv H₀ p.1.1)
        let idxs := (List.range p.1.2.numVertices).filter fun j => p.2.testBit j
        decide (idxs.length = G'.numVertices) &&
          (List.range G'.numVertices).all fun u =>
            (List.range G'.numVertices).all fun v =>
              !G'.adjBool u v || p.1.2.adjBool (idxs.getD u 0) (idxs.getD v 0))
      (encPair encOrderedGraphPair encNat) encBool :=
    hcheck.comp htriple
  exact bool_and' (bool_and' hfG hfH) hcomp

/-- `FactorHom H₀` is decidable in time `2 ^ |V(H)| · poly(|(G, H)|)` for any fixed connected
ordered core `H₀`. -/
theorem factorHom_decidableInExpTime_one {H₀ : OrderedGraph}
    (hConn : H₀.toSimpleGraph.Connected) (hCore : IsOrderedCore H₀.toSimpleGraph) :
    DecidableInExpTime (FactorHom H₀) encOrderedGraphPair (fun p => p.2.numVertices) 1 := by
  have hB : DecidableInExpTime
      {q : (OrderedGraph × OrderedGraph) × ℕ | checkFactorHomMask H₀ q = true}
      (encPair encOrderedGraphPair encNat) (fun _ => 0) 0 :=
    .of_computableInPolyTime (computableInPolyTime_checkFactorHomMask H₀) (fun _ => Iff.rfl)
  have hν : ComputableInPolyTime (fun p : OrderedGraph × OrderedGraph => p.2.numVertices)
      encOrderedGraphPair encUnary := by fun_prop
  have hfA : ∀ p : OrderedGraph × OrderedGraph,
      p ∈ FactorHom H₀ ↔ ∃ r < 2 ^ p.2.numVertices, checkFactorHomMask H₀ (p, r) = true := by
    intro ⟨G, H⟩
    rw [mem_factorHom_iff]
    simp only [checkFactorHomMask, Bool.and_eq_true, isFactorBool_eq_true_iff hConn]
    constructor
    · rintro ⟨hG, hH, hhom⟩
      obtain ⟨_, hiff⟩ := factorCore_spec hConn hCore hG
      have hsub := (hiff H hH).mp hhom
      let G' := quotientGraph G (factorCoreEqv H₀ G)
      obtain ⟨f⟩ := hsub
      let bs : List Bool := (List.range H.numVertices).map fun j =>
        (List.range G'.numVertices).any fun i =>
          if hi : i < G'.numVertices then decide ((f ⟨i, hi⟩).val = j) else false
      let r : ℕ := bs.foldr Nat.bit 0
      have hfold_lt : ∀ l : List Bool, l.foldr Nat.bit 0 < 2 ^ l.length := by
        intro l; induction l with
        | nil => simp
        | cons b l ih => cases b <;> simp [Nat.pow_succ] <;> omega
      have hr_lt : r < 2 ^ H.numVertices := (hfold_lt bs).trans_eq (by simp [bs])
      have hr_bit : ∀ j, r.testBit j = bs.getD j false := by
        have hgen : ∀ (l : List Bool) (j : ℕ), (l.foldr Nat.bit 0).testBit j = l.getD j false := by
          intro l; induction l with
          | nil => intro j; simp
          | cons b l ih =>
            intro j; cases j with
            | zero => simp
            | succ j => simp [Nat.testBit_bit_succ, ih]
        exact hgen bs
      let idxs := (List.range H.numVertices).filter fun j => r.testBit j
      have hidxs : idxs = List.ofFn (fun i : Fin G'.numVertices => (f i).val) := by
        apply list_eq_of_perm_of_pairwise_lt
        · dsimp only [idxs]
          refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
            (List.nodup_ofFn.mpr fun a b h =>
              f.strictMono'.injective (Fin.ext h))).mpr fun j => ?_
          simp only [List.mem_filter, List.mem_range, List.mem_ofFn]; constructor
          · rintro ⟨hj, hbit⟩; rw [hr_bit j] at hbit
            simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range] at hbit
            obtain ⟨i, hi, hfi⟩ := hbit
            simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfi
            exact ⟨⟨i, hi⟩, hfi⟩
          · rintro ⟨i, rfl⟩; refine ⟨(f i).isLt, ?_⟩
            have hiL : (f.toFun i).val < H.numVertices := (f i).isLt
            rw [hr_bit (f.toFun i).val]
            simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hiL, Option.map_some, Option.getD_some,
              List.any_eq_true, List.mem_range]
            have hi : i.val < G'.numVertices := i.isLt
            exact ⟨i.val, hi, by simp only [hi, ↓reduceDIte, decide_eq_true_eq]; rfl⟩
        · exact List.pairwise_lt_range.filter _
        · exact List.pairwise_ofFn.mpr fun a b hab => f.strictMono' hab
      refine ⟨r, hr_lt, ⟨hG, hH⟩,
        by change decide (idxs.length = G'.numVertices) = true; simp [hidxs], ?_⟩
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
      intro u hu v hv
      have hu' : u < G'.numVertices := hu
      have hv' : v < G'.numVertices := hv
      by_cases hadj : G'.adjBool u v = true
      · right
        change H.adjBool (idxs.getD u 0) (idxs.getD v 0) = true
        rw [hidxs, List.getD_eq_getElem _ _ (by simp [hu']),
          List.getD_eq_getElem _ _ (by simp [hv']), List.getElem_ofFn, List.getElem_ofFn]
        exact (H.adjBool_eq_true_iff _ _).mpr (f.map_rel' ((G'.adjBool_eq_true_iff ⟨u, hu'⟩ ⟨v,
          hv'⟩).mp hadj))
      · left; exact Bool.eq_false_iff.mpr hadj
    · rintro ⟨r, -, ⟨hG, hH⟩, hlen, hall⟩
      obtain ⟨_, hiff⟩ := factorCore_spec hConn hCore hG
      refine ⟨hG, hH, (hiff H hH).mpr ?_⟩
      let G' := quotientGraph G (factorCoreEqv H₀ G)
      let idxs := (List.range H.numVertices).filter fun j => r.testBit j
      have hlen' : idxs.length = G'.numVertices := by
        simpa [idxs, G'] using decide_eq_true_eq.mp hlen
      have hsorted : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
      have hlt : ∀ i : Fin G'.numVertices, idxs[i.val]'(by omega) < H.numVertices := fun i =>
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
      let f : Fin G'.numVertices → Fin H.numVertices := fun i => ⟨idxs[i.val]'(by omega), hlt i⟩
      refine ⟨⟨f, fun a b hab => List.pairwise_iff_getElem.mp hsorted a.val b.val
          (by have := a.isLt; dsimp only [G'] at hlen' ⊢; omega)
          (by have := b.isLt; dsimp only [G'] at hlen' ⊢; omega) hab,
        fun {u v} huv => ?_⟩⟩
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hall
      have h := hall u.val u.isLt v.val v.isLt
      have hadj : G'.adjBool u.val v.val = true := (G'.adjBool_eq_true_iff u v).mpr huv
      change G'.adjBool u.val v.val = false ∨
        H.adjBool (idxs.getD u.val 0) (idxs.getD v.val 0) = true at h
      simp only [hadj, Bool.true_eq_false, false_or] at h
      rw [List.getD_eq_getElem _ _ (by have := u.isLt; dsimp only [G'] at hlen' ⊢; omega),
        List.getD_eq_getElem _ _ (by have := v.isLt; dsimp only [G'] at hlen' ⊢; omega)] at h
      exact (H.adjBool_eq_true_iff (f u) (f v)).mp h
  simpa using hB.of_exhaustiveSearch id' hν hfA (c := 0) (fun _ _ => Nat.zero_le _)
    (M := 1) (K := 0) (fun _ => by simp) le_rfl

/-- **Theorem 4 (`thm:H0FPT`)**: For any fixed connected ordered core `H₀`, deciding whether an
ordered `H₀`-factor `G` admits an ordered homomorphism to an ordered `H₀`-factor `H` is
fixed-parameter tractable with respect to `|V(H)|`. -/
theorem factorHom_mem_FPT {H₀ : OrderedGraph}
    (hConn : H₀.toSimpleGraph.Connected) (hCore : IsOrderedCore H₀.toSimpleGraph) :
    FactorHom H₀ ∈ FPT encOrderedGraphPair (fun p => p.2.numVertices) :=
  (factorHom_decidableInExpTime_one hConn hCore).mem_FPT

/-! ### Counterexample for literal `thm:H0FPT` (`main.tex:430-432`) -/

/-- The ordered triangle `K₃` on `Fin 3`. -/
@[expose]
def orderedK3 : OrderedGraph := ⟨3, [(0, 1), (0, 2), (1, 2)]⟩

/-- Source graph `G = 3 K₂` (`0—1, 2—3, 4—5`) on `Fin 6`, not a `K₃`-factor. -/
@[expose]
def counterexSource3K2 : OrderedGraph := ⟨6, [(0, 1), (2, 3), (4, 5)]⟩

/-- First minimal `K₃`-factor receiving `3 K₂`: `K₃{0,1,2} ∪ K₃{3,4,5}`. -/
@[expose]
def counterexTargetHA : OrderedGraph :=
  ⟨6, [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]⟩

/-- Second minimal `K₃`-factor receiving `3 K₂`: `K₃{0,1,5} ∪ K₃{2,3,4}`. -/
@[expose]
def counterexTargetHB : OrderedGraph :=
  ⟨6, [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)]⟩

/-- `orderedK3` is connected. -/
theorem orderedK3_connected : orderedK3.toSimpleGraph.Connected := by
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨0, by decide⟩⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by simp [OrderedGraph.toSimpleGraph_adj, orderedK3])
  · exact SimpleGraph.Adj.reachable (by simp [OrderedGraph.toSimpleGraph_adj, orderedK3])
  · exact SimpleGraph.Adj.reachable (by simp [OrderedGraph.toSimpleGraph_adj, orderedK3])
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by simp [OrderedGraph.toSimpleGraph_adj, orderedK3])
  · exact SimpleGraph.Adj.reachable (by simp [OrderedGraph.toSimpleGraph_adj, orderedK3])
  · exact SimpleGraph.Adj.reachable (by simp [OrderedGraph.toSimpleGraph_adj, orderedK3])
  · exact SimpleGraph.Reachable.refl _

/-- `orderedK3` is an ordered core. -/
theorem orderedK3_isOrderedCore : IsOrderedCore orderedK3.toSimpleGraph := by
  intro f
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hadj : orderedK3.toSimpleGraph.Adj a b := by
      fin_cases a <;> fin_cases b <;> simp_all [OrderedGraph.toSimpleGraph_adj, orderedK3]
    have hfab : orderedK3.toSimpleGraph.Adj (f a) (f b) := f.map_rel' hadj
    rw [hab] at hfab
    exact orderedK3.toSimpleGraph.loopless.irrefl _ hfab
  exact Finite.injective_iff_surjective.mp hinj

/-- **Source Note Counterexample (`thm:H0FPT`, `main.tex:430-432`)**: Without requiring the
source graph `G` to be an `H₀`-factor (`main.tex:438`), `G = 3 K₂` does not map to `K₃` yet admits
ordered homomorphisms to two homomorphically incomparable minimal `K₃`-factors `H_A` and `H_B`
on 6 vertices (hence has no unique minimal `K₃`-factor target). -/
theorem thm_H0FPT_requires_factor_source :
    orderedK3.toSimpleGraph.Connected ∧
      IsOrderedCore orderedK3.toSimpleGraph ∧
      IsOrderedFactor orderedK3.toSimpleGraph counterexTargetHA.toSimpleGraph ∧
      IsOrderedFactor orderedK3.toSimpleGraph counterexTargetHB.toSimpleGraph ∧
      ¬HasOrderedHom counterexSource3K2.toSimpleGraph orderedK3.toSimpleGraph ∧
      HasOrderedHom counterexSource3K2.toSimpleGraph counterexTargetHA.toSimpleGraph ∧
      HasOrderedHom counterexSource3K2.toSimpleGraph counterexTargetHB.toSimpleGraph ∧
      ¬HasOrderedHom counterexTargetHA.toSimpleGraph counterexTargetHB.toSimpleGraph ∧
      ¬HasOrderedHom counterexTargetHB.toSimpleGraph counterexTargetHA.toSimpleGraph := by
  refine ⟨orderedK3_connected, orderedK3_isOrderedCore, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `counterexTargetHA` is a `K₃`-factor: `(0,1,2)` and `(3,4,5)`.
    let fwd : Fin 6 → Fin 2 × Fin 3 := fun u =>
      ⟨⟨u.val / 3, by omega⟩, ⟨u.val % 3, by omega⟩⟩
    let bwd : Fin 2 × Fin 3 → Fin 6 := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
    let e : Fin 6 ≃ Fin 2 × Fin 3 := ⟨fwd, bwd,
      fun u => Fin.ext (by dsimp [fwd, bwd]; omega),
      fun ⟨c, a⟩ => Prod.ext (Fin.ext (by dsimp [fwd, bwd]; omega))
        (Fin.ext (by dsimp [fwd, bwd]; omega))⟩
    refine ⟨2, e, fun u v => ?_, fun c a b hab => ?_⟩
    · fin_cases u <;> fin_cases v <;>
        (rw [OrderedGraph.toSimpleGraph_adj, OrderedGraph.toSimpleGraph_adj]; decide)
    · exact show (bwd (c, a)).val < (bwd (c, b)).val by dsimp only [bwd]; omega
  · -- `counterexTargetHB` is a `K₃`-factor: `{0,1,5}` and `{2,3,4}`.
    let fwd : Fin 6 → Fin 2 × Fin 3 := fun u =>
      match u.val with
      | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 2) | _ => (0, 2)
    let bwd : Fin 2 × Fin 3 → Fin 6 := fun p =>
      if p.1.val = 0 then
        if p.2.val = 0 then ⟨0, by decide⟩
        else if p.2.val = 1 then ⟨1, by decide⟩ else ⟨5, by decide⟩
      else ⟨p.2.val + 2, by omega⟩
    let e : Fin 6 ≃ Fin 2 × Fin 3 := ⟨fwd, bwd,
      fun u => by fin_cases u <;> decide,
      fun ⟨c, a⟩ => by fin_cases c <;> fin_cases a <;> decide⟩
    refine ⟨2, e, fun u v => ?_, fun c a b hab => ?_⟩
    · fin_cases u <;> fin_cases v <;>
        (rw [OrderedGraph.toSimpleGraph_adj, OrderedGraph.toSimpleGraph_adj]; decide)
    · fin_cases c <;> fin_cases a <;> fin_cases b <;>
        first | (exfalso; exact absurd hab (by decide)) | (dsimp only [e, bwd]; decide)
  · -- `¬HasOrderedHom 3K₂ K₃`: `f 0 < f 1 ≤ f 2 < f 3 ≤ f 4 < f 5` requires `f 5 ≥ 3`.
    rintro ⟨f⟩
    have h01 : orderedK3.toSimpleGraph.Adj (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) :=
      f.map_rel' (show counterexSource3K2.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩
        from by simp [OrderedGraph.toSimpleGraph_adj, counterexSource3K2])
    have h23 : orderedK3.toSimpleGraph.Adj (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) :=
      f.map_rel' (show counterexSource3K2.toSimpleGraph.Adj ⟨2, by decide⟩ ⟨3, by decide⟩
        from by simp [OrderedGraph.toSimpleGraph_adj, counterexSource3K2])
    have h45 : orderedK3.toSimpleGraph.Adj (f ⟨4, by decide⟩) (f ⟨5, by decide⟩) :=
      f.map_rel' (show counterexSource3K2.toSimpleGraph.Adj ⟨4, by decide⟩ ⟨5, by decide⟩
        from by simp [OrderedGraph.toSimpleGraph_adj, counterexSource3K2])
    have lt01 : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide))
        (fun h => by rw [Fin.ext h] at h01; exact orderedK3.toSimpleGraph.loopless.irrefl _ h01)
    have le12 : (f ⟨1, by decide⟩).val ≤ (f ⟨2, by decide⟩).val := f.monotone' (by decide)
    have lt23 : (f ⟨2, by decide⟩).val < (f ⟨3, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide))
        (fun h => by rw [Fin.ext h] at h23; exact orderedK3.toSimpleGraph.loopless.irrefl _ h23)
    have le34 : (f ⟨3, by decide⟩).val ≤ (f ⟨4, by decide⟩).val := f.monotone' (by decide)
    have lt45 : (f ⟨4, by decide⟩).val < (f ⟨5, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide))
        (fun h => by rw [Fin.ext h] at h45; exact orderedK3.toSimpleGraph.loopless.irrefl _ h45)
    have hlt5 := (f ⟨5, by decide⟩).isLt
    simp only [orderedK3] at hlt5; omega
  · -- `HasOrderedHom 3K₂ H_A`: `0, 1, 1, 2, 3, 4`.
    let f : Fin counterexSource3K2.numVertices → Fin counterexTargetHA.numVertices := fun u =>
      match u.val with
      | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩
      | 3 => ⟨2, by decide⟩ | 4 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
    refine ⟨⟨f, fun {u v} huv => ?_, fun u v huv => ?_⟩⟩
    · rw [OrderedGraph.toSimpleGraph_adj] at huv ⊢; revert huv
      fin_cases u <;> fin_cases v <;> decide
    · revert huv; fin_cases u <;> fin_cases v <;> decide
  · -- `HasOrderedHom 3K₂ H_B`: `0, 1, 2, 3, 3, 4`.
    let f : Fin counterexSource3K2.numVertices → Fin counterexTargetHB.numVertices := fun u =>
      match u.val with
      | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
      | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
    refine ⟨⟨f, fun {u v} huv => ?_, fun u v huv => ?_⟩⟩
    · rw [OrderedGraph.toSimpleGraph_adj] at huv ⊢; revert huv
      fin_cases u <;> fin_cases v <;> decide
    · revert huv; fin_cases u <;> fin_cases v <;> decide
  · -- `¬HasOrderedHom H_A H_B`: `f 0 < f 1 < f 2 ≤ f 3 < f 4 < f 5` has no solution in `H_B`.
    rintro ⟨f⟩
    let v0 : Fin counterexTargetHA.numVertices := ⟨0, by decide⟩
    let v1 : Fin counterexTargetHA.numVertices := ⟨1, by decide⟩
    let v2 : Fin counterexTargetHA.numVertices := ⟨2, by decide⟩
    let v3 : Fin counterexTargetHA.numVertices := ⟨3, by decide⟩
    let v4 : Fin counterexTargetHA.numVertices := ⟨4, by decide⟩
    let v5 : Fin counterexTargetHA.numVertices := ⟨5, by decide⟩
    have hlt : ∀ u v : Fin counterexTargetHA.numVertices,
        counterexTargetHA.toSimpleGraph.Adj u v → u < v → f u < f v :=
      fun u v huv h => lt_of_le_of_ne (f.monotone' (le_of_lt h)) (fun heq => by
        have h' : counterexTargetHB.toSimpleGraph.Adj (f u) (f v) := f.map_rel' huv
        rw [heq] at h'; exact counterexTargetHB.toSimpleGraph.loopless.irrefl _ h')
    have h02 : counterexTargetHB.toSimpleGraph.Adj (f v0) (f v2) :=
      f.map_rel' (show counterexTargetHA.toSimpleGraph.Adj v0 v2 from by decide)
    have h01 : f v0 < f v1 := hlt v0 v1 (by decide) (by decide)
    have h12 : f v1 < f v2 := hlt v1 v2 (by decide) (by decide)
    have h23 : f v2 ≤ f v3 := f.monotone' (by decide)
    have h34 : f v3 < f v4 := hlt v3 v4 (by decide) (by decide)
    have h45 : f v4 < f v5 := hlt v4 v5 (by decide) (by decide)
    have h2 : (f v2).val < 4 := by
      have h5 : (f v5).val < 6 := (f v5).isLt
      have h23' : (f v2).val ≤ (f v3).val := h23
      have h34' : (f v3).val < (f v4).val := h34
      have h45' : (f v4).val < (f v5).val := h45
      omega
    have he02 := (OrderedGraph.toSimpleGraph_adj.mp h02).2
    have h02_lt : (f v0).val + 2 ≤ (f v2).val := by
      have h01' : (f v0).val < (f v1).val := h01
      have h12' : (f v1).val < (f v2).val := h12
      omega
    have hedges : counterexTargetHB.edges = [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)] := rfl
    simp only [hedges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he02
    rcases he02 with (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) |
      (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> omega
  · -- `¬HasOrderedHom H_B H_A`: `{0,1,5}` must map to `{0,1,2}` or `{3,4,5}`, trapping `{2,3,4}`!
    rintro ⟨f⟩
    have h01 : counterexTargetHA.toSimpleGraph.Adj (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) :=
      f.map_rel' (show counterexTargetHB.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩
        from by decide)
    have h05 : counterexTargetHA.toSimpleGraph.Adj (f ⟨0, by decide⟩) (f ⟨5, by decide⟩) :=
      f.map_rel' (show counterexTargetHB.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨5, by decide⟩
        from by decide)
    have h15 : counterexTargetHA.toSimpleGraph.Adj (f ⟨1, by decide⟩) (f ⟨5, by decide⟩) :=
      f.map_rel' (show counterexTargetHB.toSimpleGraph.Adj ⟨1, by decide⟩ ⟨5, by decide⟩
        from by decide)
    have h23 : counterexTargetHA.toSimpleGraph.Adj (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) :=
      f.map_rel' (show counterexTargetHB.toSimpleGraph.Adj ⟨2, by decide⟩ ⟨3, by decide⟩
        from by decide)
    have h34 : counterexTargetHA.toSimpleGraph.Adj (f ⟨3, by decide⟩) (f ⟨4, by decide⟩) :=
      f.map_rel' (show counterexTargetHB.toSimpleGraph.Adj ⟨3, by decide⟩ ⟨4, by decide⟩
        from by decide)
    have h12 : (f ⟨1, by decide⟩).val ≤ (f ⟨2, by decide⟩).val := f.monotone' (by decide)
    have h45 : (f ⟨4, by decide⟩).val ≤ (f ⟨5, by decide⟩).val := f.monotone' (by decide)
    have h01' : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide)) (fun h => by
        rw [Fin.ext h] at h01; exact counterexTargetHA.toSimpleGraph.loopless.irrefl _ h01)
    have h23' : (f ⟨2, by decide⟩).val < (f ⟨3, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide)) (fun h => by
        rw [Fin.ext h] at h23; exact counterexTargetHA.toSimpleGraph.loopless.irrefl _ h23)
    have h34' : (f ⟨3, by decide⟩).val < (f ⟨4, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide)) (fun h => by
        rw [Fin.ext h] at h34; exact counterexTargetHA.toSimpleGraph.loopless.irrefl _ h34)
    have h15' : (f ⟨1, by decide⟩).val < (f ⟨5, by decide⟩).val :=
      lt_of_le_of_ne (f.monotone' (by decide)) (fun h => by
        rw [Fin.ext h] at h15; exact counterexTargetHA.toSimpleGraph.loopless.irrefl _ h15)
    have he05 := (OrderedGraph.toSimpleGraph_adj.mp h05).2
    simp only [counterexTargetHA, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he05
    omega

/-- **Strengthened Source Note Counterexample (`thm:H0FPT`, `main.tex:430-432`)**: Not only is
`counterexSource3K2` (`3K₂`) not a `K₃`-factor, there exists no `K₃`-factor `G'` at all that
serves as a universal factor representative (`3K₂ → H ↔ G' → H` for all `K₃`-factors `H`). -/
theorem thm_H0FPT_no_universal_factor_core :
    ¬IsOrderedFactor orderedK3.toSimpleGraph counterexSource3K2.toSimpleGraph ∧
      ¬∃ G' : OrderedGraph, IsOrderedFactor orderedK3.toSimpleGraph G'.toSimpleGraph ∧
        ∀ H : OrderedGraph, IsOrderedFactor orderedK3.toSimpleGraph H.toSimpleGraph →
          (HasOrderedHom counterexSource3K2.toSimpleGraph H.toSimpleGraph ↔
            HasOrderedHom G'.toSimpleGraph H.toSimpleGraph) := by
  constructor
  · intro hfac
    have htrue := (isFactorBool_eq_true_iff orderedK3_connected counterexSource3K2).mpr hfac
    revert htrue; decide
  · rintro ⟨G', hG'fac, huniv⟩
    have hGG' : HasOrderedHom counterexSource3K2.toSimpleGraph G'.toSimpleGraph :=
      (huniv G' hG'fac).mpr ⟨OrderedHom.id _⟩
    obtain ⟨hK3conn, hK3core, hHAfac, hHBfac, hnoK3, hGHA, hGHB, hnoAB, _⟩ :=
      thm_H0FPT_requires_factor_source
    have hG'HA : HasOrderedHom G'.toSimpleGraph counterexTargetHA.toSimpleGraph :=
      (huniv counterexTargetHA hHAfac).mp hGHA
    have hG'HB : HasOrderedHom G'.toSimpleGraph counterexTargetHB.toSimpleGraph :=
      (huniv counterexTargetHB hHBfac).mp hGHB
    set G'' := quotientGraph G' (factorCoreEqv orderedK3 G')
    obtain ⟨hG''fac, hG''spec⟩ := factorCore_spec hK3conn hK3core hG'fac
    have hG''subA : HasOrderedSubgraph G''.toSimpleGraph counterexTargetHA.toSimpleGraph :=
      (hG''spec counterexTargetHA hHAfac).mp hG'HA
    have hG''subB : HasOrderedSubgraph G''.toSimpleGraph counterexTargetHB.toSimpleGraph :=
      (hG''spec counterexTargetHB hHBfac).mp hG'HB
    have hG'G'' : HasOrderedHom G'.toSimpleGraph G''.toSimpleGraph :=
      (hG''spec G'' hG''fac).mpr ⟨⟨_root_.id, strictMono_id, fun h => h⟩⟩
    obtain ⟨f1⟩ := hGG'
    obtain ⟨f2⟩ := hG'G''
    obtain ⟨k, e, hadj, hord⟩ := hG''fac
    have hcard : G''.numVertices = k * 3 := by
      have h := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
      exact h
    obtain ⟨embA⟩ := hG''subA
    have hle6 : G''.numVertices ≤ 6 := by
      have h := Fintype.card_le_of_injective embA embA.strictMono'.injective
      change Fintype.card (Fin G''.numVertices) ≤ Fintype.card (Fin 6) at h
      simpa only [Fintype.card_fin] using h
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have h0 : G''.numVertices = 0 := by omega
      exact Fin.elim0 (Fin.cast h0 (f2 (f1 ⟨0, by decide⟩)))
    · apply hnoK3
      refine ⟨⟨fun v => (e (f2 (f1 v))).2, ?_, ?_⟩⟩
      · intro u v huv
        exact ((hadj _ _).mp ((f2.comp f1).map_rel' huv)).2
      · intro u v huv
        have hle := (f2.comp f1).monotone' huv
        by_contra hlt
        have hlt' : (e (f2 (f1 v))).2 < (e (f2 (f1 u))).2 := lt_of_not_ge hlt
        have heq0 : (e (f2 (f1 u))).1 = (e (f2 (f1 v))).1 := Subsingleton.elim _ _
        have hlt'' := hord (e (f2 (f1 u))).1 _ _ hlt'
        have h1 : e.symm ((e (f2 (f1 u))).1, (e (f2 (f1 v))).2) = f2 (f1 v) := by
          rw [heq0]; exact e.symm_apply_apply _
        have h2 : e.symm ((e (f2 (f1 u))).1, (e (f2 (f1 u))).2) = f2 (f1 u) :=
          e.symm_apply_apply _
        rw [h1, h2] at hlt''
        exact not_lt_of_ge hle hlt''
    · have hG''6 : G''.numVertices = 6 := by omega
      have hbijA :
          ∀ x : Fin G''.numVertices, embA x = ⟨x.val, by change x.val < 6; omega⟩ := by
        intro x
        let hfin : Fin G''.numVertices ≃o Fin 6 := Fin.castOrderIso hG''6
        let hfinA : Fin counterexTargetHA.numVertices ≃o Fin 6 := Fin.castOrderIso rfl
        have hsurj :
            Function.Surjective (fun y : Fin 6 => hfinA (embA (hfin.symm y))) := by
          apply Finite.injective_iff_surjective.mp
          intro a b hab
          exact hfin.symm.injective (embA.strictMono'.injective (hfinA.injective hab))
        have hmono : Monotone (fun y : Fin 6 => hfinA (embA (hfin.symm y))) :=
          hfinA.monotone.comp (embA.strictMono'.monotone.comp hfin.symm.monotone)
        have hid := monotone_eq_id_of_surjective hmono hsurj
        have hval := congrArg Fin.val (congrFun hid (hfin x))
        exact Fin.ext (by simpa [hfin, hfinA] using hval)
      have hHA_to_G'' : HasOrderedHom counterexTargetHA.toSimpleGraph G''.toSimpleGraph := by
        let invA : Fin counterexTargetHA.numVertices → Fin G''.numVertices :=
          fun x => ⟨x.val, by have := x.isLt; change x.val < 6 at this; omega⟩
        have hinv_emb : ∀ x, embA (invA x) = x := fun x => by
          rw [hbijA]
        have hdegG'' : ∀ u : Fin G''.numVertices,
            (Finset.univ.filter fun v => G''.toSimpleGraph.Adj u v).card = 2 := by
          intro u
          have hbij : (Finset.univ.filter fun v => G''.toSimpleGraph.Adj u v).card =
              (Finset.univ.filter fun b : Fin orderedK3.numVertices =>
                orderedK3.toSimpleGraph.Adj (e u).2 b).card := by
            refine Finset.card_bij (fun v _ => (e v).2) ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              exact ((hadj u v).mp hv).2
            · intro v₁ hv₁ v₂ hv₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
              apply e.injective
              exact Prod.ext (((hadj u v₁).mp hv₁).1.symm.trans ((hadj u v₂).mp hv₂).1) heq
            · intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              refine ⟨e.symm ((e u).1, b), ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hadj _ _).mpr ⟨by simp, by simpa using hb⟩
          rw [hbij]
          have h3 : ∀ a : Fin orderedK3.numVertices,
              (Finset.univ.filter fun b : Fin orderedK3.numVertices =>
                orderedK3.toSimpleGraph.Adj a b).card = 2 := by decide
          exact h3 (e u).2
        have hdegHA : ∀ u : Fin counterexTargetHA.numVertices,
            (Finset.univ.filter fun v => counterexTargetHA.toSimpleGraph.Adj u v).card = 2 := by
          decide
        refine ⟨⟨invA, ?_, ?_⟩⟩
        · intro u v huv
          have hsub :
              (Finset.univ.filter fun w => G''.toSimpleGraph.Adj (invA u) w).image (⇑embA) ⊆
                Finset.univ.filter fun w' => counterexTargetHA.toSimpleGraph.Adj u w' := by
            intro w' hw'
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hrel : counterexTargetHA.toSimpleGraph.Adj (embA (invA u)) (embA w) :=
              embA.map_rel' hw
            rwa [hinv_emb u] at hrel
          have hcard_eq :
              ((Finset.univ.filter fun w =>
                  G''.toSimpleGraph.Adj (invA u) w).image (⇑embA)).card =
                (Finset.univ.filter fun w' => counterexTargetHA.toSimpleGraph.Adj u w').card := by
            have hinj : Function.Injective (⇑embA) := embA.strictMono'.injective
            rw [Finset.card_image_of_injective _ hinj, hdegG'', hdegHA]
          have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
          have hv_mem :
              v ∈ (Finset.univ.filter fun w => G''.toSimpleGraph.Adj (invA u) w).image (⇑embA) := by
            rw [heq_set]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact huv
          obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hv_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have : w = invA v := embA.strictMono'.injective (hweq.trans (hinv_emb v).symm)
          rwa [← this]
        · intro u v huv; exact huv
      obtain ⟨g1⟩ := hHA_to_G''
      obtain ⟨embB⟩ := hG''subB
      exact hnoAB ⟨embB.toOrderedHom.comp g1⟩

/-! ### Non-degenerate joint-hypothesis witnesses for headline problems -/

/-- Non-degenerate witness for `SeparatedMatchingSubgraph`, `MatchingSubgraph`, and
`OrderedGraphSubgraph`: a 2-edge crossing separated matching embeds into a 3-edge separated
matching (6 vertices). -/
theorem witness_separatedMatchingSubgraph :
    (⟨4, [(0, 3), (1, 2)]⟩, ⟨6, [(0, 5), (1, 3), (2, 4)]⟩) ∈ SeparatedMatchingSubgraph := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩, fun u v huv => ?_⟩
    rw [OrderedGraph.toSimpleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  · intro u; fin_cases u
    · refine ⟨⟨3, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨2, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨1, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨0, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
  · refine ⟨⟨2, by decide⟩, ⟨⟨3, by decide⟩, by decide⟩, fun u v huv => ?_⟩
    rw [OrderedGraph.toSimpleGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  · intro u; fin_cases u
    · refine ⟨⟨5, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨3, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨4, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨1, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨2, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
    · refine ⟨⟨0, by decide⟩, by decide,
      fun y hy => ?_⟩; fin_cases y <;> simp_all [OrderedGraph.toSimpleGraph_adj]
  · let f : Fin 4 → Fin 6 := fun u =>
      match u.val with | 0 => 0 | 1 => 2 | 2 => 4 | _ => 5
    refine ⟨⟨f, fun u v huv => by fin_cases u <;> fin_cases v <;> simp_all [f],
      fun {u v} huv => by fin_cases u <;> fin_cases v <;> simp_all [OrderedGraph.toSimpleGraph_adj,
        f]⟩⟩

/-- Non-degenerate witness for `ColoredOrderedGraphToMatchingHom` with 2 distinct edge colors:
a 5-vertex 2-colored non-matching graph maps non-injectively (`0, 1 ↦ 0`) to a 4-vertex 2-colored
ordered matching. -/
theorem witness_coloredOrderedGraphToMatchingHom :
    ((⟨5, [((0, 3), 1), ((1, 3), 1), ((2, 4), 2)]⟩ : ColoredOrderedGraph),
     (⟨4, [((0, 2), 1), ((1, 3), 2)]⟩ : ColoredOrderedGraph)) ∈
      ColoredOrderedGraphToMatchingHom := by
  refine ⟨(OrderedGraph.isMatchingBool_eq_true_iff _).mp (by decide), ?_⟩
  let f : Fin 5 → Fin 4 := fun u =>
    match u.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3
  refine ⟨⟨f, fun u v huv => by revert huv; fin_cases u <;> fin_cases v <;> decide,
    fun {u v c} hc => ?_⟩⟩
  have hcheck : ∀ a b : Fin 5,
      (⟨5, [((0, 3), 1), ((1, 3), 1), ((2, 4), 2)]⟩ : ColoredOrderedGraph).colorOpt a.val b.val =
        (⟨4, [((0, 2), 1), ((1, 3), 2)]⟩ : ColoredOrderedGraph).colorOpt (f a).val (f b).val ∨
      (⟨5, [((0, 3), 1), ((1, 3), 1), ((2, 4), 2)]⟩ : ColoredOrderedGraph).colorOpt a.val b.val =
        none := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rcases hcheck u v with heq | hnone
  · exact heq.symm.trans hc
  · exact absurd (hnone.symm.trans hc) (by simp)

/-- Non-degenerate witness for `FactorHom orderedK3`: a 2-copy `K₃`-factor maps to itself. -/
theorem witness_factorHom_K3 :
    (counterexTargetHA, counterexTargetHA) ∈ FactorHom orderedK3 :=
  ⟨thm_H0FPT_requires_factor_source.2.2.1, thm_H0FPT_requires_factor_source.2.2.1,
    ⟨OrderedHom.id _⟩⟩

/-- Non-trivial collapsing witness for `FactorHom orderedK3`: two interleaved `K₃` copies
(`⟨6, [(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)]⟩`) map onto a single `K₃` via `v ↦ v / 2`. -/
theorem witness_factorHom_K3_collapse :
    ((⟨6, [(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)]⟩ : OrderedGraph), orderedK3) ∈
      FactorHom orderedK3 := by
  let parallel2K3 : OrderedGraph := ⟨6, [(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)]⟩
  refine ⟨(isFactorBool_eq_true_iff orderedK3_connected parallel2K3).mp (by decide),
    (isFactorBool_eq_true_iff orderedK3_connected orderedK3).mp (by decide), ?_⟩
  refine ⟨⟨fun v => ⟨v.val / 2, by change v.val / 2 < 3; have hv : v.val < 6 := v.isLt; omega⟩,
    ?_, ?_⟩⟩
  · intro u v huv
    rw [OrderedGraph.toSimpleGraph_adj] at huv ⊢
    revert huv
    fin_cases u <;> fin_cases v <;> decide
  · intro u v huv
    exact Nat.div_le_div_right huv

/-- Non-degenerate witness for `OrderedCoreProblem`: the 4-vertex parallel ordered matching
`⟨4, [(0, 2), (1, 3)]⟩` collapses onto `K₂` (`0, 1 ↦ 0; 2, 3 ↦ 1`). -/
theorem witness_orderedCoreProblem :
    (⟨4, [(0, 2), (1, 3)]⟩ : OrderedGraph) ∈ OrderedCoreProblem := by
  let f : Fin 4 → Fin 4 := fun u =>
    match u.val with | 0 => 0 | 1 => 0 | 2 => 2 | _ => 2
  refine ⟨⟨f, fun {u v} huv => by
      rw [OrderedGraph.toSimpleGraph_adj] at huv ⊢; revert huv
      fin_cases u <;> fin_cases v <;> decide,
    fun u v huv => by revert huv; fin_cases u <;> fin_cases v <;> decide⟩, fun hsurj => ?_⟩
  obtain ⟨u, hu⟩ := hsurj ⟨1, by decide⟩
  fin_cases u <;> exact absurd hu (by decide)

end Papers.arxiv_2511_23093
