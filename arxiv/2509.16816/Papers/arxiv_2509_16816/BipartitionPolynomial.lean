module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehul Bafna, Shaghik Amirian, "Computation
   of Graph Polynomials via Tree Decomposition: Theory, Algorithms, and Python Implementation",
   arXiv:2509.16816 (v2), https://arxiv.org/abs/2509.16816. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2509_16816.CompositionOrder

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Bipartition Polynomial via Composition Order

Formalizes Section 4.4 of Bafna and Amirian (`arXiv:2509.16816v2`) under standard Lean axioms,
expressed on the canonical edge-boundary carrier `SimpleGraph.edgeBoundaryFinset` from
`PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking`:

1. **Definition 15 and evaluation**: open neighborhood `openNeighborsIn`, the trivariate
   bipartition polynomial `bipartitionPoly` (`B(G; x, y, z)`), and the specialization
   `eval_one_bipartitionPoly` at `(1, 1, 1)` counting vertex-bipartitioned bipartite subgraphs.
2. **Lemma 16**: the edge-count identity `2|E| = [xyz] B(G; x, y, z)`
   (`two_mul_card_edgeFinset_eq_coeff_xyz`).
3. **Table 9 DP system**: `bipAddVertex`, `bipDelVertex`, `bipAddEdge`, `bipartitionDPSystem`,
   and the exactness theorem `runCompDP_bipartitionDPSystem` along any composition order.
4. **Figure 7 and Table 10 worked example**: complete graph `fig7Graph` (`K_3`), composition
   order `fig7CompOrder`, explicit polynomial `fig7_bipartitionPoly`, and DP verification
   `fig7_runCompDP_bipartition`.
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph

section DefinitionAndIdentities

/-- The open neighborhood `N_{(V, E')}(S)` of `S` in the spanning subgraph `(V, E')`, consisting
of vertices outside `S` incident to at least one edge of `E'` with an endpoint in `S`. -/
@[expose] def openNeighborsIn {V : Type*} [Fintype V] [DecidableEq V]
    (E' : Finset (Sym2 V)) (S : Finset V) : Finset V :=
  Finset.univ.filter fun b ↦ b ∉ S ∧ ∃ a ∈ S, s(a, b) ∈ E'

theorem openNeighborsIn_def {V : Type*} [Fintype V] [DecidableEq V]
    (E' : Finset (Sym2 V)) (S : Finset V) :
    openNeighborsIn E' S = Finset.univ.filter fun b ↦ b ∉ S ∧ ∃ a ∈ S, s(a, b) ∈ E' := rfl

@[simp]
theorem mem_openNeighborsIn {V : Type*} [Fintype V] [DecidableEq V]
    (E' : Finset (Sym2 V)) (S : Finset V) (b : V) :
    b ∈ openNeighborsIn E' S ↔ b ∉ S ∧ ∃ a ∈ S, s(a, b) ∈ E' := by
  simp [openNeighborsIn]

@[simp]
theorem openNeighborsIn_empty {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    openNeighborsIn ∅ S = ∅ := by
  ext; simp

/-- **Definition 15 (Bipartition polynomial)**:
`B(G; x, y, z) = ∑_{S ⊆ V} x^{|S|} ∑_{E' ⊆ ∂S} y^{|N_{(V,E')}(S)|} z^{|E'|}`,
with variables `x = MvPolynomial.X 0`, `y = MvPolynomial.X 1`, `z = MvPolynomial.X 2`. -/
@[expose] noncomputable def bipartitionPoly {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : MvPolynomial (Fin 3) ℤ :=
  ∑ S : Finset V, (MvPolynomial.X 0) ^ S.card *
    ∑ E' ∈ (G.edgeBoundaryFinset S).powerset,
      (MvPolynomial.X 1) ^ (openNeighborsIn E' S).card * (MvPolynomial.X 2) ^ E'.card

theorem bipartitionPoly_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    bipartitionPoly G =
      ∑ S : Finset V, (MvPolynomial.X 0) ^ S.card *
        ∑ E' ∈ (G.edgeBoundaryFinset S).powerset,
          (MvPolynomial.X 1) ^ (openNeighborsIn E' S).card * (MvPolynomial.X 2) ^ E'.card := rfl

/-- **Section 4.4 evaluation remark**: evaluating `B(G; x, y, z)` at `(1, 1, 1)` sums all
coefficients and yields `∑ S, 2 ^ |∂S|`, the total number of vertex-bipartitioned bipartite
subgraphs `(S, V \ S, E')` of `G`. -/
theorem eval_one_bipartitionPoly {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    MvPolynomial.eval (fun _ ↦ 1) (bipartitionPoly G) =
      ∑ S : Finset V, (2 : ℤ) ^ (G.edgeBoundaryFinset S).card := by
  rw [bipartitionPoly_def, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_X, one_pow, one_mul, MvPolynomial.eval_sum,
    mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]

private noncomputable def bipMonomial (a b c : ℕ) : MvPolynomial (Fin 3) ℤ :=
  (MvPolynomial.X (0 : Fin 3)) ^ a *
    ((MvPolynomial.X (1 : Fin 3)) ^ b * (MvPolynomial.X (2 : Fin 3)) ^ c)

private lemma bipMonomial_coeff_xyz (a b c : ℕ) :
    (bipMonomial a b c).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
      if a = 1 ∧ b = 1 ∧ c = 1 then 1 else 0 := by
  have hmon : bipMonomial a b c =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) 1 := by
    simp [bipMonomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      add_assoc]
  have heq : (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c =
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) ↔
      a = 1 ∧ b = 1 ∧ c = 1 := by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rfl⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, zero_ne_one,
      add_zero, zero_add, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  rw [hmon, MvPolynomial.coeff_monomial, if_congr heq rfl rfl]

/-- **Lemma 16**: for any finite simple graph `G = (V, E)`,
`2 |E| = [xyz] B(G; x, y, z)`. -/
theorem two_mul_card_edgeFinset_eq_coeff_xyz {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℤ) =
      (bipartitionPoly G).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) := by
  let m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let U := (Finset.univ : Finset (Finset V)) ×ˢ (Finset.univ : Finset (Finset (Sym2 V)))
  let T := U.filter fun p ↦ p.2 ⊆ G.edgeBoundaryFinset p.1 ∧
    p.1.card = 1 ∧ (openNeighborsIn p.2 p.1).card = 1 ∧ p.2.card = 1
  have hcoeff_sum : (bipartitionPoly G).coeff m = T.card := by
    rw [bipartitionPoly, MvPolynomial.coeff_sum]
    simp only [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hinner : ∀ S : Finset V,
        (∑ E' ∈ (G.edgeBoundaryFinset S).powerset,
          ((MvPolynomial.X (0 : Fin 3)) ^ S.card *
            ((MvPolynomial.X (1 : Fin 3)) ^ (openNeighborsIn E' S).card *
              (MvPolynomial.X (2 : Fin 3)) ^ E'.card)).coeff m) =
        ∑ E' : Finset (Sym2 V),
          if E' ⊆ G.edgeBoundaryFinset S ∧ S.card = 1 ∧
              (openNeighborsIn E' S).card = 1 ∧ E'.card = 1 then (1 : ℤ) else 0 := by
      intro S
      rw [show (G.edgeBoundaryFinset S).powerset =
          Finset.univ.filter (fun E' ↦ E' ⊆ G.edgeBoundaryFinset S) by ext; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun E' _ ↦ ?_
      change (if E' ⊆ G.edgeBoundaryFinset S then
          (bipMonomial S.card (openNeighborsIn E' S).card E'.card).coeff m else 0) = _
      rw [bipMonomial_coeff_xyz]; split_ifs <;> simp_all
    simp_rw [hinner]
    rw [← Finset.sum_product' (Finset.univ : Finset (Finset V))
      (Finset.univ : Finset (Finset (Sym2 V))) _]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let AdjPairs := (Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2
  have hpairs_eq : T.card = AdjPairs.card := by
    symm
    refine Finset.card_bij (s := AdjPairs) (t := T) (i := fun p _ ↦ ({p.1}, {s(p.1, p.2)}))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      have hadj : G.Adj u v := (Finset.mem_filter.mp hp).2
      have huv : u ≠ v := G.ne_of_adj hadj
      have hbnd : s(u, v) ∈ G.edgeBoundaryFinset {u} :=
        SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
          ⟨hadj, Or.inl ⟨Finset.mem_singleton_self u, by simp [huv.symm]⟩⟩
      have hopn : openNeighborsIn {s(u, v)} {u} = {v} := by
        ext w; simp only [mem_openNeighborsIn, Finset.mem_singleton, Sym2.eq_iff]
        refine ⟨fun ⟨hwu, a, ha, heq⟩ ↦ ?_, fun hwv ↦ ?_⟩
        · subst ha; exact heq.elim (fun h ↦ h.2) (fun h ↦ absurd h.2 hwu)
        · subst hwv; exact ⟨huv.symm, u, rfl, Or.inl ⟨rfl, rfl⟩⟩
      simp [T, U, hbnd, hopn]
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ _ heq
      have huv₁ : u₁ ≠ v₁ := G.ne_of_adj (Finset.mem_filter.mp hp₁).2
      have hu : u₁ = u₂ := Finset.singleton_injective (Prod.mk.inj heq).1
      subst hu
      exact (Sym2.eq_iff.mp (Finset.singleton_injective (Prod.mk.inj heq).2)).elim
        (fun h ↦ Prod.ext rfl h.2) (fun h ↦ absurd h.2.symm huv₁)
    · rintro ⟨S, E'⟩ hp
      simp only [T, Finset.mem_filter, U, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨hsub, hS1, _, hE1⟩ := hp
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS1
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hE1
      have he_bnd : e ∈ G.edgeBoundaryFinset {u} := hsub (Finset.mem_singleton_self e)
      induction e using Sym2.ind with | h a b =>
        rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff] at he_bnd
        simp only [Finset.mem_singleton] at he_bnd
        rcases he_bnd with ⟨hadj, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩,
            by simp [Sym2.eq_swap]⟩
  have hadj_card : AdjPairs.card = 2 * G.edgeFinset.card := by
    have hfib : AdjPairs.card = ∑ e ∈ G.edgeFinset,
        (AdjPairs.filter fun p ↦ s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, v⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeFinset, AdjPairs]
        exact ⟨fun h ↦ ⟨s(u, v), h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      · intro e₁ _ e₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    rw [hfib]
    have htwo : ∀ e ∈ G.edgeFinset, (AdjPairs.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he; induction e using Sym2.ind with | h u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he
        have huv : u ≠ v := G.ne_of_adj hadj
        have hset : (AdjPairs.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, AdjPairs]
          refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcoeff_sum, hpairs_eq, hadj_card, Nat.cast_mul, Nat.cast_ofNat]

/-- **Lemma 16 (Rational form, `main.tex:1145`)**: for any finite simple graph `G = (V, E)`,
`|E| = (1 / 2) * [xyz] B(G; x, y, z)`. -/
theorem card_edgeFinset_eq_half_coeff_xyz {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℚ) =
      (1 / 2 : ℚ) *
        ((bipartitionPoly G).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) : ℚ) := by
  have h : (2 : ℚ) * (G.edgeFinset.card : ℚ) =
      ((bipartitionPoly G).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) : ℚ) := by
    exact_mod_cast two_mul_card_edgeFinset_eq_coeff_xyz G
  rw [← h]
  ring

end DefinitionAndIdentities

section Table9System

/-- Table 9 vertex-addition map `δ_v` for the bipartition polynomial. -/
@[expose] noncomputable def bipAddVertex {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) :
    List ((Finset V × Finset V × Finset V) × MvPolynomial (Fin 3) ℤ) :=
  [((st.1, insert v st.2.1, st.2.2), f),
   ((st.1, st.2.1, insert v st.2.2), MvPolynomial.X 0 * f)]

theorem bipAddVertex_def {V : Type*} [DecidableEq V] (v : V) :
    bipAddVertex v = fun (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) ↦
      [((st.1, insert v st.2.1, st.2.2), f),
       ((st.1, st.2.1, insert v st.2.2), MvPolynomial.X 0 * f)] := rfl

@[simp] theorem bipAddVertex_apply {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) :
    bipAddVertex v st f = [((st.1, insert v st.2.1, st.2.2), f),
      ((st.1, st.2.1, insert v st.2.2), MvPolynomial.X 0 * f)] := rfl

/-- Table 9 vertex-deletion map `η_v` for the bipartition polynomial. -/
@[expose] def bipDelVertex {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) :
    List ((Finset V × Finset V × Finset V) × MvPolynomial (Fin 3) ℤ) :=
  [((st.1.erase v, st.2.1.erase v, st.2.2.erase v), f)]

theorem bipDelVertex_def {V : Type*} [DecidableEq V] (v : V) :
    bipDelVertex v = fun (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) ↦
      [((st.1.erase v, st.2.1.erase v, st.2.2.erase v), f)] := rfl

@[simp] theorem bipDelVertex_apply {V : Type*} [DecidableEq V] (v : V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) :
    bipDelVertex v st f = [((st.1.erase v, st.2.1.erase v, st.2.2.erase v), f)] := rfl

/-- Table 9 edge-insertion map `β_e` for the bipartition polynomial. -/
@[expose] noncomputable def bipAddEdge {V : Type*} [DecidableEq V] (e : Sym2 V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) :
    List ((Finset V × Finset V × Finset V) × MvPolynomial (Fin 3) ℤ) :=
  Sym2.lift
    ⟨fun u v ↦
      let D := st.1; let E := st.2.1; let F := st.2.2
      let y := MvPolynomial.X (1 : Fin 3); let z := MvPolynomial.X (2 : Fin 3)
      if (u ∈ F ∧ v ∈ E) ∧ (v ∈ F ∧ u ∈ E) then
        [((D, E, F), f), ((D ∪ {u, v}, (E.erase u).erase v, F), y * z * f)]
      else if u ∈ F ∧ v ∈ E then [((D, E, F), f), ((insert v D, E.erase v, F), y * z * f)]
      else if v ∈ F ∧ u ∈ E then [((D, E, F), f), ((insert u D, E.erase u, F), y * z * f)]
      else if (u ∈ F ∧ v ∈ D) ∨ (u ∈ D ∧ v ∈ F) then [((D, E, F), f), ((D, E, F), z * f)]
      else [((D, E, F), f)],
     fun u v ↦ by
      simp only [Finset.pair_comm u v, Finset.erase_right_comm, and_comm, or_comm]
      by_cases h1 : v ∈ st.2.1 ∧ u ∈ st.2.2 <;> by_cases h2 : u ∈ st.2.1 ∧ v ∈ st.2.2 <;>
        simp [h1, h2]⟩ e

private lemma bipAddEdge_eq_pair {V : Type*} [DecidableEq V] (u v : V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ) :
    bipAddEdge s(u, v) st f =
      let D := st.1; let E := st.2.1; let F := st.2.2
      let y := MvPolynomial.X (1 : Fin 3); let z := MvPolynomial.X (2 : Fin 3)
      if (u ∈ F ∧ v ∈ E) ∧ (v ∈ F ∧ u ∈ E) then
        [((D, E, F), f), ((D ∪ {u, v}, (E.erase u).erase v, F), y * z * f)]
      else if u ∈ F ∧ v ∈ E then [((D, E, F), f), ((insert v D, E.erase v, F), y * z * f)]
      else if v ∈ F ∧ u ∈ E then [((D, E, F), f), ((insert u D, E.erase u, F), y * z * f)]
      else if (u ∈ F ∧ v ∈ D) ∨ (u ∈ D ∧ v ∈ F) then [((D, E, F), f), ((D, E, F), z * f)]
      else [((D, E, F), f)] := rfl

/-- Simplification of `bipAddEdge s(u, v) st f` when `st.2.1` and `st.2.2` are disjoint. -/
theorem bipAddEdge_mk {V : Type*} [DecidableEq V] (u v : V)
    (st : Finset V × Finset V × Finset V) (f : MvPolynomial (Fin 3) ℤ)
    (hdisj : Disjoint st.2.1 st.2.2) :
    bipAddEdge s(u, v) st f =
      let y := MvPolynomial.X (1 : Fin 3)
      let z := MvPolynomial.X (2 : Fin 3)
      if u ∈ st.2.2 ∧ v ∈ st.2.1 then
        [((st.1, st.2.1, st.2.2), f), ((insert v st.1, st.2.1.erase v, st.2.2), y * z * f)]
      else if v ∈ st.2.2 ∧ u ∈ st.2.1 then
        [((st.1, st.2.1, st.2.2), f), ((insert u st.1, st.2.1.erase u, st.2.2), y * z * f)]
      else if (u ∈ st.2.2 ∧ v ∈ st.1) ∨ (u ∈ st.1 ∧ v ∈ st.2.2) then
        [((st.1, st.2.1, st.2.2), f), ((st.1, st.2.1, st.2.2), z * f)]
      else [((st.1, st.2.1, st.2.2), f)] := by
  rw [bipAddEdge_eq_pair]
  have hnot : ¬ ((u ∈ st.2.2 ∧ v ∈ st.2.1) ∧ (v ∈ st.2.2 ∧ u ∈ st.2.1)) := by
    rintro ⟨⟨huF, _⟩, ⟨_, huE⟩⟩; exact Finset.disjoint_left.mp hdisj huE huF
  simp [hnot]

/-- **Table 9**: composition-order DP system computing the bipartition polynomial
`B(G; x, y, z)`. -/
@[expose] noncomputable def bipartitionDPSystem (V : Type*) [DecidableEq V] :
    CompDPSystem V (Finset V × Finset V × Finset V) (MvPolynomial (Fin 3) ℤ) where
  init := Finsupp.single (∅, ∅, ∅) 1
  addVertex := bipAddVertex
  delVertex := bipDelVertex
  addEdge := bipAddEdge

@[simp] theorem bipartitionDPSystem_init {V : Type*} [DecidableEq V] :
    (bipartitionDPSystem V).init = Finsupp.single (∅, ∅, ∅) 1 := rfl

@[simp] theorem bipartitionDPSystem_addVertex {V : Type*} [DecidableEq V] (v : V) :
    (bipartitionDPSystem V).addVertex v = bipAddVertex v := rfl

@[simp] theorem bipartitionDPSystem_delVertex {V : Type*} [DecidableEq V] (v : V) :
    (bipartitionDPSystem V).delVertex v = bipDelVertex v := rfl

@[simp] theorem bipartitionDPSystem_addEdge {V : Type*} [DecidableEq V] (e : Sym2 V) :
    (bipartitionDPSystem V).addEdge e = bipAddEdge e := rfl

end Table9System

section DPCorrectness

private def seenGraph {V : Type*} (st : CompTrace V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ st.seenEdges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance decidableAdjSeenGraph {V : Type*} [DecidableEq V] (st : CompTrace V) :
    DecidableRel (seenGraph st).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ st.seenEdges))

private def bipState {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) (S : Finset V) (E' : Finset (Sym2 V)) :
    Finset V × Finset V × Finset V :=
  let B := st.activeBag
  ((B \ S) ∩ openNeighborsIn E' S, (B \ S) \ openNeighborsIn E' S, B ∩ S)

private lemma bipState_disjoint_EF {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) (S : Finset V) (E' : Finset (Sym2 V)) :
    Disjoint (bipState st S E').2.1 (bipState st S E').2.2 := by
  rw [Finset.disjoint_left]; intro u huE huF
  simp only [bipState, Finset.mem_sdiff, Finset.mem_inter] at huE huF
  exact huE.1.2 huF.2

private noncomputable def bipWeight {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (E' : Finset (Sym2 V)) : MvPolynomial (Fin 3) ℤ :=
  (MvPolynomial.X 0) ^ S.card * (MvPolynomial.X 1) ^ (openNeighborsIn E' S).card *
    (MvPolynomial.X 2) ^ E'.card

private noncomputable def bipPrefixTable {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) : (Finset V × Finset V × Finset V) →₀ MvPolynomial (Fin 3) ℤ :=
  ∑ S ∈ st.seenVerts.powerset,
    ∑ E' ∈ ((seenGraph st).edgeBoundaryFinset S).powerset,
      Finsupp.single (bipState st S E') (bipWeight S E')

private lemma bipDPSystem_step_addVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {v : V} {rem : List (CompToken V)}
    (hp : ValidPrefix G st (.addVertex v :: rem)) :
    stepDPTable ((bipartitionDPSystem V).addVertex v) (bipPrefixTable st) =
      bipPrefixTable (stepCompTrace st (.addVertex v)) := by
  classical
  have hv_not_seen : v ∉ st.seenVerts := (hp.step).2
  have hv_not_act : v ∉ st.activeBag := fun h ↦ hv_not_seen (hp.active_sub_seen h)
  have hno_edge : ∀ w : V, s(w, v) ∉ st.seenEdges := fun w he ↦
    hv_not_seen (hp.edges_sub_seen _ he v (Sym2.mem_mk_right w v))
  have hbnd_ins : ∀ S : Finset V,
      (seenGraph ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩).edgeBoundaryFinset
        (insert v S) = (seenGraph st).edgeBoundaryFinset S := fun S ↦ by
    ext e; induction e using Sym2.ind with | h a b =>
      rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
      simp only [seenGraph, Finset.mem_insert]
      have hav : s(a, b) ∈ st.seenEdges → a ≠ v := fun he h ↦ hno_edge b (h ▸ Sym2.eq_swap ▸ he)
      have hbv : s(a, b) ∈ st.seenEdges → b ≠ v := fun he h ↦ hno_edge a (h ▸ he)
      exact ⟨fun ⟨⟨hne, he⟩, h⟩ ↦ ⟨⟨hne, he⟩, by simpa [hav he, hbv he] using h⟩,
        fun ⟨⟨hne, he⟩, h⟩ ↦ ⟨⟨hne, he⟩, by simpa [hav he, hbv he] using h⟩⟩
  have hbnd_same : ∀ S : Finset V,
      (seenGraph ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩).edgeBoundaryFinset
        S = (seenGraph st).edgeBoundaryFinset S := fun _ ↦ rfl
  have hopn_ins : ∀ (S : Finset V) (E' : Finset (Sym2 V)),
      E' ∈ ((seenGraph st).edgeBoundaryFinset S).powerset →
      openNeighborsIn E' (insert v S) = openNeighborsIn E' S := fun S E' hE' ↦ by
    rw [Finset.mem_powerset] at hE'; ext w
    simp only [mem_openNeighborsIn, Finset.mem_insert]
    refine ⟨fun ⟨hw, a, ha, he⟩ ↦ ⟨(not_or.mp hw).2, a, ?_, he⟩,
      fun ⟨hw, a, ha, he⟩ ↦ ⟨not_or.mpr ⟨fun h ↦ ?_, hw⟩, a, Or.inr ha, he⟩⟩
    · rcases ha with rfl | haS
      · have he_bnd := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp (hE' he)
        exact absurd (Sym2.eq_swap ▸ he_bnd.1.2) (hno_edge w)
      · exact haS
    · subst h; have he_bnd := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp (hE' he)
      exact hno_edge a he_bnd.1.2
  have hadd_b : ∀ y f₁ f₂, mergePairs (bipAddVertex v y (f₁ + f₂)) =
      mergePairs (bipAddVertex v y f₁) + mergePairs (bipAddVertex v y f₂) := fun y f₁ f₂ ↦ by
    simp only [bipAddVertex, mul_add, Finsupp.single_add, mergePairs_cons, mergePairs_nil,
      add_zero]; ac_rfl
  rw [bipartitionDPSystem_addVertex, bipPrefixTable,
    stepDPTable_sum (bipAddVertex v) (fun _ ↦ by simp) hadd_b,
    bipPrefixTable, stepCompTrace_addVertex, sum_powerset_insert st.seenVerts v hv_not_seen]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hv_not_S : v ∉ S := fun h ↦ hv_not_seen (Finset.mem_powerset.mp hS h)
  rw [stepDPTable_sum (bipAddVertex v) (fun _ ↦ by simp) hadd_b]
  simp only [hbnd_same S, hbnd_ins S, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E' hE' ↦ ?_
  rw [stepDPTable_single (bipAddVertex v) (fun _ ↦ by simp)]
  have hv_not_opn : v ∉ openNeighborsIn E' S := by
    rw [mem_openNeighborsIn]; rintro ⟨_, a, _, he⟩
    exact hno_edge a
      (SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp (Finset.mem_powerset.mp hE' he)).1.2
  have hst1 : bipState ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ S E' =
      ((bipState st S E').1, insert v (bipState st S E').2.1, (bipState st S E').2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext z; simp only [bipState, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_opn]
    · ext z; simp only [bipState, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_S, hv_not_opn]
    · ext z; simp only [bipState, Finset.mem_inter, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_S]
  have hst2 :
      bipState ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ (insert v S) E' =
      ((bipState st S E').1, (bipState st S E').2.1, insert v (bipState st S E').2.2) := by
    rw [bipState, hopn_ins S E' hE']; refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext z; simp only [bipState, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_act]
    · ext z; simp only [bipState, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv, hv_not_act]
    · ext z; simp only [bipState, Finset.mem_inter, Finset.mem_insert]
      by_cases hzv : z = v <;> simp [hzv]
  have hw2 : bipWeight (insert v S) E' = MvPolynomial.X 0 * bipWeight S E' := by
    simp only [bipWeight, Finset.card_insert_of_notMem hv_not_S, hopn_ins S E' hE', pow_succ']; ring
  simp [hst1, hst2, hw2]

private lemma bipDPSystem_step_delVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {v : V} {rem : List (CompToken V)}
    (_ : ValidPrefix G st (.delVertex v :: rem)) :
    stepDPTable ((bipartitionDPSystem V).delVertex v) (bipPrefixTable st) =
      bipPrefixTable (stepCompTrace st (.delVertex v)) := by
  classical
  rw [bipartitionDPSystem_delVertex, bipPrefixTable,
    stepDPTable_sum (bipDelVertex v) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
    bipPrefixTable, stepCompTrace_delVertex]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [stepDPTable_sum (bipDelVertex v) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add])]
  refine Finset.sum_congr rfl fun E' _ ↦ ?_
  rw [stepDPTable_single (bipDelVertex v) (fun _ ↦ by simp)]
  simp only [bipDelVertex_apply, mergePairs_cons, mergePairs_nil, add_zero]; congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (ext u; simp only [bipState, Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff];
      by_cases huv : u = v <;> simp [huv])

private lemma bipDPSystem_addEdge_cross_term {V : Type*} [Fintype V] [DecidableEq V]
    (st : CompTrace V) (S : Finset V) (E_e : Finset (Sym2 V)) (u v : V)
    (hu_act : u ∈ st.activeBag) (hv_act : v ∈ st.activeBag)
    (huS : u ∈ S) (hvS : v ∉ S) (he_not_E' : s(u, v) ∉ E_e) :
    let st' : CompTrace V := ⟨st.seenVerts, st.activeBag, insert s(u, v) st.seenEdges⟩
    mergePairs (bipAddEdge s(u, v) (bipState st S E_e) (bipWeight S E_e)) =
      Finsupp.single (bipState st' S E_e) (bipWeight S E_e) +
        Finsupp.single (bipState st' S (insert s(u, v) E_e))
          (bipWeight S (insert s(u, v) E_e)) := by
  intro st'
  have huF : u ∈ (bipState st S E_e).2.2 := Finset.mem_inter.mpr ⟨hu_act, huS⟩
  have hvF : v ∉ (bipState st S E_e).2.2 := fun h ↦ hvS (Finset.mem_inter.mp h).2
  have hst1 : bipState st' S E_e = bipState st S E_e := rfl
  have hopn_ins : openNeighborsIn (insert s(u, v) E_e) S =
      insert v (openNeighborsIn E_e S) := by
    ext w; simp only [mem_openNeighborsIn, Finset.mem_insert, Sym2.eq_iff]
    refine ⟨fun ⟨hwS, a, haS, he⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases he with (⟨_, h2⟩ | ⟨h1, _⟩) | he
      · exact Or.inl h2
      · exact absurd (h1 ▸ haS) hvS
      · exact Or.inr ⟨hwS, a, haS, he⟩
    · rcases h with rfl | ⟨hwS, a, haS, he⟩
      · exact ⟨hvS, u, huS, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨hwS, a, haS, Or.inr he⟩
  rw [bipAddEdge_mk u v (bipState st S E_e) (bipWeight S E_e) (bipState_disjoint_EF st S E_e)]
  by_cases hv_opn : v ∈ openNeighborsIn E_e S
  · have hvE : v ∉ (bipState st S E_e).2.1 := by simp [bipState, hv_opn]
    have hvD : v ∈ (bipState st S E_e).1 := by simp [bipState, hv_act, hvS, hv_opn]
    have hst2 : bipState st' S (insert s(u, v) E_e) = bipState st S E_e := by
      simp [st', bipState, hopn_ins, Finset.insert_eq_of_mem hv_opn]
    have hw2 : bipWeight S (insert s(u, v) E_e) = MvPolynomial.X 2 * bipWeight S E_e := by
      simp only [bipWeight, hopn_ins, Finset.insert_eq_of_mem hv_opn,
        Finset.card_insert_of_notMem he_not_E', pow_succ']; ring
    simp [huF, hvF, hvE, hvD, hst1, hst2, hw2]
  · have hvE : v ∈ (bipState st S E_e).2.1 := by simp [bipState, hv_act, hvS, hv_opn]
    have hst2 : bipState st' S (insert s(u, v) E_e) =
        (insert v (bipState st S E_e).1, (bipState st S E_e).2.1.erase v,
          (bipState st S E_e).2.2) := by
      simp only [st', bipState, hopn_ins]; refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · ext w; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
        by_cases hwv : w = v <;> simp [hwv, hv_act, hvS]
      · ext w; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
        by_cases hwv : w = v <;> simp [hwv]
    have hw2 : bipWeight S (insert s(u, v) E_e) =
        MvPolynomial.X 1 * MvPolynomial.X 2 * bipWeight S E_e := by
      simp only [bipWeight, hopn_ins, Finset.card_insert_of_notMem hv_opn,
        Finset.card_insert_of_notMem he_not_E', pow_succ']; ring
    simp [huF, hvE, hst1, hst2, hw2]

private lemma bipDPSystem_step_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {st : CompTrace V} {e : Sym2 V}
    {rem : List (CompToken V)} (hp : ValidPrefix G st (.addEdge e :: rem)) :
    stepDPTable ((bipartitionDPSystem V).addEdge e) (bipPrefixTable st) =
      bipPrefixTable (stepCompTrace st (.addEdge e)) := by
  classical
  obtain ⟨_, heG, he_not_seen, he_act⟩ := hp.step
  induction e using Sym2.ind with | h u v =>
    have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp heG)
    have hu_act : u ∈ st.activeBag := he_act u (Sym2.mem_mk_left u v)
    have hv_act : v ∈ st.activeBag := he_act v (Sym2.mem_mk_right u v)
    have hzero_p : ∀ y, mergePairs (bipAddEdge s(u, v) y 0) = 0 := fun y ↦ by
      rw [bipAddEdge_eq_pair]; dsimp only; split_ifs <;> simp
    have hadd_p : ∀ y f₁ f₂, mergePairs (bipAddEdge s(u, v) y (f₁ + f₂)) =
        mergePairs (bipAddEdge s(u, v) y f₁) + mergePairs (bipAddEdge s(u, v) y f₂) := by
      intro y f₁ f₂; simp_rw [bipAddEdge_eq_pair]
      split_ifs <;>
        simp only [mul_add, Finsupp.single_add, mergePairs_cons, mergePairs_nil, add_zero] <;>
        ac_rfl
    rw [bipartitionDPSystem_addEdge, bipPrefixTable,
      stepDPTable_sum (bipAddEdge s(u, v)) hzero_p hadd_p, bipPrefixTable, stepCompTrace_addEdge]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [stepDPTable_sum (bipAddEdge s(u, v)) hzero_p hadd_p]
    by_cases hcross : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)
    · have hbnd_eq : (seenGraph ⟨st.seenVerts, st.activeBag,
          insert s(u, v) st.seenEdges⟩).edgeBoundaryFinset S =
          insert s(u, v) ((seenGraph st).edgeBoundaryFinset S) := by
        ext e'; induction e' using Sym2.ind with | h a b =>
          rw [Finset.mem_insert, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff,
            SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
          simp only [seenGraph, Finset.mem_insert, Sym2.eq_iff]
          refine ⟨fun ⟨⟨hne, he'⟩, hs⟩ ↦ he'.elim Or.inl (fun h ↦ Or.inr ⟨⟨hne, h⟩, hs⟩), ?_⟩
          rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨⟨hne, he'⟩, hs⟩)
          · exact ⟨⟨huv, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩, hcross⟩
          · exact ⟨⟨huv.symm, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩, hcross.symm⟩
          · exact ⟨⟨hne, Or.inr he'⟩, hs⟩
      have he_not_bnd : s(u, v) ∉ (seenGraph st).edgeBoundaryFinset S := by
        rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]; exact fun h ↦ he_not_seen h.1.2
      rw [hbnd_eq, sum_powerset_insert ((seenGraph st).edgeBoundaryFinset S) s(u, v) he_not_bnd]
      refine Finset.sum_congr rfl fun E' hE' ↦ ?_
      have he_not_E' : s(u, v) ∉ E' := fun h ↦ he_not_bnd (Finset.mem_powerset.mp hE' h)
      rw [stepDPTable_single (bipAddEdge s(u, v)) hzero_p]
      rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
      · exact bipDPSystem_addEdge_cross_term st S E' u v hu_act hv_act huS hvS he_not_E'
      · have he_comm : s(u, v) = s(v, u) := Sym2.eq_swap
        have he_not_E'_vu : s(v, u) ∉ E' := he_comm ▸ he_not_E'
        have hstep_vu := bipDPSystem_addEdge_cross_term st S E' v u hv_act hu_act hvS huS
          he_not_E'_vu
        simpa only [← he_comm] using hstep_vu
    · have hbnd_eq : (seenGraph ⟨st.seenVerts, st.activeBag,
          insert s(u, v) st.seenEdges⟩).edgeBoundaryFinset S =
          (seenGraph st).edgeBoundaryFinset S := by
        ext e'; induction e' using Sym2.ind with | h a b =>
          rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff,
            SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
          simp only [seenGraph, Finset.mem_insert, Sym2.eq_iff]
          refine ⟨fun ⟨⟨hne, he'⟩, hs⟩ ↦ he'.elim ?_ (fun h ↦ ⟨⟨hne, h⟩, hs⟩),
            fun ⟨⟨hne, he'⟩, hs⟩ ↦ ⟨⟨hne, Or.inr he'⟩, hs⟩⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact absurd hs hcross
          · exact absurd hs.symm hcross
      simp only [hbnd_eq]; refine Finset.sum_congr rfl fun E' _ ↦ ?_
      rw [stepDPTable_single (bipAddEdge s(u, v)) hzero_p,
        bipAddEdge_mk u v (bipState st S E') (bipWeight S E') (bipState_disjoint_EF st S E')]
      have h1 : ¬ (u ∈ (bipState st S E').2.2 ∧ v ∈ (bipState st S E').2.1) := fun h ↦
        hcross (Or.inl ⟨(Finset.mem_inter.mp h.1).2,
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h.2).1).2⟩)
      have h2 : ¬ (v ∈ (bipState st S E').2.2 ∧ u ∈ (bipState st S E').2.1) := fun h ↦
        hcross (Or.inr ⟨(Finset.mem_inter.mp h.1).2,
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h.2).1).2⟩)
      have h3 : ¬ ((u ∈ (bipState st S E').2.2 ∧ v ∈ (bipState st S E').1) ∨
          (u ∈ (bipState st S E').1 ∧ v ∈ (bipState st S E').2.2)) := by
        rintro (h | h)
        · exact hcross (Or.inl ⟨(Finset.mem_inter.mp h.1).2,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h.2).1).2⟩)
        · exact hcross (Or.inr ⟨(Finset.mem_inter.mp h.2).2,
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h.1).1).2⟩)
      simp only [h1, h2, h3, ↓reduceIte, mergePairs_cons, mergePairs_nil, add_zero]; rfl

/-- **Table 9 DP Correctness**: for any composition order `ord` of a finite simple graph `G`,
executing `bipartitionDPSystem` along `ord` yields the bipartition polynomial `B(G; x, y, z)`
at `(∅, ∅, ∅)`. -/
theorem runCompDP_bipartitionDPSystem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ord : List (CompToken V)}
    (hord : IsCompositionOrder G ord) :
    (runCompDP (bipartitionDPSystem V) ord) (∅, ∅, ∅) = bipartitionPoly G := by
  have hinit : bipPrefixTable (⟨∅, ∅, ∅⟩ : CompTrace V) = (bipartitionDPSystem V).init := by
    simp [bipPrefixTable, bipState, bipWeight, bipartitionDPSystem]
  obtain ⟨st, hfinal, hrun⟩ := runCompDP_fold (bipartitionDPSystem V) bipPrefixTable hinit
    (fun {G'} _ {st'} {tok} {rem} hp ↦ by
      cases tok with
      | addVertex v => exact bipDPSystem_step_addVertex hp
      | delVertex v => exact bipDPSystem_step_delVertex hp
      | addEdge e => exact bipDPSystem_step_addEdge hp)
    hord
  obtain ⟨hseen, hact, hedges⟩ := hfinal.final_eq
  have hG_eq : seenGraph st = G := by
    ext a b; simp only [seenGraph, hedges, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩
  rw [hrun, bipPrefixTable, Finsupp.finsetSum_apply, bipartitionPoly]
  simp only [hseen, hG_eq]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finsupp.finsetSum_apply]
  simp only [bipState, hact, Finset.empty_sdiff, Finset.empty_inter, Finsupp.single_eq_same,
    bipWeight, mul_assoc]
  rw [Finset.mul_sum]

end DPCorrectness

section WorkedExampleFig7

/-- **Figure 7**: complete graph `K_3` on `{v₁, v₂, v₃}` (`0, 1, 2 : Fin 3`). -/
@[expose] def fig7Graph : SimpleGraph (Fin 3) :=
  graphOfEdges 3 [(0, 1), (0, 2), (1, 2)]

instance decidableAdjFig7Graph : DecidableRel fig7Graph.Adj :=
  decidableAdjGraphOfEdges _ _

private lemma fig7Graph_edgeFinset :
    fig7Graph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
  ext e; induction e using Sym2.ind with | h a b => fin_cases a <;> fin_cases b <;> decide

/-- **Section 4.4 composition order of Figure 7**:
`(+v₁, +v₃, {v₁,v₃}, +v₂, {v₁,v₂}, {v₂,v₃}, -v₁, -v₃, -v₂)`. -/
@[expose] def fig7CompOrder : List (CompToken (Fin 3)) :=
  [.addVertex 0, .addVertex 2, .addEdge s(0, 2), .addVertex 1,
   .addEdge s(0, 1), .addEdge s(1, 2), .delVertex 0, .delVertex 2, .delVertex 1]

/-- `fig7CompOrder` is a valid composition order of `fig7Graph` of length `9 = 2·3 + 3`. -/
theorem fig7_isCompositionOrder : IsCompositionOrder fig7Graph fig7CompOrder := by
  have hperm :
      (List.filterMap CompToken.toEdge? fig7CompOrder).Perm fig7Graph.edgeFinset.toList := by
    rw [List.perm_ext_iff_of_nodup (by decide) (Finset.nodup_toList _)]
    intro e; rw [Finset.mem_toList, fig7Graph_edgeFinset]; revert e; decide
  have hlt : ∀ {n x}, fig7CompOrder[n]? = some x → n < 9 := fun {n _} h ↦ by
    by_contra hg; rw [List.getElem?_eq_none (by simp [fig7CompOrder]; omega)] at h; cases h
  rw [isCompositionOrder_iff]
  refine ⟨hperm, fun v ↦ by fin_cases v <;> simp [fig7CompOrder], ?_, ?_⟩
  · intro i e hi u hu
    have hi9 := hlt hi
    interval_cases i <;>
      simp only [fig7CompOrder, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, CompToken.addEdge.injEq, reduceCtorEq] at hi <;>
      subst hi <;> rcases Sym2.mem_iff.mp hu with rfl | rfl <;> refine ⟨?_, ?_⟩
    all_goals first
      | exact ⟨0, by omega, rfl⟩ | exact ⟨1, by omega, rfl⟩ | exact ⟨3, by omega, rfl⟩
      | exact ⟨6, by omega, rfl⟩ | exact ⟨7, by omega, rfl⟩ | exact ⟨8, by omega, rfl⟩
  · intro a c v ha hc
    have ha9 := hlt ha; have hc9 := hlt hc
    fin_cases v <;>
      · interval_cases a <;> simp [fig7CompOrder] at ha
        interval_cases c <;> simp [fig7CompOrder] at hc; omega

private lemma fig7_edgeBoundary_eq (S : Finset (Fin 3)) :
    fig7Graph.edgeBoundaryFinset S =
      ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).filter
        fun e ↦ ∃ a ∈ S, ∃ b ∉ S, e = s(a, b) := by
  ext e; induction e using Sym2.ind with | h a b =>
    rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff, Finset.mem_filter,
      ← fig7Graph_edgeFinset, SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, x, hx, y, hy, he⟩ ↦ ⟨hm, ?_⟩⟩
    · rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨a, ha, b, hb, rfl⟩
      · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩

private noncomputable def bipRow (S : Finset (Fin 3)) : MvPolynomial (Fin 3) ℤ :=
  (MvPolynomial.X 0) ^ S.card *
    ∑ E' ∈ (fig7Graph.edgeBoundaryFinset S).powerset,
      (MvPolynomial.X 1) ^ (openNeighborsIn E' S).card * (MvPolynomial.X 2) ^ E'.card

private lemma bipRow_pair (S : Finset (Fin 3)) (e₁ e₂ : Sym2 (Fin 3)) (hne : e₁ ≠ e₂)
    (hb : fig7Graph.edgeBoundaryFinset S = {e₁, e₂}) (a b₁ b₂ b₁₂ : ℕ) (ha : S.card = a)
    (hn1 : (openNeighborsIn {e₁} S).card = b₁) (hn2 : (openNeighborsIn {e₂} S).card = b₂)
    (hn12 : (openNeighborsIn {e₁, e₂} S).card = b₁₂) :
    bipRow S = (MvPolynomial.X 0) ^ a * (1 + (MvPolynomial.X 1) ^ b₁ * MvPolynomial.X 2 +
      (MvPolynomial.X 1) ^ b₂ * MvPolynomial.X 2 +
      (MvPolynomial.X 1) ^ b₁₂ * (MvPolynomial.X 2) ^ 2) := by
  have hs1 : insert e₁ (∅ : Finset (Sym2 (Fin 3))) = {e₁} := rfl
  have hs2 : insert e₂ (∅ : Finset (Sym2 (Fin 3))) = {e₂} := rfl
  rw [bipRow, ha, hb, sum_powerset_insert {e₂} e₁ (Finset.notMem_singleton.mpr hne), ← hs2,
    sum_powerset_insert ∅ e₂ (Finset.notMem_empty _), Finset.powerset_empty,
    Finset.sum_singleton, hs1, hs2]
  simp only [openNeighborsIn_empty, Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
    mul_one, hn1, hn2, Finset.card_pair hne, hn12]
  ring

private lemma bipRow_one_vertex (S : Finset (Fin 3)) (e₁ e₂ : Sym2 (Fin 3)) (hne : e₁ ≠ e₂)
    (hb : fig7Graph.edgeBoundaryFinset S = {e₁, e₂}) (ha : S.card = 1)
    (hn1 : (openNeighborsIn {e₁} S).card = 1) (hn2 : (openNeighborsIn {e₂} S).card = 1)
    (hn12 : (openNeighborsIn {e₁, e₂} S).card = 2) :
    bipRow S = MvPolynomial.X 0 *
      (1 + 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2) :=
  by rw [bipRow_pair S e₁ e₂ hne hb 1 1 1 2 ha hn1 hn2 hn12]; ring

private lemma bipRow_two_vertices (S : Finset (Fin 3)) (e₁ e₂ : Sym2 (Fin 3)) (hne : e₁ ≠ e₂)
    (hb : fig7Graph.edgeBoundaryFinset S = {e₁, e₂}) (ha : S.card = 2)
    (hn1 : (openNeighborsIn {e₁} S).card = 1) (hn2 : (openNeighborsIn {e₂} S).card = 1)
    (hn12 : (openNeighborsIn {e₁, e₂} S).card = 1) :
    bipRow S = MvPolynomial.X 0 ^ 2 *
      (1 + 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) :=
  by rw [bipRow_pair S e₁ e₂ hne hb 2 1 1 1 ha hn1 hn2 hn12]; ring

/-- **Section 4.4 worked example (`bipartitionPoly`)**:
`B(fig7Graph; x, y, z) = 1 + 3x + 3x^2 + x^3 + 6xyz + 3xy^2z^2 + 6x^2yz + 3x^2yz^2`. -/
theorem fig7_bipartitionPoly :
    bipartitionPoly fig7Graph =
      1 + 3 * MvPolynomial.X 0 + 3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 ^ 3 +
        6 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
  change ∑ S : Finset (Fin 3), bipRow S = _
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hr_empty : bipRow ∅ = 1 := by simp [bipRow]
  have hr_0 := bipRow_one_vertex {0} s(0, 1) s(0, 2) (by decide)
    (by rw [fig7_edgeBoundary_eq]; decide) (by decide) (by decide) (by decide) (by decide)
  have hr_1 := bipRow_one_vertex {1} s(0, 1) s(1, 2) (by decide)
    (by rw [fig7_edgeBoundary_eq]; decide) (by decide) (by decide) (by decide) (by decide)
  have hr_2 := bipRow_one_vertex {2} s(0, 2) s(1, 2) (by decide)
    (by rw [fig7_edgeBoundary_eq]; decide) (by decide) (by decide) (by decide) (by decide)
  have hr_01 := bipRow_two_vertices {0, 1} s(0, 2) s(1, 2) (by decide)
    (by rw [fig7_edgeBoundary_eq]; decide) (by decide) (by decide) (by decide) (by decide)
  have hr_02 := bipRow_two_vertices {0, 2} s(0, 1) s(1, 2) (by decide)
    (by rw [fig7_edgeBoundary_eq]; decide) (by decide) (by decide) (by decide) (by decide)
  have hr_12 := bipRow_two_vertices {1, 2} s(0, 1) s(0, 2) (by decide)
    (by rw [fig7_edgeBoundary_eq]; decide) (by decide) (by decide) (by decide) (by decide)
  have hr_012 : bipRow {0, 1, 2} = MvPolynomial.X 0 ^ 3 := by
    rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide]; simp [bipRow]
  rw [hr_empty, hr_0, hr_1, hr_2, hr_01, hr_02, hr_12, hr_012]; ring

/-- **Table 10 DP verification**: executing `bipartitionDPSystem` along `fig7CompOrder` produces
`1 + 3x + 3x^2 + x^3 + 6xyz + 3xy^2z^2 + 6x^2yz + 3x^2yz^2`. -/
theorem fig7_runCompDP_bipartition :
    (runCompDP (bipartitionDPSystem (Fin 3)) fig7CompOrder) (∅, ∅, ∅) =
      1 + 3 * MvPolynomial.X 0 + 3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 ^ 3 +
        6 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
        6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 := by
  rw [runCompDP_bipartitionDPSystem fig7_isCompositionOrder, fig7_bipartitionPoly]

end WorkedExampleFig7

end Papers.arxiv_2509_16816
