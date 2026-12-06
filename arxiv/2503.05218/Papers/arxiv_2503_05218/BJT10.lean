module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05218.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baber--Johnson--Talbot Tripartite Triangle Density Theorem and Conjecture

This module formalizes the Baber--Johnson--Talbot (2010) tripartite triangle density results cited
in Section 2 (`arxiv.tex:190-199`) of Mingyang Guo and Klas Markström, *Density conditions for $k$
vertex-disjoint triangles in tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`),
strictly under standard Lean axioms:

- `bjt_triangle_density_r1`: for `(α, β, γ) ∈ R1Set`, `TMin α β γ = α + β + γ - 2`
  (`Theorem 2.1`, Part 1).
- `bjt_triangle_density_r2_upper`: for `(α, β, γ) ∈ R2Set`,
  `TMin α β γ ≤ 2 * √(α * β * (1 - γ)) + 2 * γ - 2` (`Theorem 2.1`, Part 2).
- `BJT10TriangleDensityConjecture`: ordered form of `Conjecture 2.1`
  requiring `γ ≤ α` and `γ ≤ β`.
- `tMin_symm_ab`, `tMin_symm_bc`: permutation symmetry of `TMin` in `(α, β, γ)`.
- `literal_bjt_conjecture_counterexample`, `literal_bjt_conjecture_false`: refutation of the
  literal unordered statement of `Conjecture 2.1` (`arxiv.tex:197-199`)
  at `(4/5, 3/5, 4/5) ∈ R2Set`.
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section Helpers

private def triPartEmb (n : ℕ) (p : Fin 3) : Fin n ↪ Fin (3 * n) where
  toFun i := finProdFinEquiv (p, i)
  inj' _ _ h := (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2

private def triPart (n : ℕ) (p : Fin 3) : Finset (Fin (3 * n)) :=
  Finset.univ.map (triPartEmb n p)

private lemma card_triPart (n : ℕ) (p : Fin 3) : (triPart n p).card = n := by
  simp [triPart]

private lemma mem_triPart_iff (n : ℕ) (p : Fin 3) (v : Fin (3 * n)) :
    v ∈ triPart n p ↔ (finProdFinEquiv.symm v).1 = p := by
  simp only [triPart, Finset.mem_map, Finset.mem_univ, true_and, triPartEmb]
  constructor
  · rintro ⟨i, rfl⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (p, i))).1 = p
    rw [finProdFinEquiv.symm_apply_apply]
  · intro hp
    refine ⟨(finProdFinEquiv.symm v).2, ?_⟩
    change finProdFinEquiv (p, (finProdFinEquiv.symm v).2) = v
    conv_rhs => rw [← finProdFinEquiv.apply_symm_apply v]
    exact congrArg finProdFinEquiv (Prod.ext hp.symm rfl)

private lemma eq_finProdFinEquiv_of_fst_eq {n : ℕ} {p : Fin 3} {v : Fin (3 * n)}
    (hp : (finProdFinEquiv.symm v).1 = p) :
    v = finProdFinEquiv (p, (finProdFinEquiv.symm v).2) := by
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply v]
  exact congrArg finProdFinEquiv (Prod.ext hp rfl)

private def triGraph (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop) :
    SimpleGraph (Fin (3 * n)) where
  Adj u v :=
    let x := finProdFinEquiv.symm u
    let y := finProdFinEquiv.symm v
    (x.1 = 0 ∧ y.1 = 1 ∧ ¬ F_AB x.2 y.2) ∨
    (x.1 = 1 ∧ y.1 = 0 ∧ ¬ F_AB y.2 x.2) ∨
    (x.1 = 0 ∧ y.1 = 2 ∧ ¬ F_AC x.2 y.2) ∨
    (x.1 = 2 ∧ y.1 = 0 ∧ ¬ F_AC y.2 x.2) ∨
    (x.1 = 1 ∧ y.1 = 2 ∧ ¬ F_BC x.2 y.2) ∨
    (x.1 = 2 ∧ y.1 = 1 ∧ ¬ F_BC y.2 x.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h | h | h | h | h <;> exact absurd (h.1.symm.trans h.2.1) (by decide)⟩

private lemma triGraph_adj_iff (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop)
    (u v : Fin (3 * n)) :
    (triGraph n F_AB F_AC F_BC).Adj u v ↔
      let x := finProdFinEquiv.symm u
      let y := finProdFinEquiv.symm v
      (x.1 = 0 ∧ y.1 = 1 ∧ ¬ F_AB x.2 y.2) ∨
      (x.1 = 1 ∧ y.1 = 0 ∧ ¬ F_AB y.2 x.2) ∨
      (x.1 = 0 ∧ y.1 = 2 ∧ ¬ F_AC x.2 y.2) ∨
      (x.1 = 2 ∧ y.1 = 0 ∧ ¬ F_AC y.2 x.2) ∨
      (x.1 = 1 ∧ y.1 = 2 ∧ ¬ F_BC x.2 y.2) ∨
      (x.1 = 2 ∧ y.1 = 1 ∧ ¬ F_BC y.2 x.2) :=
  Iff.rfl

private instance instDecidableRelTriGraph (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop)
    [DecidableRel F_AB] [DecidableRel F_AC] [DecidableRel F_BC] :
    DecidableRel (triGraph n F_AB F_AC F_BC).Adj :=
  fun u v ↦ decidable_of_iff _ (triGraph_adj_iff n F_AB F_AC F_BC u v).symm

private lemma triGraph_adj_01 (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop) (i j : Fin n) :
    (triGraph n F_AB F_AC F_BC).Adj
      (finProdFinEquiv (0, i)) (finProdFinEquiv (1, j)) ↔ ¬ F_AB i j := by
  simp [triGraph_adj_iff]

private lemma triGraph_adj_02 (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop) (i k : Fin n) :
    (triGraph n F_AB F_AC F_BC).Adj
      (finProdFinEquiv (0, i)) (finProdFinEquiv (2, k)) ↔ ¬ F_AC i k := by
  simp [triGraph_adj_iff]

private lemma triGraph_adj_12 (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop) (j k : Fin n) :
    (triGraph n F_AB F_AC F_BC).Adj
      (finProdFinEquiv (1, j)) (finProdFinEquiv (2, k)) ↔ ¬ F_BC j k := by
  simp [triGraph_adj_iff]

private lemma triGraph_isTripartiteWith (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop) :
    (triGraph n F_AB F_AC F_BC).IsTripartiteWith
      (triPart n 0) (triPart n 1) (triPart n 2) := by
  rw [SimpleGraph.isTripartiteWith_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun v h0 h1 ↦ by
      rw [mem_triPart_iff] at h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  · exact Finset.disjoint_left.mpr fun v h0 h2 ↦ by
      rw [mem_triPart_iff] at h0 h2; exact absurd (h0.symm.trans h2) (by decide)
  · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rw [mem_triPart_iff] at h1 h2; exact absurd (h1.symm.trans h2) (by decide)
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_triPart_iff]
    have hlt : (finProdFinEquiv.symm v).1.1 < 3 := (finProdFinEquiv.symm v).1.isLt
    rcases (show (finProdFinEquiv.symm v).1.1 = 0 ∨ (finProdFinEquiv.symm v).1.1 = 1 ∨
        (finProdFinEquiv.symm v).1.1 = 2 by omega) with h | h | h
    · exact Or.inl (Or.inl (Fin.ext h))
    · exact Or.inl (Or.inr (Fin.ext h))
    · exact Or.inr (Fin.ext h)
  · intro u hu v hv hadj
    rw [mem_triPart_iff] at hu hv; rw [triGraph_adj_iff] at hadj
    rcases hadj with h | h | h | h | h | h <;> simp_all
  · intro u hu v hv hadj
    rw [mem_triPart_iff] at hu hv; rw [triGraph_adj_iff] at hadj
    rcases hadj with h | h | h | h | h | h <;> simp_all
  · intro u hu v hv hadj
    rw [mem_triPart_iff] at hu hv; rw [triGraph_adj_iff] at hadj
    rcases hadj with h | h | h | h | h | h <;> simp_all

private lemma edgeDensity_triPart_ge {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin (3 * n))) [DecidableRel G.Adj]
    {p q : Fin 3} (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hadj : ∀ i j : Fin n, G.Adj (finProdFinEquiv (p, i)) (finProdFinEquiv (q, j)) ↔ ¬ F i j)
    {ρ : ℝ}
    (hmiss : ((Finset.univ.filter (fun x : Fin n × Fin n ↦ F x.1 x.2)).card : ℝ) ≤
      (1 - ρ) * (n : ℝ) ^ 2) :
    ρ ≤ (G.edgeDensity (triPart n p) (triPart n q) : ℝ) := by
  have hcard : (G.interedges (triPart n p) (triPart n q)).card =
      (Finset.univ.filter (fun x : Fin n × Fin n ↦ ¬ F x.1 x.2)).card := by
    refine Finset.card_bij
      (fun e _ ↦ ((finProdFinEquiv.symm e.1).2, (finProdFinEquiv.symm e.2).2)) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_interedges_iff] at he
      rcases he with ⟨hu, hv, hadj_e⟩
      rw [mem_triPart_iff] at hu hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      set i := (finProdFinEquiv.symm e.1).2
      set j := (finProdFinEquiv.symm e.2).2
      have h1 : e.1 = finProdFinEquiv (p, i) := eq_finProdFinEquiv_of_fst_eq hu
      have h2 : e.2 = finProdFinEquiv (q, j) := eq_finProdFinEquiv_of_fst_eq hv
      rw [h1, h2] at hadj_e
      exact (hadj i j).mp hadj_e
    · intro e₁ he₁ e₂ he₂ h
      rw [SimpleGraph.mem_interedges_iff] at he₁ he₂
      have hu₁ := (mem_triPart_iff n p e₁.1).mp he₁.1
      have hv₁ := (mem_triPart_iff n q e₁.2).mp he₁.2.1
      have hu₂ := (mem_triPart_iff n p e₂.1).mp he₂.1
      have hv₂ := (mem_triPart_iff n q e₂.2).mp he₂.2.1
      exact Prod.ext
        (finProdFinEquiv.symm.injective (Prod.ext (hu₁.trans hu₂.symm) (Prod.ext_iff.mp h).1))
        (finProdFinEquiv.symm.injective (Prod.ext (hv₁.trans hv₂.symm) (Prod.ext_iff.mp h).2))
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(finProdFinEquiv (p, x.1), finProdFinEquiv (q, x.2)), ?_, by simp⟩
      rw [SimpleGraph.mem_interedges_iff, mem_triPart_iff, mem_triPart_iff]
      exact ⟨by simp, by simp, (hadj x.1 x.2).mpr hx.2⟩
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (fun x ↦ F x.1 x.2)
  have huniv : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
  rw [huniv] at hcomp
  have hkeep : ((G.interedges (triPart n p) (triPart n q)).card : ℝ) =
      (n : ℝ) ^ 2 -
        ((Finset.univ.filter (fun x : Fin n × Fin n ↦ F x.1 x.2)).card : ℝ) := by
    rw [hcard]
    have hnat : (Finset.univ.filter (fun x : Fin n × Fin n ↦ ¬ F x.1 x.2)).card +
        (Finset.univ.filter (fun x : Fin n × Fin n ↦ F x.1 x.2)).card = n * n := by
      simpa only [add_comm] using hcomp
    have hr : ((Finset.univ.filter (fun x : Fin n × Fin n ↦ ¬ F x.1 x.2)).card : ℝ) +
        ((Finset.univ.filter (fun x : Fin n × Fin n ↦ F x.1 x.2)).card : ℝ) =
        (n : ℝ) ^ 2 := by
      exact_mod_cast (by simpa [sq] using hnat)
    linarith
  rw [SimpleGraph.edgeDensity_def, card_triPart, card_triPart]
  push_cast
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ (mul_pos hnR hnR)]
  nlinarith

private def triFilter (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop)
    [DecidableRel F_AB] [DecidableRel F_AC] [DecidableRel F_BC] :
    Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t ↦ ¬ F_AB t.1 t.2.1 ∧ ¬ F_AC t.1 t.2.2 ∧ ¬ F_BC t.2.1 t.2.2)

private lemma mem_triFilter_iff (n : ℕ) (F_AB F_AC F_BC : Fin n → Fin n → Prop)
    [DecidableRel F_AB] [DecidableRel F_AC] [DecidableRel F_BC] (t : Fin n × Fin n × Fin n) :
    t ∈ triFilter n F_AB F_AC F_BC ↔ ¬ F_AB t.1 t.2.1 ∧ ¬ F_AC t.1 t.2.2 ∧ ¬ F_BC t.2.1 t.2.2 := by
  simp [triFilter]

private lemma card_cliqueFinset_three_triGraph (n : ℕ)
    (F_AB F_AC F_BC : Fin n → Fin n → Prop)
    [DecidableRel F_AB] [DecidableRel F_AC] [DecidableRel F_BC] :
    ((triGraph n F_AB F_AC F_BC).cliqueFinset 3).card =
      (triFilter n F_AB F_AC F_BC).card := by
  rw [(triGraph_isTripartiteWith n F_AB F_AC F_BC).card_cliqueFinset_three_eq]
  refine Finset.card_bij
    (fun t _ ↦ ((finProdFinEquiv.symm t.1).2, (finProdFinEquiv.symm t.2.1).2,
      (finProdFinEquiv.symm t.2.2).2)) ?_ ?_ ?_
  · intro t ht
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff, mem_triPart_iff, mem_triPart_iff,
      mem_triPart_iff] at ht
    rcases ht with ⟨h0, h1, h2, hab, hbc, hca⟩
    rw [mem_triFilter_iff]
    set i := (finProdFinEquiv.symm t.1).2
    set j := (finProdFinEquiv.symm t.2.1).2
    set k := (finProdFinEquiv.symm t.2.2).2
    have e0 : t.1 = finProdFinEquiv (0, i) := eq_finProdFinEquiv_of_fst_eq h0
    have e1 : t.2.1 = finProdFinEquiv (1, j) := eq_finProdFinEquiv_of_fst_eq h1
    have e2 : t.2.2 = finProdFinEquiv (2, k) := eq_finProdFinEquiv_of_fst_eq h2
    rw [e0, e1] at hab; rw [e0, e2] at hca; rw [e1, e2] at hbc
    exact ⟨(triGraph_adj_01 n F_AB F_AC F_BC i j).mp hab,
      (triGraph_adj_02 n F_AB F_AC F_BC i k).mp hca.symm,
      (triGraph_adj_12 n F_AB F_AC F_BC j k).mp hbc⟩
  · intro t₁ ht₁ t₂ ht₂ h
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff, mem_triPart_iff, mem_triPart_iff,
      mem_triPart_iff] at ht₁ ht₂
    have p1 := (Prod.ext_iff.mp h).1
    have p2 := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1
    have p3 := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    refine Prod.ext
      (finProdFinEquiv.symm.injective (Prod.ext (ht₁.1.trans ht₂.1.symm) p1))
      (Prod.ext
        (finProdFinEquiv.symm.injective (Prod.ext (ht₁.2.1.trans ht₂.2.1.symm) p2))
        (finProdFinEquiv.symm.injective (Prod.ext (ht₁.2.2.1.trans ht₂.2.2.1.symm) p3)))
  · intro t ht
    rw [mem_triFilter_iff] at ht
    refine ⟨(finProdFinEquiv (0, t.1), finProdFinEquiv (1, t.2.1),
      finProdFinEquiv (2, t.2.2)), ?_, by simp⟩
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff, mem_triPart_iff, mem_triPart_iff,
      mem_triPart_iff]
    refine ⟨by simp, by simp, by simp,
      (triGraph_adj_01 n F_AB F_AC F_BC _ _).mpr ht.1,
      (triGraph_adj_12 n F_AB F_AC F_BC _ _).mpr ht.2.2,
      ((triGraph_adj_02 n F_AB F_AC F_BC _ _).mpr ht.2.1).symm⟩

private lemma mem_tripartiteTriangleDensitiesAt_triGraph {n : ℕ} (hn : 0 < n)
    {α β γ : ℝ} (F_AB F_AC F_BC : Fin n → Fin n → Prop)
    [DecidableRel F_AB] [DecidableRel F_AC] [DecidableRel F_BC]
    (hAB : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AB p.1 p.2)).card : ℝ) ≤
      (1 - α) * (n : ℝ) ^ 2)
    (hAC : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AC p.1 p.2)).card : ℝ) ≤
      (1 - β) * (n : ℝ) ^ 2)
    (hBC : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_BC p.1 p.2)).card : ℝ) ≤
      (1 - γ) * (n : ℝ) ^ 2) :
    ((triFilter n F_AB F_AC F_BC).card : ℝ) / ((n : ℝ) ^ 3) ∈
      tripartiteTriangleDensitiesAt n α β γ := by
  let G := triGraph n F_AB F_AC F_BC
  rw [mem_tripartiteTriangleDensitiesAt_iff]
  refine ⟨G, inferInstance, triPart n 0, triPart n 1, triPart n 2,
    triGraph_isTripartiteWith n F_AB F_AC F_BC, card_triPart n 0, card_triPart n 1,
    card_triPart n 2,
    edgeDensity_triPart_ge hn G F_AB (triGraph_adj_01 n F_AB F_AC F_BC) hAB,
    edgeDensity_triPart_ge hn G F_AC (triGraph_adj_02 n F_AB F_AC F_BC) hAC,
    edgeDensity_triPart_ge hn G F_BC (triGraph_adj_12 n F_AB F_AC F_BC) hBC, ?_⟩
  rw [card_cliqueFinset_three_triGraph]

private lemma card_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)).card = m := by
  have hc : (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)).card = (Finset.range m).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro k hk
      exact ⟨⟨k, (Finset.mem_range.mp hk).trans_le hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rwa [Finset.card_range] at hc

private lemma card_filter_ge_sub (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ n - m ≤ i.1)).card = m := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i ↦ i.1 < n - m)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hcomp
  rw [card_filter_lt n (n - m) (Nat.sub_le n m)] at hcomp
  omega

private lemma card_filter_between (n a b : ℕ) (hab : a + b ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < n - b)).card = n - (a + b) := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i ↦ a ≤ i.1 ∧ i.1 < n - b)
  have heq : Finset.univ.filter (fun i : Fin n ↦ ¬ (a ≤ i.1 ∧ i.1 < n - b)) =
      Finset.univ.filter (fun i : Fin n ↦ i.1 < a) ∪
        Finset.univ.filter (fun i : Fin n ↦ n - b ≤ i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.1 < a))
      (Finset.univ.filter (fun i : Fin n ↦ n - b ≤ i.1)) :=
    Finset.disjoint_left.mpr fun i ha hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega
  rw [heq, Finset.card_union_of_disjoint hdisj, card_filter_lt n a (by omega),
    card_filter_ge_sub n b (by omega), Finset.card_univ, Fintype.card_fin] at hcomp
  omega

private lemma one_mem_tripartiteTriangleDensitiesAt {n : ℕ} (hn : 0 < n)
    {α β γ : ℝ} (hα : α ≤ 1) (hβ : β ≤ 1) (hγ : γ ≤ 1) :
    (1 : ℝ) ∈ tripartiteTriangleDensitiesAt n α β γ := by
  have hmiss : ∀ {ρ : ℝ}, ρ ≤ 1 →
      ((Finset.univ.filter (fun _ : Fin n × Fin n ↦ False)).card : ℝ) ≤
        (1 - ρ) * (n : ℝ) ^ 2 := fun hρ ↦ by
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg _)
  have hmem := mem_tripartiteTriangleDensitiesAt_triGraph hn
    (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ _ ↦ False) (hmiss hα) (hmiss hβ) (hmiss hγ)
  have hcard : (triFilter n (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ _ ↦ False)).card =
      n ^ 3 := by
    simp [triFilter, pow_three]
  rw [hcard] at hmem
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast at hmem
  rwa [div_self (pow_ne_zero 3 hn0)] at hmem

private lemma sInf_tripartiteTriangleDensitiesAt_nonneg (n : ℕ) (α β γ : ℝ) :
    0 ≤ sInf (tripartiteTriangleDensitiesAt n α β γ) := by
  by_cases hne : (tripartiteTriangleDensitiesAt n α β γ).Nonempty
  · refine le_csInf hne fun r hr ↦ ?_
    rw [mem_tripartiteTriangleDensitiesAt_iff] at hr
    rcases hr with ⟨G, _, A, B, C, _, _, _, _, _, _, _, rfl⟩
    positivity
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma isBoundedUnder_le_one_of_le_one {α β γ : ℝ}
    (hα : α ≤ 1) (hβ : β ≤ 1) (hγ : γ ≤ 1) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ sInf (tripartiteTriangleDensitiesAt n α β γ)) := by
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  exact csInf_le ⟨0, fun r hr ↦ by
    rw [mem_tripartiteTriangleDensitiesAt_iff] at hr
    rcases hr with ⟨G, _, A, B, C, _, _, _, _, _, _, _, rfl⟩
    positivity⟩ (one_mem_tripartiteTriangleDensitiesAt hn hα hβ hγ)

private lemma tMin_le_of_eventually {α β γ L : ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      ∃ r ∈ tripartiteTriangleDensitiesAt n α β γ, r ≤ L + ε) :
    TMin α β γ ≤ L := by
  rw [tMin_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := h ε hε
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      sInf (tripartiteTriangleDensitiesAt n α β γ) ≤ L + ε := by
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    obtain ⟨r, hr, hrle⟩ := hN n ((le_max_left N 1).trans hn) ((le_max_right N 1).trans hn)
    have hbdd : BddBelow (tripartiteTriangleDensitiesAt n α β γ) := ⟨0, fun x hx ↦ by
      rw [mem_tripartiteTriangleDensitiesAt_iff] at hx
      rcases hx with ⟨G, _, A, B, C, _, _, _, _, _, _, _, rfl⟩
      positivity⟩
    exact (csInf_le hbdd hr).trans hrle
  have hge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ sInf (tripartiteTriangleDensitiesAt n α β γ)) :=
    ⟨(0 : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n : ℕ ↦
      sInf_tripartiteTriangleDensitiesAt_nonneg n α β γ))⟩
  exact Filter.liminf_le_of_le hge fun b hb ↦ by
    obtain ⟨n, hbn, hnu⟩ := (hb.and hle).exists
    exact hbn.trans hnu

private lemma floor_prod_ge {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    p * q * (n : ℝ) ^ 2 - 2 * (n : ℝ) ≤ (⌊p * (n : ℝ)⌋₊ : ℝ) * (⌊q * (n : ℝ)⌋₊ : ℝ) := by
  have hp_le : (⌊p * (n : ℝ)⌋₊ : ℝ) ≤ p * (n : ℝ) := Nat.floor_le (by positivity)
  have hp_lt : p * (n : ℝ) < (⌊p * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_lt : q * (n : ℝ) < (⌊q * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h01 : 0 ≤ (⌊p * (n : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (p * (n : ℝ) - (⌊p * (n : ℝ)⌋₊ : ℝ)) * (q * (n : ℝ)) ≤ 1 * (n : ℝ) := by
    have hqn : q * (n : ℝ) ≤ 1 * (n : ℝ) := by nlinarith only [hq1, h0n]
    have hq0n : 0 ≤ q * (n : ℝ) := mul_nonneg hq0 h0n
    nlinarith only [hp_le, hp_lt, hqn, hq0n]
  have h2 : (⌊p * (n : ℝ)⌋₊ : ℝ) * (q * (n : ℝ) - (⌊q * (n : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) * 1 := by
    have hpn : (⌊p * (n : ℝ)⌋₊ : ℝ) ≤ 1 * (n : ℝ) := by nlinarith only [hp_le, hp1, h0n]
    nlinarith only [h01, hq_lt, hpn]
  nlinarith only [h1, h2]

private lemma floor_prod_le {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (n : ℕ) :
    ((⌊p * (n : ℝ)⌋₊ * ⌊q * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ p * q * (n : ℝ) ^ 2 := by
  have hp := Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg n))
  have hq := Nat.floor_le (mul_nonneg hq0 (Nat.cast_nonneg n))
  have h01 : 0 ≤ (⌊p * (n : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have h02 : 0 ≤ (⌊q * (n : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith only [hp, hq, h01, h02]

end Helpers

section RegionR1

private lemma union_bound_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {n : ℕ} (hn : 0 < n) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n) :
    (G.edgeDensity A B : ℝ) + (G.edgeDensity A C : ℝ) + (G.edgeDensity B C : ℝ) - 2 ≤
      ((G.cliqueFinset 3).card : ℝ) / ((n : ℝ) ^ 3) := by
  rw [hG.card_cliqueFinset_three_eq]
  let miss := (A ×ˢ (B ×ˢ C)) \ G.tripartiteTriangleFinset A B C
  let M_AB := ((A ×ˢ B).filter (fun p ↦ ¬ G.Adj p.1 p.2)) ×ˢ C
  let M_AC := ((A ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2)) ×ˢ B
  let M_BC := A ×ˢ ((B ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2))
  let fAB : (V × V) × V ↪ V × V × V :=
    ⟨fun p ↦ (p.1.1, p.1.2, p.2), fun x y h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2⟩
  let fAC : (V × V) × V ↪ V × V × V :=
    ⟨fun p ↦ (p.1.1, p.2, p.1.2), fun x y h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1⟩
  have hsub : miss ⊆ M_AB.map fAB ∪ M_AC.map fAC ∪ M_BC := fun t ht ↦ by
    rcases Finset.mem_sdiff.mp ht with ⟨htprod, hntri⟩
    rcases Finset.mem_product.mp htprod with ⟨ht1, ht23⟩
    rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at hntri
    by_cases h12 : G.Adj t.1 t.2.1
    · by_cases h23 : G.Adj t.2.1 t.2.2
      · have h13 : ¬ G.Adj t.1 t.2.2 := fun h ↦ hntri ⟨ht1, ht2, ht3, h12, h23, h.symm⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨((t.1, t.2.2), t.2.1), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ht1, ht3⟩, h13⟩, ht2⟩, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ht1, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ht2, ht3⟩, h23⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨((t.1, t.2.1), t.2.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ht1, ht2⟩, h12⟩, ht3⟩, rfl⟩))
  have hmiss_le : miss.card ≤ M_AB.card + M_AC.card + M_BC.card := by
    have hc := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (M_AB.map fAB ∪ M_AC.map fAC) M_BC
    have hu2 := Finset.card_union_le (M_AB.map fAB) (M_AC.map fAC)
    rw [Finset.card_map, Finset.card_map] at hu2
    omega
  have hsum_tri : (G.tripartiteTriangleFinset A B C).card + miss.card = n ^ 3 := by
    have htri_sub : G.tripartiteTriangleFinset A B C ⊆ A ×ˢ (B ×ˢ C) := fun t ht ↦ by
      rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at ht
      exact Finset.mem_product.mpr ⟨ht.1, Finset.mem_product.mpr ⟨ht.2.1, ht.2.2.1⟩⟩
    have hs := Finset.card_sdiff_add_card_inter
      (A ×ˢ (B ×ˢ C)) (G.tripartiteTriangleFinset A B C)
    have hprod : (A ×ˢ (B ×ˢ C)).card = n ^ 3 := by
      rw [Finset.card_product, Finset.card_product, hA, hB, hC]; ring
    rw [Finset.inter_eq_right.mpr htri_sub, hprod] at hs
    change miss.card + (G.tripartiteTriangleFinset A B C).card = n ^ 3 at hs
    omega
  have hpair : ∀ X Y : Finset V, X.card = n → Y.card = n →
      ((X ×ˢ Y).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card + (G.interedges X Y).card = n * n :=
    fun X Y hX hY ↦ by
      have hc := Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
        (fun p : V × V ↦ G.Adj p.1 p.2)
      rw [← SimpleGraph.interedges_def, Finset.card_product, hX, hY] at hc
      omega
  have hnat : ((G.interedges A B).card + (G.interedges A C).card +
      (G.interedges B C).card) * n ≤ 2 * n ^ 3 + (G.tripartiteTriangleFinset A B C).card := by
    have hc1 := hpair A B hA hB; have hc2 := hpair A C hA hC; have hc3 := hpair B C hB hC
    have hm1 : M_AB.card = ((A ×ˢ B).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card * n := by
      rw [Finset.card_product, hC]
    have hm2 : M_AC.card = ((A ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card * n := by
      rw [Finset.card_product, hB]
    have hm3 : M_BC.card = n * ((B ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card := by
      rw [Finset.card_product, hA]
    nlinarith only [hmiss_le, hsum_tri, hc1, hc2, hc3, hm1, hm2, hm3]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def,
    hA, hB, hC]
  push_cast
  have hnatR : (((G.interedges A B).card : ℝ) + ((G.interedges A C).card : ℝ) +
      ((G.interedges B C).card : ℝ)) * (n : ℝ) ≤
      2 * (n : ℝ) ^ 3 + ((G.tripartiteTriangleFinset A B C).card : ℝ) := by
    exact_mod_cast hnat
  rw [le_div_iff₀ (pow_pos hnR 3)]
  have hid : ((G.interedges A B).card / ((n : ℝ) * n) +
      (G.interedges A C).card / ((n : ℝ) * n) +
      (G.interedges B C).card / ((n : ℝ) * n) - 2) * (n : ℝ) ^ 3 =
      ((G.interedges A B).card + (G.interedges A C).card +
        (G.interedges B C).card) * (n : ℝ) - 2 * (n : ℝ) ^ 3 := by
    field_simp [hnR.ne']
  linarith

private lemma rSet_pos_of_mem {α β γ : ℝ} (h : (α, β, γ) ∈ RSet) :
    0 < α ∧ 0 < β ∧ 0 < γ := by
  rw [mem_rSet_iff, isCyclicTriple_iff] at h
  rcases h with ⟨hα0, hα1, hβ0, hβ1, hγ0, hγ1, hc1, hc2, hc3⟩
  refine ⟨?_, ?_, ?_⟩ <;> by_contra! hle
  · have hαeq : α = 0 := le_antisymm hle hα0
    subst hαeq; linarith
  · have hβeq : β = 0 := le_antisymm hle hβ0
    subst hβeq; linarith
  · have hγeq : γ = 0 := le_antisymm hle hγ0
    subst hγeq; linarith

private lemma r1_upper_witness {α β γ : ℝ} (h : (α, β, γ) ∈ R1Set) {n : ℕ} (hn : 0 < n) :
    ∃ r ∈ tripartiteTriangleDensitiesAt n α β γ,
      r ≤ α + β + γ - 2 + 6 / (n : ℝ) := by
  have hR := h
  rw [mem_r1Set_iff] at hR
  obtain ⟨hα_pos, hβ_pos, hγ_pos⟩ := rSet_pos_of_mem hR.1
  rw [mem_rSet_iff, isCyclicTriple_iff] at hR
  rcases hR with ⟨⟨_, hα1, _, hβ1, _, hγ1, hc1, _, hc3⟩, hΔ⟩
  rw [deltaTri_def] at hΔ
  let z₀ := (α - β + γ) / (2 * α)
  have hz_low : 1 - β < z₀ := by
    have h0 : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (by linarith) (by linarith)
    have hlt : (1 - β) * (2 * α) < α - β + γ := by nlinarith only [hc1, h0]
    exact (lt_div_iff₀ (by positivity)).mpr hlt
  have hz_high : z₀ < γ := by
    have h0 : 0 ≤ (1 - α) * (1 - γ) := mul_nonneg (by linarith) (by linarith)
    have hlt : α - β + γ < γ * (2 * α) := by nlinarith only [hc3, h0]
    exact (div_lt_iff₀ (by positivity)).mpr hlt
  have hz0_pos : 0 < z₀ := lt_of_le_of_lt (by linarith) hz_low
  have hz0_lt1 : z₀ < 1 := lt_of_lt_of_le hz_high hγ1
  let x := 1 - (1 - β) / z₀
  let y := 1 - (1 - γ) / (1 - z₀)
  have hx_pos : 0 < x := by
    have : (1 - β) / z₀ < 1 := (div_lt_one hz0_pos).mpr hz_low
    linarith
  have hx_le1 : x ≤ 1 := by
    have : 0 ≤ (1 - β) / z₀ := div_nonneg (by linarith) hz0_pos.le
    linarith
  have hy_pos : 0 < y := by
    have : (1 - γ) / (1 - z₀) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hy_le1 : y ≤ 1 := by
    have : 0 ≤ (1 - γ) / (1 - z₀) := div_nonneg (by linarith) (by linarith)
    linarith
  let x' := (1 - α) / y
  have hx'_nn : 0 ≤ x' := div_nonneg (by linarith) hy_pos.le
  have hx'_le_x : x' ≤ x := by
    refine (div_le_iff₀ hy_pos).mpr ?_
    have hz1 : 1 - z₀ ≠ 0 := by linarith
    have halg : (z₀ - (1 - β)) * (γ - z₀) - (1 - α) * z₀ * (1 - z₀) =
        (α ^ 2 + β ^ 2 + γ ^ 2 - 2 * α * β - 2 * α * γ - 2 * β * γ +
          4 * α * β * γ) / (4 * α) := by
      dsimp only [z₀]; field_simp [hα_pos.ne']; ring
    have hdiff : x * y - (1 - α) =
        ((z₀ - (1 - β)) * (γ - z₀) - (1 - α) * z₀ * (1 - z₀)) / (z₀ * (1 - z₀)) := by
      dsimp only [x, y]; field_simp [hz0_pos.ne', hz1]; ring
    have hnn : 0 ≤ ((z₀ - (1 - β)) * (γ - z₀) - (1 - α) * z₀ * (1 - z₀)) /
        (z₀ * (1 - z₀)) := by
      rw [halg]
      exact div_nonneg (div_nonneg hΔ (by positivity)) (mul_pos hz0_pos (by linarith)).le
    linarith only [hdiff, hnn]
  have hx'_le1 : x' ≤ 1 := hx'_le_x.trans hx_le1
  have hx'y : x' * y = 1 - α := by dsimp only [x']; field_simp [hy_pos.ne']
  have hxz : (1 - x) * z₀ = 1 - β := by dsimp only [x]; field_simp [hz0_pos.ne']; ring
  have hyz : (1 - y) * (1 - z₀) = 1 - γ := by
    have hz1 : 1 - z₀ ≠ 0 := by linarith
    dsimp only [y]; field_simp [hz1]; ring
  let a₁ := ⌊x' * (n : ℝ)⌋₊
  let a₂ := ⌊(1 - x) * (n : ℝ)⌋₊
  let b₁ := ⌊y * (n : ℝ)⌋₊
  let b₂ := ⌊(1 - y) * (n : ℝ)⌋₊
  let c₁ := ⌊z₀ * (n : ℝ)⌋₊
  let c₂ := ⌊(1 - z₀) * (n : ℝ)⌋₊
  have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha_sum : a₁ + a₂ ≤ n := by
    have h1 : (a₁ : ℝ) ≤ x' * n := Nat.floor_le (by positivity)
    have h2 : (a₂ : ℝ) ≤ (1 - x) * n := Nat.floor_le (mul_nonneg (by linarith) h0n)
    exact Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith only [h1, h2, hx'_le_x, h0n])
  have hb_sum : b₁ + b₂ ≤ n := by
    have h1 : (b₁ : ℝ) ≤ y * n := Nat.floor_le (by positivity)
    have h2 : (b₂ : ℝ) ≤ (1 - y) * n := Nat.floor_le (mul_nonneg (by linarith) h0n)
    exact Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith only [h1, h2])
  have hc_sum : c₁ + c₂ ≤ n := by
    have h1 : (c₁ : ℝ) ≤ z₀ * n := Nat.floor_le (by positivity)
    have h2 : (c₂ : ℝ) ≤ (1 - z₀) * n := Nat.floor_le (mul_nonneg (by linarith) h0n)
    exact Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith only [h1, h2])
  let F_AB : Fin n → Fin n → Prop := fun i j ↦ i.1 < a₁ ∧ j.1 < b₁
  let F_AC : Fin n → Fin n → Prop := fun i k ↦ n - a₂ ≤ i.1 ∧ k.1 < c₁
  let F_BC : Fin n → Fin n → Prop := fun j k ↦ n - b₂ ≤ j.1 ∧ n - c₂ ≤ k.1
  have hmAB : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AB p.1 p.2)).card : ℝ) ≤
      (1 - α) * (n : ℝ) ^ 2 := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AB p.1 p.2) =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < a₁) ×ˢ
          Finset.univ.filter (fun j : Fin n ↦ j.1 < b₁) := by
      ext p; simp [F_AB]
    rw [heq, Finset.card_product, card_filter_lt n a₁ (by omega),
      card_filter_lt n b₁ (by omega), ← hx'y]
    exact floor_prod_le hx'_nn hy_pos.le n
  have hmAC : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AC p.1 p.2)).card : ℝ) ≤
      (1 - β) * (n : ℝ) ^ 2 := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AC p.1 p.2) =
        Finset.univ.filter (fun i : Fin n ↦ n - a₂ ≤ i.1) ×ˢ
          Finset.univ.filter (fun k : Fin n ↦ k.1 < c₁) := by
      ext p; simp [F_AC]
    rw [heq, Finset.card_product, card_filter_ge_sub n a₂ (by omega),
      card_filter_lt n c₁ (by omega), ← hxz]
    exact floor_prod_le (by linarith) hz0_pos.le n
  have hmBC : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_BC p.1 p.2)).card : ℝ) ≤
      (1 - γ) * (n : ℝ) ^ 2 := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ F_BC p.1 p.2) =
        Finset.univ.filter (fun j : Fin n ↦ n - b₂ ≤ j.1) ×ˢ
          Finset.univ.filter (fun k : Fin n ↦ n - c₂ ≤ k.1) := by
      ext p; simp [F_BC]
    rw [heq, Finset.card_product, card_filter_ge_sub n b₂ (by omega),
      card_filter_ge_sub n c₂ (by omega), ← hyz]
    exact floor_prod_le (by linarith) (by linarith) n
  let B_AB : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ.filter (fun i : Fin n ↦ i.1 < a₁)) ×ˢ
      ((Finset.univ.filter (fun j : Fin n ↦ j.1 < b₁)) ×ˢ Finset.univ)
  let B_AC : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ.filter (fun i : Fin n ↦ n - a₂ ≤ i.1)) ×ˢ
      (Finset.univ ×ˢ (Finset.univ.filter (fun k : Fin n ↦ k.1 < c₁)))
  let B_BC : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ ×ˢ ((Finset.univ.filter (fun j : Fin n ↦ n - b₂ ≤ j.1)) ×ˢ
      (Finset.univ.filter (fun k : Fin n ↦ n - c₂ ≤ k.1)))
  have htri_eq : triFilter n F_AB F_AC F_BC = Finset.univ \ (B_AB ∪ B_AC ∪ B_BC) := by
    ext t
    simp only [mem_triFilter_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product, Finset.mem_filter, B_AB, B_AC, B_BC, F_AB, F_AC, F_BC]
    tauto
  have hdisj12 : Disjoint B_AB B_AC := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      B_AB, B_AC] at h1 h2; omega
  have hdisj13 : Disjoint B_AB B_BC := Finset.disjoint_left.mpr fun t h1 h3 ↦ by
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      B_AB, B_BC] at h1 h3; omega
  have hdisj23 : Disjoint B_AC B_BC := Finset.disjoint_left.mpr fun t h2 h3 ↦ by
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      B_AC, B_BC] at h2 h3; omega
  have hB_card : (B_AB ∪ B_AC ∪ B_BC).card =
      a₁ * b₁ * n + a₂ * c₁ * n + b₂ * c₂ * n := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12]
    have c1 : B_AB.card = a₁ * b₁ * n := by
      simp only [B_AB, Finset.card_product, card_filter_lt n a₁ (by omega),
        card_filter_lt n b₁ (by omega), Finset.card_univ, Fintype.card_fin]; ring
    have c2 : B_AC.card = a₂ * c₁ * n := by
      simp only [B_AC, Finset.card_product, card_filter_ge_sub n a₂ (by omega),
        card_filter_lt n c₁ (by omega), Finset.card_univ, Fintype.card_fin]; ring
    have c3 : B_BC.card = b₂ * c₂ * n := by
      simp only [B_BC, Finset.card_product, card_filter_ge_sub n b₂ (by omega),
        card_filter_ge_sub n c₂ (by omega), Finset.card_univ, Fintype.card_fin]; ring
    rw [c1, c2, c3]
  have htri_nat : (triFilter n F_AB F_AC F_BC).card =
      n ^ 3 - (a₁ * b₁ * n + a₂ * c₁ * n + b₂ * c₂ * n) := by
    rw [htri_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hB_card, pow_three]
  have hB_le_n3 : a₁ * b₁ * n + a₂ * c₁ * n + b₂ * c₂ * n ≤ n ^ 3 := by
    have := Finset.card_le_univ (B_AB ∪ B_AC ∪ B_BC)
    rw [hB_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
    simpa [pow_three] using this
  have htri_real : ((triFilter n F_AB F_AC F_BC).card : ℝ) ≤
      (α + β + γ - 2) * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 := by
    rw [htri_nat, Nat.cast_sub hB_le_n3]
    have g1 := floor_prod_ge hx'_nn hx'_le1 hy_pos.le hy_le1 n
    have g2 := floor_prod_ge (by linarith : 0 ≤ 1 - x) (by linarith) hz0_pos.le hz0_lt1.le n
    have g3 := floor_prod_ge (by linarith : 0 ≤ 1 - y) (by linarith)
      (by linarith : 0 ≤ 1 - z₀) (by linarith) n
    rw [hx'y] at g1; rw [hxz] at g2; rw [hyz] at g3
    push_cast
    nlinarith only [g1, g2, g3, h0n]
  refine ⟨((triFilter n F_AB F_AC F_BC).card : ℝ) / ((n : ℝ) ^ 3),
    mem_tripartiteTriangleDensitiesAt_triGraph hn F_AB F_AC F_BC hmAB hmAC hmBC, ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (pow_pos hnR 3)]
  have hid : (α + β + γ - 2 + 6 / (n : ℝ)) * (n : ℝ) ^ 3 =
      (α + β + γ - 2) * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 := by
    field_simp [hnR.ne']
  linarith only [htri_real, hid]

/-- **Baber--Johnson--Talbot (2010), Part 1 (`Theorem 2.1`,
`arxiv.tex:194-195`)**: on `R₁`, `T_min(α, β, γ) = α + β + γ - 2`. -/
theorem bjt_triangle_density_r1 {α β γ : ℝ} (h : (α, β, γ) ∈ R1Set) :
    TMin α β γ = α + β + γ - 2 := by
  have hR := (mem_r1Set_iff α β γ).mp h
  have hR1 := (mem_rSet_iff α β γ).mp hR.1
  have hle : α + β + γ - 2 ≤ TMin α β γ := by
    rw [tMin_def]
    refine Filter.le_liminf_of_le
      (isBoundedUnder_le_one_of_le_one hR1.2.1 hR1.2.2.2.1 hR1.2.2.2.2.2.1).isCoboundedUnder_ge ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    refine le_csInf
      ⟨1, one_mem_tripartiteTriangleDensitiesAt hn hR1.2.1 hR1.2.2.2.1 hR1.2.2.2.2.2.1⟩ ?_
    intro r hr
    rw [mem_tripartiteTriangleDensitiesAt_iff] at hr
    rcases hr with ⟨G, _, A, B, C, hG, hA, hB, hC, hab, hac, hbc, rfl⟩
    have hub := union_bound_triangles G hG hn hA hB hC
    linarith
  have hge : TMin α β γ ≤ α + β + γ - 2 := by
    refine tMin_le_of_eventually fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    refine ⟨N, fun n hnN hn1 ↦ ?_⟩
    obtain ⟨r, hr, hrle⟩ := r1_upper_witness h hn1
    have h6 : 6 / (n : ℝ) ≤ ε := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hN' : 6 / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hnN)
      exact (div_le_iff₀ hnR).mpr (by nlinarith [(div_lt_iff₀ hε).mp hN'])
    exact ⟨r, hr, hrle.trans (by linarith)⟩
  exact le_antisymm hge hle

end RegionR1

section RegionR2

private lemma r2_witness_bounds {α β γ : ℝ} (h : (α, β, γ) ∈ R2Set) :
    0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < γ ∧ γ < 1 ∧
      α * β + γ > 1 ∧ β * γ + α > 1 ∧ γ * α + β > 1 ∧ deltaTri α β γ < 0 := by
  have h2 := (mem_r2Set_iff α β γ).mp h
  obtain ⟨hα0, hβ0, hγ0⟩ := rSet_pos_of_mem h2.1
  have h1 := (mem_rSet_iff α β γ).mp h2.1
  rw [isCyclicTriple_iff] at h1
  rcases h1 with ⟨_, hα1, _, hβ1, _, hγ1, hc1, hc2, hc3⟩
  have hγ_lt : γ < 1 := by
    by_contra! hge
    have hγeq : γ = 1 := le_antisymm hγ1 hge
    have hΔ := h2.2
    rw [deltaTri_def, hγeq] at hΔ
    have hsq : (α + β - 1) ^ 2 =
        α ^ 2 + β ^ 2 + 1 ^ 2 - 2 * α * β - 2 * α * 1 - 2 * β * 1 + 4 * α * β * 1 := by ring
    linarith [sq_nonneg (α + β - 1)]
  exact ⟨hα0, hα1, hβ0, hβ1, hγ0, hγ_lt, hc1, hc2, hc3, h2.2⟩

private lemma r2_upper_witness {α β γ : ℝ} (h : (α, β, γ) ∈ R2Set) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      ∃ r ∈ tripartiteTriangleDensitiesAt n α β γ,
        r ≤ 2 * √(α * β * (1 - γ)) + 2 * γ - 2 + 4 / (n : ℝ) := by
  obtain ⟨hα0, hα1, hβ0, hβ1, _, hγ1, hc1, hc2, hc3, hΔ⟩ := r2_witness_bounds h
  rw [deltaTri_def] at hΔ
  let u := √(α * (1 - γ) / β)
  let v := √(β * (1 - γ) / α)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos (mul_pos hα0 (sub_pos.mpr hγ1)) hβ0)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos (mul_pos hβ0 (sub_pos.mpr hγ1)) hα0)
  have hu_lt1 : u < 1 := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    rw [one_pow, div_lt_one hβ0]
    nlinarith only [hα1, hc3]
  have hv_lt1 : v < 1 := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    rw [one_pow, div_lt_one hα0]
    nlinarith only [hβ1, hc2]
  have hv_lt_β : v < β := by
    have hsq : v ^ 2 < β ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      rw [div_lt_iff₀ hα0]
      nlinarith only [hβ0, hc1]
    nlinarith only [hv_pos, hβ0, hsq]
  have hu_lt_α : u < α := by
    have hsq : u ^ 2 < α ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      rw [div_lt_iff₀ hβ0]
      nlinarith only [hα0, hc1]
    nlinarith only [hu_pos, hα0, hsq]
  let x := 1 - (1 - β) / (1 - v)
  let y := 1 - (1 - α) / (1 - u)
  have hx_pos : 0 < x := by
    have : (1 - β) / (1 - v) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hx_le1 : x ≤ 1 := by
    have : 0 ≤ (1 - β) / (1 - v) := div_nonneg (by linarith) (by linarith)
    linarith
  have hy_pos : 0 < y := by
    have : (1 - α) / (1 - u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hy_le1 : y ≤ 1 := by
    have : 0 ≤ (1 - α) / (1 - u) := div_nonneg (by linarith) (by linarith)
    linarith
  have huv : u * v = 1 - γ := by
    dsimp only [u, v]
    rw [← Real.sqrt_mul (by positivity)]
    have heq : α * (1 - γ) / β * (β * (1 - γ) / α) = (1 - γ) ^ 2 := by
      field_simp [hα0.ne', hβ0.ne']
    rw [heq, Real.sqrt_sq (by linarith)]
  have hβu : β * u = √(α * β * (1 - γ)) := by
    calc β * u = √(β ^ 2) * √(α * (1 - γ) / β) := by rw [Real.sqrt_sq hβ0.le]
      _ = √(β ^ 2 * (α * (1 - γ) / β)) := (Real.sqrt_mul (sq_nonneg β) _).symm
      _ = √(α * β * (1 - γ)) := by congr 1; field_simp [hβ0.ne']
  have hαv : α * v = √(α * β * (1 - γ)) := by
    calc α * v = √(α ^ 2) * √(β * (1 - γ) / α) := by rw [Real.sqrt_sq hα0.le]
      _ = √(α ^ 2 * (β * (1 - γ) / α)) := (Real.sqrt_mul (sq_nonneg α) _).symm
      _ = √(α * β * (1 - γ)) := by congr 1; field_simp [hα0.ne']
  have hxy_lt1 : x + y < 1 := by
    have hsq_lt : (α + β - γ) ^ 2 < (2 * √(α * β * (1 - γ))) ^ 2 := by
      have hs : (2 * √(α * β * (1 - γ))) ^ 2 = 4 * α * β * (1 - γ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hid : (α + β - γ) ^ 2 - 4 * α * β * (1 - γ) =
          α ^ 2 + β ^ 2 + γ ^ 2 - 2 * α * β - 2 * α * γ - 2 * β * γ + 4 * α * β * γ := by
        ring
      linarith only [hs, hid, hΔ]
    have hroot : α + β - γ < 2 * √(α * β * (1 - γ)) := by
      have hnn : 0 ≤ 2 * √(α * β * (1 - γ)) := by positivity
      by_contra! hle
      nlinarith only [hnn, hle, hsq_lt]
    have hden : 0 < (1 - u) * (1 - v) := mul_pos (by linarith) (by linarith)
    have hdiff : (1 - x) + (1 - y) - 1 =
        (2 * √(α * β * (1 - γ)) - (α + β - γ)) / ((1 - u) * (1 - v)) := by
      have hu1 : 1 - u ≠ 0 := by linarith
      have hv1 : 1 - v ≠ 0 := by linarith
      have hid : (1 - x) + (1 - y) - 1 =
          (β * u + α * v - u * v - α - β + 1) / ((1 - u) * (1 - v)) := by
        dsimp only [x, y]; field_simp [hu1, hv1]; ring
      rw [hid, hβu, hαv, huv]; ring_nf
    have hpos : 0 < (1 - x) + (1 - y) - 1 := by
      rw [hdiff]; exact div_pos (by linarith) hden
    linarith only [hpos]
  have h1y1u : (1 - y) * (1 - u) = 1 - α := by
    have hu1 : 1 - u ≠ 0 := by linarith
    dsimp only [y]; field_simp [hu1]; ring
  have h1x1v : (1 - x) * (1 - v) = 1 - β := by
    have hv1 : 1 - v ≠ 0 := by linarith
    dsimp only [x]; field_simp [hv1]; ring
  have htri_id : x * u * (1 - v) + y * (1 - u) * v = 2 * √(α * β * (1 - γ)) + 2 * γ - 2 := by
    have hu1 : 1 - u ≠ 0 := by linarith
    have hv1 : 1 - v ≠ 0 := by linarith
    have hx_mul : x * (1 - v) = β - v := by dsimp only [x]; field_simp [hv1]; ring
    have hy_mul : y * (1 - u) = α - u := by dsimp only [y]; field_simp [hu1]; ring
    calc x * u * (1 - v) + y * (1 - u) * v
        = (x * (1 - v)) * u + (y * (1 - u)) * v := by ring
      _ = (β - v) * u + (α - u) * v := by rw [hx_mul, hy_mul]
      _ = β * u + α * v - 2 * (u * v) := by ring
      _ = 2 * √(α * β * (1 - γ)) + 2 * γ - 2 := by rw [hβu, hαv, huv]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - x - y))
  refine ⟨N, fun n hnN hn1 ↦ ?_⟩
  have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_big : 2 < (1 - x - y) * (n : ℝ) := by
    have hlt : 2 / (1 - x - y) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hnN)
    have hlt' := (div_lt_iff₀ (by linarith only [hxy_lt1])).mp hlt
    linarith only [hlt']
  let mx := ⌊(1 - x) * (n : ℝ)⌋₊
  let my := ⌊(1 - y) * (n : ℝ)⌋₊
  let a₁ := n - mx
  let a₂ := n - my
  let b₁ := ⌊u * (n : ℝ)⌋₊
  let b₂ := ⌊(1 - u) * (n : ℝ)⌋₊
  let c₁ := ⌊v * (n : ℝ)⌋₊
  let c₂ := ⌊(1 - v) * (n : ℝ)⌋₊
  have hmx_le : mx ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (mul_nonneg (by linarith) h0n)).trans (by nlinarith only [hx_pos, h0n]))
  have hmy_le : my ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (mul_nonneg (by linarith) h0n)).trans (by nlinarith only [hy_pos, h0n]))
  have hmx_my : n ≤ mx + my := by
    have h1 : (1 - x) * (n : ℝ) < (mx : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 - y) * (n : ℝ) < (my : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : (n : ℝ) < (mx : ℝ) + (my : ℝ) := by nlinarith only [h1, h2, hn_big]
    exact (Nat.cast_lt (α := ℝ).mp (by push_cast; exact hlt)).le
  have ha_sum : a₁ + a₂ ≤ n := by omega
  have hb_sum : b₁ + b₂ ≤ n := by
    have h1 : (b₁ : ℝ) ≤ u * n := Nat.floor_le (by positivity)
    have h2 : (b₂ : ℝ) ≤ (1 - u) * n := Nat.floor_le (mul_nonneg (by linarith) h0n)
    exact Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith only [h1, h2])
  have hc_sum : c₁ + c₂ ≤ n := by
    have h1 : (c₁ : ℝ) ≤ v * n := Nat.floor_le (by positivity)
    have h2 : (c₂ : ℝ) ≤ (1 - v) * n := Nat.floor_le (mul_nonneg (by linarith) h0n)
    exact Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith only [h1, h2])
  have hb_cov : n - (b₁ + b₂) ≤ 1 := by
    have h1 : u * (n : ℝ) < (b₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 - u) * (n : ℝ) < (b₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : (n : ℝ) < (b₁ : ℝ) + (b₂ : ℝ) + 2 := by nlinarith only [h1, h2]
    have hltN : n < b₁ + b₂ + 2 := Nat.cast_lt (α := ℝ).mp (by push_cast; exact hlt)
    omega
  have hc_cov : n - (c₁ + c₂) ≤ 1 := by
    have h1 : v * (n : ℝ) < (c₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 - v) * (n : ℝ) < (c₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : (n : ℝ) < (c₁ : ℝ) + (c₂ : ℝ) + 2 := by nlinarith only [h1, h2]
    have hltN : n < c₁ + c₂ + 2 := Nat.cast_lt (α := ℝ).mp (by push_cast; exact hlt)
    omega
  let F_AB : Fin n → Fin n → Prop := fun i j ↦ i.1 < n - a₂ ∧ n - b₂ ≤ j.1
  let F_AC : Fin n → Fin n → Prop := fun i k ↦ a₁ ≤ i.1 ∧ n - c₂ ≤ k.1
  let F_BC : Fin n → Fin n → Prop := fun j k ↦ j.1 < b₁ ∧ k.1 < c₁
  have hmAB : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AB p.1 p.2)).card : ℝ) ≤
      (1 - α) * (n : ℝ) ^ 2 := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AB p.1 p.2) =
        Finset.univ.filter (fun i : Fin n ↦ i.1 < n - a₂) ×ˢ
          Finset.univ.filter (fun j : Fin n ↦ n - b₂ ≤ j.1) := by
      ext p; simp [F_AB]
    rw [heq, Finset.card_product, card_filter_lt n (n - a₂) (Nat.sub_le _ _),
      card_filter_ge_sub n b₂ (by omega), show n - a₂ = my by omega, ← h1y1u]
    exact floor_prod_le (by linarith) (by linarith) n
  have hmAC : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AC p.1 p.2)).card : ℝ) ≤
      (1 - β) * (n : ℝ) ^ 2 := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ F_AC p.1 p.2) =
        Finset.univ.filter (fun i : Fin n ↦ a₁ ≤ i.1) ×ˢ
          Finset.univ.filter (fun k : Fin n ↦ n - c₂ ≤ k.1) := by
      ext p; simp [F_AC]
    have heq' : Finset.univ.filter (fun i : Fin n ↦ a₁ ≤ i.1) =
        Finset.univ.filter (fun i : Fin n ↦ n - mx ≤ i.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, heq', Finset.card_product, card_filter_ge_sub n mx hmx_le,
      card_filter_ge_sub n c₂ (by omega), ← h1x1v]
    exact floor_prod_le (by linarith) (by linarith) n
  have hmBC : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ F_BC p.1 p.2)).card : ℝ) ≤
      (1 - γ) * (n : ℝ) ^ 2 := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ F_BC p.1 p.2) =
        Finset.univ.filter (fun j : Fin n ↦ j.1 < b₁) ×ˢ
          Finset.univ.filter (fun k : Fin n ↦ k.1 < c₁) := by
      ext p; simp [F_BC]
    rw [heq, Finset.card_product, card_filter_lt n b₁ (by omega),
      card_filter_lt n c₁ (by omega), ← huv]
    exact floor_prod_le hu_pos.le hv_pos.le n
  let S₁ : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ i.1 < a₁) ×ˢ
      (Finset.univ.filter (fun j : Fin n ↦ j.1 < b₁) ×ˢ
        Finset.univ.filter (fun k : Fin n ↦ n - c₂ ≤ k.1))
  let S₂ : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ n - a₂ ≤ i.1) ×ˢ
      (Finset.univ.filter (fun j : Fin n ↦ n - b₂ ≤ j.1) ×ˢ
        Finset.univ.filter (fun k : Fin n ↦ k.1 < c₁))
  let S₃ : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ ×ˢ
      (Finset.univ.filter (fun j : Fin n ↦ b₁ ≤ j.1 ∧ j.1 < n - b₂) ×ˢ Finset.univ)
  let S₄ : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ ×ˢ
      (Finset.univ ×ˢ Finset.univ.filter (fun k : Fin n ↦ c₁ ≤ k.1 ∧ k.1 < n - c₂))
  have hsub : triFilter n F_AB F_AC F_BC ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := fun t ht ↦ by
    rw [mem_triFilter_iff] at ht
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, S₁, S₂, S₃, S₄]
    dsimp only [F_AB, F_AC, F_BC] at ht
    by_cases hj1 : t.2.1.1 < b₁ <;> by_cases hj2 : n - b₂ ≤ t.2.1.1 <;>
      by_cases hk1 : t.2.2.1 < c₁ <;> by_cases hk2 : n - c₂ ≤ t.2.2.1 <;>
      simp_all <;> omega
  have hcard1 : S₁.card = a₁ * b₁ * c₂ := by
    simp only [S₁, Finset.card_product, card_filter_lt n a₁ (by omega),
      card_filter_lt n b₁ (by omega), card_filter_ge_sub n c₂ (by omega)]; ring
  have hcard2 : S₂.card = a₂ * b₂ * c₁ := by
    simp only [S₂, Finset.card_product, card_filter_ge_sub n a₂ (by omega),
      card_filter_ge_sub n b₂ (by omega), card_filter_lt n c₁ (by omega)]; ring
  have hcard3 : S₃.card ≤ n ^ 2 := by
    simp only [S₃, Finset.card_product, card_filter_between n b₁ b₂ hb_sum,
      Finset.card_univ, Fintype.card_fin]
    nlinarith only [hb_cov]
  have hcard4 : S₄.card ≤ n ^ 2 := by
    simp only [S₄, Finset.card_product, card_filter_between n c₁ c₂ hc_sum,
      Finset.card_univ, Fintype.card_fin]
    nlinarith only [hc_cov]
  have htri_nat : (triFilter n F_AB F_AC F_BC).card ≤ a₁ * b₁ * c₂ + a₂ * b₂ * c₁ + 2 * n ^ 2 := by
    have h0 := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have hu2 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have hu3 := Finset.card_union_le S₁ S₂
    omega
  have htri_real : ((triFilter n F_AB F_AC F_BC).card : ℝ) ≤
      (2 * √(α * β * (1 - γ)) + 2 * γ - 2) * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 := by
    have ha1R : (a₁ : ℝ) ≤ x * (n : ℝ) + 1 := by
      have hmx_lt : (1 - x) * (n : ℝ) < (mx : ℝ) + 1 := Nat.lt_floor_add_one _
      have ha1_eq : (a₁ : ℝ) = (n : ℝ) - (mx : ℝ) := Nat.cast_sub hmx_le
      linarith only [hmx_lt, ha1_eq]
    have ha2R : (a₂ : ℝ) ≤ y * (n : ℝ) + 1 := by
      have hmy_lt : (1 - y) * (n : ℝ) < (my : ℝ) + 1 := Nat.lt_floor_add_one _
      have ha2_eq : (a₂ : ℝ) = (n : ℝ) - (my : ℝ) := Nat.cast_sub hmy_le
      linarith only [hmy_lt, ha2_eq]
    have hb1R : (b₁ : ℝ) ≤ u * (n : ℝ) := Nat.floor_le (by positivity)
    have hb2R : (b₂ : ℝ) ≤ (1 - u) * (n : ℝ) := Nat.floor_le (mul_nonneg (by linarith) h0n)
    have hc1R : (c₁ : ℝ) ≤ v * (n : ℝ) := Nat.floor_le (by positivity)
    have hc2R : (c₂ : ℝ) ≤ (1 - v) * (n : ℝ) := Nat.floor_le (mul_nonneg (by linarith) h0n)
    have h0b1 : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
    have h0b2 : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg _
    have h0c1 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have h0c2 : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
    have hp1 : (a₁ : ℝ) * (b₁ : ℝ) * (c₂ : ℝ) ≤
        x * u * (1 - v) * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by
      have hb1c2 : (b₁ : ℝ) * (c₂ : ℝ) ≤ u * (1 - v) * (n : ℝ) ^ 2 :=
        by nlinarith only [hb1R, hc2R, h0b1, h0c2]
      have hbc_n2 : (b₁ : ℝ) * (c₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : u * (1 - v) ≤ 1 := by nlinarith only [hu_pos, hu_lt1, hv_pos, hv_lt1]
        nlinarith only [hb1c2, this, sq_nonneg (n : ℝ)]
      have ha1_nn : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
      have hbc_nn : (0 : ℝ) ≤ (b₁ : ℝ) * (c₂ : ℝ) := mul_nonneg h0b1 h0c2
      calc (a₁ : ℝ) * (b₁ : ℝ) * (c₂ : ℝ)
          = (a₁ : ℝ) * ((b₁ : ℝ) * (c₂ : ℝ)) := by ring
        _ ≤ (x * (n : ℝ) + 1) * ((b₁ : ℝ) * (c₂ : ℝ)) := mul_le_mul_of_nonneg_right ha1R hbc_nn
        _ = x * (n : ℝ) * ((b₁ : ℝ) * (c₂ : ℝ)) + (b₁ : ℝ) * (c₂ : ℝ) := by ring
        _ ≤ x * (n : ℝ) * (u * (1 - v) * (n : ℝ) ^ 2) + (n : ℝ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hb1c2 (mul_nonneg hx_pos.le h0n)) hbc_n2
        _ = x * u * (1 - v) * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by ring
    have hp2 : (a₂ : ℝ) * (b₂ : ℝ) * (c₁ : ℝ) ≤
        y * (1 - u) * v * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by
      have hb2c1 : (b₂ : ℝ) * (c₁ : ℝ) ≤ (1 - u) * v * (n : ℝ) ^ 2 :=
        by nlinarith only [hb2R, hc1R, h0b2, h0c1]
      have hbc_n2 : (b₂ : ℝ) * (c₁ : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 - u) * v ≤ 1 := by nlinarith only [hu_pos, hu_lt1, hv_pos, hv_lt1]
        nlinarith only [hb2c1, this, sq_nonneg (n : ℝ)]
      have hbc_nn : (0 : ℝ) ≤ (b₂ : ℝ) * (c₁ : ℝ) := mul_nonneg h0b2 h0c1
      calc (a₂ : ℝ) * (b₂ : ℝ) * (c₁ : ℝ)
          = (a₂ : ℝ) * ((b₂ : ℝ) * (c₁ : ℝ)) := by ring
        _ ≤ (y * (n : ℝ) + 1) * ((b₂ : ℝ) * (c₁ : ℝ)) := mul_le_mul_of_nonneg_right ha2R hbc_nn
        _ = y * (n : ℝ) * ((b₂ : ℝ) * (c₁ : ℝ)) + (b₂ : ℝ) * (c₁ : ℝ) := by ring
        _ ≤ y * (n : ℝ) * ((1 - u) * v * (n : ℝ) ^ 2) + (n : ℝ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hb2c1 (mul_nonneg hy_pos.le h0n)) hbc_n2
        _ = y * (1 - u) * v * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by ring
    have htriR : ((triFilter n F_AB F_AC F_BC).card : ℝ) ≤
        (a₁ : ℝ) * (b₁ : ℝ) * (c₂ : ℝ) + (a₂ : ℝ) * (b₂ : ℝ) * (c₁ : ℝ) + 2 * (n : ℝ) ^ 2 := by
      exact_mod_cast htri_nat
    rw [← htri_id]
    linarith only [htriR, hp1, hp2]
  refine ⟨((triFilter n F_AB F_AC F_BC).card : ℝ) / ((n : ℝ) ^ 3),
    mem_tripartiteTriangleDensitiesAt_triGraph hn1 F_AB F_AC F_BC hmAB hmAC hmBC, ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [div_le_iff₀ (pow_pos hnR 3)]
  have hid : (2 * √(α * β * (1 - γ)) + 2 * γ - 2 + 4 / (n : ℝ)) * (n : ℝ) ^ 3 =
      (2 * √(α * β * (1 - γ)) + 2 * γ - 2) * (n : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 := by
    field_simp [hnR.ne']
  linarith only [htri_real, hid]

/-- **Baber--Johnson--Talbot (2010), Part 2 (`Theorem 2.1`,
`arxiv.tex:194-196`)**: on `R₂`, `T_min(α, β, γ) ≤ 2 √(α β (1 - γ)) + 2 γ - 2`. -/
theorem bjt_triangle_density_r2_upper {α β γ : ℝ} (h : (α, β, γ) ∈ R2Set) :
    TMin α β γ ≤ 2 * √(α * β * (1 - γ)) + 2 * γ - 2 := by
  refine tMin_le_of_eventually fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := r2_upper_witness h
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε)
  refine ⟨max N₁ N₂, fun n hn hn1 ↦ ?_⟩
  obtain ⟨r, hr, hrle⟩ := hN₁ n ((le_max_left N₁ N₂).trans hn) hn1
  have h4 : 4 / (n : ℝ) ≤ ε := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hN' : 4 / ε < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn))
    exact (div_le_iff₀ hnR).mpr (by nlinarith [(div_lt_iff₀ hε).mp hN'])
  exact ⟨r, hr, hrle.trans (by linarith)⟩

end RegionR2

section ConjectureAndSymmetry

/-- The Baber--Johnson--Talbot (2010) conjecture (`Conjecture 2.1`,
`arxiv.tex:197-199`), with the intended minimality condition `γ ≤ α` and `γ ≤ β`. -/
def BJT10TriangleDensityConjecture : Prop :=
  ∀ α β γ : ℝ, (α, β, γ) ∈ R2Set → γ ≤ α → γ ≤ β →
    TMin α β γ = 2 * √(α * β * (1 - γ)) + 2 * γ - 2

/-- Characterization of `BJT10TriangleDensityConjecture`. -/
@[simp]
lemma bjt10TriangleDensityConjecture_iff :
    BJT10TriangleDensityConjecture ↔
      ∀ α β γ : ℝ, (α, β, γ) ∈ R2Set → γ ≤ α → γ ≤ β →
        TMin α β γ = 2 * √(α * β * (1 - γ)) + 2 * γ - 2 :=
  Iff.rfl

/-- Symmetry of `TMin` under swapping the first two density bounds. -/
theorem tMin_symm_ab (α β γ : ℝ) : TMin α β γ = TMin β α γ := by
  have hset : ∀ n : ℕ,
      tripartiteTriangleDensitiesAt n α β γ = tripartiteTriangleDensitiesAt n β α γ := by
    intro n
    ext r
    simp only [mem_tripartiteTriangleDensitiesAt_iff]
    constructor
    · rintro ⟨G, hdec, A, B, C, hG, hA, hB, hC, hab, hac, hbc, rfl⟩
      exact ⟨G, hdec, A, C, B, hG.symm_yz, hA, hC, hB, hac, hab,
        (by rwa [SimpleGraph.edgeDensity_comm]), rfl⟩
    · rintro ⟨G, hdec, A, B, C, hG, hA, hB, hC, hab, hac, hbc, rfl⟩
      exact ⟨G, hdec, A, C, B, hG.symm_yz, hA, hC, hB, hac, hab,
        (by rwa [SimpleGraph.edgeDensity_comm]), rfl⟩
  simp only [tMin_def, hset]

/-- Symmetry of `TMin` under swapping the last two density bounds. -/
theorem tMin_symm_bc (α β γ : ℝ) : TMin α β γ = TMin α γ β := by
  have hset : ∀ n : ℕ,
      tripartiteTriangleDensitiesAt n α β γ = tripartiteTriangleDensitiesAt n α γ β := by
    intro n
    ext r
    simp only [mem_tripartiteTriangleDensitiesAt_iff]
    constructor
    · rintro ⟨G, hdec, A, B, C, hG, hA, hB, hC, hab, hac, hbc, rfl⟩
      exact ⟨G, hdec, B, A, C, hG.symm_xy, hB, hA, hC,
        (by rwa [SimpleGraph.edgeDensity_comm]), hbc, hac, rfl⟩
    · rintro ⟨G, hdec, A, B, C, hG, hA, hB, hC, hab, hac, hbc, rfl⟩
      exact ⟨G, hdec, B, A, C, hG.symm_xy, hB, hA, hC,
        (by rwa [SimpleGraph.edgeDensity_comm]), hbc, hac, rfl⟩
  simp only [tMin_def, hset]

/-- Counterexample at `(4/5, 3/5, 4/5) ∈ R2Set` refuting the literal unordered statement of
`Conjecture 2.1` (`arxiv.tex:197-199`). -/
theorem literal_bjt_conjecture_counterexample :
    ((4 / 5 : ℝ), (3 / 5 : ℝ), (4 / 5 : ℝ)) ∈ R2Set ∧
      TMin (4 / 5) (3 / 5) (4 / 5) ≠
        2 * √((4 / 5 : ℝ) * (3 / 5) * (1 - 4 / 5)) + 2 * (4 / 5) - 2 := by
  have hmem : ((4 / 5 : ℝ), (3 / 5 : ℝ), (4 / 5 : ℝ)) ∈ R2Set := by
    rw [mem_r2Set_iff, mem_rSet_iff, isCyclicTriple_iff, deltaTri_def]
    norm_num
  have hmem_perm : ((4 / 5 : ℝ), (4 / 5 : ℝ), (3 / 5 : ℝ)) ∈ R2Set := by
    rw [mem_r2Set_iff, mem_rSet_iff, isCyclicTriple_iff, deltaTri_def]
    norm_num
  refine ⟨hmem, fun heq ↦ ?_⟩
  have hup := bjt_triangle_density_r2_upper hmem_perm
  rw [← tMin_symm_bc (4 / 5) (3 / 5) (4 / 5), heq] at hup
  have hsqrt12 : 3 / 10 < √((12 : ℝ) / 125) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have hlt : √((32 : ℝ) / 125) < 1 / 5 + √((12 : ℝ) / 125) := by
    have hsq : (32 : ℝ) / 125 < (1 / 5 + √((12 : ℝ) / 125)) ^ 2 := by
      have h12 : √((12 : ℝ) / 125) ^ 2 = 12 / 125 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact Real.sqrt_lt' (by positivity) |>.mpr hsq
  have hup' : 2 * √((12 : ℝ) / 125) + 2 * (4 / 5 : ℝ) - 2 ≤
      2 * √((32 : ℝ) / 125) + 2 * (3 / 5 : ℝ) - 2 := by
    have ha : (4 / 5 : ℝ) * (3 / 5) * (1 - 4 / 5) = 12 / 125 := by norm_num
    have hb : (4 / 5 : ℝ) * (4 / 5) * (1 - 3 / 5) = 32 / 125 := by norm_num
    rwa [← ha, ← hb]
  linarith

/-- The literal universally quantified statement of `Conjecture 2.1`
without `γ ≤ α, β` (`arxiv.tex:197-199`) is false. -/
theorem literal_bjt_conjecture_false :
    ¬ (∀ α β γ : ℝ, (α, β, γ) ∈ R2Set →
      TMin α β γ = 2 * √(α * β * (1 - γ)) + 2 * γ - 2) := by
  intro h
  obtain ⟨hmem, hne⟩ := literal_bjt_conjecture_counterexample
  exact hne (h (4 / 5) (3 / 5) (4 / 5) hmem)

end ConjectureAndSymmetry

end Papers.arxiv_2503_05218
