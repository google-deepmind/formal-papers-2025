module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_01721.LengthTwoPaths

import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Cycles of Length 4 in Representation Graphs of Quadratic Forms

This module formalizes Section 4.3 (`Cycles of Length 4`) of Nico Lorenz and Marc Christian
Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic Forms*
(`arXiv:2503.01721v1`, `main.tex:1158–1262`):

1. **Proposition 4.8 (`main.tex:1233–1243`)**:
   - Part 1 (`polar_diagonals_eq_zero_of_four_cycle`): in any representation graph `G_{q, a}` over
     an arbitrary field and in any dimension, the two diagonal vectors `x₂ - x₀` and `x₃ - x₁` of a
     `4`-cycle `(x₀, x₁, x₂, x₃, x₀)` are polar-orthogonal (`polar q (x₂ - x₀) (x₃ - x₁) = 0`).
   - Part 2 (`equivalent_weightedSumSquares_diagonals_of_four_cycle`): when `dim(q) = 2`,
     `char(F) ≠ 2`, `q` is polar-nondegenerate, and `a ≠ 0`, `q ≅ ⟨q (x₂ - x₀), q (x₃ - x₁)⟩`.
   - Part 3 (`diagonals_eq_of_four_cycle_charTwo`): when `dim(q) = 2`, `char(F) = 2`, `q` is
     polar-nondegenerate, and `a ≠ 0`, the two diagonals coincide (`x₂ - x₀ = x₃ - x₁`).
2. **Theorem 4.7 (Table 6, `main.tex:1173–1192`)**:
   - Exact count of `4`-cycles through `0` when `a ≠ 0`
     (`cycleCountAt_four_zero_eq_natCard_twoSumSet`) and when `a = 0` on `hyperbolicPlane₂ F`
     (`cycleCountAt_four_zero_hyperbolicPlane₂_zero`).
   - All five cells of Table 6 (`cycleCount_four_dim_two_isotropic_char_ne_two`,
     `cycleCount_four_dim_two_isotropic_char_two`,
     `cycleCount_four_dim_two_anisotropic_char_ne_two`,
     `cycleCount_four_dim_two_anisotropic_char_two`, `cycleCount_four_dim_two_zero`) and the
     unified Table 6 theorem (`cycleCount_four_dim_two_table`).
3. **Higher-dimensional non-uniqueness example (`main.tex:1258–1262`)**:
   - `higher_dim_four_cycle_nonunique_zmod_five`: over `ZMod 5` for `q = ⟨1, 1, 1⟩` and `a = 1`,
     two distinct unoriented `4`-cycles through `0` share the same opposite diagonal vertex
     `w = ![1, 4, 0]`.

## Main declarations

* `polar_diagonals_eq_zero_of_four_cycle`, `equivalent_weightedSumSquares_diagonals_of_four_cycle`,
  `diagonals_eq_of_four_cycle_charTwo`: Proposition 4.8(1)–(3).
* `cycleCountAt_four_zero_eq_natCard_twoSumSet`,
  `cycleCount_four_dim_two_isotropic_char_ne_two`, `cycleCount_four_dim_two_isotropic_char_two`,
  `cycleCount_four_dim_two_anisotropic_char_ne_two`,
  `cycleCount_four_dim_two_anisotropic_char_two`,
  `cycleCountAt_four_zero_hyperbolicPlane₂_zero`, `cycleCount_four_dim_two_zero`,
  `cycleCount_four_dim_two_table`: Theorem 4.7 and Table 6.
* `higher_dim_four_cycle_nonunique_zmod_five`: `3`-dimensional non-uniqueness example over
  `ZMod 5`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.01721v1`, Section 4.3,
lines 1158–1262):
* Theorem 4.7, Table 6 (`main.tex:1173–1192`):
  `cycleCountAt_four_zero_eq_natCard_twoSumSet`,
  `cycleCount_four_dim_two_isotropic_char_ne_two`, `cycleCount_four_dim_two_isotropic_char_two`,
  `cycleCount_four_dim_two_anisotropic_char_ne_two`,
  `cycleCount_four_dim_two_anisotropic_char_two`,
  `cycleCountAt_four_zero_hyperbolicPlane₂_zero`, `cycleCount_four_dim_two_zero`,
  `cycleCount_four_dim_two_table`.
* Proposition 4.8(1)–(3) (`main.tex:1233–1243`):
  `polar_diagonals_eq_zero_of_four_cycle`, `equivalent_weightedSumSquares_diagonals_of_four_cycle`,
  `diagonals_eq_of_four_cycle_charTwo`.
* `main.tex:1258–1262`: `higher_dim_four_cycle_nonunique_zmod_five`.

## Formalization Notes

None.
-/

public section

open QuadraticMap QuadraticForm SimpleGraph

namespace Papers.arxiv_2503_01721

local instance instFactPrimeFive_CyclesLength4 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Proposition 4.8: Orthogonality and Geometry of `4`-Cycle Diagonals -/

section Proposition48

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Proposition 4.8(1) (`main.tex:1236`)**: over an arbitrary field `F` and in
any dimension, the diagonal vectors `x₂ - x₀` and `x₃ - x₁` of a `4`-cycle `(x₀, x₁, x₂, x₃, x₀)`
in `repGraph q a` are polar-orthogonal: `polar q (x₂ - x₀) (x₃ - x₁) = 0`. -/
theorem polar_diagonals_eq_zero_of_four_cycle {q : QuadraticForm F V} {a : F}
    {x₀ x₁ x₂ x₃ : V}
    (h01 : (repGraph q a).Adj x₀ x₁) (h12 : (repGraph q a).Adj x₁ x₂)
    (h23 : (repGraph q a).Adj x₂ x₃) (h30 : (repGraph q a).Adj x₃ x₀) :
    QuadraticMap.polar q (x₂ - x₀) (x₃ - x₁) = 0 := by
  rw [repGraph_adj] at h01 h12 h23 h30
  set u := x₁ - x₀
  set w := x₂ - x₀
  set v := x₃ - x₀
  have hqu : q u = a := by
    have h := h01.2
    rwa [← neg_sub, QuadraticMap.map_neg] at h
  have hqv : q v = a := h30.2
  have hqwu : q (w - u) = a := by
    have h : w - u = -(x₁ - x₂) := by dsimp only [w, u]; abel
    rw [h, QuadraticMap.map_neg]
    exact h12.2
  have hqwv : q (w - v) = a := by
    have h : w - v = x₂ - x₃ := by dsimp only [w, v]; abel
    rw [h]
    exact h23.2
  have hpol_u : QuadraticMap.polar q w u = q w := by
    have hexp : q (w - u) = q w + q u - QuadraticMap.polar q w u := by
      rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
        QuadraticMap.polar_neg_right, sub_eq_add_neg]
    rw [hqwu, hqu] at hexp
    linear_combination hexp
  have hpol_v : QuadraticMap.polar q w v = q w := by
    have hexp : q (w - v) = q w + q v - QuadraticMap.polar q w v := by
      rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg,
        QuadraticMap.polar_neg_right, sub_eq_add_neg]
    rw [hqwv, hqv] at hexp
    linear_combination hexp
  have hdiag : x₃ - x₁ = v - u := by dsimp only [v, u]; abel
  rw [hdiag, sub_eq_add_neg, QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
    hpol_v, hpol_u, add_neg_cancel]

private lemma translate_four_cycle_to_zero {q : QuadraticForm F V} {a : F}
    {x₀ x₁ x₂ x₃ : V}
    (h01 : (repGraph q a).Adj x₀ x₁) (h12 : (repGraph q a).Adj x₁ x₂)
    (h23 : (repGraph q a).Adj x₂ x₃) (h30 : (repGraph q a).Adj x₃ x₀)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) :
    (repGraph q a).Adj 0 (x₁ - x₀) ∧ (repGraph q a).Adj (x₁ - x₀) (x₂ - x₀) ∧
      (repGraph q a).Adj (x₂ - x₀) (x₃ - x₀) ∧ (repGraph q a).Adj (x₃ - x₀) 0 ∧
      x₂ - x₀ ≠ 0 ∧ x₁ - x₀ ≠ x₃ - x₀ := by
  rw [repGraph_adj] at h01 h12 h23 h30
  refine ⟨repGraph_adj.mpr ⟨?_, ?_⟩, repGraph_adj.mpr ⟨?_, ?_⟩, repGraph_adj.mpr ⟨?_, ?_⟩,
    repGraph_adj.mpr ⟨?_, ?_⟩, sub_ne_zero.mpr h02.symm, fun h ↦ h13 (sub_left_inj.mp h)⟩
  · exact (sub_ne_zero.mpr h01.1.symm).symm
  · have h : (0 : V) - (x₁ - x₀) = x₀ - x₁ := by abel
    rw [h]; exact h01.2
  · exact fun h ↦ h12.1 (sub_left_inj.mp h)
  · rw [sub_sub_sub_cancel_right]; exact h12.2
  · exact fun h ↦ h23.1 (sub_left_inj.mp h)
  · rw [sub_sub_sub_cancel_right]; exact h23.2
  · exact sub_ne_zero.mpr h30.1
  · rw [sub_zero]; exact h30.2

/-- **Proposition 4.8(2) (`main.tex:1240`)**: over an arbitrary field `F`
with `2` invertible, if `q` is a `2`-dimensional polar-nondegenerate quadratic form, `a ≠ 0`, and
`(x₀, x₁, x₂, x₃, x₀)` is a `4`-cycle in `repGraph q a`, then
`q ≅ ⟨q (x₂ - x₀), q (x₃ - x₁)⟩`. -/
theorem equivalent_weightedSumSquares_diagonals_of_four_cycle [Invertible (2 : F)]
    [FiniteDimensional F V] {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) {x₀ x₁ x₂ x₃ : V}
    (h01 : (repGraph q a).Adj x₀ x₁) (h12 : (repGraph q a).Adj x₁ x₂)
    (h23 : (repGraph q a).Adj x₂ x₃) (h30 : (repGraph q a).Adj x₃ x₀)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) :
    q.Equivalent (QuadraticMap.weightedSumSquares F ![q (x₂ - x₀), q (x₃ - x₁)]) := by
  obtain ⟨h0u, huw, hwv, hv0, hw0, huv_ne⟩ :=
    translate_four_cycle_to_zero h01 h12 h23 h30 h02 h13
  obtain ⟨hw_eq, hli_uv, _, _⟩ :=
    four_cycle_zero_eq_add hq hdim ha h0u huw hwv hv0 hw0 huv_ne
  set u := x₁ - x₀
  set v := x₃ - x₀
  set d₁ := x₂ - x₀
  set d₂ := x₃ - x₁
  have hd₂_eq : d₂ = v - u := by dsimp only [d₂, v, u]; abel
  have hli_d : LinearIndependent F ![d₁, d₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hcomb : (g 0 - g 1) • u + (g 0 + g 1) • v = 0 := by
      rw [hw_eq, hd₂_eq] at hg
      calc (g 0 - g 1) • u + (g 0 + g 1) • v
          = g 0 • (u + v) + g 1 • (v - u) := by module
        _ = 0 := hg
    have hcoeff := Fintype.linearIndependent_iff.mp hli_uv ![g 0 - g 1, g 0 + g 1]
      (by simpa [Fin.sum_univ_two] using hcomb)
    have hsub0 : g 0 - g 1 = 0 := hcoeff 0
    have hadd0 : g 0 + g 1 = 0 := hcoeff 1
    have h2g0 : (2 : F) * g 0 = 0 := by linear_combination hsub0 + hadd0
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h2g0).resolve_left (Invertible.ne_zero (2 : F))
    have hg1 : g 1 = 0 := by linear_combination hadd0 - hg0
    intro i; fin_cases i <;> [exact hg0; exact hg1]
  let B : Module.Basis (Fin 2) F V :=
    basisOfLinearIndependentOfCardEqFinrank hli_d (by simp [hdim])
  have hB0 : B 0 = d₁ := by simp [B]
  have hB1 : B 1 = d₂ := by simp [B]
  have horth : QuadraticMap.polar q d₁ d₂ = 0 :=
    polar_diagonals_eq_zero_of_four_cycle h01 h12 h23 h30
  refine ⟨{
    toLinearEquiv := B.equivFun
    map_app' := fun x ↦ by
      have hx : x = B.equivFun x 0 • d₁ + B.equivFun x 1 • d₂ := by
        conv_lhs => rw [← B.sum_equivFun x]
        rw [Fin.sum_univ_two, hB0, hB1]
      change QuadraticMap.weightedSumSquares F ![q d₁, q d₂] (B.equivFun x) = q x
      conv_rhs => rw [hx]
      rw [QuadraticMap.map_add (⇑q), q.map_smul, q.map_smul, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, horth]
      simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, mul_zero, add_zero]
      ring }⟩

/-- **Proposition 4.8(3) (`main.tex:1241`)**: over an arbitrary field `F` of
characteristic `2`, if `q` is a `2`-dimensional polar-nondegenerate quadratic form, `a ≠ 0`, and
`(x₀, x₁, x₂, x₃, x₀)` is a `4`-cycle in `repGraph q a`, then the two diagonal vectors coincide:
`x₂ - x₀ = x₃ - x₁`. -/
theorem diagonals_eq_of_four_cycle_charTwo [CharP F 2] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2)
    {a : F} (ha : a ≠ 0) {x₀ x₁ x₂ x₃ : V}
    (h01 : (repGraph q a).Adj x₀ x₁) (h12 : (repGraph q a).Adj x₁ x₂)
    (h23 : (repGraph q a).Adj x₂ x₃) (h30 : (repGraph q a).Adj x₃ x₀)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) :
    x₂ - x₀ = x₃ - x₁ := by
  obtain ⟨h0u, huw, hwv, hv0, hw0, huv_ne⟩ :=
    translate_four_cycle_to_zero h01 h12 h23 h30 h02 h13
  obtain ⟨hw_eq, _, _, _⟩ :=
    four_cycle_zero_eq_add hq hdim ha h0u huw hwv hv0 hw0 huv_ne
  have h2u : (x₁ - x₀) + (x₁ - x₀) = 0 := by
    rw [← two_smul F (x₁ - x₀), CharTwo.two_eq_zero, zero_smul]
  have hdiff : (x₂ - x₀) - (x₃ - x₁) = (x₁ - x₀) + (x₁ - x₀) := by
    rw [hw_eq]; abel
  exact sub_eq_zero.mp (hdiff.trans h2u)

end Proposition48

/-! ### 2. General `4`-Cycle Counting Formula Through a Base Vertex -/

section GeneralFourCycleCount

private lemma exists_of_walk_length_eq_four {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hlen : c.length = 4) :
    ∃ (u w v : V) (h1 : G.Adj v₀ u) (h2 : G.Adj u w) (h3 : G.Adj w v) (h4 : G.Adj v v₀),
      c = .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))) := by
  cases c with
  | nil => simp at hlen
  | @cons _ u _ h1 q1 =>
    cases q1 with
    | nil => simp at hlen
    | @cons _ w _ h2 q2 =>
      cases q2 with
      | nil => simp at hlen
      | @cons _ v _ h3 q3 =>
        cases q3 with
        | nil => simp at hlen
        | @cons _ z _ h4 q4 =>
          cases q4 with
          | nil => exact ⟨u, w, v, h1, h2, h3, h4, rfl⟩
          | cons _ _ => simp at hlen

private lemma isCycle_four_walk {V : Type*} {G : SimpleGraph V} {v₀ u w v : V}
    (h1 : G.Adj v₀ u) (h2 : G.Adj u w) (h3 : G.Adj w v) (h4 : G.Adj v v₀)
    (hw : w ≠ v₀) (huv : u ≠ v) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil)))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h2.ne, huv, h1.ne.symm⟩, ⟨h3.ne, hw⟩, h4.ne⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact h1.ne h'
      · exact hw h'.symm
    · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hw h'.symm
      · exact h4.ne.symm h'
    · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact h4.ne.symm h'
      · exact huv h'

private def fourCycleEdgeFinset {V : Type*} [DecidableEq V] (v₀ w : V) (p : Finset V) :
    Finset (Sym2 V) :=
  p.image (fun u ↦ s(v₀, u)) ∪ p.image (fun u ↦ s(u, w))

private lemma isSimpleCycleEdgeSet_fourCycleEdgeFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v₀ w : V} {p : Finset V} (hw : w ≠ v₀) (hp_card : p.card = 2)
    (hp_adj : ∀ u ∈ p, G.Adj v₀ u ∧ G.Adj u w) :
    G.IsSimpleCycleEdgeSet (fourCycleEdgeFinset v₀ w p) ∧
      (fourCycleEdgeFinset v₀ w p).card = 4 ∧
      ∃ e ∈ fourCycleEdgeFinset v₀ w p, v₀ ∈ e := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp_card
  obtain ⟨h0u, huw⟩ := hp_adj u (by simp)
  obtain ⟨h0v, hvw⟩ := hp_adj v (by simp)
  let c : G.Walk v₀ v₀ := .cons h0u (.cons huw (.cons hvw.symm (.cons h0v.symm .nil)))
  have hc : c.IsCycle := isCycle_four_walk h0u huw hvw.symm h0v.symm hw huv
  have hedges_iff : ∀ e : Sym2 V, e ∈ fourCycleEdgeFinset v₀ w {u, v} ↔ e ∈ c.edges := by
    intro e
    simp only [fourCycleEdgeFinset, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, c, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [Sym2.eq_swap (a := w) (b := v), Sym2.eq_swap (a := v) (b := v₀)]
    tauto
  have heq_cyc : fourCycleEdgeFinset v₀ w {u, v} = (SimpleCycle.ofWalk c hc).edges := by
    ext e; exact hedges_iff e
  refine ⟨⟨v₀, c, hc, hedges_iff⟩, ?_, ?_⟩
  · rw [heq_cyc, ← SimpleCycle.length_def, SimpleCycle.length_ofWalk]; rfl
  · exact ⟨s(v₀, u), (hedges_iff _).mpr (by simp [c]), Sym2.mem_mk_left v₀ u⟩

private lemma cycleCountAt_four_eq_sum_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    G.cycleCountAt 4 v₀ =
      ∑ w ∈ Finset.univ.erase v₀,
        (Finset.univ.filter fun u : V ↦ G.Adj v₀ u ∧ G.Adj u w).card.choose 2 := by
  let N₂ : V → Finset V := fun w ↦ Finset.univ.filter fun u : V ↦ G.Adj v₀ u ∧ G.Adj u w
  let S : Finset (Σ _ : V, Finset V) :=
    (Finset.univ.erase v₀).sigma fun w ↦ (N₂ w).powersetCard 2
  have hS_card : S.card = ∑ w ∈ Finset.univ.erase v₀, (N₂ w).card.choose 2 := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.card_powersetCard 2 (N₂ w)
  rw [← hS_card, SimpleGraph.cycleCountAt_def]
  symm
  have hmem_S : ∀ {x : Σ _ : V, Finset V}, x ∈ S →
      x.1 ≠ v₀ ∧ x.2.card = 2 ∧ ∀ u ∈ x.2, G.Adj v₀ u ∧ G.Adj u x.1 := by
    intro ⟨w, p⟩ hx
    rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard] at hx
    exact ⟨hx.1.1, hx.2.2, fun u hu ↦ (Finset.mem_filter.mp (hx.2.1 hu)).2⟩
  let toCycle : ∀ x ∈ S, SimpleCycle G := fun x hx ↦
    ⟨fourCycleEdgeFinset v₀ x.1 x.2,
      (isSimpleCycleEdgeSet_fourCycleEdgeFinset (hmem_S hx).1 (hmem_S hx).2.1 (hmem_S hx).2.2).1⟩
  refine Finset.card_bij toCycle ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hc4, hvert⟩ :=
      isSimpleCycleEdgeSet_fourCycleEdgeFinset (hmem_S hx).1 (hmem_S hx).2.1 (hmem_S hx).2.2
    rw [SimpleGraph.mem_cyclesOfLengthAt]
    exact ⟨hc4, hvert⟩
  · intro ⟨w₁, p₁⟩ hx₁ ⟨w₂, p₂⟩ hx₂ heq
    have hedges_eq : fourCycleEdgeFinset v₀ w₁ p₁ = fourCycleEdgeFinset v₀ w₂ p₂ :=
      congrArg SimpleCycle.edges heq
    obtain ⟨hw₁, hp₁_card, hp₁_adj⟩ := hmem_S hx₁
    obtain ⟨hw₂, _, hp₂_adj⟩ := hmem_S hx₂
    have hrec_p : ∀ {w : V} {p : Finset V}, w ≠ v₀ → (∀ u ∈ p, G.Adj v₀ u ∧ G.Adj u w) →
        ∀ z : V, z ∈ p ↔ s(v₀, z) ∈ fourCycleEdgeFinset v₀ w p := by
      intro w p hw hp_adj z
      refine ⟨fun hz ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), fun hz ↦ ?_⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨u, hu, he⟩
        rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, h0⟩
        · exact hu
        · exact ((hp_adj u hu).1.ne h0.symm).elim
      · rcases Finset.mem_image.mp hz2 with ⟨u, hu, he⟩
        rcases Sym2.eq_iff.mp he with ⟨hu0, _⟩ | ⟨_, hw0⟩
        · exact ((hp_adj u hu).1.ne hu0.symm).elim
        · exact (hw hw0).elim
    have hp_eq : p₁ = p₂ := by
      ext z
      rw [hrec_p hw₁ hp₁_adj z, hedges_eq, ← hrec_p hw₂ hp₂_adj z]
    subst hp_eq
    have hp_pos : 0 < p₁.card := by
      change 0 < (⟨w₁, p₁⟩ : Σ _ : V, Finset V).2.card
      rw [hp₁_card]; decide
    obtain ⟨u, hu⟩ : p₁.Nonempty := Finset.card_pos.mp hp_pos
    have huw₁_mem : s(u, w₁) ∈ fourCycleEdgeFinset v₀ w₂ p₁ := by
      rw [← hedges_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    have hw_eq : w₁ = w₂ := by
      rcases Finset.mem_union.mp huw₁_mem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨z, _, he⟩
        rcases Sym2.eq_iff.mp he with ⟨h0u, _⟩ | ⟨h0w, _⟩
        · exact ((hp₁_adj u hu).1.ne h0u).elim
        · exact (hw₁ h0w.symm).elim
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, he⟩
        rcases Sym2.eq_iff.mp he with ⟨_, hww⟩ | ⟨hzw, _⟩
        · exact hww.symm
        · subst hzw
          exact ((hp₁_adj z hz).2.ne rfl).elim
    subst hw_eq
    rfl
  · intro γ hγ
    rw [SimpleGraph.mem_cyclesOfLengthAt] at hγ
    obtain ⟨x₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    have hv₀ : v₀ ∈ c₀.support := (SimpleCycle.hasVert_ofWalk_iff c₀ hc₀ v₀).mp hγ.2
    let c := c₀.rotate v₀ hv₀
    have hc : c.IsCycle := hc₀.rotate hv₀
    have hrot : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ :=
      SimpleCycle.ofWalk_rotate c₀ hc₀ hv₀
    have hlen : c.length = 4 := by
      have hl := hγ.1
      rwa [← hrot, SimpleCycle.length_ofWalk] at hl
    obtain ⟨u, w, v, h1, h2, h3, h4, hc_eq⟩ := exists_of_walk_length_eq_four c hlen
    have hnodup := hc.support_nodup
    rw [hc_eq] at hnodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at hnodup
    have huv : u ≠ v := by tauto
    have hwv0 : w ≠ v₀ := by tauto
    have hS_mem : (⟨w, {u, v}⟩ : Σ _ : V, Finset V) ∈ S := by
      rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powersetCard]
      refine ⟨⟨hwv0, Finset.mem_univ _⟩, ?_, Finset.card_pair huv⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4.symm, h3.symm⟩
    refine ⟨⟨w, {u, v}⟩, hS_mem, ?_⟩
    rw [← hrot]
    apply SimpleCycle.ext
    ext e
    change e ∈ fourCycleEdgeFinset v₀ w {u, v} ↔ e ∈ c.edges
    rw [hc_eq]
    simp only [fourCycleEdgeFinset, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rw [Sym2.eq_swap (a := w) (b := v), Sym2.eq_swap (a := v) (b := v₀)]
    tauto

end GeneralFourCycleCount

/-! ### 3. Theorem 4.7 (Table 6): Counting `4`-Cycles in Dimension `2` over Finite Fields -/

section Theorem47Nonzero

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V] [Fintype V]

/-- **Theorem 4.7 (`a ≠ 0`, `4`-cycles through `0`)**: for a `2`-dimensional polar-nondegenerate
quadratic form `q` over a finite space `V` and `a ≠ 0`, the number of unoriented `4`-cycles
incident to `0` in `repGraph q a` equals `Nat.card (twoSumSet q a a)`. -/
theorem cycleCountAt_four_zero_eq_natCard_twoSumSet {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) :
    (repGraph q a).cycleCountAt 4 0 = Nat.card (twoSumSet q a a) := by
  classical
  rw [cycleCountAt_four_eq_sum_choose_two]
  have hterm : ∀ w ∈ Finset.univ.erase (0 : V),
      (Finset.univ.filter fun u : V ↦ (repGraph q a).Adj 0 u ∧ (repGraph q a).Adj u w).card.choose
        2 = if w ∈ twoSumSet q a a then 1 else 0 := by
    intro w hw
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have hcard_eq : (Finset.univ.filter fun u : V ↦
          (repGraph q a).Adj 0 u ∧ (repGraph q a).Adj u w).card =
        Nat.card (sumDecomps q a a w) := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      refine Finset.card_bij (fun u _ ↦ (u, w - u)) ?_ ?_ ?_
      · intro u hu
        obtain ⟨h0u, huw⟩ := (Finset.mem_filter.mp hu).2
        rw [repGraph_adj] at h0u huw
        have hqu : q u = a := by simpa [zero_sub, QuadraticMap.map_neg] using h0u.2
        have hqwu : q (w - u) = a := by
          have h := huw.2
          rwa [← neg_sub, QuadraticMap.map_neg] at h
        exact Set.mem_toFinset.mpr ⟨hqu, hqwu, add_sub_cancel u w⟩
      · intro _ _ _ _ h
        exact (Prod.mk.inj h).1
      · rintro ⟨u, v⟩ hp
        obtain ⟨hu, hv, huv⟩ := Set.mem_toFinset.mp hp
        have hv_eq : v = w - u := eq_sub_of_add_eq' huv
        have hu0 : (0 : V) ≠ u := fun h ↦ ha (by
          have hq : q u = a := hu; rw [← h, map_zero] at hq; exact hq.symm)
        have huw_ne : u ≠ w := fun h ↦ ha (by
          have hq : q v = a := hv; rw [hv_eq, h, sub_self, map_zero] at hq; exact hq.symm)
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          repGraph_adj.mpr ⟨hu0, by simpa [zero_sub, QuadraticMap.map_neg] using hu⟩,
          repGraph_adj.mpr ⟨huw_ne, by
            have h : u - w = -v := by rw [hv_eq]; abel
            rw [h, QuadraticMap.map_neg]; exact hv⟩⟩,
          Prod.ext rfl hv_eq.symm⟩
    have hle2 : Nat.card (sumDecomps q a a w) ≤ 2 :=
      (finite_and_natCard_sumDecomps_le_two hq hdim ha a hw0).2.1
    rw [hcard_eq]
    split_ifs with hmem
    · rw [hmem.2]; rfl
    · have hne2 : Nat.card (sumDecomps q a a w) ≠ 2 := fun h2 ↦ hmem ⟨hw0, h2⟩
      have hlt2 : Nat.card (sumDecomps q a a w) < 2 := by omega
      exact Nat.choose_eq_zero_of_lt hlt2
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

variable [Finite F]

omit [FiniteDimensional F V] in
private lemma card_space_dim_two (hdim : Module.finrank F V = 2) :
    Fintype.card V = Nat.card F ^ 2 := by
  cases nonempty_fintype F
  rw [Module.card_eq_pow_finrank (K := F), hdim, Nat.card_eq_fintype_card]

private lemma three_le_natCard_of_two_ne_zero (h2 : (2 : F) ≠ 0) : 3 ≤ Nat.card F := by
  cases nonempty_fintype F
  classical
  have h12 : (1 : F) ≠ 2 := fun h ↦ one_ne_zero (by linear_combination -h)
  have hcard : ({(0 : F), 1, 2} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, h2.symm]),
      Finset.card_pair h12]
  rw [Nat.card_eq_fintype_card, ← hcard]
  exact Finset.card_le_univ _

private lemma two_le_natCard : 2 ≤ Nat.card F := by
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

omit [FiniteDimensional F V] in
private lemma eight_mul_cycleCount_four {q : QuadraticForm F V} (hdim : Module.finrank F V = 2)
    (a : F) :
    8 * (repGraph q a).cycleCount 4 =
      Nat.card F ^ 2 * (2 * (repGraph q a).cycleCountAt 4 0) := by
  have h4 : 4 * (repGraph q a).cycleCount 4 =
      Fintype.card V * (repGraph q a).cycleCountAt 4 0 :=
    SimpleGraph.mul_cycleCount_addCayley (valueSet q a) 4
  rw [card_space_dim_two hdim] at h4
  calc 8 * (repGraph q a).cycleCount 4
      = 2 * (4 * (repGraph q a).cycleCount 4) := by ring
    _ = 2 * (Nat.card F ^ 2 * (repGraph q a).cycleCountAt 4 0) := by rw [h4]
    _ = Nat.card F ^ 2 * (2 * (repGraph q a).cycleCountAt 4 0) := by ring

/-- **Theorem 4.7 (Table 6, cell 1)**: for a `2`-dimensional polar-nondegenerate isotropic form `q`
over a finite field `F` of cardinality `f` with `char(F) ≠ 2` and `a ≠ 0`,
`8 * cycleCount 4 = f ^ 2 * (f - 1) * (f - 3)` and
`cycleCount 4 = f ^ 2 * (f - 1) * (f - 3) / 8`. -/
theorem cycleCount_four_dim_two_isotropic_char_ne_two {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (hiso : ¬ q.Anisotropic)
    (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    let f := Nat.card F
    8 * (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 3) ∧
      (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 3) / 8 := by
  intro f
  have hf3 : 3 ≤ f := three_le_natCard_of_two_ne_zero h2
  obtain ⟨h2dvd, hle, hcard⟩ := (natCard_twoSumSet_self hq hdim ha).1 h2
  rw [binaryUnitCard_of_not_anisotropic hiso] at h2dvd hle hcard
  have htwo : 2 * (repGraph q a).cycleCountAt 4 0 = (f - 1) * (f - 3) := by
    rw [cycleCountAt_four_zero_eq_natCard_twoSumSet hq hdim ha, hcard]
    rcases h2dvd with ⟨m, hm⟩
    have hdiv : (Nat.card F - 1) ^ 2 / 2 = m := by
      rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hdiv] at hle ⊢
    have hmul : (f - 1) ^ 2 = (f - 1) * (f - 3) + 2 * (f - 1) := by
      zify [show 1 ≤ f by omega, show 3 ≤ f from hf3]; ring
    dsimp only [f] at hm hmul ⊢
    omega
  have h8 : 8 * (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 3) := by
    rw [eight_mul_cycleCount_four hdim a, htwo, mul_assoc]
  exact ⟨h8, by rw [← h8, Nat.mul_div_cancel_left _ (by norm_num)]⟩

/-- **Theorem 4.7 (Table 6, cell 2)**: for a `2`-dimensional polar-nondegenerate isotropic form `q`
over a finite field `F` of cardinality `f` with `char(F) = 2` and `a ≠ 0`,
`8 * cycleCount 4 = f ^ 2 * (f - 1) * (f - 2)` and
`cycleCount 4 = f ^ 2 * (f - 1) * (f - 2) / 8`. -/
theorem cycleCount_four_dim_two_isotropic_char_two {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (hiso : ¬ q.Anisotropic)
    (h2 : (2 : F) = 0) {a : F} (ha : a ≠ 0) :
    let f := Nat.card F
    8 * (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 2) ∧
      (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 2) / 8 := by
  intro f
  have hcard := (natCard_twoSumSet_self hq hdim ha).2 h2
  rw [binaryUnitCard_of_not_anisotropic hiso] at hcard
  have heven : 2 ∣ (f - 1) * (f - 1 - 1) :=
    even_iff_two_dvd.mp (Nat.even_mul_pred_self (f - 1))
  have htwo : 2 * (repGraph q a).cycleCountAt 4 0 = (f - 1) * (f - 2) := by
    rw [cycleCountAt_four_zero_eq_natCard_twoSumSet hq hdim ha, hcard,
      Nat.mul_div_cancel' heven, show f - 1 - 1 = f - 2 by omega]
  have h8 : 8 * (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 2) := by
    rw [eight_mul_cycleCount_four hdim a, htwo, mul_assoc]
  exact ⟨h8, by rw [← h8, Nat.mul_div_cancel_left _ (by norm_num)]⟩

/-- **Theorem 4.7 (Table 6, cell 3)**: for a `2`-dimensional polar-nondegenerate anisotropic form
`q` over a finite field `F` of cardinality `f` with `char(F) ≠ 2` and `a ≠ 0`,
`8 * cycleCount 4 = f ^ 2 * (f + 1) * (f - 1)` and
`cycleCount 4 = f ^ 2 * (f + 1) * (f - 1) / 8`. -/
theorem cycleCount_four_dim_two_anisotropic_char_ne_two {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (haniso : q.Anisotropic)
    (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    let f := Nat.card F
    8 * (repGraph q a).cycleCount 4 = f ^ 2 * (f + 1) * (f - 1) ∧
      (repGraph q a).cycleCount 4 = f ^ 2 * (f + 1) * (f - 1) / 8 := by
  intro f
  have hf2 : 2 ≤ f := two_le_natCard (F := F)
  obtain ⟨h2dvd, hle, hcard⟩ := (natCard_twoSumSet_self hq hdim ha).1 h2
  rw [binaryUnitCard_of_anisotropic haniso] at h2dvd hle hcard
  have htwo : 2 * (repGraph q a).cycleCountAt 4 0 = (f + 1) * (f - 1) := by
    rw [cycleCountAt_four_zero_eq_natCard_twoSumSet hq hdim ha, hcard]
    rcases h2dvd with ⟨m, hm⟩
    have hdiv : (Nat.card F + 1) ^ 2 / 2 = m := by
      rw [hm, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hdiv] at hle ⊢
    have hmul : (f + 1) ^ 2 = (f + 1) * (f - 1) + 2 * (f + 1) := by
      zify [show 1 ≤ f by omega]; ring
    dsimp only [f] at hm hmul ⊢
    omega
  have h8 : 8 * (repGraph q a).cycleCount 4 = f ^ 2 * (f + 1) * (f - 1) := by
    rw [eight_mul_cycleCount_four hdim a, htwo, mul_assoc]
  exact ⟨h8, by rw [← h8, Nat.mul_div_cancel_left _ (by norm_num)]⟩

/-- **Theorem 4.7 (Table 6, cell 4)**: for a `2`-dimensional polar-nondegenerate anisotropic form
`q` over a finite field `F` of cardinality `f` with `char(F) = 2` and `a ≠ 0`,
`8 * cycleCount 4 = f ^ 3 * (f + 1)` and `cycleCount 4 = f ^ 3 * (f + 1) / 8`. -/
theorem cycleCount_four_dim_two_anisotropic_char_two {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (haniso : q.Anisotropic)
    (h2 : (2 : F) = 0) {a : F} (ha : a ≠ 0) :
    let f := Nat.card F
    8 * (repGraph q a).cycleCount 4 = f ^ 3 * (f + 1) ∧
      (repGraph q a).cycleCount 4 = f ^ 3 * (f + 1) / 8 := by
  intro f
  have hcard := (natCard_twoSumSet_self hq hdim ha).2 h2
  rw [binaryUnitCard_of_anisotropic haniso] at hcard
  have heven : 2 ∣ (f + 1) * (f + 1 - 1) :=
    even_iff_two_dvd.mp (Nat.even_mul_pred_self (f + 1))
  have htwo : 2 * (repGraph q a).cycleCountAt 4 0 = f * (f + 1) := by
    rw [cycleCountAt_four_zero_eq_natCard_twoSumSet hq hdim ha, hcard,
      Nat.mul_div_cancel' heven, Nat.add_sub_cancel, mul_comm]
  have h8 : 8 * (repGraph q a).cycleCount 4 = f ^ 3 * (f + 1) := by
    rw [eight_mul_cycleCount_four hdim a, htwo]
    ring
  exact ⟨h8, by rw [← h8, Nat.mul_div_cancel_left _ (by norm_num)]⟩

end Theorem47Nonzero

section Theorem47Zero

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, mul_add, ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma mul_choose_two_eq_three_mul_choose_three (n : ℕ) :
    (n + 1) * n.choose 2 = 3 * (n + 1).choose 3 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * ((k + 1 + 1) * (k + 1).choose 2) = 2 * (3 * (k + 1 + 1).choose 3) := by
      rw [Nat.choose_succ_succ (k + 1) 2, mul_add, mul_add, ← ih]
      have hc1 := two_mul_choose_two (k + 1)
      have hc0 := two_mul_choose_two k
      simp only [Nat.add_sub_cancel] at hc1
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel] at hc0
        have hL : 2 * ((m + 1 + 1 + 1) * (m + 1 + 1).choose 2) =
            (m + 1 + 1 + 1) * (2 * (m + 1 + 1).choose 2) := by ring
        have hR : 2 * (3 * (m + 1 + 1).choose 2) + 2 * ((m + 1 + 1) * (m + 1).choose 2) =
            3 * (2 * (m + 1 + 1).choose 2) + (m + 1 + 1) * (2 * (m + 1).choose 2) := by ring
        rw [hL, hR, hc1, hc0]
        ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

/-- **Theorem 4.7 (`a = 0`, `4`-cycles through `0` on `ℍ`)**: over a finite field `F` of
cardinality `f`, `(repGraph (hyperbolicPlane₂ F) 0).cycleCountAt 4 0 =
6 * (f - 1).choose 3 + (f - 1) ^ 2`. -/
theorem cycleCountAt_four_zero_hyperbolicPlane₂_zero (F : Type*) [Field F] [Finite F]
    [Fintype (Fin 2 → F)] :
    let f := Nat.card F
    (repGraph (hyperbolicPlane₂ F) 0).cycleCountAt 4 0 =
      6 * (f - 1).choose 3 + (f - 1) ^ 2 := by
  intro f
  cases nonempty_fintype F
  classical
  have hcardF : Fintype.card F = f := Nat.card_eq_fintype_card.symm
  have hf2 : 2 ≤ f := by rw [← hcardF]; exact Fintype.one_lt_card
  let G := repGraph (hyperbolicPlane₂ F) 0
  let N₂ : (Fin 2 → F) → Finset (Fin 2 → F) :=
    fun w ↦ Finset.univ.filter fun u ↦ G.Adj 0 u ∧ G.Adj u w
  have hadj0 : ∀ u : Fin 2 → F, G.Adj 0 u ↔ (u 0 ≠ 0 ∧ u 1 = 0) ∨ (u 0 = 0 ∧ u 1 ≠ 0) := by
    intro u
    simp only [G, repGraph_adj, zero_sub, QuadraticMap.map_neg, hyperbolicPlane₂_apply, mul_eq_zero]
    constructor
    · rintro ⟨hu0, h0 | h1⟩
      · right
        refine ⟨h0, fun h1 ↦ hu0 ?_⟩
        ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
      · left
        refine ⟨fun h0 ↦ hu0 ?_, h1⟩
        ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨fun h ↦ h0 (congrFun h.symm 0), Or.inr h1⟩
      · exact ⟨fun h ↦ h1 (congrFun h.symm 1), Or.inl h0⟩
  have hadj_uw : ∀ u w : Fin 2 → F, G.Adj u w ↔ u ≠ w ∧ (u 0 = w 0 ∨ u 1 = w 1) := by
    intro u w
    simp only [G, repGraph_adj, hyperbolicPlane₂_apply, Pi.sub_apply, mul_eq_zero, sub_eq_zero]
  let A : Finset (Fin 2 → F) := Finset.univ.filter fun w ↦ w 0 ≠ 0 ∧ w 1 = 0
  let B : Finset (Fin 2 → F) := Finset.univ.filter fun w ↦ w 0 = 0 ∧ w 1 ≠ 0
  let C : Finset (Fin 2 → F) := Finset.univ.filter fun w ↦ w 0 ≠ 0 ∧ w 1 ≠ 0
  have hA_card : A.card = f - 1 := by
    have hbij : A.card = (Finset.univ.erase (0 : F)).card := by
      refine Finset.card_bij (fun w _ ↦ w 0) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, Finset.mem_univ _⟩
      · intro w₁ hw₁ w₂ hw₂ h
        ext i; fin_cases i
        · exact h
        · exact (Finset.mem_filter.mp hw₁).2.2.trans (Finset.mem_filter.mp hw₂).2.2.symm
      · intro x hx
        exact ⟨![x, 0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hx).1, rfl⟩,
          rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hcardF]
  have hB_card : B.card = f - 1 := by
    have hbij : B.card = (Finset.univ.erase (0 : F)).card := by
      refine Finset.card_bij (fun w _ ↦ w 1) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.2, Finset.mem_univ _⟩
      · intro w₁ hw₁ w₂ hw₂ h
        ext i; fin_cases i
        · exact (Finset.mem_filter.mp hw₁).2.1.trans (Finset.mem_filter.mp hw₂).2.1.symm
        · exact h
      · intro y hy
        exact ⟨![0, y], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_erase.mp hy).1⟩,
          rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hcardF]
  have hC_card : C.card = (f - 1) ^ 2 := by
    have hbij : C.card = ((Finset.univ.erase (0 : F)) ×ˢ (Finset.univ.erase (0 : F))).card := by
      refine Finset.card_bij (fun w _ ↦ (w 0, w 1)) ?_ ?_ ?_
      · intro w hw
        have h := (Finset.mem_filter.mp hw).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩,
           Finset.mem_erase.mpr ⟨h.2, Finset.mem_univ _⟩⟩
      · intro w₁ _ w₂ _ h
        ext i; fin_cases i
        · exact (Prod.mk.inj h).1
        · exact (Prod.mk.inj h).2
      · rintro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        exact ⟨![x, y], Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1⟩, rfl⟩
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, hcardF, _root_.sq]
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦
    (Finset.mem_filter.mp hwA).2.1 (Finset.mem_filter.mp hwB).2.1
  have hdisj_ABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun w hwAB hwC ↦ by
    rcases Finset.mem_union.mp hwAB with hwA | hwB
    · exact (Finset.mem_filter.mp hwC).2.2 (Finset.mem_filter.mp hwA).2.2
    · exact (Finset.mem_filter.mp hwC).2.1 (Finset.mem_filter.mp hwB).2.1
  have hunion : Finset.univ.erase (0 : Fin 2 → F) = A ∪ B ∪ C := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, A, B, C]
    constructor
    · intro hw0
      by_cases h0 : w 0 = 0
      · by_cases h1 : w 1 = 0
        · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hw0
        · exact Or.inl (Or.inr ⟨h0, h1⟩)
      · by_cases h1 : w 1 = 0
        · exact Or.inl (Or.inl ⟨h0, h1⟩)
        · exact Or.inr ⟨h0, h1⟩
    · rintro ((⟨h0, _⟩ | ⟨_, h1⟩) | ⟨h0, _⟩) <;> intro h
      · exact h0 (congrFun h 0)
      · exact h1 (congrFun h 1)
      · exact h0 (congrFun h 0)
  have hN2_A : ∀ w ∈ A, N₂ w = A.erase w := by
    intro w hw
    obtain ⟨hw0, hw1⟩ := (Finset.mem_filter.mp hw).2
    ext u
    simp only [N₂, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hadj0,
      hadj_uw]
    constructor
    · rintro ⟨(⟨hu0, hu1⟩ | ⟨hu0, hu1⟩), huw, hcoord⟩
      · exact ⟨huw, hu0, hu1⟩
      · rcases hcoord with h0 | h1
        · exact absurd (hu0.symm.trans h0) hw0.symm
        · exact absurd (h1.trans hw1) hu1
    · rintro ⟨huw, hu0, hu1⟩
      exact ⟨Or.inl ⟨hu0, hu1⟩, huw, Or.inr (hu1.trans hw1.symm)⟩
  have hN2_B : ∀ w ∈ B, N₂ w = B.erase w := by
    intro w hw
    obtain ⟨hw0, hw1⟩ := (Finset.mem_filter.mp hw).2
    ext u
    simp only [N₂, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hadj0,
      hadj_uw]
    constructor
    · rintro ⟨(⟨hu0, hu1⟩ | ⟨hu0, hu1⟩), huw, hcoord⟩
      · rcases hcoord with h0 | h1
        · exact absurd (h0.trans hw0) hu0
        · exact absurd (hu1.symm.trans h1) hw1.symm
      · exact ⟨huw, hu0, hu1⟩
    · rintro ⟨huw, hu0, hu1⟩
      exact ⟨Or.inr ⟨hu0, hu1⟩, huw, Or.inl (hu0.trans hw0.symm)⟩
  have hN2_C : ∀ w ∈ C, N₂ w = {![w 0, 0], ![0, w 1]} := by
    intro w hw
    obtain ⟨hw0, hw1⟩ := (Finset.mem_filter.mp hw).2
    ext u
    simp only [N₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hadj0, hadj_uw]
    constructor
    · rintro ⟨(⟨hu0, hu1⟩ | ⟨hu0, hu1⟩), _, hcoord⟩
      · left
        have h0 : u 0 = w 0 := hcoord.resolve_right (by rwa [hu1, eq_comm])
        ext i; fin_cases i <;> [exact h0; exact hu1]
      · right
        have h1 : u 1 = w 1 := hcoord.resolve_left (by rwa [hu0, eq_comm])
        ext i; fin_cases i <;> [exact hu0; exact h1]
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨hw0, rfl⟩, fun h ↦ hw1 (congrFun h.symm 1), Or.inl rfl⟩
      · exact ⟨Or.inr ⟨rfl, hw1⟩, fun h ↦ hw0 (congrFun h.symm 0), Or.inr rfl⟩
  have hsum_A : ∑ w ∈ A, (N₂ w).card.choose 2 = 3 * (f - 1).choose 3 := by
    have hconst : ∀ w ∈ A, (N₂ w).card.choose 2 = (f - 2).choose 2 := by
      intro w hw
      rw [hN2_A w hw, Finset.card_erase_of_mem hw, hA_card, show f - 1 - 1 = f - 2 by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hA_card, smul_eq_mul]
    have hch := mul_choose_two_eq_three_mul_choose_three (f - 2)
    rwa [show f - 2 + 1 = f - 1 by omega] at hch
  have hsum_B : ∑ w ∈ B, (N₂ w).card.choose 2 = 3 * (f - 1).choose 3 := by
    have hconst : ∀ w ∈ B, (N₂ w).card.choose 2 = (f - 2).choose 2 := by
      intro w hw
      rw [hN2_B w hw, Finset.card_erase_of_mem hw, hB_card, show f - 1 - 1 = f - 2 by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hB_card, smul_eq_mul]
    have hch := mul_choose_two_eq_three_mul_choose_three (f - 2)
    rwa [show f - 2 + 1 = f - 1 by omega] at hch
  have hsum_C : ∑ w ∈ C, (N₂ w).card.choose 2 = (f - 1) ^ 2 := by
    have hconst : ∀ w ∈ C, (N₂ w).card.choose 2 = 1 := by
      intro w hw
      obtain ⟨hw0, _⟩ := (Finset.mem_filter.mp hw).2
      have hne : (![w 0, 0] : Fin 2 → F) ≠ ![0, w 1] := fun h ↦ hw0 (congrFun h 0)
      rw [hN2_C w hw, Finset.card_pair hne]; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hC_card, smul_eq_mul, mul_one]
  change G.cycleCountAt 4 0 = 6 * (f - 1).choose 3 + (f - 1) ^ 2
  rw [cycleCountAt_four_eq_sum_choose_two]
  change ∑ w ∈ Finset.univ.erase (0 : Fin 2 → F), (N₂ w).card.choose 2 = _
  rw [hunion, Finset.sum_union hdisj_ABC, Finset.sum_union hdisj_AB, hsum_A, hsum_B, hsum_C]
  ring

/-- **Theorem 4.7 (Table 6, cell 5, `a = 0`)**: for a `2`-dimensional polar-nondegenerate isotropic
quadratic form `q` over a finite field `F` of cardinality `f`,
`4 * cycleCount 4 = f ^ 2 * (6 * (f - 1).choose 3 + (f - 1) ^ 2)` and
`cycleCount 4 = f ^ 2 * (6 * (f - 1).choose 3 + (f - 1) ^ 2) / 4`. -/
theorem cycleCount_four_dim_two_zero {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Fintype V] {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) (hiso : ¬ q.Anisotropic) :
    let f := Nat.card F
    4 * (repGraph q 0).cycleCount 4 = f ^ 2 * (6 * (f - 1).choose 3 + (f - 1) ^ 2) ∧
      (repGraph q 0).cycleCount 4 = f ^ 2 * (6 * (f - 1).choose 3 + (f - 1) ^ 2) / 4 := by
  intro f
  cases nonempty_fintype F
  obtain ⟨e⟩ := (binary_dichotomy_and_isRound_of_finite hq hdim).1.resolve_left hiso
  let φ : repGraph q 0 ≃g repGraph (hyperbolicPlane₂ F) 0 := repGraphIsoOfIsometryEquiv e 0
  have hφ0 : φ 0 = 0 := map_zero e.toLinearEquiv
  have hat : (repGraph q 0).cycleCountAt 4 0 = 6 * (f - 1).choose 3 + (f - 1) ^ 2 := by
    have hiso_at := φ.cycleCountAt_eq 4 0
    rw [hφ0] at hiso_at
    rw [← hiso_at]
    exact cycleCountAt_four_zero_hyperbolicPlane₂_zero F
  have h4 : 4 * (repGraph q 0).cycleCount 4 = f ^ 2 * (6 * (f - 1).choose 3 + (f - 1) ^ 2) := by
    have hmul : 4 * (repGraph q 0).cycleCount 4 =
        Fintype.card V * (repGraph q 0).cycleCountAt 4 0 :=
      SimpleGraph.mul_cycleCount_addCayley (valueSet q 0) 4
    rw [hmul, card_space_dim_two hdim, hat]
  exact ⟨h4, by rw [← h4, Nat.mul_div_cancel_left _ (by norm_num)]⟩

/-- **Theorem 4.7 (`main.tex:1173–1192`, Table 6)**: complete unified `4`-cycle count
table for every `2`-dimensional polar-nondegenerate quadratic form `q` over a finite field `F` of
cardinality `f` and every `a ∈ D̃(q)` (`nonzeroRepSet q`). -/
theorem cycleCount_four_dim_two_table {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Fintype V] {q : QuadraticForm F V}
    (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 2) {a : F}
    (ha_mem : a ∈ nonzeroRepSet q) :
    let f := Nat.card F
    (a ≠ 0 → ¬ q.Anisotropic → (2 : F) ≠ 0 →
      (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 3) / 8) ∧
    (a ≠ 0 → ¬ q.Anisotropic → (2 : F) = 0 →
      (repGraph q a).cycleCount 4 = f ^ 2 * (f - 1) * (f - 2) / 8) ∧
    (a ≠ 0 → q.Anisotropic → (2 : F) ≠ 0 →
      (repGraph q a).cycleCount 4 = f ^ 2 * (f + 1) * (f - 1) / 8) ∧
    (a ≠ 0 → q.Anisotropic → (2 : F) = 0 →
      (repGraph q a).cycleCount 4 = f ^ 3 * (f + 1) / 8) ∧
    (a = 0 → ¬ q.Anisotropic ∧
      (repGraph q a).cycleCount 4 = f ^ 2 * (6 * (f - 1).choose 3 + (f - 1) ^ 2) / 4) := by
  refine ⟨fun ha hiso h2 ↦ (cycleCount_four_dim_two_isotropic_char_ne_two hq hdim hiso h2 ha).2,
    fun ha hiso h2 ↦ (cycleCount_four_dim_two_isotropic_char_two hq hdim hiso h2 ha).2,
    fun ha haniso h2 ↦ (cycleCount_four_dim_two_anisotropic_char_ne_two hq hdim haniso h2 ha).2,
    fun ha haniso h2 ↦ (cycleCount_four_dim_two_anisotropic_char_two hq hdim haniso h2 ha).2,
    fun ha0 ↦ ?_⟩
  subst ha0
  have hiso : ¬ q.Anisotropic := by
    rw [QuadraticMap.not_anisotropic_iff_exists]
    exact mem_nonzeroRepSet.mp ha_mem
  exact ⟨hiso, (cycleCount_four_dim_two_zero hq hdim hiso).2⟩

end Theorem47Zero

/-! ### 4. Higher-Dimensional Non-Uniqueness Example (`main.tex:1258–1262`) -/

section HigherDimExample

/-- **Higher-dimensional non-uniqueness example (`main.tex:1258–1262`)**: over `ZMod 5` with
`q = ⟨1, 1, 1⟩`, `a = 1`, and shared diagonal vertex `w = ![1, 4, 0]`, the two walks
`c₁ = (0, ![0, 4, 0], w, ![2, 1, 1], 0)` and `c₂ = (0, ![0, 4, 0], w, ![1, 0, 0], 0)` are valid
`4`-cycles in `repGraph q 1` whose unoriented `SimpleCycle`s are distinct, both belong to
`(repGraph q 1).cyclesOfLengthAt 4 0`, and both contain `w` opposite `0`. -/
theorem higher_dim_four_cycle_nonunique_zmod_five :
    let q := QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 3 ↦ (1 : ZMod 5))
    let G := repGraph q 1
    let w : Fin 3 → ZMod 5 := ![1, 4, 0]
    let u₁ : Fin 3 → ZMod 5 := ![0, 4, 0]
    let v₁ : Fin 3 → ZMod 5 := ![2, 1, 1]
    let u₂ : Fin 3 → ZMod 5 := ![0, 4, 0]
    let v₂ : Fin 3 → ZMod 5 := ![1, 0, 0]
    ∃ (c₁ c₂ : G.Walk 0 0) (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle),
      c₁.support = [0, u₁, w, v₁, 0] ∧
      c₂.support = [0, u₂, w, v₂, 0] ∧
      c₁.length = 4 ∧
      c₂.length = 4 ∧
      SimpleCycle.ofWalk c₁ hc₁ ≠ SimpleCycle.ofWalk c₂ hc₂ ∧
      SimpleCycle.ofWalk c₁ hc₁ ∈ G.cyclesOfLengthAt 4 0 ∧
      SimpleCycle.ofWalk c₂ hc₂ ∈ G.cyclesOfLengthAt 4 0 ∧
      (SimpleCycle.ofWalk c₁ hc₁).HasVert w ∧
      (SimpleCycle.ofWalk c₂ hc₂).HasVert w := by
  intro q G w u₁ v₁ u₂ v₂
  have hq_eval : ∀ x : Fin 3 → ZMod 5, q x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := fun x ↦ by
    simp only [q, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, one_smul]
  have h0u₁ : G.Adj 0 u₁ := repGraph_adj.mpr ⟨by decide, by rw [hq_eval]; decide⟩
  have hu₁w : G.Adj u₁ w := repGraph_adj.mpr ⟨by decide, by rw [hq_eval]; decide⟩
  have hwv₁ : G.Adj w v₁ := repGraph_adj.mpr ⟨by decide, by rw [hq_eval]; decide⟩
  have hv₁0 : G.Adj v₁ 0 := repGraph_adj.mpr ⟨by decide, by rw [hq_eval]; decide⟩
  have h0u₂ : G.Adj 0 u₂ := h0u₁
  have hu₂w : G.Adj u₂ w := hu₁w
  have hwv₂ : G.Adj w v₂ := repGraph_adj.mpr ⟨by decide, by rw [hq_eval]; decide⟩
  have hv₂0 : G.Adj v₂ 0 := repGraph_adj.mpr ⟨by decide, by rw [hq_eval]; decide⟩
  let c₁ : G.Walk 0 0 := .cons h0u₁ (.cons hu₁w (.cons hwv₁ (.cons hv₁0 .nil)))
  let c₂ : G.Walk 0 0 := .cons h0u₂ (.cons hu₂w (.cons hwv₂ (.cons hv₂0 .nil)))
  have hc₁ : c₁.IsCycle := isCycle_four_walk h0u₁ hu₁w hwv₁ hv₁0 (by decide) (by decide)
  have hc₂ : c₂.IsCycle := isCycle_four_walk h0u₂ hu₂w hwv₂ hv₂0 (by decide) (by decide)
  have hne : SimpleCycle.ofWalk c₁ hc₁ ≠ SimpleCycle.ofWalk c₂ hc₂ := by
    intro heq
    have hv₁_on : (SimpleCycle.ofWalk c₂ hc₂).HasVert v₁ := by
      rw [← heq, SimpleCycle.hasVert_ofWalk_iff]
      simp [c₁]
    rw [SimpleCycle.hasVert_ofWalk_iff] at hv₁_on
    have hnot : v₁ ∉ ([0, u₂, w, v₂, 0] : List (Fin 3 → ZMod 5)) := by decide
    exact hnot hv₁_on
  refine ⟨c₁, c₂, hc₁, hc₂, rfl, rfl, rfl, rfl, hne, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.mem_cyclesOfLengthAt, SimpleCycle.length_ofWalk,
      SimpleCycle.hasVert_ofWalk_iff]
    exact ⟨rfl, by simp [c₁]⟩
  · rw [SimpleGraph.mem_cyclesOfLengthAt, SimpleCycle.length_ofWalk,
      SimpleCycle.hasVert_ofWalk_iff]
    exact ⟨rfl, by simp [c₂]⟩
  · rw [SimpleCycle.hasVert_ofWalk_iff]; simp [c₁]
  · rw [SimpleCycle.hasVert_ofWalk_iff]; simp [c₂]

end HigherDimExample

end Papers.arxiv_2503_01721

end
