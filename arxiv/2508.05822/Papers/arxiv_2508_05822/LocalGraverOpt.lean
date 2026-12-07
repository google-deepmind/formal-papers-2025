module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Sven Leyffer, and Miles
   Bakenhus, "Augmentation Algorithms for Integer Programs with Total Variation-like
   Regularization", arXiv:2508.05822 (2025-08-20), https://arxiv.org/abs/2508.05822v2.
   Copyright © 2025 Dominic Yang, Sven Leyffer, Miles Bakenhus. Retained manuscript notice:
   created by UChicago Argonne, LLC, Operator of Argonne National Laboratory, under U.S. DOE
   Contract No. DE-AC02-06CH11357, with retained U.S. Government worldwide license.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical definitions, statements, and proofs adapted and
   formalized in Lean 4; no endorsement by the original authors, Argonne National Laboratory, the
   U.S. Department of Energy, or arXiv is implied.
-/

public import Papers.arxiv_2508_05822.ForestConverse
public import Papers.arxiv_2508_05822.PenaltyPolishing
public import Papers.arxiv_2508_05822.SplitGraver

/-!
# Local Graver Optimality, Minimal-Budget Trajectories, and Grid Non-Vacuity

This module formalizes Section 3.1 of Dominic Yang, Sven Leyffer, and Miles Bakenhus,
*"Augmentation Algorithms for Integer Programs with Total Variation-like Regularization"*
(`arXiv:2508.05822`), together with a standing-assumption-compliant counterexample to the
$2^{|S|}$ fiber count typo in Section 2.4.1 and concrete joint non-vacuity theorems on the
two-dimensional grid digraph `gridDigraph 2 2`:

1. **Local Graver optimality and Proposition 9**:
   the local $\mathfrak{G}_{A_{\mathrm{TV}}}$-optimality predicate `IsLocalGraverOptimal`,
   equivalence with local optimality under weakly connected `± charVec S` moves
   (`isLocalGraverOptimal_iff_connected_moves`), exact global optimality when the budget constraint
   is inactive (`isUnconstrainedOptimal_of_isLocalGraverOptimal_unconstrained`), Proposition 9
   (`isOneOptimal_of_isLocalGraverOptimal`), and a concrete 2-vertex directed-path counterexample
   (`exists_isLocalGraverOptimal_not_isTwoOptimal`) showing that local Graver optimality does not
   imply 2-optimality.
2. **Monotone feasible Graver trajectories from minimal-budget points (Proposition 10)**:
   `exists_monotone_graver_sequence_from_min_budget` (and its explicit budget-threshold corollary
   `exists_monotone_graver_sequence_from_min_budget_of_le_Δ`), constructing a finite conformal
   Graver sequence in `tvFeasibleSet Q H Δ` from any coordinatewise minimal-budget box point `x₀`
   to a global constrained optimum with antitone objective values.
3. **Section 2.4.1 fiber-multiplicity counterexample on `gridDigraph 2 2`**:
   `grid2x2_corner_splitGraver_fiber_ne_two_pow_card`, proving on the loopless weakly connected
   $2 \times 2$ grid graph that the corner singleton `S = {(0, 0)}` has `S.ncard = 1`,
   `(cutBoundary D S).ncard = 2`, and split-Graver fiber size
   `{z ∈ tvSplitGraverSet2 D | z ∘ Sum.inl = charVec S}.ncard = 4 ≠ 2 ^ S.ncard`.
4. **Intended-domain joint non-vacuity on `gridDigraph 2 2`**:
   `grid2x2_imageReconstruction_joint_nonvacuity` ($Q = 3$, image reconstruction with strictly
   improving trajectory, singleton spanning-forest basis, 2-opt polishing, and nontrivial
   Proposition 12 ratio $p \ge 1 / 4$) and `grid2x2_trustRegion_joint_nonvacuity` ($Q = 1$,
   $\ell_1$ trust-region subproblem with strictly improving trajectory from the integer center and
   continuous-relaxation rounding of a strictly fractional interior point).

## Main declarations

- `IsLocalGraverOptimal`, `isLocalGraverOptimal_iff_connected_moves`,
  `isUnconstrainedOptimal_of_isLocalGraverOptimal_unconstrained`,
  `isOneOptimal_of_isLocalGraverOptimal`, `exists_isLocalGraverOptimal_not_isTwoOptimal`
- `exists_monotone_graver_sequence_from_min_budget`,
  `exists_monotone_graver_sequence_from_min_budget_of_le_Δ`
- `grid2x2_corner_splitGraver_fiber_ne_two_pow_card`
- `grid2x2_imageReconstruction_joint_nonvacuity`, `grid2x2_trustRegion_joint_nonvacuity`

## Source correspondence

Compiled source in `CoAP_submission.tex`:
- Section 3.1 (lines 987–996, Proposition 9): `IsLocalGraverOptimal`,
  `isLocalGraverOptimal_iff_connected_moves`,
  `isUnconstrainedOptimal_of_isLocalGraverOptimal_unconstrained`,
  `isOneOptimal_of_isLocalGraverOptimal`, `exists_isLocalGraverOptimal_not_isTwoOptimal`.
- Section 3.1 (`\label{prop:minimal-budget}`, Proposition 10, lines 999–1011):
  `exists_monotone_graver_sequence_from_min_budget`,
  `exists_monotone_graver_sequence_from_min_budget_of_le_Δ`.
- Section 2.4.1 (line 642 counterexample witness):
  `grid2x2_corner_splitGraver_fiber_ne_two_pow_card`.
- Section 1 & Sections
  2–3 joint instantiation: `grid2x2_imageReconstruction_joint_nonvacuity`,
  `grid2x2_trustRegion_joint_nonvacuity`.

## Formalization notes

In Section 2.4.1 (`CoAP_submission.tex` line 642, preceding `\label{thm:alt-graver-basis}`), the
statement "For each connected $S \subset V$, there are $2^{|S|}$ such moves" writes $2^{|S|}$ in
place of $2^{|\delta(S)|}$ (`ncard_tvSplitConnectedMove_fiber`). On the loopless weakly connected
benchmark graph `gridDigraph 2 2`, the proper connected singleton `S = {(0, 0)}` satisfies
`|S| = 1` and `|\delta(S)| = 2`, yielding $2^2 = 4 \ne 2 = 2^1$ moves
(`grid2x2_corner_splitGraver_fiber_ne_two_pow_card`).
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Local Graver optimality and 1-optimality -/

section LocalGraverOptimality
variable {V : Type*} [Fintype V]

/-- Local $\mathfrak{G}_{A_{\mathrm{TV}}}$-optimality predicate: a feasible point
`x ∈ tvFeasibleSet Q H Δ` is locally Graver-optimal if no feasible unit Graver step
`x + (g ∘ Sum.inl)` (`g ∈ (tvConstraintMatrix D).graverBasis`) strictly decreases
`tvObjective D F G`. -/
def IsLocalGraverOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) (x : V → ℤ) : Prop :=
  x ∈ tvFeasibleSet Q H Δ ∧
    ∀ g ∈ (tvConstraintMatrix D).graverBasis,
      x + (g ∘ Sum.inl) ∈ tvFeasibleSet Q H Δ →
        tvObjective D F G x ≤ tvObjective D F G (x + (g ∘ Sum.inl))

lemma isLocalGraverOptimal_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) (x : V → ℤ) :
    IsLocalGraverOptimal D Q F G H Δ x =
      (x ∈ tvFeasibleSet Q H Δ ∧
        ∀ g ∈ (tvConstraintMatrix D).graverBasis,
          x + (g ∘ Sum.inl) ∈ tvFeasibleSet Q H Δ →
            tvObjective D F G x ≤ tvObjective D F G (x + (g ∘ Sum.inl))) := by
  simp [IsLocalGraverOptimal]

@[simp, grind =] theorem isLocalGraverOptimal_iff {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ} :
    IsLocalGraverOptimal D Q F G H Δ x ↔
      x ∈ tvFeasibleSet Q H Δ ∧
        ∀ g ∈ (tvConstraintMatrix D).graverBasis,
          x + (g ∘ Sum.inl) ∈ tvFeasibleSet Q H Δ →
            tvObjective D F G x ≤ tvObjective D F G (x + (g ∘ Sum.inl)) := by
  rw [isLocalGraverOptimal_def]

/-- Every locally Graver-optimal point belongs to `tvFeasibleSet Q H Δ`. -/
theorem IsLocalGraverOptimal.feasible {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ}
    (hx : IsLocalGraverOptimal D Q F G H Δ x) : x ∈ tvFeasibleSet Q H Δ :=
  (isLocalGraverOptimal_iff.mp hx).1

/-- Every globally constrained-optimal solution is locally Graver-optimal. -/
theorem IsConstrainedOptimal.isLocalGraverOptimal {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ}
    (hx : IsConstrainedOptimal D Q F G H Δ x) : IsLocalGraverOptimal D Q F G H Δ x := by
  rw [isConstrainedOptimal_iff] at hx
  exact isLocalGraverOptimal_iff.mpr ⟨hx.1, fun _ _ hfeas ↦ hx.2 _ hfeas⟩

/-- On a loopless finite digraph, `IsLocalGraverOptimal D Q F G H Δ x` is equivalent to feasibility
together with local optimality against all feasible connected-subgraph steps `x ± charVec S`. -/
theorem isLocalGraverOptimal_iff_connected_moves {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ}
    {x : V → ℤ} :
    IsLocalGraverOptimal D Q F G H Δ x ↔
      x ∈ tvFeasibleSet Q H Δ ∧
        ∀ S : Set V, InducesWeaklyConnected D S →
          (x + charVec S ∈ tvFeasibleSet Q H Δ →
              tvObjective D F G x ≤ tvObjective D F G (x + charVec S)) ∧
            (x - charVec S ∈ tvFeasibleSet Q H Δ →
              tvObjective D F G x ≤ tvObjective D F G (x - charVec S)) := by
  rw [isLocalGraverOptimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ⟨?_, ?_⟩, fun h g hg hfeas ↦ ?_⟩
  · have hg := tvLift_charVec_mem_graverBasis hD hS
    have hproj :
        (Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)) : V ⊕ Arc D → ℤ) ∘
          Sum.inl = charVec S := rfl
    simpa [hproj] using h _ hg
  · have hg := neg_tvLift_charVec_mem_graverBasis hD hS
    have hproj :
        x + ((-Sum.elim (charVec S)
          (charVec (outCut D S) - charVec (inCut D S)) : V ⊕ Arc D → ℤ) ∘ Sum.inl) =
          x - charVec S := by
      ext v; simp [sub_eq_add_neg]
    simpa [hproj] using h _ hg
  · obtain ⟨S, hS, rfl | rfl⟩ := (mem_graverBasis_tvConstraintMatrix_iff hD).mp hg
    · exact (h S hS).1 hfeas
    · have hproj :
          x + ((-Sum.elim (charVec S)
            (charVec (outCut D S) - charVec (inCut D S)) : V ⊕ Arc D → ℤ) ∘ Sum.inl) =
            x - charVec S := by
        ext v; simp [sub_eq_add_neg]
      rw [hproj] at hfeas ⊢
      exact (h S hS).2 hfeas

/-- When the budget constraint is inactive on `intBox V Q` (`∀ y ∈ intBox V Q, tvBudget H y ≤ Δ`)
and `F v`, `G e` are convex, every locally Graver-optimal point is globally unconstrained-optimal
on `intBox V Q`. -/
theorem isUnconstrainedOptimal_of_isLocalGraverOptimal_unconstrained {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    {H : V → ℝ → ℝ} {Δ : ℝ} (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v))
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    (huncon : ∀ y ∈ intBox V Q, tvBudget H y ≤ Δ) {x : V → ℤ}
    (hx : IsLocalGraverOptimal D Q F G H Δ x) :
    IsUnconstrainedOptimal D Q F G x := by
  obtain ⟨hx_feas, hconn⟩ := (isLocalGraverOptimal_iff_connected_moves hD).mp hx
  refine isUnconstrainedOptimal_of_connected_moves hD hF hG (mem_tvFeasibleSet_iff.mp hx_feas).1
    fun S hS ↦
    ⟨fun hadd ↦ (hconn S hS).1 (mem_tvFeasibleSet_iff.mpr ⟨hadd, huncon _ hadd⟩),
     fun hsub ↦ (hconn S hS).2 (mem_tvFeasibleSet_iff.mpr ⟨hsub, huncon _ hsub⟩)⟩

/-- On any loopless finite digraph, every locally $\mathfrak{G}_{A_{\mathrm{TV}}}$-optimal point
`x` is 1-optimal (`IsKOptimal D Q F G H Δ 1 x`). -/
theorem isOneOptimal_of_isLocalGraverOptimal {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ}
    {x : V → ℤ} (hx : IsLocalGraverOptimal D Q F G H Δ x) :
    IsKOptimal D Q F G H Δ 1 x := by
  obtain ⟨hx_feas, hconn⟩ := (isLocalGraverOptimal_iff_connected_moves hD).mp hx
  rw [isKOptimal_iff]
  refine ⟨hx_feas, fun x' hx' hdist ↦ ?_⟩
  rcases (l1IntDist_le_one_iff x x').mp hdist with rfl | ⟨v, rfl | rfl⟩
  · exact le_rfl
  · exact (hconn {v} (inducesWeaklyConnected_singleton D v)).1 hx'
  · exact (hconn {v} (inducesWeaklyConnected_singleton D v)).2 hx'

end LocalGraverOptimality

section NonTwoOptimalWitness

/-- Concrete separation between local Graver optimality and 2-optimality: on the connected
2-vertex directed path `D = gridDigraph 1 2` with `Q = 1`, `Δ = 1`, linear budget
`H = linearBudgetTerm`, positive TV weight `G = tvAbsEdgeTerm (1 / 2)`, and convex linear fidelity
`F`, the feasible point `x = charVec {(0, 0)}` is locally Graver-optimal (and hence 1-optimal) but
is not 2-optimal because swapping `(1, 0)` to `(0, 1)` at $\ell_1$ distance `2` strictly decreases
the objective from `-1 / 2` to `-3 / 2`. -/
theorem exists_isLocalGraverOptimal_not_isTwoOptimal :
    let D := gridDigraph 1 2
    let u₀ : Fin 1 × Fin 2 := (0, 0)
    let F : Fin 1 × Fin 2 → ℝ → ℝ :=
      linearFidelityTerm (fun v ↦ if v = u₀ then (-1 : ℝ) else -2)
    let G : Arc D → ℝ → ℝ := tvAbsEdgeTerm (1 / 2 : ℝ)
    let H : Fin 1 × Fin 2 → ℝ → ℝ := linearBudgetTerm
    let x : Fin 1 × Fin 2 → ℤ := charVec {u₀}
    D.IsLoopless ∧
      InducesWeaklyConnected D Set.univ ∧
      Fintype.card (Arc D) = 1 ∧
      (∀ v, ConvexOn ℝ Set.univ (F v)) ∧
      (∀ e, ConvexOn ℝ Set.univ (G e)) ∧
      (∀ v, ConvexOn ℝ Set.univ (H v)) ∧
      IsLocalGraverOptimal D 1 F G H 1 x ∧
      ¬ IsKOptimal D 1 F G H 1 2 x := by
  intro D u₀ F G H x
  let u₁ : Fin 1 × Fin 2 := (0, 1)
  have hloop : D.IsLoopless := isLoopless_gridDigraph 1 2
  have hconn_univ : InducesWeaklyConnected D Set.univ :=
    inducesWeaklyConnected_univ_gridDigraph (by decide) (by decide)
  have hcard_arc : Fintype.card (Arc D) = 1 := by decide
  have hu_ne : u₀ ≠ u₁ := by decide
  have hsum_V : ∀ f : Fin 1 × Fin 2 → ℝ, (∑ v : Fin 1 × Fin 2, f v) = f u₀ + f u₁ := fun f ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  let e₀ : Arc D := ⟨(u₀, u₁), Or.inl ⟨rfl, rfl⟩⟩
  have harc_uniq : ∀ e : Arc D, e = e₀ := by
    rintro ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩
    fin_cases i₁; fin_cases j₁ <;> (fin_cases i₂; fin_cases j₂)
    · simp [D, gridDigraph_adj] at hadj
    · rfl
    · simp [D, gridDigraph_adj] at hadj
    · simp [D, gridDigraph_adj] at hadj
  have hsum_E : ∀ g : Arc D → ℝ, (∑ e : Arc D, g e) = g e₀ := fun g ↦ by
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ (hne (harc_uniq e)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ e₀)).elim)]
  have hx_u0 : x u₀ = 1 := charVec_of_mem (Set.mem_singleton u₀)
  have hx_u1 : x u₁ = 0 := charVec_of_notMem (Set.mem_singleton_iff.not.mpr hu_ne.symm)
  have hx_feas : x ∈ tvFeasibleSet 1 H 1 := by
    rw [mem_tvFeasibleSet_iff]
    refine ⟨mem_intBox_iff.mpr fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j
      · change 0 ≤ x u₀ ∧ x u₀ ≤ 1; omega
      · change 0 ≤ x u₁ ∧ x u₁ ≤ 1; omega
    · rw [tvBudget_apply, hsum_V]; simp [H, hx_u0, hx_u1]
  have hJ_x : tvObjective D F G x = -1 / 2 := by
    rw [tvObjective_apply, hsum_V, hsum_E]
    simp [F, G, e₀, hx_u0, hx_u1, hu_ne.symm]
    norm_num
  have hJ_zero : tvObjective D F G 0 = 0 := by
    rw [tvObjective_apply, hsum_V, hsum_E]
    simp [F, G, e₀]
  have hloc : IsLocalGraverOptimal D 1 F G H 1 x := by
    rw [isLocalGraverOptimal_iff_connected_moves hloop]
    refine ⟨hx_feas, fun S _ ↦ ⟨fun hadd ↦ ?_, fun hsub ↦ ?_⟩⟩
    · obtain ⟨hadd_box, hadd_bud⟩ := mem_tvFeasibleSet_iff.mp hadd
      have hbox := mem_intBox_iff.mp hadd_box
      have hbud : ((x + charVec S) u₀ : ℝ) + ((x + charVec S) u₁ : ℝ) ≤ 1 := by
        simpa [tvBudget_apply, hsum_V, H] using hadd_bud
      have hbudZ : (x + charVec S) u₀ + (x + charVec S) u₁ ≤ 1 := by exact_mod_cast hbud
      have hnn0 : 0 ≤ charVec S u₀ := charVec_nonneg S u₀
      have h1 : (x + charVec S) u₀ = 1 := by
        have := (hbox u₀).2; simp only [Pi.add_apply, hx_u0] at this hbudZ ⊢; omega
      have h2 : (x + charVec S) u₁ = 0 := by
        have := (hbox u₁).1; omega
      have heq : x + charVec S = x := by
        ext ⟨i, j⟩; fin_cases i; fin_cases j
        · exact h1.trans hx_u0.symm
        · exact h2.trans hx_u1.symm
      rw [heq]
    · obtain ⟨hsub_box, _⟩ := mem_tvFeasibleSet_iff.mp hsub
      have hbox := mem_intBox_iff.mp hsub_box
      have hnn1 : 0 ≤ charVec S u₁ := charVec_nonneg S u₁
      have h2 : (x - charVec S) u₁ = 0 := by
        have hlo := (hbox u₁).1
        simp only [Pi.sub_apply, hx_u1] at hlo ⊢; omega
      have h0_or_1 : (x - charVec S) u₀ = 0 ∨ (x - charVec S) u₀ = 1 := by
        have hlu := hbox u₀; omega
      rcases h0_or_1 with h0 | h1
      · have heq0 : x - charVec S = 0 := by
          ext ⟨i, j⟩; fin_cases i; fin_cases j
          · exact h0
          · exact h2
        rw [heq0, hJ_x, hJ_zero]; norm_num
      · have heqx : x - charVec S = x := by
          ext ⟨i, j⟩; fin_cases i; fin_cases j
          · exact h1.trans hx_u0.symm
          · exact h2.trans hx_u1.symm
        rw [heqx]
  have hnot_two : ¬ IsKOptimal D 1 F G H 1 2 x := by
    intro h2opt
    let y : Fin 1 × Fin 2 → ℤ := charVec {u₁}
    have hy_u0 : y u₀ = 0 := charVec_of_notMem (Set.mem_singleton_iff.not.mpr hu_ne)
    have hy_u1 : y u₁ = 1 := charVec_of_mem (Set.mem_singleton u₁)
    have hy_feas : y ∈ tvFeasibleSet 1 H 1 := by
      rw [mem_tvFeasibleSet_iff]
      refine ⟨mem_intBox_iff.mpr fun ⟨i, j⟩ ↦ ?_, ?_⟩
      · fin_cases i; fin_cases j
        · change 0 ≤ y u₀ ∧ y u₀ ≤ 1; omega
        · change 0 ≤ y u₁ ∧ y u₁ ≤ 1; omega
      · rw [tvBudget_apply, hsum_V]; simp [H, hy_u0, hy_u1]
    have hdist : l1IntDist x y ≤ 2 := by
      have hd : (l1IntDist x y : ℝ) = 2 := by
        rw [cast_l1IntDist_eq_sum_abs, hsum_V, hx_u0, hx_u1, hy_u0, hy_u1]; norm_num
      exact_mod_cast hd.le
    have hJ_y : tvObjective D F G y = -3 / 2 := by
      rw [tvObjective_apply, hsum_V, hsum_E]
      simp [F, G, e₀, hy_u0, hy_u1, hu_ne.symm]
      norm_num
    have hle := (isKOptimal_iff.mp h2opt).2 y hy_feas hdist
    rw [hJ_x, hJ_y] at hle
    linarith
  exact ⟨hloop, hconn_univ, hcard_arc,
    convexOn_linearFidelityTerm _, convexOn_tvAbsEdgeTerm (by norm_num), convexOn_linearBudgetTerm,
    hloc, hnot_two⟩

end NonTwoOptimalWitness

/-! ### Monotone Graver trajectories from minimal-budget points -/

section Proposition10
variable {V : Type*} [Fintype V]

/-- On any finite loopless digraph `D` with convex vertex objectives `F v`, convex arc penalties
`G e`, and convex vertex budget terms `H v`, if `x₀ ∈ intBox V Q` minimizes each `H v` over
`{0, ..., Q}` and `tvFeasibleSet Q H Δ` is nonempty, there exists a finite sequence of positive
Graver steps `xSeq (k + 1) = xSeq k + α k • (g k ∘ Sum.inl)`
(`g k ∈ (tvConstraintMatrix D).graverBasis`, `0 < α k`) starting at `x₀`, remaining inside
`tvFeasibleSet Q H Δ` at every iterate, antitone in `tvObjective D F G`, and terminating at a
globally constrained-optimal solution in `tvFeasibleSet Q H Δ`. -/
theorem exists_monotone_graver_sequence_from_min_budget {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    {H : V → ℝ → ℝ} {Δ : ℝ} (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v))
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    (hH : ∀ v : V, ConvexOn ℝ Set.univ (H v)) {x₀ : V → ℤ} (hx₀_box : x₀ ∈ intBox V Q)
    (hx₀_min : ∀ v : V, ∀ m ∈ Set.Icc (0 : ℤ) (Q : ℤ), H v (x₀ v : ℝ) ≤ H v (m : ℝ))
    (hfeas : (tvFeasibleSet Q H Δ).Nonempty) :
    ∃ (N : ℕ) (g : Fin N → (V ⊕ Arc D) → ℤ) (α : Fin N → ℕ) (xSeq : Fin (N + 1) → V → ℤ),
      xSeq 0 = x₀ ∧
      (∀ k : Fin N, g k ∈ (tvConstraintMatrix D).graverBasis ∧ 0 < α k ∧
        xSeq k.succ = xSeq k.castSucc + (α k : ℤ) • (g k ∘ Sum.inl)) ∧
      Antitone (fun k : Fin (N + 1) ↦ tvObjective D F G (xSeq k)) ∧
      (∀ k : Fin (N + 1), xSeq k ∈ tvFeasibleSet Q H Δ) ∧
      IsConstrainedOptimal D Q F G H Δ (xSeq (Fin.last N)) := by
  obtain ⟨xStar, hxStar⟩ := exists_isConstrainedOptimal_of_nonempty D Q F G H Δ hfeas
  obtain ⟨hxStar_feas, hxStar_opt⟩ := isConstrainedOptimal_iff.mp hxStar
  obtain ⟨hxStar_box, hxStar_Δ⟩ := mem_tvFeasibleSet_iff.mp hxStar_feas
  have hx₀_Δ : tvBudget H x₀ ≤ Δ := by
    rw [tvBudget_apply] at hxStar_Δ ⊢
    refine le_trans (Finset.sum_le_sum fun v _ ↦ ?_) hxStar_Δ
    exact hx₀_min v (xStar v) (mem_intBox_iff.mp hxStar_box v)
  have hx₀_feas : x₀ ∈ tvFeasibleSet Q H Δ := mem_tvFeasibleSet_iff.mpr ⟨hx₀_box, hx₀_Δ⟩
  let F_sub : Set (V ⊕ Arc D → ℤ) :=
    {z ∈ tvSubFeasibleSet D Q | z ∘ Sum.inl ∈ tvFeasibleSet Q H Δ}
  have hF_sub : F_sub ⊆ (tvConstraintMatrix D).feasibleSet 0 (tvSubLower D Q) (tvSubUpper D Q) :=
    fun _ hz ↦ (tvSubFeasibleSet_def D Q) ▸ hz.1
  have hz₀_comp : tvLift D x₀ ∘ Sum.inl = x₀ := funext fun v ↦ tvLift_inl D x₀ v
  have hzStar_comp : tvLift D xStar ∘ Sum.inl = xStar := funext fun v ↦ tvLift_inl D xStar v
  have hz₀_mem : tvLift D x₀ ∈ F_sub :=
    ⟨(tvLift_mem_tvSubFeasibleSet_iff hD).mpr hx₀_box, by rwa [hz₀_comp]⟩
  have hzStar_mem : tvLift D xStar ∈ F_sub :=
    ⟨(tvLift_mem_tvSubFeasibleSet_iff hD).mpr hxStar_box, by rwa [hzStar_comp]⟩
  have hFG : ∀ j : V ⊕ Arc D, ConvexOn ℝ Set.univ (tvSeparableTerm D F G j) := by
    rintro (v | e)
    · simpa using hF v
    · simpa using hG e
  have hF_conf : ∀ z ∈ (tvConstraintMatrix D).feasibleSet 0 (tvSubLower D Q) (tvSubUpper D Q),
      ConformalLe (z - tvLift D x₀) (tvLift D xStar - tvLift D x₀) → z ∈ F_sub := by
    intro z hz hconf
    have hz_sub : z ∈ tvSubFeasibleSet D Q := (tvSubFeasibleSet_def D Q).symm ▸ hz
    obtain ⟨hy_box, _⟩ := (mem_tvSubFeasibleSet_iff_tvLift hD).mp hz_sub
    refine ⟨hz_sub, mem_tvFeasibleSet_iff.mpr ⟨hy_box, ?_⟩⟩
    have hcoord_le : ∀ v : V, H v ((z ∘ Sum.inl) v : ℝ) ≤ H v (xStar v : ℝ) := fun v ↦ by
      have hcv := conformalLe_iff.mp hconf (.inl v)
      simp only [Pi.sub_apply, tvLift_inl] at hcv
      exact (convexOn_int_le_of_min_on_Icc (hH v)
        (mem_intBox_iff.mp hx₀_box v) (mem_intBox_iff.mp hxStar_box v) (hx₀_min v) hcv).2
    rw [tvBudget_apply] at hxStar_Δ ⊢
    exact le_trans (Finset.sum_le_sum fun v _ ↦ hcoord_le v) hxStar_Δ
  have hOpt : ∀ z ∈ F_sub,
      ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (tvLift D xStar j : ℝ) ≤
        ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (z j : ℝ) := by
    intro z hz
    obtain ⟨_, hz_lift⟩ := (mem_tvSubFeasibleSet_iff_tvLift hD).mp hz.1
    rw [hz_lift, sum_tvSeparableTerm_tvLift, sum_tvSeparableTerm_tvLift]
    exact hxStar_opt (z ∘ Sum.inl) hz.2
  obtain ⟨N, g, α, seq, hseq0, hseqN, hstep, hseq_mem, hanti⟩ :=
    (tvConstraintMatrix D).exists_monotone_conformal_graver_trajectory hFG hF_sub hz₀_mem
      hzStar_mem hF_conf hOpt
  let xSeq : Fin (N + 1) → V → ℤ := fun k ↦ seq k ∘ Sum.inl
  have hseq_obj : ∀ k : Fin (N + 1),
      (∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (seq k j : ℝ)) = tvObjective D F G (xSeq k) := by
    intro k
    obtain ⟨_, hlift⟩ := (mem_tvSubFeasibleSet_iff_tvLift hD).mp (hseq_mem k).1
    rw [hlift, sum_tvSeparableTerm_tvLift]
  refine ⟨N, g, α, xSeq, by simp [xSeq, hseq0, hz₀_comp], fun k ↦ ?_, ?_,
    fun k ↦ (hseq_mem k).2, ?_⟩
  · obtain ⟨hgk, hαk, _, hsk⟩ := hstep k
    refine ⟨hgk, hαk, ?_⟩
    ext v
    simpa [xSeq] using congrFun hsk (.inl v)
  · intro a b hab
    dsimp only
    rw [← hseq_obj b, ← hseq_obj a]
    exact hanti hab
  · have hlast : xSeq (Fin.last N) = xStar := by
      ext v; simpa [xSeq] using congrFun hseqN (.inl v)
    rwa [hlast]

/-- Budget-threshold specialization of `exists_monotone_graver_sequence_from_min_budget` assuming
`tvBudget H x₀ ≤ Δ` directly. -/
theorem exists_monotone_graver_sequence_from_min_budget_of_le_Δ {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    {H : V → ℝ → ℝ} {Δ : ℝ} (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v))
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    (hH : ∀ v : V, ConvexOn ℝ Set.univ (H v)) {x₀ : V → ℤ} (hx₀_box : x₀ ∈ intBox V Q)
    (hx₀_min : ∀ v : V, ∀ m ∈ Set.Icc (0 : ℤ) (Q : ℤ), H v (x₀ v : ℝ) ≤ H v (m : ℝ))
    (hx₀_Δ : tvBudget H x₀ ≤ Δ) :
    ∃ (N : ℕ) (g : Fin N → (V ⊕ Arc D) → ℤ) (α : Fin N → ℕ) (xSeq : Fin (N + 1) → V → ℤ),
      xSeq 0 = x₀ ∧
      (∀ k : Fin N, g k ∈ (tvConstraintMatrix D).graverBasis ∧ 0 < α k ∧
        xSeq k.succ = xSeq k.castSucc + (α k : ℤ) • (g k ∘ Sum.inl)) ∧
      Antitone (fun k : Fin (N + 1) ↦ tvObjective D F G (xSeq k)) ∧
      (∀ k : Fin (N + 1), xSeq k ∈ tvFeasibleSet Q H Δ) ∧
      IsConstrainedOptimal D Q F G H Δ (xSeq (Fin.last N)) :=
  exists_monotone_graver_sequence_from_min_budget hD hF hG hH hx₀_box hx₀_min
    ⟨x₀, mem_tvFeasibleSet_iff.mpr ⟨hx₀_box, hx₀_Δ⟩⟩

end Proposition10

/-! ### Split-Graver fiber counterexample and concrete `gridDigraph 2 2` joint non-vacuity -/

section Grid2x2Witnesses

private lemma card_arc_gridDigraph_two : Fintype.card (Arc (gridDigraph 2 2)) = 4 := by decide

/-- On the loopless weakly connected $2 \times 2$ grid digraph `D = gridDigraph 2 2` (`|V| = 4`,
`|E| = 4`), the proper connected singleton `S = {(0, 0)}` satisfies `S.ncard = 1` and
`(cutBoundary D S).ncard = 2`, so the positive split-Graver fiber over `charVec S` in
`tvSplitGraverSet2 D` has cardinality `2 ^ 2 = 4`, whereas `2 ^ S.ncard = 2`. -/
theorem grid2x2_corner_splitGraver_fiber_ne_two_pow_card :
    let D := gridDigraph 2 2
    let S : Set (Fin 2 × Fin 2) := {(0, 0)}
    D.IsLoopless ∧
      InducesWeaklyConnected D Set.univ ∧
      Fintype.card (Arc D) = 4 ∧
      S ⊂ Set.univ ∧
      InducesWeaklyConnected D S ∧
      S.ncard = 1 ∧
      (cutBoundary D S).ncard = 2 ∧
      {z ∈ tvSplitGraverSet2 D | z ∘ Sum.inl = charVec S}.ncard = 4 ∧
      2 ^ S.ncard = 2 ∧
      {z ∈ tvSplitGraverSet2 D | z ∘ Sum.inl = charVec S}.ncard ≠ 2 ^ S.ncard := by
  intro D S
  have hloop : D.IsLoopless := isLoopless_gridDigraph 2 2
  have huniv : InducesWeaklyConnected D Set.univ :=
    inducesWeaklyConnected_univ_gridDigraph (by decide) (by decide)
  have hS_ssub : S ⊂ Set.univ :=
    ⟨Set.subset_univ S, fun h ↦ by
      have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ S := h (Set.mem_univ _)
      simp [S] at hmem⟩
  have hS_conn : InducesWeaklyConnected D S := inducesWeaklyConnected_singleton D (0, 0)
  have hS_card : S.ncard = 1 := Set.ncard_singleton (0, 0)
  let e₁ : Arc D := ⟨((0, 0), (0, 1)), Or.inl ⟨rfl, rfl⟩⟩
  let e₂ : Arc D := ⟨((0, 0), (1, 0)), Or.inr ⟨rfl, rfl⟩⟩
  have he_ne : e₁ ≠ e₂ := by decide
  have hbd_eq : cutBoundary D S = {e₁, e₂} := by
    ext ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      first
      | (exfalso; revert hadj; decide)
      | (dsimp [D, S, e₁, e₂]; simp [mem_cutBoundary_iff, Subtype.ext_iff])
  have hbd_card : (cutBoundary D S).ncard = 2 := by
    rw [hbd_eq, Set.ncard_pair he_ne]
  have hfib_eq :
      {z ∈ tvSplitGraverSet2 D | z ∘ Sum.inl = charVec S} =
        {z : (Fin 2 × Fin 2) ⊕ Arc D ⊕ Arc D → ℤ | ∃ A B : Set (Arc D),
          A ∪ B = cutBoundary D S ∧ Disjoint A B ∧ z = tvSplitConnectedMove D S A B} := by
    ext z
    simp only [mem_tvSplitGraverSet2_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨S', A, B, _, hAB, hdisj, rfl | rfl⟩, hproj⟩
      · have hS_eq : S' = S := charVec_injective (by
          ext v; simpa using congrFun hproj v)
        subst hS_eq
        exact ⟨A, B, hAB, hdisj, rfl⟩
      · exfalso
        have hv0 := congrFun hproj (0, 0)
        simp only [Function.comp_apply, Pi.neg_apply, tvSplitConnectedMove_inl] at hv0
        have hs0 : charVec S (0, 0) = 1 := charVec_of_mem (Set.mem_singleton _)
        have hnn := charVec_nonneg S' (0, 0)
        omega
    · rintro ⟨A, B, hAB, hdisj, rfl⟩
      exact ⟨⟨S, A, B, hS_conn, hAB, hdisj, Or.inl rfl⟩,
        funext fun v ↦ tvSplitConnectedMove_inl D S A B v⟩
  have hfib_card : {z ∈ tvSplitGraverSet2 D | z ∘ Sum.inl = charVec S}.ncard = 4 := by
    rw [hfib_eq, ncard_tvSplitConnectedMove_fiber D S, hbd_card]
    norm_num
  have hpow : 2 ^ S.ncard = 2 := by rw [hS_card]; norm_num
  exact ⟨hloop, huniv, card_arc_gridDigraph_two, hS_ssub, hS_conn, hS_card, hbd_card,
    hfib_card, hpow, by omega⟩

/-- Concrete joint non-vacuity of the image reconstruction problem on `gridDigraph 2 2` with
`Q = 3`, `α = 1 / 2`, non-constant target `xHat`, and budget `Δ = 4`: simultaneously witnesses
loopless weak connectivity, `4` directed arcs, convexity of all terms, global optimality of both
`nlAugment` and `tvGraverAugment`, a strictly nontrivial monotone Graver trajectory (`0 < N`) from
`0` to the constrained optimum `xStar`, a valid singleton spanning-forest basis and basic feasible
solution, 2-opt polishing (`IsKOptimal ... 2`), and the conditional $p$-approximation bound with a
strictly positive realized budget fraction `1 / 4 ≤ p ≤ 1`. -/
theorem grid2x2_imageReconstruction_joint_nonvacuity :
    let D := gridDigraph 2 2
    let xHat : Fin 2 × Fin 2 → ℝ := fun v ↦ if v = (0, 0) then 3 else 0
    let F := imageFidelityTerm xHat
    let G : Arc D → ℝ → ℝ := tvAbsEdgeTerm (1 / 2 : ℝ)
    let H : Fin 2 × Fin 2 → ℝ → ℝ := linearBudgetTerm
    D.IsLoopless ∧
      InducesWeaklyConnected D Set.univ ∧
      Fintype.card (Arc D) = 4 ∧
      xHat (0, 0) ≠ xHat (0, 1) ∧
      IsUnconstrainedOptimal D 3 F G (nlAugment D 3 F G 0) ∧
      IsUnconstrainedOptimal D 3 F G (tvGraverAugment D 3 F G 0) ∧
      (∃ (N : ℕ) (g : Fin N → ((Fin 2 × Fin 2) ⊕ Arc D) → ℤ) (α : Fin N → ℕ)
          (xSeq : Fin (N + 1) → Fin 2 × Fin 2 → ℤ),
        0 < N ∧ xSeq 0 = 0 ∧
        (∀ k : Fin N, g k ∈ (tvConstraintMatrix D).graverBasis ∧ 0 < α k ∧
          xSeq k.succ = xSeq k.castSucc + (α k : ℤ) • (g k ∘ Sum.inl)) ∧
        Antitone (fun k : Fin (N + 1) ↦ tvObjective D F G (xSeq k)) ∧
        (∀ k : Fin (N + 1), xSeq k ∈ tvFeasibleSet 3 H 4) ∧
        IsConstrainedOptimal D 3 F G H 4 (xSeq (Fin.last N))) ∧
      (∃ B : Set ((Fin 2 × Fin 2) ⊕ Arc D ⊕ Arc D),
        IsTvSplitBasis D B ∧ IsTvSplitBasicFeasibleSolution D 3 B 0 ∧
          (nonbasicSubdigraph D B).IsOriented ∧
          (nonbasicSubdigraph D B).toSimpleGraphInclusive.IsAcyclic) ∧
      IsKOptimal D 3 F G H 4 2 (polishTwoOpt D 3 F G H 4 0) ∧
      (∃ (xBar xStar : Fin 2 × Fin 2 → ℤ) (p : ℝ),
        1 / 4 ≤ p ∧ p ≤ 1 ∧
        IsPenaltyOptimal D 3 F G H 4 3 xBar ∧
        IsConstrainedOptimal D 3 F G H 4 xStar ∧
        p * 4 ≤ tvBudget H xBar ∧ tvBudget H xBar ≤ 4 ∧
        tvObjective D F G xBar - tvObjective D F G 0 ≤
          p * (tvObjective D F G xStar - tvObjective D F G 0)) := by
  intro D xHat F G H
  have hloop : D.IsLoopless := isLoopless_gridDigraph 2 2
  have huniv : InducesWeaklyConnected D Set.univ :=
    inducesWeaklyConnected_univ_gridDigraph (by decide) (by decide)
  have hF : ∀ v, ConvexOn ℝ Set.univ (F v) := convexOn_imageFidelityTerm xHat
  have hG : ∀ e, ConvexOn ℝ Set.univ (G e) := convexOn_tvAbsEdgeTerm (by norm_num)
  have hH : ∀ v, ConvexOn ℝ Set.univ (H v) := convexOn_linearBudgetTerm
  have h0_box : (0 : Fin 2 × Fin 2 → ℤ) ∈ intBox (Fin 2 × Fin 2) 3 := zero_mem_intBox _ 3
  have h0_bud : tvBudget H (0 : Fin 2 × Fin 2 → ℤ) = 0 := by simp [tvBudget_apply, H]
  have h0_feas : (0 : Fin 2 × Fin 2 → ℤ) ∈ tvFeasibleSet 3 H 4 :=
    mem_tvFeasibleSet_iff.mpr ⟨h0_box, by linarith⟩
  have h0_min_box : ∀ y ∈ intBox (Fin 2 × Fin 2) 3, tvBudget H 0 ≤ tvBudget H y := fun y hy ↦ by
    rw [h0_bud, tvBudget_apply]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    have hv := (mem_intBox_iff.mp hy v).1
    simp only [H, linearBudgetTerm_apply]
    exact_mod_cast hv
  have h0_coord_min : ∀ v : Fin 2 × Fin 2, ∀ m ∈ Set.Icc (0 : ℤ) 3, H v ((0 : ℤ) : ℝ) ≤ H v m :=
    fun _ m hm ↦ by simp only [H, linearBudgetTerm_apply, Int.cast_zero]; exact_mod_cast hm.1
  -- Evaluate objective at 0 and at y₁ = charVec {(0, 0)}
  have hsum_V : ∀ f : Fin 2 × Fin 2 → ℝ,
      (∑ v : Fin 2 × Fin 2, f v) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := fun f ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  let e₁ : Arc D := ⟨((0, 0), (0, 1)), Or.inl ⟨rfl, rfl⟩⟩
  let e₂ : Arc D := ⟨((1, 0), (1, 1)), Or.inl ⟨rfl, rfl⟩⟩
  let e₃ : Arc D := ⟨((0, 0), (1, 0)), Or.inr ⟨rfl, rfl⟩⟩
  let e₄ : Arc D := ⟨((0, 1), (1, 1)), Or.inr ⟨rfl, rfl⟩⟩
  have harc_univ : (Finset.univ : Finset (Arc D)) = {e₁, e₂, e₃, e₄} := by
    ext ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      first
      | (exfalso; revert hadj; decide)
      | simp [e₁, e₂, e₃, e₄]
  have hsum_E : ∀ g : Arc D → ℝ, (∑ e : Arc D, g e) = g e₁ + g e₂ + g e₃ + g e₄ := fun g ↦ by
    rw [harc_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hJ0 : tvObjective D F G 0 = 9 := by
    rw [tvObjective_apply, hsum_V, hsum_E]
    have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
    have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
    simp [F, G, xHat, h01, h10, h11]
    norm_num
  let y₁ : Fin 2 × Fin 2 → ℤ := charVec {(0, 0)}
  have hy₁_00 : y₁ (0, 0) = 1 := charVec_of_mem (Set.mem_singleton _)
  have hy₁_01 : y₁ (0, 1) = 0 := charVec_of_notMem (by simp)
  have hy₁_10 : y₁ (1, 0) = 0 := charVec_of_notMem (by simp)
  have hy₁_11 : y₁ (1, 1) = 0 := charVec_of_notMem (by simp)
  have hy₁_box : y₁ ∈ intBox (Fin 2 × Fin 2) 3 := mem_intBox_iff.mpr fun v ↦
    ⟨charVec_nonneg _ v, le_trans (charVec_le_one _ v) (by omega)⟩
  have hy₁_bud : tvBudget H y₁ = 1 := by
    rw [tvBudget_apply, hsum_V]
    simp [H, hy₁_00, hy₁_01, hy₁_10, hy₁_11]
  have hy₁_feas : y₁ ∈ tvFeasibleSet 3 H 4 := mem_tvFeasibleSet_iff.mpr ⟨hy₁_box, by linarith⟩
  have hJy₁ : tvObjective D F G y₁ = 5 := by
    rw [tvObjective_apply, hsum_V, hsum_E]
    have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
    have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
    simp [F, G, xHat, e₁, e₂, e₃, e₄, hy₁_00, hy₁_01, hy₁_10, hy₁_11, h01, h10, h11]
    norm_num
  -- Monotone Graver trajectory
  obtain ⟨N, g, α_step, xSeq, hseq0, hstep, hanti, hseq_feas, hxStar_opt⟩ :=
    exists_monotone_graver_sequence_from_min_budget_of_le_Δ hloop hF hG hH h0_box h0_coord_min
      (by linarith : tvBudget H 0 ≤ 4)
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := by omega
    have hlast0 : xSeq (Fin.last N) = 0 := by
      have hidx : Fin.last N = 0 := Fin.ext (by simp [hN_eq])
      rw [hidx, hseq0]
    have hle := (isConstrainedOptimal_iff.mp hxStar_opt).2 y₁ hy₁_feas
    rw [hlast0, hJ0, hJy₁] at hle
    linarith
  -- Forest basis witness
  obtain ⟨hB_basis, _, _, hB_bfs⟩ :=
    isTvSplitBasis_singletonForest (D := D) hloop 3 (fun _ ↦ true)
  obtain ⟨_, _, ⟨hB_orient, hB_acyc⟩, _⟩ :=
    tv_linear_basic_characterization hloop (isTvSplitBasicFeasibleSolution_iff.mp hB_bfs).1
  -- Penalty witness with μ = 3
  let F_pen : Fin 2 × Fin 2 → ℝ → ℝ := fun v t ↦ F v t + 3 * H v t
  have hF_pen : ∀ v, ConvexOn ℝ Set.univ (F_pen v) :=
    fun v ↦ (hF v).add ((hH v).smul (by norm_num : (0 : ℝ) ≤ 3))
  let xBar : Fin 2 × Fin 2 → ℤ := tvGraverAugment D 3 F_pen G 0
  have hxBar_uncon : IsUnconstrainedOptimal D 3 F_pen G xBar :=
    (tvGraverAugment_isUnconstrainedOptimal hloop hF_pen hG h0_box).1
  have hxBar_pen : IsPenaltyOptimal D 3 F G H 4 3 xBar :=
    (isPenaltyOptimal_iff_isUnconstrainedOptimal D 3 F G H 4 3 xBar).mpr hxBar_uncon
  obtain ⟨hxBar_box, hxBar_pen_opt⟩ := isPenaltyOptimal_iff.mp hxBar_pen
  have hJ_nn : 0 ≤ tvObjective D F G xBar := by
    rw [tvObjective_apply]
    refine add_nonneg (Finset.sum_nonneg fun v _ ↦ by simp [F, sq_nonneg])
      (Finset.sum_nonneg fun e _ ↦ by simp [G, abs_nonneg])
  have hpen_y₁ : tvPenaltyObjective D F G H 4 3 y₁ = -4 := by
    rw [tvPenaltyObjective_apply, hJy₁, hy₁_bud]; norm_num
  have hpen_0 : tvPenaltyObjective D F G H 4 3 0 = -3 := by
    rw [tvPenaltyObjective_apply, hJ0, h0_bud]; norm_num
  have hpen_le : tvPenaltyObjective D F G H 4 3 xBar ≤ -4 :=
    hpen_y₁ ▸ hxBar_pen_opt y₁ hy₁_box
  have hxBar_bud_le : tvBudget H xBar ≤ 4 := by
    rw [tvPenaltyObjective_apply] at hpen_le
    linarith
  have hxBar_bud_ge1 : 1 ≤ tvBudget H xBar := by
    have hsum_int : tvBudget H xBar = ((∑ v : Fin 2 × Fin 2, xBar v : ℤ) : ℝ) := by
      simp [tvBudget_apply, H]
    have hsum_nn : 0 ≤ ∑ v : Fin 2 × Fin 2, xBar v :=
      Finset.sum_nonneg fun v _ ↦ (mem_intBox_iff.mp hxBar_box v).1
    by_contra hlt1
    push Not at hlt1
    have hsum0 : ∑ v : Fin 2 × Fin 2, xBar v = 0 := by
      have hltZ : (∑ v : Fin 2 × Fin 2, xBar v : ℤ) < 1 := by exact_mod_cast (hsum_int ▸ hlt1)
      omega
    have hxBar_eq0 : xBar = 0 := by
      ext v
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ (mem_intBox_iff.mp hxBar_box u).1).mp
        hsum0 v (Finset.mem_univ v)
    rw [hxBar_eq0, hpen_0] at hpen_le
    linarith
  let p : ℝ := tvBudget H xBar / 4
  have hp_approx := penalty_form_approx_of_pos_budget (μ := 3) (Δ := 4) (p := p)
    (by norm_num) (by norm_num) h0_box h0_min_box h0_bud hxBar_pen hxStar_opt
    (by dsimp [p]; linarith) hxBar_bud_le
  exact ⟨hloop, huniv, card_arc_gridDigraph_two, by simp [xHat],
    (nlAugment_isUnconstrainedOptimal hloop hF hG h0_box).1,
    (tvGraverAugment_isUnconstrainedOptimal hloop hF hG h0_box).1,
    ⟨N, g, α_step, xSeq, hN_pos, hseq0, hstep, hanti, hseq_feas, hxStar_opt⟩,
    ⟨_, hB_basis, hB_bfs, hB_orient, hB_acyc⟩,
    polishTwoOpt_isTwoOptimal D 3 F G H 4 h0_feas,
    ⟨xBar, xSeq (Fin.last N), p,
      by change 1 / 4 ≤ tvBudget H xBar / 4; linarith,
      by change tvBudget H xBar / 4 ≤ 1; linarith,
      hxBar_pen, hxStar_opt,
      by change (tvBudget H xBar / 4) * 4 ≤ tvBudget H xBar; linarith,
      hxBar_bud_le, hp_approx⟩⟩

/-- Concrete joint non-vacuity of the $\ell_1$ trust-region-constrained subproblem on
`gridDigraph 2 2` with `Q = 1`, `α = 1 / 4`, non-zero linear gradient `c`, integer center
`xHat = charVec {(0, 1)}`, and radius `Δ = 2`: simultaneously witnesses a strictly nontrivial
monotone Graver trajectory (`0 < N`) from `xHat` to the constrained optimum and a feasible
floor/ceiling integer rounding of the strictly fractional continuous point `fun _ ↦ 1 / 2`. -/
theorem grid2x2_trustRegion_joint_nonvacuity :
    let D := gridDigraph 2 2
    let c : Fin 2 × Fin 2 → ℝ := fun v ↦ if v = (0, 0) then -2 else 1
    let xHat : Fin 2 × Fin 2 → ℤ := charVec {(0, 1)}
    let F := linearFidelityTerm c
    let G : Arc D → ℝ → ℝ := tvAbsEdgeTerm (1 / 4 : ℝ)
    let H := l1TrustRegionTerm xHat
    let xCont : Fin 2 × Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    xHat ∈ intBox (Fin 2 × Fin 2) 1 ∧
      tvBudget H xHat = 0 ∧
      (∃ (N : ℕ) (g : Fin N → ((Fin 2 × Fin 2) ⊕ Arc D) → ℤ) (α : Fin N → ℕ)
          (xSeq : Fin (N + 1) → Fin 2 × Fin 2 → ℤ),
        0 < N ∧ xSeq 0 = xHat ∧
        (∀ k : Fin N, g k ∈ (tvConstraintMatrix D).graverBasis ∧ 0 < α k ∧
          xSeq k.succ = xSeq k.castSucc + (α k : ℤ) • (g k ∘ Sum.inl)) ∧
        Antitone (fun k : Fin (N + 1) ↦ tvObjective D F G (xSeq k)) ∧
        (∀ k : Fin (N + 1), xSeq k ∈ tvFeasibleSet 1 H 2) ∧
        IsConstrainedOptimal D 1 F G H 2 (xSeq (Fin.last N))) ∧
      xCont ∈ tvContinuousFeasibleSet 1 H 2 ∧
      (∀ v : Fin 2 × Fin 2, 0 < xCont v ∧ xCont v < 1) ∧
      (∃ z ∈ tvFeasibleSet 1 H 2,
        (∀ v : Fin 2 × Fin 2, z v = ⌊xCont v⌋ ∨ z v = ⌈xCont v⌉) ∧
        tvBudget H z ≤ ∑ v : Fin 2 × Fin 2, H v (xCont v)) := by
  intro D c xHat F G H xCont
  have hloop : D.IsLoopless := isLoopless_gridDigraph 2 2
  have hxHat_box : xHat ∈ intBox (Fin 2 × Fin 2) 1 := mem_intBox_iff.mpr fun v ↦
    ⟨charVec_nonneg _ v, charVec_le_one _ v⟩
  have hxHat_bud : tvBudget H xHat = 0 := by simp [tvBudget_apply, H]
  have hxHat_min : ∀ v : Fin 2 × Fin 2, ∀ m ∈ Set.Icc (0 : ℤ) 1,
      H v (xHat v : ℝ) ≤ H v (m : ℝ) := fun v m _ ↦ by simp [H]
  obtain ⟨N, g, α_step, xSeq, hseq0, hstep, hanti, hseq_feas, hxStar_opt⟩ :=
    exists_monotone_graver_sequence_from_min_budget_of_le_Δ hloop (F := F) (G := G) (H := H)
      (Δ := 2) (convexOn_linearFidelityTerm c) (convexOn_tvAbsEdgeTerm (by norm_num))
      (convexOn_l1TrustRegionTerm xHat) hxHat_box hxHat_min (by linarith)
  -- Show 0 < N by comparing xHat against y = charVec {(0, 0), (0, 1)}
  have hsum_V : ∀ f : Fin 2 × Fin 2 → ℝ,
      (∑ v : Fin 2 × Fin 2, f v) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := fun f ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  let e₁ : Arc D := ⟨((0, 0), (0, 1)), Or.inl ⟨rfl, rfl⟩⟩
  let e₂ : Arc D := ⟨((1, 0), (1, 1)), Or.inl ⟨rfl, rfl⟩⟩
  let e₃ : Arc D := ⟨((0, 0), (1, 0)), Or.inr ⟨rfl, rfl⟩⟩
  let e₄ : Arc D := ⟨((0, 1), (1, 1)), Or.inr ⟨rfl, rfl⟩⟩
  have harc_univ : (Finset.univ : Finset (Arc D)) = {e₁, e₂, e₃, e₄} := by
    ext ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      first
      | (exfalso; revert hadj; decide)
      | simp [e₁, e₂, e₃, e₄]
  have hsum_E : ∀ f : Arc D → ℝ, (∑ e : Arc D, f e) = f e₁ + f e₂ + f e₃ + f e₄ := fun f ↦ by
    rw [harc_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hxHat_00 : xHat (0, 0) = 0 := charVec_of_notMem (by simp)
  have hxHat_01 : xHat (0, 1) = 1 := charVec_of_mem (Set.mem_singleton _)
  have hxHat_10 : xHat (1, 0) = 0 := charVec_of_notMem (by simp)
  have hxHat_11 : xHat (1, 1) = 0 := charVec_of_notMem (by simp)
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have hJ_xHat : tvObjective D F G xHat = 3 / 2 := by
    rw [tvObjective_apply, hsum_V, hsum_E]
    simp [F, G, c, e₁, e₂, e₃, e₄, hxHat_00, hxHat_01, hxHat_10, hxHat_11, h01, h10, h11]
    norm_num
  let y : Fin 2 × Fin 2 → ℤ := charVec {(0, 0), (0, 1)}
  have hy_00 : y (0, 0) = 1 := charVec_of_mem (by simp)
  have hy_01 : y (0, 1) = 1 := charVec_of_mem (by simp)
  have hy_10 : y (1, 0) = 0 := charVec_of_notMem (by simp)
  have hy_11 : y (1, 1) = 0 := charVec_of_notMem (by simp)
  have hy_feas : y ∈ tvFeasibleSet 1 H 2 := by
    rw [mem_tvFeasibleSet_iff]
    refine ⟨mem_intBox_iff.mpr fun v ↦ ⟨charVec_nonneg _ v, charVec_le_one _ v⟩, ?_⟩
    rw [tvBudget_apply, hsum_V]
    simp [H, hy_00, hy_01, hy_10, hy_11, hxHat_00, hxHat_01, hxHat_10, hxHat_11]
  have hJ_y : tvObjective D F G y = -1 / 2 := by
    rw [tvObjective_apply, hsum_V, hsum_E]
    simp [F, G, c, e₁, e₂, e₃, e₄, hy_00, hy_01, hy_10, hy_11, h01, h10, h11]
    norm_num
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := by omega
    have hlast0 : xSeq (Fin.last N) = xHat := by
      have hidx : Fin.last N = 0 := Fin.ext (by simp [hN_eq])
      rw [hidx, hseq0]
    have hle := (isConstrainedOptimal_iff.mp hxStar_opt).2 y hy_feas
    rw [hlast0, hJ_xHat, hJ_y] at hle
    linarith
  have hxCont_mem : xCont ∈ tvContinuousFeasibleSet 1 H 2 := by
    rw [mem_tvContinuousFeasibleSet_iff]
    refine ⟨fun _ ↦ ⟨by norm_num [xCont], by norm_num [xCont]⟩, ?_⟩
    rw [hsum_V]
    simp [H, xCont, hxHat_00, hxHat_01, hxHat_10, hxHat_11]
    norm_num
  exact ⟨hxHat_box, hxHat_bud,
    ⟨N, g, α_step, xSeq, hN_pos, hseq0, hstep, hanti, hseq_feas, hxStar_opt⟩,
    hxCont_mem, fun _ ↦ ⟨by norm_num [xCont], by norm_num [xCont]⟩,
    exists_feasible_rounding_of_continuous_l1TrustRegion hxCont_mem⟩

end Grid2x2Witnesses

end

end Papers.arxiv_2508_05822
