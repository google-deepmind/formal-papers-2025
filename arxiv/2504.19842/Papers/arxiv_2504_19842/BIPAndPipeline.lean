module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Chhabra, Christian Schulz, Bora Uçar,
   Loris Wilwert, "Near-Optimal Minimum Cuts in Hypergraphs at Scale", arXiv:2504.19842,
   https://arxiv.org/abs/2504.19842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19842.GraphReductions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Binary Integer Program, Label Propagation, HeiCut Pipeline, `(k, 2)`-Core, and Trimmer
(`arXiv:2504.19842`, Sections 2.2, 3, 3.2, 3.3, 4, and Appendix A)

This module formalizes the remaining mathematical results from Chhabra, Schulz, Uçar, and Wilwert,
*Near-Optimal Minimum Cuts in Hypergraphs at Scale* (`arXiv:2504.19842`, `main.tex`):

## Main definitions and results

- **Section 3.2 (Binary Integer Linear Program, Eq. 2–3,
  `main.tex:280-302`)**: `IsBIPFeasible`, `IsLPRelaxFeasible`, `bipObj`, `bipOpt`, `lpRelaxOpt`,
  `bipOpt_eq_minCut` (exact optimality of the BIP formulation), `lpRelaxOpt_le_minCut`, and
  `lpRelaxOpt_eq_zero` (constant `1/2` solution of the unrounded `[0, 1]` LP relaxation).
- **Section 3.3 (Label Propagation / Absorption Clustering, Eq. 4, `main.tex:304-322`)**:
  `cliqueEdgeWeight`,
  `absorptionScore`, `absorptionScoreLoopless`, `absorptionScore_eq_cliqueExpansion_sum`,
  `absorptionScoreLoopless_eq_cliqueExpansion_sum`, `absorptionScore_eq_loopless_add_selfLoop`,
  and `sum_cliqueEdgeWeight_eq_weightedDegree`.
- **Algorithm 1 (`HeiCut`, `main.tex:173-200`)**:
  `HeiCutInvariant`, `HeiCutExactStep`, `heiCutInvariant_init`, `heiCutInvariant_step`,
  `heiCutInvariant_rtc`, and `heiCut_termination_exact` (multi-round exactness invariant and
  termination recovery via `|V| = 1`, `|E| = 0`, or exact BIP).
- **Section 4 (`(k, 2)`-Core, `main.tex:347`)**: `IsWeakSubhypergraph`, `restrictVerts`,
  `stripSmallEdges`, `kTwoCoreStep`, `kTwoCore`, `isWeakSubhypergraph_kTwoCoreStep`,
  `isSubhypergraph_kTwoCoreStep`, `isWeakSubhypergraph_kTwoCore_self`,
  `isSubhypergraph_kTwoCore_self`, `kTwoCore_spec`,
  `isWeakSubhypergraph_kTwoCore_of_hasMinDegree`, `isSubhypergraph_kTwoCore_of_hasMinDegree`,
  and `kTwoCore_pinRemoval_witness`.
- **Section 2.2 & Appendix A (`Trimmer`, `main.tex:165, 493-532`)**:
  `stMinCut`, `unweightedMinCut`, `IsKTrimmedCertificate`, `isKTrimmedCertificate_minCut_eq`,
  `trimmer_doubling_terminates`, and `card_backwardEdges_union_le` (`|E(H_k)| ≤ k (|V| - 1)`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2504_19842

/-! ### Section 3.2: Binary Integer Linear Program (Eq. 2–3, `main.tex:280-302`) -/

section BIP

variable {V E : Type*}

/-- Binary Integer Linear Program feasibility (Eq. 3,
`main.tex:289-295`): `x_v, y_e ∈ {0, 1}`, (a) `∑ x_v ≥ 1`, (b) `∑ x_v ≤ |V| - 1`, and
(c) `∀ e ∈ E, ∀ u, v ∈ e, u ≠ v → y_e ≥ x_u - x_v`. -/
def IsBIPFeasible (H : MultiHypergraph V E) (x : V → ℝ) (y : E → ℝ) : Prop :=
  (∀ v ∈ H.verts, x v = 0 ∨ x v = 1) ∧
  (∀ e ∈ H.edges, y e = 0 ∨ y e = 1) ∧
  (1 : ℝ) ≤ ∑ v ∈ H.verts, x v ∧
  ∑ v ∈ H.verts, x v ≤ (#H.verts : ℝ) - 1 ∧
  ∀ e ∈ H.edges, ∀ u ∈ H.inc e, ∀ v ∈ H.inc e, u ≠ v → x u - x v ≤ y e

/-- Continuous LP relaxation feasibility (`x_v, y_e ∈ [0, 1]` satisfying constraints (a)–(c)). -/
def IsLPRelaxFeasible (H : MultiHypergraph V E) (x : V → ℝ) (y : E → ℝ) : Prop :=
  (∀ v ∈ H.verts, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ e ∈ H.edges, 0 ≤ y e ∧ y e ≤ 1) ∧
  (1 : ℝ) ≤ ∑ v ∈ H.verts, x v ∧
  ∑ v ∈ H.verts, x v ≤ (#H.verts : ℝ) - 1 ∧
  ∀ e ∈ H.edges, ∀ u ∈ H.inc e, ∀ v ∈ H.inc e, u ≠ v → x u - x v ≤ y e

/-- BIP / LP objective function `∑_{e ∈ E} ω(e) · y_e` (Eq. 2, `main.tex:283-287`). -/
def bipObj (H : MultiHypergraph V E) (ω : E → ℝ) (y : E → ℝ) : ℝ :=
  ∑ e ∈ H.edges, ω e * y e

/-- Optimal value of the exact BIP (Eq. 2–3, `main.tex:283-295`). -/
noncomputable def bipOpt (H : MultiHypergraph V E) (ω : E → ℝ) : ℝ :=
  sInf { z : ℝ | ∃ x y, IsBIPFeasible H x y ∧ z = bipObj H ω y }

/-- Optimal value of the continuous `[0, 1]` LP relaxation. -/
noncomputable def lpRelaxOpt (H : MultiHypergraph V E) (ω : E → ℝ) : ℝ :=
  sInf { z : ℝ | ∃ x y, IsLPRelaxFeasible H x y ∧ z = bipObj H ω y }

/-- Every binary feasible solution is LP-relaxation feasible. -/
theorem isLPRelaxFeasible_of_isBIPFeasible {H : MultiHypergraph V E} {x : V → ℝ} {y : E → ℝ}
    (h : IsBIPFeasible H x y) : IsLPRelaxFeasible H x y := by
  rcases h with ⟨hx, hy, ha, hb, hc⟩
  refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_, ha, hb, hc⟩
  · rcases hx v hv with h | h <;> simp [h]
  · rcases hy e he with h | h <;> simp [h]

/-- The block `A_x := {v ∈ H.verts | x v = 1}` induced by a binary feasible solution `(x, y)` is
a non-trivial cut of `H` (`main.tex:297`). -/
theorem bipFeasible_inducedCut {H : MultiHypergraph V E} {x : V → ℝ} {y : E → ℝ}
    (h : IsBIPFeasible H x y) :
    IsNonTrivialCut H (@Finset.filter V (fun v ↦ x v = 1) (Classical.decPred _) H.verts) := by
  classical
  rcases h with ⟨hx, _, ha, hb, _⟩
  let A := @Finset.filter V (fun v ↦ x v = 1) (Classical.decPred _) H.verts
  have hsum_eq : ∑ v ∈ H.verts, x v = (#A : ℝ) := by
    have h1 : ∑ v ∈ H.verts, x v = ∑ v ∈ H.verts, if x v = 1 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rcases hx v hv with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [h1, Finset.sum_boole]
  have hA_sub : A ⊆ H.verts :=
    fun _ hv ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv).1
  have hpos : 0 < #A := by
    have : (1 : ℝ) ≤ (#A : ℝ) := hsum_eq ▸ ha
    have hnat : 1 ≤ #A := by exact_mod_cast this
    omega
  have hlt : #A < #H.verts := by
    have hle : (#A : ℝ) ≤ (#H.verts : ℝ) - 1 := hsum_eq ▸ hb
    have hlt_real : (#A : ℝ) < (#H.verts : ℝ) := by linarith
    exact_mod_cast hlt_real
  exact isNonTrivialCut_iff_nonempty_ssubset.mpr
    ⟨Finset.card_pos.mp hpos, Finset.ssubset_iff_subset_ne.mpr
      ⟨hA_sub, fun heq ↦ by
        have heqA : A = H.verts := heq
        rw [heqA] at hlt
        omega⟩⟩

/-- Every binary feasible solution `(x, y)` satisfies `H.cutVal ω A_x ≤ bipObj H ω y`
(`main.tex:298-299`). -/
theorem cutVal_le_bipObj {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) {x : V → ℝ} {y : E → ℝ} (h : IsBIPFeasible H x y) :
    H.cutVal ω (@Finset.filter V (fun v ↦ x v = 1) (Classical.decPred _) H.verts) ≤
      bipObj H ω y := by
  classical
  rcases h with ⟨hx, hy, _, _, hc⟩
  let A := @Finset.filter V (fun v ↦ x v = 1) (Classical.decPred _) H.verts
  rw [H.cutVal_def, bipObj]
  calc ∑ e ∈ H.cutEdges A, ω e
      ≤ ∑ e ∈ H.cutEdges A, ω e * y e := by
        apply Finset.sum_le_sum
        intro e he
        rw [MultiHypergraph.mem_cutEdges_iff] at he
        rcases he with ⟨heH, ⟨u, hu, huA⟩, ⟨v, hv, hvA⟩⟩
        have hxu : x u = 1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp huA).2
        have hxv : x v = 0 := by
          rcases hx v (H.inc_subset_verts heH hv) with h0 | h1
          · exact h0
          · exfalso; exact hvA ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨H.inc_subset_verts heH hv, h1⟩)
        have huv : u ≠ v := fun h ↦ by rw [h, hxv] at hxu; norm_num at hxu
        have hye_ge : 1 ≤ y e := by linarith [hc e heH u hu v hv huv]
        have hye_eq : y e = 1 := by
          rcases hy e heH with h0 | h1
          · linarith
          · exact h1
        rw [hye_eq, mul_one]
    _ ≤ ∑ e ∈ H.edges, ω e * y e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (H.cutEdges_subset_edges A)
        intro e he _
        have hye_nn : 0 ≤ y e := by rcases hy e he with h | h <;> simp [h]
        exact mul_nonneg (hω e he) hye_nn

/-- Every non-trivial cut `A` of `H` induces a binary feasible solution `(x_A, y_A)` with
objective equal to `H.cutVal ω A` (`main.tex:281-299`). -/
theorem nonTrivialCut_to_bipFeasible {H : MultiHypergraph V E} (ω : E → ℝ) {A : Finset V}
    (hA : IsNonTrivialCut H A) :
    ∃ x y, IsBIPFeasible H x y ∧ bipObj H ω y = H.cutVal ω A := by
  classical
  let x : V → ℝ := fun v ↦ if v ∈ A then 1 else 0
  let y : E → ℝ := fun e ↦ if e ∈ H.cutEdges A then 1 else 0
  refine ⟨x, y, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v _; simp only [x]; split_ifs <;> simp
  · intro e _; simp only [y]; split_ifs <;> simp
  · have hsum : ∑ v ∈ H.verts, x v = (#A : ℝ) := by
      simp only [x, Finset.sum_boole]
      congr 2
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hA.subset_verts hv, hv⟩⟩
    rw [hsum]
    have hpos : 1 ≤ #A := Finset.card_pos.mpr hA.nonempty
    exact_mod_cast hpos
  · have hsum : ∑ v ∈ H.verts, x v = (#A : ℝ) := by
      simp only [x, Finset.sum_boole]
      congr 2
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hA.subset_verts hv, hv⟩⟩
    rw [hsum]
    have hlt : #A + 1 ≤ #H.verts := Finset.card_lt_card hA.ssubset_verts
    have hcast : (#A : ℝ) + 1 ≤ (#H.verts : ℝ) := by exact_mod_cast hlt
    linarith
  · intro e he u hu v hv _
    simp only [x, y]
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [huA, hvA, ↓reduceIte, sub_self]; split_ifs <;> norm_num
    · have hcut : e ∈ H.cutEdges A :=
        MultiHypergraph.mem_cutEdges_iff.mpr ⟨he, ⟨u, hu, huA⟩, ⟨v, hv, hvA⟩⟩
      simp [huA, hvA, hcut]
    · simp only [huA, hvA, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [huA, hvA, ↓reduceIte, sub_self]; split_ifs <;> norm_num
  · rw [bipObj, H.cutVal_def]
    calc ∑ e ∈ H.edges, ω e * y e
        = ∑ e ∈ H.edges, if e ∈ H.cutEdges A then ω e else 0 := by
          apply Finset.sum_congr rfl
          intro e _; simp only [y]; split_ifs <;> ring
      _ = ∑ e ∈ H.cutEdges A, ω e := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.cutEdges_subset_edges A h, h⟩⟩

/-- **Exactness of the Binary Integer Linear Program (Section 3.2, Eq. 2–3, `main.tex:280-299`)**:
When `#H.verts ≥ 2` and `ω ≥ 0`, the minimum BIP objective equals the hypergraph minimum cut
value `minCut H ω`. -/
theorem bipOpt_eq_minCut {H : MultiHypergraph V E} {ω : E → ℝ} (hV : 2 ≤ #H.verts)
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) : bipOpt H ω = minCut H ω := by
  obtain ⟨A₀, hA₀, hval₀⟩ := exists_minCut ω hV
  obtain ⟨x₀, y₀, hfeas₀, hobj₀⟩ := nonTrivialCut_to_bipFeasible ω hA₀
  rw [bipOpt]
  apply IsLeast.csInf_eq
  refine ⟨⟨x₀, y₀, hfeas₀, by linarith⟩, ?_⟩
  rintro z ⟨x, y, hfeas, rfl⟩
  exact le_trans (minCut_le_cutVal ω (bipFeasible_inducedCut hfeas)) (cutVal_le_bipObj hω hfeas)

/-- The continuous `[0, 1]` LP relaxation is a lower bound on `minCut H ω`. -/
theorem lpRelaxOpt_le_minCut {H : MultiHypergraph V E} {ω : E → ℝ} (hV : 2 ≤ #H.verts)
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) : lpRelaxOpt H ω ≤ minCut H ω := by
  obtain ⟨A₀, hA₀, hval₀⟩ := exists_minCut ω hV
  obtain ⟨x₀, y₀, hfeas₀, hobj₀⟩ := nonTrivialCut_to_bipFeasible ω hA₀
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro z ⟨x, y, hfeas, rfl⟩
    exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hω e he) (hfeas.2.1 e he).1
  · exact ⟨x₀, y₀, isLPRelaxFeasible_of_isBIPFeasible hfeas₀, by linarith⟩

/-- Full `[0, 1]` LP relaxation collapse: for every hypergraph with `#H.verts ≥ 2` and `ω ≥ 0`,
the constant assignment `x_v = 1/2`, `y_e = 0` is LP-feasible with objective `0`, so
`lpRelaxOpt H ω = 0` (explaining why `main.tex:301, 338` solves a near-binary tolerance-relaxed
BIP rather than the full `[0, 1]` LP relaxation). -/
theorem lpRelaxOpt_eq_zero {H : MultiHypergraph V E} {ω : E → ℝ} (hV : 2 ≤ #H.verts)
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) : lpRelaxOpt H ω = 0 := by
  have hfeas : IsLPRelaxFeasible H (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
    refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_, ?_, ?_⟩
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (2 : ℝ) ≤ (#H.verts : ℝ) := by exact_mod_cast hV
      linarith
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (2 : ℝ) ≤ (#H.verts : ℝ) := by exact_mod_cast hV
      linarith
    · intro _ _ _ _ _ _ _; norm_num
  have hobj : bipObj H ω (fun _ ↦ 0) = 0 := by
    simp [bipObj]
  apply IsLeast.csInf_eq
  refine ⟨⟨fun _ ↦ 1 / 2, fun _ ↦ 0, hfeas, hobj.symm⟩, ?_⟩
  rintro z ⟨x, y, hf, rfl⟩
  exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hω e he) (hf.2.1 e he).1

end BIP

/-! ### Section 3.3: Label Propagation / Absorption Clustering Equivalence
(Eq. 4, `main.tex:304-322`) -/

section LabelPropagation

variable {V E : Type*}

/-- Clique-expanded weight between vertices `v` and `u` (`main.tex:319`): every hyperedge `e` of
size `≥ 2` containing both `v` and `u` contributes `ω(e) / (|e| - 1)`. -/
noncomputable def cliqueEdgeWeight (H : MultiHypergraph V E) (ω : E → ℝ) (v u : V) : ℝ :=
  ∑ e ∈ @Finset.filter E (fun e ↦ v ∈ H.inc e ∧ u ∈ H.inc e ∧ 2 ≤ #(H.inc e))
    (Classical.decPred _) H.edges,
    ω e / ((#(H.inc e) : ℝ) - 1)

/-- Literal absorption-clustering score of cluster `C` at vertex `v` (Eq. 4, `main.tex:315`):
`∑_{e ∈ I(v)} |e ∩ C| · (ω(e) / (|e| - 1))`. -/
noncomputable def absorptionScore (H : MultiHypergraph V E) (ω : E → ℝ) (v : V) (C : Finset V) :
    ℝ :=
  let _ := Classical.decEq V
  ∑ e ∈ H.incEdges v, (#(H.inc e ∩ C) : ℝ) * (ω e / ((#(H.inc e) : ℝ) - 1))

/-- Loopless absorption-clustering score of cluster `C` at vertex `v`:
`∑_{e ∈ I(v)} |(e \ {v}) ∩ C| · (ω(e) / (|e| - 1))`. -/
noncomputable def absorptionScoreLoopless (H : MultiHypergraph V E) (ω : E → ℝ) (v : V)
    (C : Finset V) : ℝ :=
  let _ := Classical.decEq V
  ∑ e ∈ H.incEdges v, (#((H.inc e).erase v ∩ C) : ℝ) * (ω e / ((#(H.inc e) : ℝ) - 1))

/-- Explicit sum formula for `absorptionScore` using an arbitrary `[DecidableEq V]` instance. -/
theorem absorptionScore_eq_sum [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℝ) (v : V)
    (C : Finset V) :
    absorptionScore H ω v C =
      ∑ e ∈ H.incEdges v, (#(H.inc e ∩ C) : ℝ) * (ω e / ((#(H.inc e) : ℝ) - 1)) := by
  simp only [absorptionScore]
  apply Finset.sum_congr rfl
  intro e _
  congr 3
  ext u
  simp only [Finset.mem_inter]

/-- Explicit sum formula for `absorptionScoreLoopless` using an arbitrary `[DecidableEq V]`. -/
theorem absorptionScoreLoopless_eq_sum [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℝ)
    (v : V) (C : Finset V) :
    absorptionScoreLoopless H ω v C =
      ∑ e ∈ H.incEdges v, (#((H.inc e).erase v ∩ C) : ℝ) * (ω e / ((#(H.inc e) : ℝ) - 1)) := by
  simp only [absorptionScoreLoopless]
  apply Finset.sum_congr rfl
  intro e _
  congr 3
  ext u
  simp only [Finset.mem_inter, Finset.mem_erase]

/-- **Absorption clustering = clique expansion (with self-loops, `main.tex:315, 319`)**:
When every hyperedge has size `≥ 2`, Eq. (4) equals `∑_{u ∈ C} W_clique(v, u)`. -/
theorem absorptionScore_eq_cliqueExpansion_sum {H : MultiHypergraph V E} (ω : E → ℝ)
    (hge2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) (v : V) (C : Finset V) :
    absorptionScore H ω v C = ∑ u ∈ C, cliqueEdgeWeight H ω v u := by
  classical
  simp only [absorptionScore, cliqueEdgeWeight]
  calc ∑ e ∈ H.incEdges v, (#(H.inc e ∩ C) : ℝ) * (ω e / ((#(H.inc e) : ℝ) - 1))
      = ∑ e ∈ H.incEdges v, ∑ u ∈ C,
          if u ∈ H.inc e then ω e / ((#(H.inc e) : ℝ) - 1) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext u
        simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
    _ = ∑ u ∈ C, ∑ e ∈ H.incEdges v,
          if u ∈ H.inc e then ω e / ((#(H.inc e) : ℝ) - 1) else 0 := Finset.sum_comm
    _ = ∑ u ∈ C, ∑ e ∈ @Finset.filter E (fun e ↦ v ∈ H.inc e ∧ u ∈ H.inc e ∧ 2 ≤ #(H.inc e))
          (Classical.decPred _) H.edges, ω e / ((#(H.inc e) : ℝ) - 1) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter]
        congr 1
        ext e
        rw [Finset.mem_filter, MultiHypergraph.mem_incEdges_iff,
          @Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨fun ⟨⟨heH, hv⟩, hu⟩ ↦ ⟨heH, hv, hu, hge2 e heH⟩,
          fun ⟨heH, hv, hu, _⟩ ↦ ⟨⟨heH, hv⟩, hu⟩⟩

/-- **Loopless absorption clustering = loopless clique expansion (`main.tex:319`)**:
When every hyperedge has size `≥ 2`, excluding `v` from `e ∩ C` yields the exact loopless
clique-expanded graph label propagation score `∑_{u ∈ C \ {v}} W_clique(v, u)`. -/
theorem absorptionScoreLoopless_eq_cliqueExpansion_sum [DecidableEq V] {H : MultiHypergraph V E}
    (ω : E → ℝ) (hge2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) (v : V) (C : Finset V) :
    absorptionScoreLoopless H ω v C = ∑ u ∈ C.erase v, cliqueEdgeWeight H ω v u := by
  classical
  have hEq : absorptionScoreLoopless H ω v C = absorptionScore H ω v (C.erase v) := by
    simp only [absorptionScoreLoopless, absorptionScore]
    apply Finset.sum_congr rfl
    intro e _
    congr 3
    ext u
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  rw [hEq, absorptionScore_eq_cliqueExpansion_sum ω hge2 v (C.erase v)]

/-- Exact relation between literal Eq. (4) (`main.tex:315`) and loopless clique-expansion label
propagation (`main.tex:319`): they agree whenever `v ∉ C`, and differ by the self-loop bonus
`∑_{e ∈ I(v)} ω(e) / (|e| - 1)` when `v ∈ C`. -/
theorem absorptionScore_eq_loopless_add_selfLoop [DecidableEq V] {H : MultiHypergraph V E}
    (ω : E → ℝ) (hge2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) (v : V) (C : Finset V) :
    absorptionScore H ω v C =
      absorptionScoreLoopless H ω v C +
        if v ∈ C then ∑ e ∈ H.incEdges v, ω e / ((#(H.inc e) : ℝ) - 1) else 0 := by
  classical
  rw [absorptionScore_eq_cliqueExpansion_sum ω hge2,
    absorptionScoreLoopless_eq_cliqueExpansion_sum ω hge2]
  by_cases hvC : v ∈ C
  · simp only [hvC, ↓reduceIte]
    have hsplit : ∑ u ∈ C, cliqueEdgeWeight H ω v u =
        ∑ u ∈ C.erase v, cliqueEdgeWeight H ω v u + cliqueEdgeWeight H ω v v :=
      (Finset.sum_erase_add C (cliqueEdgeWeight H ω v) hvC).symm
    rw [hsplit]
    congr 1
    simp only [cliqueEdgeWeight]
    congr 1
    ext e
    rw [@Finset.mem_filter _ _ (Classical.decPred _), MultiHypergraph.mem_incEdges_iff]
    exact ⟨fun ⟨heH, hv, _, _⟩ ↦ ⟨heH, hv⟩, fun ⟨heH, hv⟩ ↦ ⟨heH, hv, hv, hge2 e heH⟩⟩
  · simp only [hvC, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hvC]

/-- Degree preservation under loopless clique expansion (`main.tex:319`): when every hyperedge has
size `≥ 2`, the weighted degree of every vertex `v` in the loopless clique-expanded graph equals
its hypergraph weighted degree `d_ω(v)`. -/
theorem sum_cliqueEdgeWeight_eq_weightedDegree [DecidableEq V] {H : MultiHypergraph V E}
    (ω : E → ℝ) (hge2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e)) (v : V) :
    ∑ u ∈ H.verts.erase v, cliqueEdgeWeight H ω v u = weightedDegree H ω v := by
  rw [← absorptionScoreLoopless_eq_cliqueExpansion_sum ω hge2, absorptionScoreLoopless_eq_sum,
    weightedDegree_eq_sum]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨heH, hv_in⟩ := H.mem_incEdges_iff.mp he
  have hsub : (H.inc e).erase v ⊆ H.verts :=
    (Finset.erase_subset v (H.inc e)).trans (H.inc_subset_verts heH)
  have hinter : (H.inc e).erase v ∩ H.verts = (H.inc e).erase v := Finset.inter_eq_left.mpr hsub
  have hcard_er : #((H.inc e).erase v) = #(H.inc e) - 1 := Finset.card_erase_of_mem hv_in
  have hcard2 : 2 ≤ #(H.inc e) := hge2 e heH
  have hne : ((#(H.inc e) : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (#(H.inc e) : ℝ) := by exact_mod_cast hcard2
    linarith
  have hcast : (#((H.inc e).erase v) : ℝ) = (#(H.inc e) : ℝ) - 1 := by
    rw [hcard_er, Nat.cast_sub (by omega : 1 ≤ #(H.inc e)), Nat.cast_one]
  rw [hinter, hcast]
  field_simp

end LabelPropagation

/-! ### Algorithm 1 (`HeiCut`, `main.tex:173-200`) -/

section HeiCutPipeline

variable {V E : Type*}

/-- Exactness invariant maintained by Algorithm 1 (`HeiCut`, `useLP = false`, `main.tex:173-200`)
across arbitrarily many exact reduction steps and upper-bound updates. -/
def HeiCutInvariant (H₀ : MultiHypergraph V E) (ω : E → ℝ)
    (H : MultiHypergraph V E) (lamHat : ℝ) : Prop :=
  1 ≤ #H.verts ∧
  (∀ e ∈ H.edges, 0 ≤ ω e) ∧
  minCut H₀ ω ≤ lamHat ∧
  (#H.verts = 1 → lamHat = minCut H₀ ω) ∧
  (2 ≤ #H.verts → min lamHat (minCut H ω) = minCut H₀ ω)

/-- One exact reduction or upper-bound update step of Algorithm 1 (`useLP = false`,
`main.tex:186-189`), incorporating all seven exact reduction rules (with repaired Rules 4 and 6). -/
inductive HeiCutExactStep [DecidableEq V] (ω : E → ℝ) :
    (MultiHypergraph V E × ℝ) → (MultiHypergraph V E × ℝ) → Prop
  | updateBound (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts) :
      HeiCutExactStep ω (H, lamHat) (H, min lamHat (minWeightedDegree H ω))
  | rule1Singleton (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts) :
      HeiCutExactStep ω (H, lamHat) (applySingletonRule H ω, lamHat)
  | rule2HeavyEdge (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts)
      (e : E) (he : e ∈ H.edges) (hcard : 2 ≤ #(H.inc e)) (hheavy : lamHat ≤ ω e)
      (r : V) (hr : r ∈ H.inc e) :
      HeiCutExactStep ω (H, lamHat) (contractEdge H e r, lamHat)
  | rule3HeavyOverlap (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts)
      (F : Finset E) (hF : F ⊆ H.edges) (hFcard : 2 ≤ #F)
      (hOcard : 2 ≤ #(hyperedgeOverlap H F)) (hheavy : lamHat ≤ ∑ e ∈ F, ω e)
      (r : V) (hr : r ∈ hyperedgeOverlap H F) :
      HeiCutExactStep ω (H, lamHat) (contractSet H (hyperedgeOverlap H F) r, lamHat)
  | rule4NestedSubstructure (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts)
      (e : E) (he : e ∈ H.edges) (he_proper : H.inc e ⊂ H.verts)
      (F : Finset E) (hF : F ⊆ H.edges) (hFnested : ∀ f ∈ F, H.inc f ⊂ H.inc e)
      (hUne : (@Finset.biUnion E V (Classical.decEq V) F H.inc).Nonempty)
      (hUssub : @Finset.biUnion E V (Classical.decEq V) F H.inc ⊂ H.inc e)
      (hno : NoEscapeEdgePath H e (@Finset.biUnion E V (Classical.decEq V) F H.inc))
      (r : V) (hr : r ∈ @Finset.biUnion E V (Classical.decEq V) F H.inc) :
      HeiCutExactStep ω (H, lamHat)
        (contractSet H (@Finset.biUnion E V (Classical.decEq V) F H.inc) r, lamHat)
  | rule5ImbalancedVertex (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts)
      (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
      (hlam_deg : lamHat ≤ minWeightedDegree H ω)
      (e : E) (he : e ∈ H.edges) (u v : V) (huv : u ≠ v) (hinc : H.inc e = {u, v})
      (himb : weightedDegree H ω u ≤ 2 * ω e ∨ weightedDegree H ω v ≤ 2 * ω e) :
      HeiCutExactStep ω (H, lamHat) (contractEdge H e u, lamHat)
  | rule6ImbalancedTriangle (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts)
      (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
      (hlam_deg : lamHat ≤ minWeightedDegree H ω)
      (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (e_uv e_uw e_vw : E) (huv_e : e_uv ∈ H.edges) (huw_e : e_uw ∈ H.edges)
      (hvw_e : e_vw ∈ H.edges) (hinc_uv : H.inc e_uv = {u, v})
      (hinc_uw : H.inc e_uw = {u, w}) (hinc_vw : H.inc e_vw = {v, w})
      (himb_u : weightedDegree H ω u ≤ 2 * (ω e_uv + ω e_uw))
      (himb_v : weightedDegree H ω v ≤ 2 * (ω e_uv + ω e_vw)) :
      HeiCutExactStep ω (H, lamHat) (contractEdge H e_uv u, lamHat)
  | rule7HeavyNeighborhood (H : MultiHypergraph V E) (lamHat : ℝ) (hV : 2 ≤ #H.verts)
      (u v : V) (e_uv : E) (huv_e : e_uv ∈ H.edges) (hinc_uv : H.inc e_uv = {u, v})
      (U : Finset V) (huU : u ∉ U) (hvU : v ∉ U) (eu ev : V → E)
      (hU : ∀ w ∈ U, eu w ∈ H.edges ∧ H.inc (eu w) = {u, w} ∧
        ev w ∈ H.edges ∧ H.inc (ev w) = {v, w})
      (hheavy : lamHat ≤ ω e_uv + ∑ w ∈ U, min (ω (eu w)) (ω (ev w))) :
      HeiCutExactStep ω (H, lamHat) (contractEdge H e_uv u, lamHat)

/-- Initialization of Algorithm 1 (line 180, `main.tex:180`): `(H₀, δ_ω(H₀))` satisfies
`HeiCutInvariant`. -/
theorem heiCutInvariant_init {H₀ : MultiHypergraph V E} {ω : E → ℝ}
    (hV : 2 ≤ #H₀.verts) (hω : ∀ e ∈ H₀.edges, 0 ≤ ω e) :
    HeiCutInvariant H₀ ω H₀ (minWeightedDegree H₀ ω) := by
  have hle := minCut_le_minWeightedDegree hV hω
  exact ⟨by omega, hω, hle, fun h1 ↦ False.elim (by omega), fun _ ↦ min_eq_right hle⟩

/-- Helper lifting a single contraction's local invariant to `HeiCutInvariant H₀ ω`. -/
private lemma heiCutInvariant_of_contraction {H₀ H H' : MultiHypergraph V E} {ω : E → ℝ}
    {lamHat : ℝ} (hinv : HeiCutInvariant H₀ ω H lamHat) (hV : 2 ≤ #H.verts)
    (hV1' : 1 ≤ #H'.verts) (hω' : ∀ e ∈ H'.edges, 0 ≤ ω e)
    (hloc : minCut H ω ≤ lamHat →
      (#H'.verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #H'.verts → min lamHat (minCut H' ω) = minCut H ω))
    (hmono : 2 ≤ #H'.verts → minCut H ω ≤ minCut H' ω) :
    HeiCutInvariant H₀ ω H' lamHat := by
  rcases hinv with ⟨_, _, hle0, _, hmin0⟩
  have hminH := hmin0 hV
  refine ⟨hV1', hω', hle0, ?_, ?_⟩
  · intro h1
    by_cases hleH : minCut H ω ≤ lamHat
    · have heq := (hloc hleH).1 h1
      rw [← hminH, heq, min_self]
    · push Not at hleH
      rw [← hminH, min_eq_left (le_of_lt hleH)]
  · intro h2
    by_cases hleH : minCut H ω ≤ lamHat
    · rw [(hloc hleH).2 h2, ← hminH, min_eq_right hleH]
    · push Not at hleH
      have hge := le_trans (le_of_lt hleH) (hmono h2)
      rw [min_eq_left hge, ← hminH, min_eq_left (le_of_lt hleH)]

/-- Helper: contracting a nonempty vertex set leaves `1 ≤ #verts`. -/
private lemma one_le_card_contractSet {H : MultiHypergraph V E} (hV : 2 ≤ #H.verts)
    (S : Finset V) (r : V) : 1 ≤ #(contractSet H S r).verts := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #H.verts)
  exact Finset.card_pos.mpr ⟨contractMap S r v, mem_contractSet_verts_iff.mpr ⟨v, hv, rfl⟩⟩

/-- **Single-step preservation of `HeiCutInvariant`** across all 7 exact rules and bound updates. -/
theorem heiCutInvariant_step [DecidableEq V] {H₀ : MultiHypergraph V E} {ω : E → ℝ}
    {s₁ s₂ : MultiHypergraph V E × ℝ} (hinv : HeiCutInvariant H₀ ω s₁.1 s₁.2)
    (hstep : HeiCutExactStep ω s₁ s₂) : HeiCutInvariant H₀ ω s₂.1 s₂.2 := by
  cases hstep with
  | updateBound H lamHat hV =>
    dsimp only at hinv ⊢
    rcases hinv with ⟨hV1, hω, hle0, _, hmin0⟩
    have hminH := hmin0 hV
    have hdeg : minCut H ω ≤ minWeightedDegree H ω := minCut_le_minWeightedDegree hV hω
    have hle_new : minCut H₀ ω ≤ min lamHat (minWeightedDegree H ω) := by
      rw [← hminH]; exact min_le_min le_rfl hdeg
    refine ⟨hV1, hω, hle_new, fun h1 ↦ False.elim (by omega), fun _ ↦ ?_⟩
    rw [min_assoc, min_eq_right hdeg, hminH]
  | rule1Singleton H lamHat hV =>
    dsimp only at hinv ⊢
    rcases hinv with ⟨hV1, hω, hle0, _, hmin0⟩
    have hverts := applySingletonRule_verts H ω
    refine ⟨hverts.symm ▸ hV1, fun e he ↦ hω e (applySingletonRule_edges_subset H ω he), hle0,
      fun h1 ↦ False.elim (by rw [hverts] at h1; omega), fun _ ↦ ?_⟩
    rw [singletonRule_minCut_eq ω hV]
    exact hmin0 hV
  | rule2HeavyEdge H lamHat hV e he _hcard hheavy r hr =>
    dsimp only at hinv ⊢
    refine heiCutInvariant_of_contraction hinv hV
      (by rw [contractEdge_verts]; exact one_le_card_contractSet hV _ _)
      (fun f hf ↦ hinv.2.1 f (mem_contractEdge_edges_iff.mp hf).1)
      (fun hleH ↦ heavyEdge_contract_minCut hV hinv.2.1 hleH he hheavy hr)
      (fun h2 ↦ ?_)
    have h2' : 2 ≤ #(contractSet H (H.inc e) r).verts := by rw [← contractEdge_verts]; exact h2
    rw [minCut_contractEdge_eq_contractSet ω e r h2', contractSet_eq_contract]
    exact minCut_le_minCut_contract ω _ (by rw [← contractSet_eq_contract]; exact h2')
  | rule3HeavyOverlap H lamHat hV F hF _hFcard _hOcard hheavy r hr =>
    dsimp only at hinv ⊢
    refine heiCutInvariant_of_contraction hinv hV
      (one_le_card_contractSet hV _ _)
      (fun f hf ↦ hinv.2.1 f (by rw [contractSet_edges] at hf; exact hf))
      (fun hleH ↦ heavyOverlap_contract_minCut hV hinv.2.1 hleH hF hheavy hr)
      (fun h2 ↦ by rw [contractSet_eq_contract] at h2 ⊢; exact minCut_le_minCut_contract ω _ h2)
  | rule4NestedSubstructure H lamHat hV e he he_proper F _hF _hFnested hUne hUssub hno r hr =>
    dsimp only at hinv ⊢
    have ⟨hV', heq⟩ := nestedSubstructure_preserves_minCut hV hinv.2.1 he he_proper
      hUne hUssub hno hr
    refine ⟨by omega, fun f hf ↦ hinv.2.1 f (by rw [contractSet_edges] at hf; exact hf),
      hinv.2.2.1, fun h1 ↦ False.elim (by omega), fun _ ↦ ?_⟩
    rw [heq]
    exact hinv.2.2.2.2 hV
  | rule5ImbalancedVertex H lamHat hV hno_sing hlam_deg e he u v huv hinc himb =>
    dsimp only at hinv ⊢
    refine heiCutInvariant_of_contraction hinv hV
      (by rw [contractEdge_verts]; exact one_le_card_contractSet hV _ _)
      (fun f hf ↦ hinv.2.1 f (mem_contractEdge_edges_iff.mp hf).1)
      (fun hleH ↦ imbalancedVertex_single_contract_minCut hV hinv.2.1 hleH hno_sing hlam_deg
        he huv hinc himb)
      (fun h2 ↦ ?_)
    have h2' : 2 ≤ #(contractSet H (H.inc e) u).verts := by rw [← contractEdge_verts]; exact h2
    rw [minCut_contractEdge_eq_contractSet ω e u h2', contractSet_eq_contract]
    exact minCut_le_minCut_contract ω _ (by rw [← contractSet_eq_contract]; exact h2')
  | rule6ImbalancedTriangle H lamHat hV hno_sing hlam_deg u v w _huv huw hvw e_uv e_uw e_vw
      huv_e huw_e hvw_e hinc_uv hinc_uw hinc_vw himb_u himb_v =>
    dsimp only at hinv ⊢
    refine heiCutInvariant_of_contraction hinv hV
      (by rw [contractEdge_verts]; exact one_le_card_contractSet hV _ _)
      (fun f hf ↦ hinv.2.1 f (mem_contractEdge_edges_iff.mp hf).1)
      (fun hleH ↦ by
        have ⟨h2', hmin⟩ := imbalancedTriangle_single_contract_minCut hV hinv.2.1 hleH hno_sing
          hlam_deg huw hvw huv_e huw_e hvw_e hinc_uv hinc_uw hinc_vw himb_u himb_v
        exact ⟨fun h1 ↦ False.elim (by omega), fun _ ↦ hmin⟩)
      (fun h2 ↦ ?_)
    have h2' : 2 ≤ #(contractSet H (H.inc e_uv) u).verts := by
      rw [← contractEdge_verts]; exact h2
    rw [minCut_contractEdge_eq_contractSet ω e_uv u h2', contractSet_eq_contract]
    exact minCut_le_minCut_contract ω _ (by rw [← contractSet_eq_contract]; exact h2')
  | rule7HeavyNeighborhood H lamHat hV u v e_uv huv_e hinc_uv U huU hvU eu ev hU hheavy =>
    dsimp only at hinv ⊢
    refine heiCutInvariant_of_contraction hinv hV
      (by rw [contractEdge_verts]; exact one_le_card_contractSet hV _ _)
      (fun f hf ↦ hinv.2.1 f (mem_contractEdge_edges_iff.mp hf).1)
      (fun hleH ↦ heavyNeighborhood_contract_minCut hV hinv.2.1 hleH huv_e hinc_uv huU hvU eu ev
        hU hheavy)
      (fun h2 ↦ ?_)
    have h2' : 2 ≤ #(contractSet H (H.inc e_uv) u).verts := by
      rw [← contractEdge_verts]; exact h2
    rw [minCut_contractEdge_eq_contractSet ω e_uv u h2', contractSet_eq_contract]
    exact minCut_le_minCut_contract ω _ (by rw [← contractSet_eq_contract]; exact h2')

/-- **Multi-round exactness of Algorithm 1 (`useLP = false`, `main.tex:173-200`)**: any state
`(H, lamHat)` reachable from `(H₀, δ_ω(H₀))` via arbitrarily many exact reduction rounds and
upper-bound updates preserves `HeiCutInvariant H₀ ω H lamHat`. -/
theorem heiCutInvariant_rtc [DecidableEq V] {H₀ H : MultiHypergraph V E} {ω : E → ℝ} {lamHat : ℝ}
    (hV : 2 ≤ #H₀.verts) (hω : ∀ e ∈ H₀.edges, 0 ≤ ω e)
    (hreach : Relation.ReflTransGen (HeiCutExactStep ω) (H₀, minWeightedDegree H₀ ω) (H, lamHat)) :
    HeiCutInvariant H₀ ω H lamHat := by
  have haux : ∀ {s : MultiHypergraph V E × ℝ},
      Relation.ReflTransGen (HeiCutExactStep ω) (H₀, minWeightedDegree H₀ ω) s →
      HeiCutInvariant H₀ ω s.1 s.2 := by
    intro s hr
    induction hr with
    | refl => exact heiCutInvariant_init hV hω
    | tail _ hstep ih => exact heiCutInvariant_step ih hstep
  exact haux hreach

/-- **Termination Exactness of Algorithm 1 (`useLP = false`, `main.tex:192-198`)**:
At termination of the exact reduction loop in state `(H, lamHat)`:
1. If `#H.verts = 1`, then `lamHat = minCut H₀ ω`;
2. If `2 ≤ #H.verts` and `H.edges = ∅`, then `0 = minCut H₀ ω`;
3. If `2 ≤ #H.verts`, then `min lamHat (bipOpt H ω) = minCut H₀ ω`. -/
theorem heiCut_termination_exact [DecidableEq V] {H₀ H : MultiHypergraph V E} {ω : E → ℝ}
    {lamHat : ℝ} (hV : 2 ≤ #H₀.verts) (hω : ∀ e ∈ H₀.edges, 0 ≤ ω e)
    (hreach : Relation.ReflTransGen (HeiCutExactStep ω) (H₀, minWeightedDegree H₀ ω) (H, lamHat)) :
    (#H.verts = 1 → lamHat = minCut H₀ ω) ∧
    (2 ≤ #H.verts ∧ H.edges = ∅ → (0 : ℝ) = minCut H₀ ω) ∧
    (2 ≤ #H.verts → min lamHat (bipOpt H ω) = minCut H₀ ω) := by
  have hinv := heiCutInvariant_rtc hV hω hreach
  refine ⟨hinv.2.2.2.1, ?_, ?_⟩
  · rintro ⟨h2, hE⟩
    have h0 := minCut_eq_zero_of_edges_empty ω h2 hE
    have hnn := minCut_nonneg hV hω
    have hmin := hinv.2.2.2.2 h2
    rw [h0] at hmin
    have hlam_nn : 0 ≤ lamHat := le_trans hnn hinv.2.2.1
    rw [min_eq_right hlam_nn] at hmin
    exact hmin
  · intro h2
    rw [bipOpt_eq_minCut h2 hinv.2.1]
    exact hinv.2.2.2.2 h2

end HeiCutPipeline

/-! ### Section 4: `(k, 2)`-Core Decomposition (`main.tex:347`) -/

section KTwoCore

variable {V E : Type*}

/-- Weak (pin-removal) subhypergraph relation: `H'` has vertex set `⊆ H.verts`, edge set
`⊆ H.edges`, and every surviving hyperedge `e ∈ H'.edges` retains a subset `H'.inc e ⊆ H.inc e`
of its original pins. -/
def IsWeakSubhypergraph (H' H : MultiHypergraph V E) : Prop :=
  H'.verts ⊆ H.verts ∧ H'.edges ⊆ H.edges ∧ ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e

/-- Characterization of `IsWeakSubhypergraph`. -/
theorem isWeakSubhypergraph_iff {H' H : MultiHypergraph V E} :
    IsWeakSubhypergraph H' H ↔
      H'.verts ⊆ H.verts ∧ H'.edges ⊆ H.edges ∧ ∀ ⦃e⦄, e ∈ H'.edges → H'.inc e ⊆ H.inc e :=
  Iff.rfl

/-- Weak subhypergraph inclusion is reflexive. -/
theorem IsWeakSubhypergraph.refl (H : MultiHypergraph V E) : IsWeakSubhypergraph H H :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ ↦ Finset.Subset.refl _⟩

/-- Weak subhypergraph inclusion is transitive. -/
theorem IsWeakSubhypergraph.trans {H₁ H₂ H₃ : MultiHypergraph V E}
    (h₁₂ : IsWeakSubhypergraph H₁ H₂) (h₂₃ : IsWeakSubhypergraph H₂ H₃) :
    IsWeakSubhypergraph H₁ H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1,
    fun _ he ↦ (h₁₂.2.2 he).trans (h₂₃.2.2 (h₁₂.2.1 he))⟩

/-- Weak subhypergraph inclusion is antisymmetric. -/
theorem IsWeakSubhypergraph.antisymm {H₁ H₂ : MultiHypergraph V E}
    (h₁₂ : IsWeakSubhypergraph H₁ H₂) (h₂₁ : IsWeakSubhypergraph H₂ H₁) : H₁ = H₂ := by
  apply MultiHypergraph.ext (Finset.Subset.antisymm h₁₂.1 h₂₁.1)
    (Finset.Subset.antisymm h₁₂.2.1 h₂₁.2.1)
  funext e
  by_cases he : e ∈ H₁.edges
  · exact Finset.Subset.antisymm (h₁₂.2.2 he) (h₂₁.2.2 (h₁₂.2.1 he))
  · have he₂ : e ∉ H₂.edges := fun h ↦ he (h₂₁.2.1 h)
    rw [H₁.inc_eq_empty_of_notMem he, H₂.inc_eq_empty_of_notMem he₂]

/-- Every strong subhypergraph (`MultiHypergraph.IsSubhypergraph`) is a weak subhypergraph. -/
theorem isWeakSubhypergraph_of_isSubhypergraph {H' H : MultiHypergraph V E}
    (hsub : H'.IsSubhypergraph H) : IsWeakSubhypergraph H' H :=
  ⟨hsub.1, hsub.2.1, fun _ he ↦ (hsub.2.2 he).subset⟩

/-- Incident-edge sets are monotone with respect to weak subhypergraph inclusion. -/
theorem IsWeakSubhypergraph.incEdges_subset {H' H : MultiHypergraph V E}
    (h : IsWeakSubhypergraph H' H) (v : V) : H'.incEdges v ⊆ H.incEdges v := by
  intro e he
  rw [MultiHypergraph.mem_incEdges_iff] at he ⊢
  exact ⟨h.2.1 he.1, h.2.2 he.1 he.2⟩

/-- Vertex degrees are monotone with respect to weak subhypergraph inclusion. -/
theorem IsWeakSubhypergraph.degree_le {H' H : MultiHypergraph V E}
    (h : IsWeakSubhypergraph H' H) (v : V) : H'.degree v ≤ H.degree v := by
  rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def]
  exact Finset.card_le_card (h.incEdges_subset v)

/-- Pin-removal restriction of `H` to vertex subset `S`: keeps vertices `H.verts ∩ S` and
shrinks each hyperedge `e ∈ H.edges` to its pins in `S` (`H.inc e ∩ S`). -/
noncomputable def restrictVerts (H : MultiHypergraph V E) (S : Finset V) :
    MultiHypergraph V E where
  verts := @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts
  edges := H.edges
  inc e :=
    @ite _ (e ∈ H.edges) (Classical.dec _)
      (@Finset.filter V (· ∈ S) (Classical.decPred _) (H.inc e)) ∅
  inc_subset_verts e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges)) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h he)]
    intro v hv
    have hv' := (@Finset.mem_filter V (· ∈ S) (Classical.decPred _) (H.inc e) v).mp hv
    exact (@Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts v).mpr
      ⟨H.inc_subset_verts he hv'.1, hv'.2⟩
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ H.edges)) inferInstance]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (he h)

/-- Membership characterization of `(restrictVerts H S).verts`. -/
theorem mem_restrictVerts_verts_iff {H : MultiHypergraph V E} {S : Finset V} {v : V} :
    v ∈ (restrictVerts H S).verts ↔ v ∈ H.verts ∧ v ∈ S :=
  @Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts v

/-- Edge-index set of `restrictVerts H S` equals `H.edges`. -/
theorem restrictVerts_edges (H : MultiHypergraph V E) (S : Finset V) :
    (restrictVerts H S).edges = H.edges := by
  dsimp only [restrictVerts]

/-- Incidence set of an active edge `e ∈ H.edges` in `restrictVerts H S`. -/
theorem restrictVerts_inc_of_mem {H : MultiHypergraph V E} {S : Finset V} {e : E}
    (he : e ∈ H.edges) :
    (restrictVerts H S).inc e = @Finset.filter V (· ∈ S) (Classical.decPred _) (H.inc e) := by
  classical
  change @ite _ (e ∈ H.edges) (Classical.dec _) _ ∅ = _
  rw [Subsingleton.elim (Classical.dec (e ∈ H.edges)) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h he)]

/-- Membership characterization of `(restrictVerts H S).inc e`. -/
theorem mem_restrictVerts_inc_iff {H : MultiHypergraph V E} {S : Finset V} {e : E} {v : V} :
    v ∈ (restrictVerts H S).inc e ↔ e ∈ H.edges ∧ v ∈ H.inc e ∧ v ∈ S := by
  by_cases he : e ∈ H.edges
  · rw [restrictVerts_inc_of_mem he]
    simp only [@Finset.mem_filter V (· ∈ S) (Classical.decPred _), he, true_and]
  · rw [(restrictVerts H S).inc_eq_empty_of_notMem (by rwa [restrictVerts_edges])]
    simp [he]

/-- `restrictVerts H S` is a weak subhypergraph of `H`. -/
theorem isWeakSubhypergraph_restrictVerts (H : MultiHypergraph V E) (S : Finset V) :
    IsWeakSubhypergraph (restrictVerts H S) H := by
  refine ⟨?_, Finset.Subset.refl _, fun e he ↦ ?_⟩
  · intro v hv
    exact (mem_restrictVerts_verts_iff.mp hv).1
  · intro v hv
    exact (mem_restrictVerts_inc_iff.mp hv).2.1

/-- Restricting `H` to `H.verts` recovers `H`. -/
theorem restrictVerts_verts_self (H : MultiHypergraph V E) : restrictVerts H H.verts = H := by
  apply MultiHypergraph.ext
  · ext v
    rw [mem_restrictVerts_verts_iff]
    exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hv⟩⟩
  · rfl
  · funext e
    by_cases he : e ∈ H.edges
    · ext v
      rw [mem_restrictVerts_inc_iff]
      exact ⟨fun h ↦ h.2.1, fun hv ↦ ⟨he, hv, H.inc_subset_verts he hv⟩⟩
    · rw [(restrictVerts H H.verts).inc_eq_empty_of_notMem (by rwa [restrictVerts_edges]),
        H.inc_eq_empty_of_notMem he]

/-- Remove all hyperedges of size `< 2` from `H` (`main.tex:347`). -/
noncomputable def stripSmallEdges (H : MultiHypergraph V E) : MultiHypergraph V E :=
  H.deleteEdges (@Finset.filter E (fun e ↦ #(H.inc e) < 2) (Classical.decPred _) H.edges)

/-- One weak `(k, 2)`-core stripping round (`main.tex:347`): remove hyperedges of size `< 2` and
remove vertices of unweighted degree `< k` (shrinking surviving hyperedges via pin removal). -/
noncomputable def kTwoCoreStep (k : ℕ) (H : MultiHypergraph V E) : MultiHypergraph V E :=
  let H₁ := stripSmallEdges H
  restrictVerts H₁ (@Finset.filter V (fun v ↦ k ≤ H₁.degree v) (Classical.decPred _) H₁.verts)

/-- The `(k, 2)`-core of `H`, obtained by iterating `kTwoCoreStep k` until stabilization
(`main.tex:347`). -/
noncomputable def kTwoCore (H : MultiHypergraph V E) (k : ℕ) : MultiHypergraph V E :=
  (kTwoCoreStep k)^[#H.verts + #H.edges + 1] H

/-- `stripSmallEdges H` is a subhypergraph of `H`. -/
theorem isSubhypergraph_stripSmallEdges (H : MultiHypergraph V E) :
    (stripSmallEdges H).IsSubhypergraph H :=
  MultiHypergraph.isSubhypergraph_deleteEdges H _

/-- `kTwoCoreStep k H` is a weak subhypergraph of `H`. -/
theorem isWeakSubhypergraph_kTwoCoreStep (k : ℕ) (H : MultiHypergraph V E) :
    IsWeakSubhypergraph (kTwoCoreStep k H) H :=
  (isWeakSubhypergraph_restrictVerts _ _).trans
    (isWeakSubhypergraph_of_isSubhypergraph (isSubhypergraph_stripSmallEdges H))

/-- `kTwoCoreStep k H` is a strong subhypergraph of `H` when every hyperedge of size `≥ 2`
retains all its pins (all its incident vertices have degree `≥ k` in `stripSmallEdges H`). -/
theorem isSubhypergraph_kTwoCoreStep (k : ℕ) (H : MultiHypergraph V E)
    (hpin : ∀ e ∈ H.edges, 2 ≤ #(H.inc e) →
      ∀ v ∈ H.inc e, k ≤ (stripSmallEdges H).degree v) :
    (kTwoCoreStep k H).IsSubhypergraph H := by
  classical
  have hweak := isWeakSubhypergraph_kTwoCoreStep k H
  refine ⟨hweak.1, hweak.2.1, fun e he ↦ ?_⟩
  ext v
  dsimp only [kTwoCoreStep] at he ⊢
  rw [mem_restrictVerts_inc_iff]
  have he1 : e ∈ (stripSmallEdges H).edges := by rwa [restrictVerts_edges] at he
  have h1 := (isSubhypergraph_stripSmallEdges H).2.2 he1
  have heH : e ∈ H.edges := (isSubhypergraph_stripSmallEdges H).2.1 he1
  have hge2 : 2 ≤ #(H.inc e) := by
    rw [stripSmallEdges, MultiHypergraph.mem_deleteEdges_edges_iff] at he1
    by_contra hlt
    exact he1.2 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he1.1, by omega⟩)
  constructor
  · rintro ⟨_, hv1, _⟩
    rwa [h1] at hv1
  · intro hv
    refine ⟨he1, by rwa [h1], ?_⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(isSubhypergraph_stripSmallEdges H).1 (H.inc_subset_verts heH hv), hpin e heH hge2 v hv⟩

/-- Fixed-point characterization of `kTwoCoreStep`: `kTwoCoreStep k H = H` iff `H.HasMinDegree k`
and every hyperedge of `H` has size `≥ 2`. -/
theorem kTwoCoreStep_eq_self_iff (k : ℕ) (H : MultiHypergraph V E) :
    kTwoCoreStep k H = H ↔ H.HasMinDegree k ∧ ∀ e ∈ H.edges, 2 ≤ #(H.inc e) := by
  classical
  constructor
  · intro heq
    have hstep_sub : IsWeakSubhypergraph (kTwoCoreStep k H) (stripSmallEdges H) :=
      isWeakSubhypergraph_restrictVerts _ _
    have hge2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e) := by
      intro e he
      have he1 : e ∈ (stripSmallEdges H).edges := hstep_sub.2.1 (heq.symm ▸ he)
      rw [stripSmallEdges, MultiHypergraph.mem_deleteEdges_edges_iff] at he1
      by_contra hlt
      exact he1.2 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he1.1, by omega⟩)
    have hstrip_eq : stripSmallEdges H = H := by
      apply MultiHypergraph.ext
      · exact MultiHypergraph.deleteEdges_verts H _
      · ext e
        simp only [stripSmallEdges, MultiHypergraph.mem_deleteEdges_edges_iff,
          @Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun h ↦ by have := hge2 e he; omega⟩⟩
      · funext e
        by_cases he : e ∈ H.edges
        · apply MultiHypergraph.deleteEdges_inc_of_notMem
          intro h
          have := hge2 e he
          have := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2
          omega
        · rw [stripSmallEdges, MultiHypergraph.inc_eq_empty_of_notMem _
              (fun h ↦ he (MultiHypergraph.mem_deleteEdges_edges_iff.mp h).1),
            H.inc_eq_empty_of_notMem he]
    refine ⟨MultiHypergraph.hasMinDegree_iff.mpr fun v hv ↦ ?_, hge2⟩
    have hv' : v ∈ (kTwoCoreStep k H).verts := heq.symm ▸ hv
    rw [kTwoCoreStep, hstrip_eq, mem_restrictVerts_verts_iff] at hv'
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv'.2).2
  · rintro ⟨hmin, hge2⟩
    have hstrip_eq : stripSmallEdges H = H := by
      apply MultiHypergraph.ext
      · exact MultiHypergraph.deleteEdges_verts H _
      · ext e
        simp only [stripSmallEdges, MultiHypergraph.mem_deleteEdges_edges_iff,
          @Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun h ↦ by have := hge2 e he; omega⟩⟩
      · funext e
        by_cases he : e ∈ H.edges
        · apply MultiHypergraph.deleteEdges_inc_of_notMem
          intro h
          have := hge2 e he
          have := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2
          omega
        · rw [stripSmallEdges, MultiHypergraph.inc_eq_empty_of_notMem _
              (fun h ↦ he (MultiHypergraph.mem_deleteEdges_edges_iff.mp h).1),
            H.inc_eq_empty_of_notMem he]
    rw [kTwoCoreStep, hstrip_eq]
    have hfilt_eq :
        @Finset.filter V (fun v ↦ k ≤ H.degree v) (Classical.decPred _) H.verts = H.verts := by
      ext v
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, MultiHypergraph.hasMinDegree_iff.mp hmin v hv⟩⟩
    rw [hfilt_eq, restrictVerts_verts_self]

/-- Strict size drop when `kTwoCoreStep k H ≠ H`. -/
private lemma card_verts_add_edges_kTwoCoreStep_lt (k : ℕ) (H : MultiHypergraph V E)
    (hne : kTwoCoreStep k H ≠ H) :
    #(kTwoCoreStep k H).verts + #(kTwoCoreStep k H).edges < #H.verts + #H.edges := by
  have hsub := isWeakSubhypergraph_kTwoCoreStep k H
  have hv_le : #(kTwoCoreStep k H).verts ≤ #H.verts := Finset.card_le_card hsub.1
  have he_le : #(kTwoCoreStep k H).edges ≤ #H.edges := Finset.card_le_card hsub.2.1
  by_contra hnot
  have hv_eq : #(kTwoCoreStep k H).verts = #H.verts := by omega
  have he_eq : #(kTwoCoreStep k H).edges = #H.edges := by omega
  have hverts_eq : (kTwoCoreStep k H).verts = H.verts :=
    Finset.eq_of_subset_of_card_le hsub.1 (by omega)
  have hedges_eq : (kTwoCoreStep k H).edges = H.edges :=
    Finset.eq_of_subset_of_card_le hsub.2.1 (by omega)
  have hstrip_edges_eq : (stripSmallEdges H).edges = H.edges := by
    apply Finset.Subset.antisymm (isSubhypergraph_stripSmallEdges H).2.1
    intro e he
    have he' : e ∈ (kTwoCoreStep k H).edges := hedges_eq.symm ▸ he
    exact (isWeakSubhypergraph_restrictVerts _ _).2.1 he'
  have hstrip_eq : stripSmallEdges H = H := by
    apply MultiHypergraph.ext (MultiHypergraph.deleteEdges_verts H _) hstrip_edges_eq
    funext e
    by_cases he : e ∈ H.edges
    · exact (isSubhypergraph_stripSmallEdges H).2.2 (hstrip_edges_eq.symm ▸ he)
    · change (stripSmallEdges H).inc e = H.inc e
      rw [(stripSmallEdges H).inc_eq_empty_of_notMem (hstrip_edges_eq.symm ▸ he),
        H.inc_eq_empty_of_notMem he]
  apply hne
  apply MultiHypergraph.ext hverts_eq hedges_eq
  funext e
  by_cases he : e ∈ H.edges
  · ext v
    dsimp only [kTwoCoreStep]
    have he1 : e ∈ (stripSmallEdges H).edges := hstrip_edges_eq.symm ▸ he
    rw [mem_restrictVerts_inc_iff]
    constructor
    · rintro ⟨_, hv, _⟩
      rwa [hstrip_eq] at hv
    · intro hv
      refine ⟨he1, by rwa [hstrip_eq], ?_⟩
      have hv_verts : v ∈ (kTwoCoreStep k H).verts := hverts_eq.symm ▸ H.inc_subset_verts he hv
      dsimp only [kTwoCoreStep] at hv_verts
      rw [mem_restrictVerts_verts_iff] at hv_verts
      exact hv_verts.2
  · rw [(kTwoCoreStep k H).inc_eq_empty_of_notMem (hedges_eq.symm ▸ he),
      H.inc_eq_empty_of_notMem he]

/-- Stabilization of `kTwoCoreStep` after `#H.verts + #H.edges + 1` iterations. -/
private lemma kTwoCoreStep_iterate_fix (k : ℕ) :
    ∀ (n : ℕ) (H : MultiHypergraph V E), #H.verts + #H.edges ≤ n →
      kTwoCoreStep k ((kTwoCoreStep k)^[n] H) = (kTwoCoreStep k)^[n] H := by
  intro n
  induction n with
  | zero =>
    intro H h0
    by_contra hne
    have := card_verts_add_edges_kTwoCoreStep_lt k H hne
    omega
  | succ m ih =>
    intro H hle
    by_cases hfix : kTwoCoreStep k H = H
    · have hiter : ∀ j, (kTwoCoreStep k)^[j] H = H := fun j ↦ Function.iterate_fixed hfix j
      rw [hiter (m + 1), hfix]
    · have hlt := card_verts_add_edges_kTwoCoreStep_lt k H hfix
      rw [Function.iterate_succ_apply]
      exact ih (kTwoCoreStep k H) (by omega)

/-- `kTwoCore H k` is a weak subhypergraph of `H`. -/
theorem isWeakSubhypergraph_kTwoCore_self (H : MultiHypergraph V E) (k : ℕ) :
    IsWeakSubhypergraph (kTwoCore H k) H := by
  have haux : ∀ n, IsWeakSubhypergraph ((kTwoCoreStep k)^[n] H) H := by
    intro n; induction n with
    | zero => exact IsWeakSubhypergraph.refl H
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (isWeakSubhypergraph_kTwoCoreStep k _).trans ih
  exact haux _

/-- Every surviving hyperedge `e ∈ (kTwoCore H k).edges` has incidence set equal to the
restriction of `H.inc e` to `(kTwoCore H k).verts`. -/
theorem kTwoCore_inc_eq_filter (H : MultiHypergraph V E) (k : ℕ) {e : E}
    (he : e ∈ (kTwoCore H k).edges) :
    (kTwoCore H k).inc e =
      @Finset.filter V (· ∈ (kTwoCore H k).verts) (Classical.decPred _) (H.inc e) := by
  have haux : ∀ n, ∀ f ∈ ((kTwoCoreStep k)^[n] H).edges,
      ((kTwoCoreStep k)^[n] H).inc f =
        @Finset.filter V (· ∈ ((kTwoCoreStep k)^[n] H).verts) (Classical.decPred _) (H.inc f) := by
    intro n
    induction n with
    | zero =>
      intro f hf
      ext v
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun hv ↦ ⟨hv, H.inc_subset_verts hf hv⟩, fun h ↦ h.1⟩
    | succ m ih =>
      intro f hf
      rw [Function.iterate_succ_apply'] at hf ⊢
      let G := (kTwoCoreStep k)^[m] H
      have hstep_sub : IsWeakSubhypergraph (kTwoCoreStep k G) G :=
        isWeakSubhypergraph_kTwoCoreStep k G
      have hfG : f ∈ G.edges := hstep_sub.2.1 hf
      have hf1 : f ∈ (stripSmallEdges G).edges :=
        (isWeakSubhypergraph_restrictVerts _ _).2.1 hf
      ext v
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      change v ∈ (kTwoCoreStep k G).inc f ↔ v ∈ H.inc f ∧ v ∈ (kTwoCoreStep k G).verts
      dsimp only [kTwoCoreStep]
      rw [mem_restrictVerts_inc_iff]
      constructor
      · rintro ⟨_, hv1, hvS⟩
        rw [(isSubhypergraph_stripSmallEdges G).2.2 hf1, ih f hfG,
          @Finset.mem_filter _ _ (Classical.decPred _)] at hv1
        refine ⟨hv1.1, ?_⟩
        rw [mem_restrictVerts_verts_iff, stripSmallEdges, MultiHypergraph.deleteEdges_verts]
        exact ⟨hv1.2, hvS⟩
      · rintro ⟨hvH, hv_verts⟩
        rw [mem_restrictVerts_verts_iff] at hv_verts
        refine ⟨hf1, ?_, hv_verts.2⟩
        rw [(isSubhypergraph_stripSmallEdges G).2.2 hf1, ih f hfG,
          @Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨hvH, (isSubhypergraph_stripSmallEdges G).1 hv_verts.1⟩
  exact haux _ e he

/-- Every vertex of `kTwoCore H k` has unweighted degree `≥ k`, and every hyperedge has size `≥ 2`
(`main.tex:347`). -/
theorem kTwoCore_spec (H : MultiHypergraph V E) (k : ℕ) :
    (kTwoCore H k).HasMinDegree k ∧ ∀ e ∈ (kTwoCore H k).edges, 2 ≤ #((kTwoCore H k).inc e) :=
  (kTwoCoreStep_eq_self_iff k (kTwoCore H k)).mp
    (kTwoCoreStep_iterate_fix k (#H.verts + #H.edges + 1) H (by omega))

/-- For hypergraphs whose hyperedges have size at most `2` (in particular, ordinary graphs),
`kTwoCore H k` is a strong subhypergraph of `H`. -/
theorem isSubhypergraph_kTwoCore_self (H : MultiHypergraph V E) (k : ℕ)
    (hgraph : ∀ e ∈ H.edges, #(H.inc e) ≤ 2) :
    (kTwoCore H k).IsSubhypergraph H := by
  have hweak := isWeakSubhypergraph_kTwoCore_self H k
  have hspec := kTwoCore_spec H k
  refine ⟨hweak.1, hweak.2.1, fun e he ↦ ?_⟩
  exact Finset.eq_of_subset_of_card_le (hweak.2.2 he)
    (le_trans (hgraph e (hweak.2.1 he)) (hspec.2 e he))

/-- Weak-subhypergraph maximality of the `(k, 2)`-core: every weak subhypergraph `H'` of `H`
with `HasMinDegree k` and all edges of size `≥ 2` is a weak subhypergraph of `kTwoCore H k`. -/
theorem isWeakSubhypergraph_kTwoCore_of_hasMinDegree {H' H : MultiHypergraph V E} {k : ℕ}
    (hsub : IsWeakSubhypergraph H' H) (hmin : H'.HasMinDegree k)
    (hge2 : ∀ e ∈ H'.edges, 2 ≤ #(H'.inc e)) :
    IsWeakSubhypergraph H' (kTwoCore H k) := by
  classical
  have hstep_mono : ∀ {G : MultiHypergraph V E}, IsWeakSubhypergraph H' G →
      IsWeakSubhypergraph H' (kTwoCoreStep k G) := by
    intro G hG
    have hG1 : IsWeakSubhypergraph H' (stripSmallEdges G) := by
      refine ⟨hG.1, fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rw [stripSmallEdges, MultiHypergraph.mem_deleteEdges_edges_iff]
        refine ⟨hG.2.1 he, fun hfilt ↦ ?_⟩
        have hlt := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfilt).2
        have hle_card : #(H'.inc e) ≤ #(G.inc e) := Finset.card_le_card (hG.2.2 he)
        have := hge2 e he
        omega
      · have he1 : e ∈ (stripSmallEdges G).edges := by
          rw [stripSmallEdges, MultiHypergraph.mem_deleteEdges_edges_iff]
          refine ⟨hG.2.1 he, fun hfilt ↦ ?_⟩
          have hlt := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfilt).2
          have hle_card : #(H'.inc e) ≤ #(G.inc e) := Finset.card_le_card (hG.2.2 he)
          have := hge2 e he; omega
        rw [stripSmallEdges, MultiHypergraph.deleteEdges_inc_of_mem_edges he1]
        exact hG.2.2 he
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [kTwoCoreStep, mem_restrictVerts_verts_iff]
      refine ⟨hG1.1 hv, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hG1.1 hv, ?_⟩⟩
      have hdeg_le : H'.degree v ≤ (stripSmallEdges G).degree v := hG1.degree_le v
      exact le_trans (MultiHypergraph.hasMinDegree_iff.mp hmin v hv) hdeg_le
    · intro e he
      rw [kTwoCoreStep, restrictVerts_edges]
      exact hG1.2.1 he
    · intro e he v hv
      rw [kTwoCoreStep, mem_restrictVerts_inc_iff]
      have hv' : v ∈ H'.verts := H'.inc_subset_verts he hv
      refine ⟨hG1.2.1 he, hG1.2.2 he hv, ?_⟩
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hG1.1 hv', le_trans (MultiHypergraph.hasMinDegree_iff.mp hmin v hv') (hG1.degree_le v)⟩
  have hiter : ∀ n, IsWeakSubhypergraph H' ((kTwoCoreStep k)^[n] H) := by
    intro n; induction n with
    | zero => exact hsub
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep_mono ih
  exact hiter _

/-- Maximality of the `(k, 2)`-core over strong subhypergraphs: every strong subhypergraph `H'`
of `H` with `HasMinDegree k` and all edges of size `≥ 2` is a strong subhypergraph of
`kTwoCore H k`. -/
theorem isSubhypergraph_kTwoCore_of_hasMinDegree {H' H : MultiHypergraph V E} {k : ℕ}
    (hsub : H'.IsSubhypergraph H) (hmin : H'.HasMinDegree k)
    (hge2 : ∀ e ∈ H'.edges, 2 ≤ #(H'.inc e)) :
    H'.IsSubhypergraph (kTwoCore H k) := by
  have hweak := isWeakSubhypergraph_kTwoCore_of_hasMinDegree
    (isWeakSubhypergraph_of_isSubhypergraph hsub) hmin hge2
  refine ⟨hweak.1, hweak.2.1, fun e he ↦ ?_⟩
  rw [kTwoCore_inc_eq_filter H k (hweak.2.1 he)]
  ext v
  rw [@Finset.mem_filter _ _ (Classical.decPred _), hsub.2.2 he]
  exact ⟨fun hv ↦ ⟨hv, hweak.1 (H'.inc_subset_verts he ((hsub.2.2 he).symm ▸ hv))⟩, fun h ↦ h.1⟩

/-- Concrete pin-removal witness separating the weak `(k, 2)`-core from strong induced deletion:
on `V = {0, 1, 2, 3}` with `e₀ = {0, 1, 2}`, `e₁ = {0, 1, 3}`, `e₂ = {0, 1}` and `k = 2`,
peeling degree-1 pins `2` and `3` shrinks `e₀` and `e₁` to `{0, 1}` rather than deleting them,
so `kTwoCore H 2` retains all three parallel edges on `{0, 1}` (whereas strong induced deletion
collapses the entire hypergraph to `∅`). -/
theorem kTwoCore_pinRemoval_witness :
    ∃ H : MultiHypergraph (Fin 4) (Fin 3),
      (kTwoCore H 2).verts = ({0, 1} : Finset (Fin 4)) ∧
      (kTwoCore H 2).edges = Finset.univ ∧
      (∀ e : Fin 3, (kTwoCore H 2).inc e = ({0, 1} : Finset (Fin 4))) ∧
      ¬ (kTwoCore H 2).IsSubhypergraph H := by
  let H : MultiHypergraph (Fin 4) (Fin 3) :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun e ↦ match e with | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 1}
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
  let Hcore : MultiHypergraph (Fin 4) (Fin 3) :=
    { verts := {0, 1}
      edges := Finset.univ
      inc := fun _ ↦ {0, 1}
      inc_subset_verts := fun _ _ _ hv ↦ hv
      inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }
  have hsub_core : IsWeakSubhypergraph Hcore H := by
    refine ⟨Finset.subset_univ _, Finset.Subset.refl _, fun e _ v hv ↦ ?_⟩
    fin_cases e <;> simp [Hcore, H] at hv ⊢ <;> tauto
  have hmin_core : Hcore.HasMinDegree 2 := by
    intro v hv
    have hinc : Hcore.incEdges v = Finset.univ := by
      ext e
      rw [MultiHypergraph.mem_incEdges_iff]
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨Finset.mem_univ _, hv⟩⟩
    rw [MultiHypergraph.degree_def, hinc, Finset.card_univ, Fintype.card_fin]
    omega
  have hge2_core : ∀ e ∈ Hcore.edges, 2 ≤ #(Hcore.inc e) := by
    intro e _
    change 2 ≤ #({(0 : Fin 4), 1} : Finset (Fin 4))
    decide
  have hcore_le := isWeakSubhypergraph_kTwoCore_of_hasMinDegree hsub_core hmin_core hge2_core
  have hspec := kTwoCore_spec H 2
  have hself := isWeakSubhypergraph_kTwoCore_self H 2
  have hdeg2 : H.degree 2 = 1 := by
    have hinc2 : H.incEdges 2 = {0} := by
      ext e
      rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_singleton]
      fin_cases e <;> decide
    rw [MultiHypergraph.degree_def, hinc2, Finset.card_singleton]
  have hdeg3 : H.degree 3 = 1 := by
    have hinc3 : H.incEdges 3 = {1} := by
      ext e
      rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_singleton]
      fin_cases e <;> decide
    rw [MultiHypergraph.degree_def, hinc3, Finset.card_singleton]
  have hverts : (kTwoCore H 2).verts = ({0, 1} : Finset (Fin 4)) := by
    apply Finset.Subset.antisymm _ hcore_le.1
    intro v hv
    fin_cases v
    · simp [Hcore]
    · simp [Hcore]
    · exfalso
      have hk := hspec.1 2 hv
      have hle := hself.degree_le 2
      omega
    · exfalso
      have hk := hspec.1 3 hv
      have hle := hself.degree_le 3
      omega
  have hedges : (kTwoCore H 2).edges = Finset.univ :=
    Finset.eq_univ_of_forall fun e ↦ hcore_le.2.1 (Finset.mem_univ e)
  have hinc : ∀ e : Fin 3, (kTwoCore H 2).inc e = ({0, 1} : Finset (Fin 4)) := by
    intro e
    apply Finset.Subset.antisymm
    · rw [← hverts]
      exact (kTwoCore H 2).inc_subset_verts (hedges ▸ Finset.mem_univ e)
    · exact hcore_le.2.2 (Finset.mem_univ e)
  refine ⟨H, hverts, hedges, hinc, fun hsub ↦ ?_⟩
  have h0 : (kTwoCore H 2).inc 0 = H.inc 0 := hsub.2.2 (hedges ▸ Finset.mem_univ 0)
  rw [hinc 0] at h0
  have hmem : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := h0 ▸ (by decide : (2 : Fin 4) ∈ H.inc 0)
  exact absurd hmem (by decide)

end KTwoCore

/-! ### Section 2.2 & Appendix A: `Trimmer` (Algorithm 2, `main.tex:165, 493-532`) -/

section Trimmer

variable {V E : Type*}

/-- Unweighted hypergraph minimum cut value `λ(H) : ℕ`, built directly on
`MultiHypergraph.optKCutVal H (fun _ ↦ 1) 2`. -/
noncomputable def unweightedMinCut (H : MultiHypergraph V E) : ℕ :=
  H.optKCutVal (fun _ ↦ (1 : ℕ)) 2

/-- Local unweighted `s`-`t` minimum cut value `λ(H, s, t) : ℕ`, built directly on
`MultiHypergraph.IsTerminalCut` and `MultiHypergraph.cutCard`. -/
noncomputable def stMinCut (H : MultiHypergraph V E) (s t : V) : ℕ :=
  sInf ((H.cutCard) '' { A : Finset V | H.IsTerminalCut {s} {t} A })

/-- Every `(s, t)`-terminal cut has cardinality at least `stMinCut H s t`. -/
theorem stMinCut_le_cutCard {H : MultiHypergraph V E} {s t : V} {A : Finset V}
    (hA : H.IsTerminalCut {s} {t} A) : stMinCut H s t ≤ H.cutCard A :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- When `s ∈ H.verts` and `s ≠ t`, there exists an `(s, t)`-terminal cut attaining
`stMinCut H s t`. -/
theorem exists_stMinCut {H : MultiHypergraph V E} {s t : V} (hs : s ∈ H.verts) (hst : s ≠ t) :
    ∃ A : Finset V, H.IsTerminalCut {s} {t} A ∧ H.cutCard A = stMinCut H s t := by
  have hS : ({s} : Finset V) ⊆ H.verts := Finset.singleton_subset_iff.mpr hs
  have hdisj : Disjoint ({s} : Finset V) {t} := Finset.disjoint_singleton.mpr hst
  obtain ⟨A, hA⟩ := H.exists_isMinTerminalCut (fun _ ↦ (1 : ℕ)) hS hdisj
  have hcut_eq : ∀ B, H.cutVal (fun _ ↦ (1 : ℕ)) B = H.cutCard B :=
    fun B ↦ H.cutVal_one_eq_cutCard B
  refine ⟨A, hA.1, ?_⟩
  symm
  exact IsLeast.csInf_eq ⟨⟨A, hA.1, rfl⟩, fun _ ⟨B, hB, hx⟩ ↦ by
    rw [← hx, ← hcut_eq A, ← hcut_eq B]; exact hA.le hB⟩

/-- Every non-trivial cut has cardinality at least `unweightedMinCut H`. -/
theorem unweightedMinCut_le_cutCard {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) : unweightedMinCut H ≤ H.cutCard A := by
  classical
  let P : Fin 2 → Finset V := fun i ↦ if i = 0 then A else H.verts \ A
  have hP : H.IsKPartition P := by
    rw [H.isKPartition_two_iff]
    exact ⟨hA.nonempty, hA.sdiff_verts.nonempty, hA.ssubset_verts, rfl⟩
  have h0 : P 0 = A := rfl
  rw [unweightedMinCut, ← H.cutVal_one_eq_cutCard A, ← h0,
    ← H.partitionCutVal_two_eq_cutVal (fun _ ↦ (1 : ℕ)) hP]
  exact H.optKCutVal_le_partitionCutVal (fun _ ↦ (1 : ℕ)) hP

/-- When `#H.verts ≥ 2`, there exists a non-trivial cut attaining `unweightedMinCut H`. -/
theorem exists_unweightedMinCut {H : MultiHypergraph V E} (hV : 2 ≤ #H.verts) :
    ∃ A : Finset V, IsNonTrivialCut H A ∧ H.cutCard A = unweightedMinCut H := by
  obtain ⟨P, hP⟩ := H.exists_isOptKCutPartition (fun _ ↦ (1 : ℕ)) (by decide : 1 ≤ 2) hV
  have hP' := H.isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hP
  refine ⟨P 0, isNonTrivialCut_of_isKPartition_two hP'.1, ?_⟩
  rw [← H.cutVal_one_eq_cutCard (P 0), ← H.partitionCutVal_two_eq_cutVal (fun _ ↦ (1 : ℕ)) hP'.1,
    hP'.2, unweightedMinCut]

/-- A spanning subhypergraph `Hk` of `H` is a *`k`-trimmed certificate* (`main.tex:165, 522`) if
it preserves all local `s`-`t` connectivities up to `k`:
`∀ s, t ∈ H.verts, s ≠ t → min k (λ(H, s, t)) ≤ λ(Hk, s, t)`. -/
def IsKTrimmedCertificate (H Hk : MultiHypergraph V E) (k : ℕ) : Prop :=
  Hk.verts = H.verts ∧ Hk.IsSubhypergraph H ∧
    ∀ s ∈ H.verts, ∀ t ∈ H.verts, s ≠ t → min k (stMinCut H s t) ≤ stMinCut Hk s t

/-- Every hypergraph `H` is trivially a `k`-trimmed certificate of itself. -/
theorem isKTrimmedCertificate_self (H : MultiHypergraph V E) (k : ℕ) :
    IsKTrimmedCertificate H H k :=
  ⟨rfl, MultiHypergraph.IsSubhypergraph.refl H, fun _ _ _ _ _ ↦ Nat.min_le_right _ _⟩

/-- Non-trivial strict-subhypergraph producer for `IsKTrimmedCertificate`: deleting a hyperedge `e`
that already has `k` distinct parallel hyperedges `F ⊆ H.edges` (`e ∉ F`) with identical incidence
yields a strict `k`-trimmed certificate `H.deleteEdges {e}` of `H`. -/
theorem isKTrimmedCertificate_deleteEdge_of_parallel {H : MultiHypergraph V E} {k : ℕ} {e : E}
    {F : Finset E} (hF : F ⊆ H.edges) (heF : e ∉ F) (hFcard : k ≤ #F)
    (hpar : ∀ f ∈ F, H.inc f = H.inc e) :
    IsKTrimmedCertificate H (H.deleteEdges {e}) k := by
  let Hk := H.deleteEdges {e}
  have hverts : Hk.verts = H.verts := MultiHypergraph.deleteEdges_verts H {e}
  refine ⟨hverts, MultiHypergraph.isSubhypergraph_deleteEdges H {e}, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨A, hAterm, hAval⟩ := exists_stMinCut (H := Hk) (hverts.symm ▸ hs) hst
  rw [← hAval]
  by_cases hecut : e ∈ H.cutEdges A
  · have hFsub : F ⊆ Hk.cutEdges A := by
      intro f hf
      rw [MultiHypergraph.mem_cutEdges_iff] at hecut ⊢
      have hfne : f ≠ e := fun h ↦ heF (h ▸ hf)
      have hfHk : f ∈ Hk.edges :=
        MultiHypergraph.mem_deleteEdges_edges_iff.mpr ⟨hF hf, Finset.notMem_singleton.mpr hfne⟩
      refine ⟨hfHk, ?_, ?_⟩
      · obtain ⟨u, hu, huA⟩ := hecut.2.1
        exact ⟨u, by rw [MultiHypergraph.deleteEdges_inc_of_mem_edges hfHk, hpar f hf]; exact hu,
          huA⟩
      · obtain ⟨v, hv, hvA⟩ := hecut.2.2
        exact ⟨v, by rw [MultiHypergraph.deleteEdges_inc_of_mem_edges hfHk, hpar f hf]; exact hv,
          hvA⟩
    calc min k (stMinCut H s t) ≤ k := Nat.min_le_left _ _
      _ ≤ #F := hFcard
      _ ≤ Hk.cutCard A := by rw [Hk.cutCard_def]; exact Finset.card_le_card hFsub
  · have hcut_eq : H.cutEdges A ⊆ Hk.cutEdges A := by
      intro f hf
      rw [MultiHypergraph.mem_cutEdges_iff] at hf ⊢
      have hfne : f ≠ e := fun h ↦ hecut (h ▸ (MultiHypergraph.mem_cutEdges_iff.mpr hf))
      have hfHk : f ∈ Hk.edges :=
        MultiHypergraph.mem_deleteEdges_edges_iff.mpr ⟨hf.1, Finset.notMem_singleton.mpr hfne⟩
      refine ⟨hfHk, ?_, ?_⟩
      · obtain ⟨u, hu, huA⟩ := hf.2.1
        exact ⟨u, by rw [MultiHypergraph.deleteEdges_inc_of_mem_edges hfHk]; exact hu, huA⟩
      · obtain ⟨v, hv, hvA⟩ := hf.2.2
        exact ⟨v, by rw [MultiHypergraph.deleteEdges_inc_of_mem_edges hfHk]; exact hv, hvA⟩
    have hAtermH : H.IsTerminalCut {s} {t} A := ⟨hverts ▸ hAterm.1, hAterm.2.1, hAterm.2.2⟩
    calc min k (stMinCut H s t) ≤ stMinCut H s t := Nat.min_le_right _ _
      _ ≤ H.cutCard A := stMinCut_le_cutCard hAtermH
      _ ≤ Hk.cutCard A := by rw [H.cutCard_def, Hk.cutCard_def]; exact Finset.card_le_card hcut_eq

/-- Subhypergraph monotonicity of `cutCard`. -/
theorem cutCard_le_of_isSubhypergraph {Hk H : MultiHypergraph V E}
    (hsub : Hk.IsSubhypergraph H) (A : Finset V) : Hk.cutCard A ≤ H.cutCard A := by
  rw [Hk.cutCard_def, H.cutCard_def]
  apply Finset.card_le_card
  intro e he
  rw [MultiHypergraph.mem_cutEdges_iff] at he ⊢
  obtain ⟨heHk, hu, hv⟩ := he
  rw [hsub.2.2 heHk] at hu hv
  exact ⟨hsub.2.1 heHk, hu, hv⟩

/-- **`k`-Trimmed Certificate Sufficiency (`main.tex:165, 531`)**: If `Hk` is a `k`-trimmed
certificate of `H` (`#H.verts ≥ 2`) and `λ(Hk) < k`, then `λ(H) = λ(Hk)`. -/
theorem isKTrimmedCertificate_minCut_eq {H Hk : MultiHypergraph V E} {k : ℕ}
    (hV : 2 ≤ #H.verts) (hcert : IsKTrimmedCertificate H Hk k)
    (hlt : unweightedMinCut Hk < k) :
    unweightedMinCut H = unweightedMinCut Hk := by
  rcases hcert with ⟨hverts, hsub, hlocal⟩
  have hVk : 2 ≤ #Hk.verts := hverts.symm ▸ hV
  have hle_right : unweightedMinCut Hk ≤ unweightedMinCut H := by
    obtain ⟨A, hA, hval⟩ := exists_unweightedMinCut hV
    have hAk : IsNonTrivialCut Hk A :=
      isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨hA.nonempty, hverts.symm ▸ hA.ssubset_verts⟩
    calc unweightedMinCut Hk ≤ Hk.cutCard A := unweightedMinCut_le_cutCard hAk
      _ ≤ H.cutCard A := cutCard_le_of_isSubhypergraph hsub A
      _ = unweightedMinCut H := hval
  have hle_left : unweightedMinCut H ≤ unweightedMinCut Hk := by
    obtain ⟨Ak, hAk, hvalk⟩ := exists_unweightedMinCut hVk
    obtain ⟨hAk_sub, ⟨s, hsAk⟩, t, htVk, htAk⟩ := isNonTrivialCut_iff.mp hAk
    have hsV : s ∈ H.verts := hverts ▸ hAk_sub hsAk
    have htV : t ∈ H.verts := hverts ▸ htVk
    have hst : s ≠ t := fun h ↦ htAk (h ▸ hsAk)
    have hterm_k : Hk.IsTerminalCut {s} {t} Ak :=
      ⟨hAk_sub, Finset.singleton_subset_iff.mpr hsAk,
        Finset.disjoint_singleton_right.mpr htAk⟩
    have hst_le_k : stMinCut Hk s t ≤ unweightedMinCut Hk :=
      hvalk ▸ stMinCut_le_cutCard hterm_k
    have hloc := hlocal s hsV t htV hst
    have hst_H_le : stMinCut H s t ≤ unweightedMinCut Hk := by
      have hmin_lt : min k (stMinCut H s t) < k := lt_of_le_of_lt (le_trans hloc hst_le_k) hlt
      have hst_lt : stMinCut H s t < k := by
        by_contra hge; rw [min_eq_left (by omega)] at hmin_lt; omega
      rw [min_eq_right (le_of_lt hst_lt)] at hloc
      exact le_trans hloc hst_le_k
    obtain ⟨A, hAterm, hAval⟩ := exists_stMinCut hsV hst
    have hAnon : IsNonTrivialCut H A :=
      isNonTrivialCut_iff.mpr ⟨hAterm.1, ⟨s, hAterm.2.1 (Finset.mem_singleton_self s)⟩,
        t, htV, Finset.disjoint_singleton_right.mp hAterm.2.2⟩
    calc unweightedMinCut H ≤ H.cutCard A := unweightedMinCut_le_cutCard hAnon
      _ = stMinCut H s t := hAval
      _ ≤ unweightedMinCut Hk := hst_H_le
  exact le_antisymm hle_left hle_right

/-- **Termination and Exactness of `Trimmer`'s Doubling Schedule (`alg:trimmer`,
`main.tex:165, 509-519, 531`)**: Starting from `k = 2` and doubling `k ← 2k`, there exists a
step `t` with `k = 2 ^ (t + 1)` where `λ(H_k) < k` and hence `λ(H_k) = λ(H)`. -/
theorem trimmer_doubling_terminates {H : MultiHypergraph V E} (hV : 2 ≤ #H.verts)
    (cert : ℕ → MultiHypergraph V E) (hcert : ∀ k, IsKTrimmedCertificate H (cert k) k) :
    ∃ t : ℕ, unweightedMinCut (cert (2 ^ (t + 1))) < 2 ^ (t + 1) ∧
      unweightedMinCut (cert (2 ^ (t + 1))) = unweightedMinCut H := by
  let t := unweightedMinCut H
  have hlt_pow : unweightedMinCut H < 2 ^ (t + 1) := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ t)
    omega
  have hle_cert : unweightedMinCut (cert (2 ^ (t + 1))) ≤ unweightedMinCut H := by
    obtain ⟨A, hA, hval⟩ := exists_unweightedMinCut hV
    have hverts := (hcert (2 ^ (t + 1))).1
    have hAk : IsNonTrivialCut (cert (2 ^ (t + 1))) A :=
      isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨hA.nonempty, hverts.symm ▸ hA.ssubset_verts⟩
    calc unweightedMinCut (cert (2 ^ (t + 1))) ≤ (cert (2 ^ (t + 1))).cutCard A :=
          unweightedMinCut_le_cutCard hAk
      _ ≤ H.cutCard A := cutCard_le_of_isSubhypergraph (hcert (2 ^ (t + 1))).2.1 A
      _ = unweightedMinCut H := hval
  have hlt_cert : unweightedMinCut (cert (2 ^ (t + 1))) < 2 ^ (t + 1) :=
    lt_of_le_of_lt hle_cert hlt_pow
  exact ⟨t, hlt_cert, (isKTrimmedCertificate_minCut_eq hV (hcert (2 ^ (t + 1))) hlt_cert).symm⟩

/-- **Certificate Size Bound (`main.tex:165, 503-507, 522, 529`)**: Retaining at most `k` backward
edges for each non-head vertex (with the first vertex `v₀` having `0` backward edges) yields a
subhypergraph with at most `k * (#H.verts - 1) ≤ k * #H.verts` hyperedges. -/
theorem card_backwardEdges_union_le [DecidableEq E] {H : MultiHypergraph V E} {k : ℕ}
    {v₀ : V} (hv₀ : v₀ ∈ H.verts) (keep : V → Finset E)
    (hkeep_v₀ : keep v₀ = ∅) (hkeep_le : ∀ v ∈ H.verts, #(keep v) ≤ k) :
    #(H.verts.biUnion keep) ≤ k * (#H.verts - 1) ∧ #(H.verts.biUnion keep) ≤ k * #H.verts := by
  classical
  have hbi : H.verts.biUnion keep = (H.verts.erase v₀).biUnion keep := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨v, hv, he⟩
      have hvne : v ≠ v₀ := fun h ↦ by rw [h, hkeep_v₀] at he; exact Finset.notMem_empty e he
      exact ⟨v, ⟨hvne, hv⟩, he⟩
    · rintro ⟨v, ⟨_, hv⟩, he⟩
      exact ⟨v, hv, he⟩
  have hbound : #(H.verts.biUnion keep) ≤ k * (#H.verts - 1) := by
    rw [hbi]
    calc #((H.verts.erase v₀).biUnion keep)
        ≤ ∑ v ∈ H.verts.erase v₀, #(keep v) := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ H.verts.erase v₀, k :=
          Finset.sum_le_sum fun v hv ↦ hkeep_le v (Finset.mem_of_mem_erase hv)
      _ = #(H.verts.erase v₀) * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = k * (#H.verts - 1) := by rw [Finset.card_erase_of_mem hv₀, mul_comm]
  exact ⟨hbound, le_trans hbound (Nat.mul_le_mul_left k (Nat.sub_le _ _))⟩

end Trimmer

end Papers.arxiv_2504_19842
