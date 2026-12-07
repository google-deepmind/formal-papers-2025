module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuga Kanaya, Kenjiro Takazawa, "On the
   Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular
   Matchings", arXiv:2508.00349 (v1), https://arxiv.org/abs/2508.00349. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00349.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Popular Matching Characterizations for House Allocation

Formalizes Section 3 and the popularity characterizations of Section 2.2 of Yuga Kanaya and
Kenjiro Takazawa, *On the Equivalence of the Graph-Structural and Optimization-Based
Characterizations of Popular Matchings* (`arXiv:2508.00349v2`), under standard Lean axioms:

1. **Subsection 3.1 (`lem_prime_ha`, `lem_dual_ha`, `graphChar_imp_optChar`, `cor_wcover_ha`,
   `cor_ha`)**: Direct LP-duality proof that the graph-structural characterization implies the
   optimization-based characterization without appealing to popularity, yielding an explicit
   `{0, 1}` minimum `w_M`-vertex cover `y^*` built from `A_s` and `H_f`.
2. **Subsection 3.2 (`lem_int_ha`, `lem_y01_ha`, `lem_a0_ha`, `lem_a1_ha`,
   `lem_firstHouseSet_matched_ha`, `optChar_imp_graphChar`, `graphChar_iff_optChar`)**: Direct
   LP-integrality and complementary-slackness proof of the converse implication without appealing
   to popularity.
3. **Section 2.2 (`thm_opt_ha`, `thm_graph_ha`) & Intended-Domain Witnesses**: Equivalence of
   `IsPopular` with `OptChar` and `GraphChar`, together with concrete `Fin 2`/`Fin 4` non-vacuity
   and hypothesis-sharpness witnesses.

## Main declarations

- `Papers.arxiv_2508_00349.HouseAllocation.lem_prime_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.dualStarA`
- `Papers.arxiv_2508_00349.HouseAllocation.dualStarH`
- `Papers.arxiv_2508_00349.HouseAllocation.lem_dual_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.graphChar_imp_optChar`
- `Papers.arxiv_2508_00349.HouseAllocation.cor_wcover_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.cor_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.lem_int_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.lem_y01_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.lem_a0_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.lem_a1_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.lem_firstHouseSet_matched_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.optChar_imp_graphChar`
- `Papers.arxiv_2508_00349.HouseAllocation.graphChar_iff_optChar`
- `Papers.arxiv_2508_00349.HouseAllocation.thm_opt_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.thm_graph_ha`
- `Papers.arxiv_2508_00349.HouseAllocation.witnessHA`

## Source correspondence

- `\label{THMgraphHA}` (`main.tex:495–505`):
  `Papers.arxiv_2508_00349.HouseAllocation.thm_graph_ha`
- `\label{THMopt}` (`main.tex:526–531`):
  `Papers.arxiv_2508_00349.HouseAllocation.thm_opt_ha`
- Section 3 (`main.tex:738–740`):
  `Papers.arxiv_2508_00349.HouseAllocation.graphChar_iff_optChar`
- `\label{LEMprimeHA}` (`main.tex:782–787`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_prime_ha`
- `\eqref{EQyHA}` (`main.tex:795–814`):
  `Papers.arxiv_2508_00349.HouseAllocation.dualStarA`,
  `Papers.arxiv_2508_00349.HouseAllocation.dualStarH`
- `\label{LEMdualHA}` (`main.tex:816–820`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_dual_ha`
- `\label{CORwcoverHA}` (`main.tex:886–892`):
  `Papers.arxiv_2508_00349.HouseAllocation.cor_wcover_ha`
- `\label{CORHA}` (`main.tex:907–910`):
  `Papers.arxiv_2508_00349.HouseAllocation.cor_ha`
- `\label{LEMint}` (`main.tex:933–936`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_int_ha`
- `\label{LEMy01}` (`main.tex:961–965`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_y01_ha`
- `\label{LEMA0HA}` (`main.tex:1048–1052`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_a0_ha`
- `\label{LEMA1HA}` (`main.tex:1062–1066`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_a1_ha`
- Unlabelled lemma (`main.tex:1102–1104`):
  `Papers.arxiv_2508_00349.HouseAllocation.lem_firstHouseSet_matched_ha`

## Formalization Notes

None.
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349

namespace HouseAllocation

/-! ### 1. Subsection 3.1: Deriving the Optimization-Based Characterization for HA -/

section DualStar
variable {A H : Type*} [Finite H] (I : HouseAllocation A H)

/-- Set `A_f = {a ∈ A | M(a) = f(a)}` of applicants matched to their first-choice house in `M`. -/
def firstApplicants (M : I.G.Subgraph) : Set A :=
  {a : A | M.Adj (.inl a) (.inr (I.firstHouse a))}

@[simp, grind =] lemma mem_firstApplicants_iff {M : I.G.Subgraph} {a : A} :
    a ∈ I.firstApplicants M ↔ M.Adj (.inl a) (.inr (I.firstHouse a)) := by
  rw [firstApplicants]
  rfl

/-- Set `A_s = {a ∈ A | M(a) = s(a)}` of applicants matched to their second-choice house in `M`. -/
def secondApplicants (M : I.G.Subgraph) : Set A :=
  {a : A | M.Adj (.inl a) (.inr (I.secondHouse a))}

@[simp, grind =] lemma mem_secondApplicants_iff {M : I.G.Subgraph} {a : A} :
    a ∈ I.secondApplicants M ↔ M.Adj (.inl a) (.inr (I.secondHouse a)) := by
  rw [secondApplicants]
  rfl

/-- Under `GraphChar M`, `A` partitions into `A_f` and `A_s`. -/
lemma mem_secondApplicants_iff_notMem_firstApplicants {M : I.G.Subgraph} (hG : I.GraphChar M)
    {a : A} : a ∈ I.secondApplicants M ↔ a ∉ I.firstApplicants M := by
  rw [mem_secondApplicants_iff, mem_firstApplicants_iff]
  refine ⟨fun hs hf ↦ I.secondHouse_ne_firstHouse a a
    (Sum.inr.inj (hG.isLeftPerfectMatching.isMatching.eq_of_adj_left hf hs)).symm, fun hnf ↦ ?_⟩
  exact ((I.graphChar_iff.mp hG).2.2 a).resolve_left hnf

/-- Applicant component `y^*(a)` of the explicit `{0, 1}` dual vector (`0` on `A_f`, `1`
outside `A_f`). -/
noncomputable def dualStarA (M : I.G.Subgraph) (a : A) : ℝ := by
  classical
  exact if a ∈ I.firstApplicants M then 0 else 1

/-- House component `y^*(h)` of the explicit `{0, 1}` dual vector (`1` on `H_f`, `0` on
`H \ H_f`). -/
noncomputable def dualStarH (h : H) : ℝ := by
  classical
  exact if h ∈ I.firstHouseSet then 1 else 0

@[simp] lemma dualStarA_of_mem_firstApplicants {M : I.G.Subgraph} {a : A}
    (ha : a ∈ I.firstApplicants M) : I.dualStarA M a = 0 := by
  classical
  rw [dualStarA]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ha h

@[simp] lemma dualStarA_of_notMem_firstApplicants {M : I.G.Subgraph} {a : A}
    (ha : a ∉ I.firstApplicants M) : I.dualStarA M a = 1 := by
  classical
  rw [dualStarA]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ha

lemma dualStarA_of_mem_secondApplicants {M : I.G.Subgraph} (hG : I.GraphChar M) {a : A}
    (ha : a ∈ I.secondApplicants M) : I.dualStarA M a = 1 :=
  I.dualStarA_of_notMem_firstApplicants
    ((I.mem_secondApplicants_iff_notMem_firstApplicants hG).mp ha)

@[simp] lemma dualStarH_of_mem_firstHouseSet {h : H} (hh : h ∈ I.firstHouseSet) :
    I.dualStarH h = 1 := by
  classical
  rw [dualStarH]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hh h

@[simp] lemma dualStarH_of_notMem_firstHouseSet {h : H} (hh : h ∉ I.firstHouseSet) :
    I.dualStarH h = 0 := by
  classical
  rw [dualStarH]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hh

lemma dualStarA_nonneg (M : I.G.Subgraph) (a : A) : 0 ≤ I.dualStarA M a := by
  rw [dualStarA]
  split_ifs <;> norm_num

lemma dualStarH_nonneg (h : H) : 0 ≤ I.dualStarH h := by
  rw [dualStarH]
  split_ifs <;> norm_num

/-- The explicit potential pair `(dualStarA M, dualStarH)` takes values in `{0, 1}`. -/
lemma isZeroOnePotentials_dualStar (M : I.G.Subgraph) :
    IsZeroOnePotentials (I.dualStarA M) I.dualStarH := by
  refine isZeroOnePotentials_iff.mpr ⟨fun a ↦ ?_, fun h ↦ ?_⟩
  · rw [dualStarA]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rw [dualStarH]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

end DualStar

section Subsection31
variable {A H : Type*} [Fintype A] [Fintype H] (I : HouseAllocation A H)

/-- If `M` is an `A`-perfect matching, then its characteristic vector `χ_M` is feasible for the
left-perfect matching LP with objective value `|A|`. -/
theorem lem_prime_ha {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) :
    IsLeftPerfectMatchingLPFeasible I.G (matchingIndicator I.G M) ∧
      matchingWeight (I.weight hM) (matchingIndicator I.G M) = (Fintype.card A : ℝ) := by
  refine ⟨isLeftPerfectMatchingLPFeasible_matchingIndicator I.isBipartite hM, ?_⟩
  rw [← matchingEdgeWeight_def, matchingEdgeWeight_eq_const_mul_ncard I.isBipartite M (c := 1),
    ncard_edgeSet_of_isLeftPerfectMatching I.isBipartite hM, one_mul]
  intro e hm
  exact (I.weight_eq_one_iff hM e).mpr ((I.matchedHouse_eq_iff hM).mpr hm).symm

/-- Under the graph-structural characterization `GraphChar M`, `M` maps `A_f` bijectively onto
`H_f`, so `|H_f| = |A_f|`. -/
private lemma card_firstHouseSet_eq_card_firstApplicants {M : I.G.Subgraph} (hG : I.GraphChar M)
    [DecidablePred (· ∈ I.firstApplicants M)] [DecidablePred (· ∈ I.firstHouseSet)] :
    (Finset.univ.filter (· ∈ I.firstHouseSet)).card =
      (Finset.univ.filter (· ∈ I.firstApplicants M)).card := by
  let hM := hG.isLeftPerfectMatching
  let Af := Finset.univ.filter (· ∈ I.firstApplicants M)
  let Hf := Finset.univ.filter (· ∈ I.firstHouseSet)
  let φ : Af → Hf := fun a ↦ ⟨I.firstHouse a.1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.mem_firstHouseSet_iff.mpr ⟨a.1, rfl⟩⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hφ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
    · have hfeq : I.firstHouse a₁ = I.firstHouse a₂ := congrArg Subtype.val hφ
      have hm₁ : M.Adj (.inl a₁) (.inr (I.firstHouse a₁)) :=
        I.mem_firstApplicants_iff.mp (Finset.mem_filter.mp ha₁).2
      have hm₂ : M.Adj (.inl a₂) (.inr (I.firstHouse a₁)) :=
        hfeq ▸ I.mem_firstApplicants_iff.mp (Finset.mem_filter.mp ha₂).2
      exact Subtype.ext (Sum.inl.inj (hM.isMatching.eq_of_adj_left hm₁.symm hm₂.symm))
    · have hh_mem : h ∈ I.firstHouseSet := (Finset.mem_filter.mp hh).2
      have hverts : Sum.inr h ∈ M.verts := (I.graphChar_iff.mp hG).2.1 h hh_mem
      obtain ⟨w, hw, _⟩ := hM.isMatching hverts
      rcases I.isBipartite.mem_of_adj (M.adj_sub hw.symm) with ⟨⟨a, rfl⟩, _⟩ | ⟨_, ⟨a, ha⟩⟩
      · have haf : a ∈ I.firstApplicants M := by
          by_contra hnf
          have has : M.Adj (.inl a) (.inr (I.secondHouse a)) := I.mem_secondApplicants_iff.mp
            ((I.mem_secondApplicants_iff_notMem_firstApplicants hG).mpr hnf)
          have hseq : h = I.secondHouse a :=
            Sum.inr.inj (hM.isMatching.eq_of_adj_left hw.symm has)
          exact I.secondHouse_notMem_firstHouseSet a (hseq ▸ hh_mem)
        have hm_f : M.Adj (.inl a) (.inr (I.firstHouse a)) := I.mem_firstApplicants_iff.mp haf
        have hfeq : I.firstHouse a = h := Sum.inr.inj (hM.isMatching.eq_of_adj_left hm_f hw.symm)
        exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haf⟩⟩, Subtype.ext hfeq⟩
      · cases ha
  simpa [Af, Hf] using (Fintype.card_of_bijective hbij).symm

/-- If `M` satisfies `GraphChar M`, then `(dualStarA M, dualStarH)` is feasible for the dual
left-perfect matching LP with objective value `|A|`. -/
theorem lem_dual_ha {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsLeftPerfectMatchingLPDualFeasible I.G (I.weight hG.isLeftPerfectMatching)
      (I.dualStarA M) I.dualStarH ∧
      dualCoverObj (I.dualStarA M) I.dualStarH = (Fintype.card A : ℝ) := by
  classical
  let hM := hG.isLeftPerfectMatching
  refine ⟨isLeftPerfectMatchingLPDualFeasible_iff.mpr ⟨I.dualStarH_nonneg, fun e ↦ ?_⟩, ?_⟩
  · let a := e.1.1
    let h := e.1.2
    have hadj : I.G.Adj (.inl a) (.inr h) := e.2
    by_cases haf : a ∈ I.firstApplicants M
    · have hma : I.matchedHouse hM a = I.firstHouse a :=
        (I.matchedHouse_eq_iff hM).mpr (I.mem_firstApplicants_iff.mp haf)
      rw [I.dualStarA_of_mem_firstApplicants haf, zero_add]
      by_cases hhm : h = I.matchedHouse hM a
      · have hw1 : I.weight hM e = 1 := (I.weight_eq_one_iff hM e).mpr hhm
        have hhf : h ∈ I.firstHouseSet := I.mem_firstHouseSet_iff.mpr ⟨a, (hhm.trans hma).symm⟩
        rw [hw1, I.dualStarH_of_mem_firstHouseSet hhf]
      · have hne : h ≠ I.firstHouse a := fun heq ↦ hhm (heq.trans hma.symm)
        have hp : I.prefers a (I.matchedHouse hM a) h :=
          hma.symm ▸ I.prefers_firstHouse_of_ne a hadj hne
        have hw0 : I.weight hM e = 0 := (I.weight_eq_zero_iff hM e).mpr hp
        rw [hw0]
        exact I.dualStarH_nonneg h
    · have has : a ∈ I.secondApplicants M :=
        (I.mem_secondApplicants_iff_notMem_firstApplicants hG).mpr haf
      have hma : I.matchedHouse hM a = I.secondHouse a :=
        (I.matchedHouse_eq_iff hM).mpr (I.mem_secondApplicants_iff.mp has)
      rw [I.dualStarA_of_notMem_firstApplicants haf]
      by_cases hhs : h = I.secondHouse a
      · have hw1 : I.weight hM e = 1 := (I.weight_eq_one_iff hM e).mpr (hhs.trans hma.symm)
        have hnf : h ∉ I.firstHouseSet := hhs ▸ I.secondHouse_notMem_firstHouseSet a
        rw [hw1, I.dualStarH_of_notMem_firstHouseSet hnf, add_zero]
      · by_cases hhf : h ∈ I.firstHouseSet
        · rw [I.dualStarH_of_mem_firstHouseSet hhf]
          rcases I.weight_cases hM e with hw | hw | hw <;> linarith
        · have hp : I.prefers a (I.matchedHouse hM a) h :=
            hma.symm ▸ I.prefers_secondHouse_of_ne a hadj hhf hhs
          have hw0 : I.weight hM e = 0 := (I.weight_eq_zero_iff hM e).mpr hp
          rw [hw0, I.dualStarH_of_notMem_firstHouseSet hhf]
          norm_num
  · rw [dualCoverObj_def]
    have hsumA : ∑ a : A, I.dualStarA M a =
        ((Finset.univ.filter (· ∉ I.firstApplicants M)).card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I.firstApplicants M)]
      have h0 : ∑ a ∈ Finset.univ.filter (· ∈ I.firstApplicants M), I.dualStarA M a = 0 :=
        Finset.sum_eq_zero fun a ha ↦
          I.dualStarA_of_mem_firstApplicants (Finset.mem_filter.mp ha).2
      have h1 : ∑ a ∈ Finset.univ.filter (· ∉ I.firstApplicants M), I.dualStarA M a =
          ((Finset.univ.filter (· ∉ I.firstApplicants M)).card : ℝ) := by
        rw [Finset.sum_congr rfl fun a ha ↦
          I.dualStarA_of_notMem_firstApplicants (Finset.mem_filter.mp ha).2]
        simp
      rw [h0, h1, zero_add]
    have hsumH : ∑ h : H, I.dualStarH h =
        ((Finset.univ.filter (· ∈ I.firstHouseSet)).card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I.firstHouseSet)]
      have h1 : ∑ h ∈ Finset.univ.filter (· ∈ I.firstHouseSet), I.dualStarH h =
          ((Finset.univ.filter (· ∈ I.firstHouseSet)).card : ℝ) := by
        rw [Finset.sum_congr rfl fun h hh ↦
          I.dualStarH_of_mem_firstHouseSet (Finset.mem_filter.mp hh).2]
        simp
      have h0 : ∑ h ∈ Finset.univ.filter (· ∉ I.firstHouseSet), I.dualStarH h = 0 :=
        Finset.sum_eq_zero fun h hh ↦
          I.dualStarH_of_notMem_firstHouseSet (Finset.mem_filter.mp hh).2
      rw [h1, h0, add_zero]
    have hpartR : ((Finset.univ.filter (· ∈ I.firstApplicants M)).card : ℝ) +
        ((Finset.univ.filter (· ∉ I.firstApplicants M)).card : ℝ) = (Fintype.card A : ℝ) := by
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I.firstApplicants M)
        (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      exact h1
    rw [hsumA, hsumH, I.card_firstHouseSet_eq_card_firstApplicants hG]
    linarith

/-- Direct LP-duality derivation: if `M` satisfies the graph-structural characterization, then `M`
satisfies the optimization-based characterization (proved without using `IsPopular` or
`voteDiff`). -/
theorem graphChar_imp_optChar {M : I.G.Subgraph} (hG : I.GraphChar M) : I.OptChar M := by
  let hM := hG.isLeftPerfectMatching
  obtain ⟨hx_feas, hx_obj⟩ := I.lem_prime_ha hM
  obtain ⟨hy_feas, hy_obj⟩ := I.lem_dual_ha hG
  have hP := isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness
    hx_feas hy_feas (hx_obj.trans hy_obj.symm)
  exact I.optChar_iff.mpr ⟨hM, (isMaxWeightAPerfectMatching_iff_primalOptimal I.isBipartite).mpr
    ⟨hM, hP⟩⟩

/-- If `M` satisfies `GraphChar M`, then `(dualStarA M, dualStarH)` is a `{0, 1}` minimum
`w_M`-vertex cover in `(G, w_M)`. -/
theorem cor_wcover_ha {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsMinWVertexCover I.G (I.weight hG.isLeftPerfectMatching) (I.dualStarA M) I.dualStarH ∧
      IsZeroOnePotentials (I.dualStarA M) I.dualStarH := by
  let hM := hG.isLeftPerfectMatching
  obtain ⟨_, hx_obj⟩ := I.lem_prime_ha hM
  obtain ⟨hy_feas, hy_obj⟩ := I.lem_dual_ha hG
  have hx_bip := isBipartiteMatchingLPFeasible_matchingIndicator hM.isMatching
  have hy_bip := isBipartiteMatchingLPDualFeasible_iff.mpr
    ⟨I.dualStarA_nonneg M, hy_feas.nonneg_right, hy_feas.le_add⟩
  exact ⟨isMinWVertexCover_iff.mpr (isBipartiteMatchingLPDualOptimal_of_complementary_slackness
    hx_bip hy_bip (hx_obj.trans hy_obj.symm)), I.isZeroOnePotentials_dualStar M⟩

/-- If `M` satisfies `GraphChar M`, then the dual left-perfect matching LP for `(G, w_M)` admits a
`{0, 1}` optimal solution. -/
theorem cor_ha {M : I.G.Subgraph} (hG : I.GraphChar M) :
    ∃ (yA : A → ℝ) (yH : H → ℝ),
      IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hG.isLeftPerfectMatching) yA yH ∧
        IsZeroOnePotentials yA yH := by
  obtain ⟨hx_feas, hx_obj⟩ := I.lem_prime_ha hG.isLeftPerfectMatching
  obtain ⟨hy_feas, hy_obj⟩ := I.lem_dual_ha hG
  exact ⟨I.dualStarA M, I.dualStarH,
    isLeftPerfectMatchingLPDualOptimal_of_complementary_slackness hx_feas hy_feas
      (hx_obj.trans hy_obj.symm),
    I.isZeroOnePotentials_dualStar M⟩

end Subsection31

/-! ### 2. Subsection 3.2: Deriving the Graph-Structural Characterization for HA -/

section Subsection32
variable {A H : Type*} [Fintype A] [Fintype H] (I : HouseAllocation A H)

/-- For any `A`-perfect matching `M`, the primal left-perfect matching LP for `(G, w_M)` has a
`{0, 1}` optimal solution and its dual LP has an integral optimal solution. -/
theorem lem_int_ha {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) :
    (∃ x : BipartiteEdge I.G → ℝ,
      IsLeftPerfectMatchingLPPrimalOptimal I.G (I.weight hM) x ∧ ∀ e, x e = 0 ∨ x e = 1) ∧
    (∃ (yA : A → ℝ) (yH : H → ℝ),
      IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH ∧
        IsIntegralPotentials yA yH) := by
  have hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible I.G x :=
    ⟨matchingIndicator I.G M, isLeftPerfectMatchingLPFeasible_matchingIndicator I.isBipartite hM⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨M₀, _, hP⟩ := exists_isLeftPerfectMatchingLPPrimalOptimal_indicator
      I.G (I.weight hM) hfeas
    exact ⟨matchingIndicator I.G M₀, hP, matchingIndicator_zero_or_one I.G M₀⟩
  · obtain ⟨yAZ, yHZ, hD⟩ := exists_int_isLeftPerfectMatchingLPDualOptimal
      I.G (I.weightZ hM) hfeas
    have hw_eq : (fun e ↦ (I.weightZ hM e : ℝ)) = I.weight hM :=
      funext fun e ↦ (I.weight_eq_coe_weightZ hM e).symm
    rw [hw_eq] at hD
    exact ⟨fun a ↦ (yAZ a : ℝ), fun h ↦ (yHZ h : ℝ), hD,
      isIntegralPotentials_iff.mpr ⟨fun a ↦ ⟨yAZ a, rfl⟩, fun h ↦ ⟨yHZ h, rfl⟩⟩⟩

/-- Complementary slackness conditions between a maximum-weight `A`-perfect matching `M` and any
optimal dual solution `(yA, yH)` for `(G, w_M)`. -/
private lemma complementary_slackness_ha {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M) {yA : A → ℝ} {yH : H → ℝ}
    (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH) :
    (∀ {a : A} {h : H}, M.Adj (.inl a) (.inr h) → yA a + yH h = 1) ∧
      (∀ {h : H}, Sum.inr h ∉ M.verts → yH h = 0) ∧
      (∀ {h : H}, 0 < yH h → ∃ a' : A, M.Adj (.inl a') (.inr h)) := by
  have hP := ((isMaxWeightAPerfectMatching_iff_primalOptimal I.isBipartite).mp hOpt).2
  obtain ⟨yA₀, yH₀, hy₀, heq₀⟩ := exists_isLeftPerfectMatchingLPDualOptimal_of_primalOptimal hP
  have hobj_eq : dualCoverObj yA yH = dualCoverObj yA₀ yH₀ :=
    le_antisymm (hy.le_obj hy₀.feasible) (hy₀.le_obj hy.feasible)
  have hcs := (leftPerfectMatchingLP_complementary_slackness_iff hP.feasible hy.feasible).mp
    (heq₀.trans hobj_eq.symm)
  have hcs1 : ∀ {a : A} {h : H}, M.Adj (.inl a) (.inr h) → yA a + yH h = 1 := by
    intro a h hm
    let e : BipartiteEdge I.G := ⟨(a, h), M.adj_sub hm⟩
    have hx1 : matchingIndicator I.G M e = 1 := matchingIndicator_eq_one_iff.mpr hm
    have hw1 : I.weight hM e = 1 :=
      (I.weight_eq_one_iff hM e).mpr ((I.matchedHouse_eq_iff hM).mpr hm).symm
    have hmul := hcs.1 e
    rw [hx1, hw1, mul_one] at hmul
    linarith
  have hcs_unm : ∀ {h : H}, Sum.inr h ∉ M.verts → yH h = 0 := by
    intro h hunm
    have hr0 := (rightIncidentSum_matchingIndicator I.isBipartite hM.isMatching h).2 hunm
    have hmul := hcs.2 h
    rw [hr0, sub_zero, one_mul] at hmul
    exact hmul
  refine ⟨hcs1, hcs_unm, fun {h} hpos ↦ ?_⟩
  have hmem : Sum.inr h ∈ M.verts := by
    by_contra hunm
    linarith [hcs_unm hunm]
  obtain ⟨w, hw, _⟩ := hM.isMatching hmem
  rcases I.isBipartite.mem_of_adj (M.adj_sub hw.symm) with ⟨⟨a', rfl⟩, _⟩ | ⟨_, ⟨a', ha'⟩⟩
  · exact ⟨a', hw.symm⟩
  · cases ha'

private lemma zero_or_one_of_int_bounds {r : ℝ} (hint : ∃ k : ℤ, r = (k : ℝ)) (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : r = 0 ∨ r = 1 := by
  obtain ⟨k, rfl⟩ := hint
  have hk0 : 0 ≤ k := by exact_mod_cast h0
  have hk1 : k ≤ 1 := by exact_mod_cast h1
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> simp

/-- Every integral optimal solution `(yA, yH)` of the dual LP for a maximum-weight `A`-perfect
matching `M` in `(G, w_M)` takes values in `{0, 1}`. -/
theorem lem_y01_ha {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M) {yA : A → ℝ} {yH : H → ℝ}
    (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) :
    IsZeroOnePotentials yA yH := by
  obtain ⟨hcs1, hcs_unm, hcs_pos⟩ := I.complementary_slackness_ha hM hOpt hy
  obtain ⟨hintA, _⟩ := isIntegralPotentials_iff.mp hint
  have hyA_le_one : ∀ a : A, yA a ≤ 1 := fun a ↦ by
    have heq := hcs1 (I.m_adj_matchedHouse hM a)
    have hnn := hy.feasible.nonneg_right (I.matchedHouse hM a)
    linarith
  have h_nonlast : ∀ a : A, I.matchedHouse hM a ≠ I.lastResort a → yA a = 0 ∨ yA a = 1 := by
    intro a hne
    have hunm_la : Sum.inr (I.lastResort a) ∉ M.verts := by
      intro hmem
      obtain ⟨w, hw, _⟩ := hM.isMatching hmem
      rcases I.isBipartite.mem_of_adj (M.adj_sub hw.symm) with ⟨⟨a', rfl⟩, _⟩ | ⟨_, ⟨_, hc⟩⟩
      · have ha' : a' = a := (I.adj_lastResort_iff a' a).mp (M.adj_sub hw.symm)
        subst ha'
        exact hne ((I.matchedHouse_eq_iff hM).mpr hw.symm)
      · cases hc
    have hyla : yH (I.lastResort a) = 0 := hcs_unm hunm_la
    let ela : BipartiteEdge I.G := ⟨(a, I.lastResort a), I.adj_lastResort a⟩
    have hp : I.prefers a (I.matchedHouse hM a) (I.lastResort a) :=
      I.prefers_lastResort a (I.g_adj_matchedHouse hM a) hne
    have hw0 : I.weight hM ela = 0 := (I.weight_eq_zero_iff hM ela).mpr hp
    have hge := hy.feasible.le_add ela
    have hyA_nn : 0 ≤ yA a := by
      change I.weight hM ela ≤ yA a + yH (I.lastResort a) at hge
      linarith
    exact zero_or_one_of_int_bounds (hintA a) hyA_nn (hyA_le_one a)
  have hyA_01 : ∀ a : A, yA a = 0 ∨ yA a = 1 := by
    intro a
    by_cases hne : I.matchedHouse hM a ≠ I.lastResort a
    · exact h_nonlast a hne
    · push Not at hne
      obtain ⟨h', hne', hadj'⟩ := I.exists_nonLastResort_adj a
      let e' : BipartiteEdge I.G := ⟨(a, h'), hadj'⟩
      have hp' : I.prefers a h' (I.matchedHouse hM a) :=
        hne.symm ▸ I.prefers_lastResort a hadj' hne'
      have hw2 : I.weight hM e' = 2 := (I.weight_eq_two_iff hM e').mpr hp'
      have hge := hy.feasible.le_add e'
      change I.weight hM e' ≤ yA a + yH h' at hge
      have hyh'_ge1 : 1 ≤ yH h' := by linarith [hyA_le_one a]
      obtain ⟨a', hm'⟩ := hcs_pos (by linarith : 0 < yH h')
      have hma' : I.matchedHouse hM a' = h' := (I.matchedHouse_eq_iff hM).mpr hm'
      have hne_a' : I.matchedHouse hM a' ≠ I.lastResort a' := by
        rw [hma']
        intro hl'
        have haa' : a = a' := (I.adj_lastResort_iff a a').mp (hl' ▸ hadj')
        exact hne' (haa' ▸ hl')
      have h01_a' := h_nonlast a' hne_a'
      have heq_a' := hcs1 hm'
      have hyh'_le1 : yH h' ≤ 1 := by rcases h01_a' with h0 | h1 <;> linarith
      have hyh'_eq1 : yH h' = 1 := le_antisymm hyh'_le1 hyh'_ge1
      exact Or.inr (by linarith [hyA_le_one a])
  refine isZeroOnePotentials_iff.mpr ⟨hyA_01, fun h ↦ ?_⟩
  by_cases hmem : Sum.inr h ∈ M.verts
  · obtain ⟨w, hw, _⟩ := hM.isMatching hmem
    rcases I.isBipartite.mem_of_adj (M.adj_sub hw.symm) with ⟨⟨a, rfl⟩, _⟩ | ⟨_, ⟨_, hc⟩⟩
    · have heq := hcs1 hw.symm
      rcases hyA_01 a with h0 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · cases hc
  · exact Or.inl (hcs_unm hmem)

/-- For each applicant `a` with `y^*(a) = 0`, `M(a) = f(a)`. -/
theorem lem_a0_ha {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M) {yA : A → ℝ} {yH : H → ℝ}
    (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) {a : A} (hya : yA a = 0) :
    I.matchedHouse hM a = I.firstHouse a := by
  have h01 := isZeroOnePotentials_iff.mp (I.lem_y01_ha hM hOpt hy hint)
  refine (I.firstHouse_eq_iff.mpr ⟨I.g_adj_matchedHouse hM a, fun h hadj hne ↦ ?_⟩).symm
  let e : BipartiteEdge I.G := ⟨(a, h), hadj⟩
  have hle := hy.feasible.le_add e
  change I.weight hM e ≤ yA a + yH h at hle
  have hyh_le1 : yH h ≤ 1 := by rcases h01.2 h with h0 | h1 <;> linarith
  have hw_le1 : I.weight hM e ≤ 1 := by linarith
  have hw_ne1 : I.weight hM e ≠ 1 := fun hw1 ↦ hne ((I.weight_eq_one_iff hM e).mp hw1)
  have hw0 : I.weight hM e = 0 := by
    rcases I.weight_cases hM e with hw | hw | hw
    · exact hw
    · exact absurd hw hw_ne1
    · linarith
  exact (I.weight_eq_zero_iff hM e).mp hw0

/-- For each applicant `a` with `y^*(a) = 1`, `M(a) ∈ {f(a), s(a)}`. -/
theorem lem_a1_ha {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M) {yA : A → ℝ} {yH : H → ℝ}
    (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) {a : A} (hya : yA a = 1) :
    I.matchedHouse hM a = I.firstHouse a ∨ I.matchedHouse hM a = I.secondHouse a := by
  by_cases hmf : I.matchedHouse hM a = I.firstHouse a
  · exact Or.inl hmf
  · refine Or.inr ?_
    obtain ⟨hcs1, _, hcs_pos⟩ := I.complementary_slackness_ha hM hOpt hy
    have h01 := isZeroOnePotentials_iff.mp (I.lem_y01_ha hM hOpt hy hint)
    have hnot_hf : I.matchedHouse hM a ∉ I.firstHouseSet := by
      intro hmem
      obtain ⟨a'', ha''⟩ := I.mem_firstHouseSet_iff.mp hmem
      have hne_a'' : a'' ≠ a := fun heq ↦ hmf (heq ▸ ha''.symm)
      have hnot_m : ¬ M.Adj (.inl a'') (.inr (I.matchedHouse hM a)) := fun hm'' ↦
        hne_a'' (Sum.inl.inj
          (hM.isMatching.eq_of_adj_left hm''.symm (I.m_adj_matchedHouse hM a).symm))
      have hne_m'' : I.matchedHouse hM a'' ≠ I.firstHouse a'' := fun heq ↦
        hnot_m (ha'' ▸ heq ▸ I.m_adj_matchedHouse hM a'')
      have hp'' : I.prefers a'' (I.matchedHouse hM a) (I.matchedHouse hM a'') :=
        ha'' ▸ I.prefers_firstHouse_of_ne a'' (I.g_adj_matchedHouse hM a'') hne_m''
      let e'' : BipartiteEdge I.G :=
        ⟨(a'', I.matchedHouse hM a), ha'' ▸ I.g_adj_firstHouse a''⟩
      have hw2 : I.weight hM e'' = 2 := (I.weight_eq_two_iff hM e'').mpr hp''
      have hyh0 : yH (I.matchedHouse hM a) = 0 := by
        linarith [hcs1 (I.m_adj_matchedHouse hM a)]
      have hge := hy.feasible.le_add e''
      change I.weight hM e'' ≤ yA a'' + yH (I.matchedHouse hM a) at hge
      rcases h01.1 a'' with h0 | h1 <;> linarith
    refine (I.secondHouse_eq_iff.mpr
      ⟨I.g_adj_matchedHouse hM a, hnot_hf, fun h hadj hnf hne ↦ ?_⟩).symm
    rcases I.prefers_total a hadj (I.g_adj_matchedHouse hM a) hne with hp_better | hp_worse
    · exfalso
      let e : BipartiteEdge I.G := ⟨(a, h), hadj⟩
      have hw2 : I.weight hM e = 2 := (I.weight_eq_two_iff hM e).mpr hp_better
      have hge := hy.feasible.le_add e
      change I.weight hM e ≤ yA a + yH h at hge
      have hyh_ge1 : 1 ≤ yH h := by linarith
      obtain ⟨a', hm'⟩ := hcs_pos (by linarith : 0 < yH h)
      have hyh_le1 : yH h ≤ 1 := by rcases h01.2 h with h0 | h1 <;> linarith
      have hyh_eq1 : yH h = 1 := le_antisymm hyh_le1 hyh_ge1
      have hya'0 : yA a' = 0 := by linarith [hcs1 hm']
      have hfa' : I.matchedHouse hM a' = I.firstHouse a' :=
        I.lem_a0_ha hM hOpt hy hint hya'0
      have hh_eq : h = I.firstHouse a' :=
        ((I.matchedHouse_eq_iff hM).mpr hm').symm.trans hfa'
      exact hnf (I.mem_firstHouseSet_iff.mpr ⟨a', hh_eq.symm⟩)
    · exact hp_worse

/-- Under the optimization-based characterization `OptChar M`, every first-choice house `h ∈ H_f`
is matched by `M`. -/
theorem lem_firstHouseSet_matched_ha {M : I.G.Subgraph} (hOptChar : I.OptChar M) :
    ∀ h ∈ I.firstHouseSet, Sum.inr h ∈ M.verts := by
  obtain ⟨hM, hOpt⟩ := I.optChar_iff.mp hOptChar
  obtain ⟨yA, yH, hy, hint⟩ := (I.lem_int_ha hM).2
  obtain ⟨_, hcs_unm, _⟩ := I.complementary_slackness_ha hM hOpt hy
  have h01 := isZeroOnePotentials_iff.mp (I.lem_y01_ha hM hOpt hy hint)
  intro h hh
  obtain ⟨a, rfl⟩ := I.mem_firstHouseSet_iff.mp hh
  by_contra hunm
  have hyh0 : yH (I.firstHouse a) = 0 := hcs_unm hunm
  let e : BipartiteEdge I.G := ⟨(a, I.firstHouse a), I.g_adj_firstHouse a⟩
  have hle := hy.feasible.le_add e
  change I.weight hM e ≤ yA a + yH (I.firstHouse a) at hle
  have hya_le1 : yA a ≤ 1 := by rcases h01.1 a with h0 | h1 <;> linarith
  have hw_le1 : I.weight hM e ≤ 1 := by linarith
  have hne_mf : I.firstHouse a ≠ I.matchedHouse hM a := fun heq ↦
    hunm (M.edge_vert ((heq ▸ I.m_adj_matchedHouse hM a).symm))
  have hw_ne1 : I.weight hM e ≠ 1 := fun hw1 ↦ hne_mf ((I.weight_eq_one_iff hM e).mp hw1)
  have hw0 : I.weight hM e = 0 := by
    rcases I.weight_cases hM e with hw | hw | hw
    · exact hw
    · exact absurd hw hw_ne1
    · linarith
  have hp_m : I.prefers a (I.matchedHouse hM a) (I.firstHouse a) :=
    (I.weight_eq_zero_iff hM e).mp hw0
  have hp_f : I.prefers a (I.firstHouse a) (I.matchedHouse hM a) :=
    I.prefers_firstHouse_of_ne a (I.g_adj_matchedHouse hM a) hne_mf.symm
  exact I.prefers_asymm (I.g_adj_matchedHouse hM a) (I.g_adj_firstHouse a) hp_m hp_f

/-- Direct LP-integrality derivation: if `M` satisfies the optimization-based characterization,
then `M` satisfies the graph-structural characterization (proved without using `IsPopular` or
`voteDiff`). -/
theorem optChar_imp_graphChar {M : I.G.Subgraph} (hOptChar : I.OptChar M) : I.GraphChar M := by
  obtain ⟨hM, hOpt⟩ := I.optChar_iff.mp hOptChar
  obtain ⟨yA, yH, hy, hint⟩ := (I.lem_int_ha hM).2
  have h01 := isZeroOnePotentials_iff.mp (I.lem_y01_ha hM hOpt hy hint)
  refine I.graphChar_iff.mpr ⟨hM.isMatching, I.lem_firstHouseSet_matched_ha hOptChar, fun a ↦ ?_⟩
  rcases h01.1 a with hya0 | hya1
  · exact Or.inl ((I.matchedHouse_eq_iff hM).mp (I.lem_a0_ha hM hOpt hy hint hya0))
  · rcases I.lem_a1_ha hM hOpt hy hint hya1 with hf | hs
    · exact Or.inl ((I.matchedHouse_eq_iff hM).mp hf)
    · exact Or.inr ((I.matchedHouse_eq_iff hM).mp hs)

/-- Equivalence of the graph-structural and optimization-based characterizations in the HA problem
(established directly via LP duality and integrality without appealing to `IsPopular`). -/
theorem graphChar_iff_optChar {M : I.G.Subgraph} : I.GraphChar M ↔ I.OptChar M :=
  ⟨I.graphChar_imp_optChar, I.optChar_imp_graphChar⟩

end Subsection32

/-! ### 3. Section 2.2: Popularity Characterizations in the HA Problem -/

section VoteDiffSymm
variable {A H : Type*} [Fintype A] (I : HouseAllocation A H)

/-- Skew-symmetry `Δ(N, M) = -Δ(M, N)` of the majority margin between `A`-perfect matchings. -/
theorem voteDiff_symm {M N : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hN : IsLeftPerfectMatching I.G N) :
    I.voteDiff hN hM = -I.voteDiff hM hN := by
  classical
  rw [I.voteDiff_eq hN hM, I.voteDiff_eq hM hN]
  ring

end VoteDiffSymm

section Popularity
variable {A H : Type*} [Fintype A] [Fintype H] (I : HouseAllocation A H)

/-- Exact identity `w_M(N) = |A| - Δ(M, N)` relating the edge weight of any `A`-perfect matching
`N` in `(G, w_M)` to the majority margin `Δ(M, N)`. -/
theorem matchingEdgeWeight_eq_card_sub_voteDiff {M N : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hN : IsLeftPerfectMatching I.G N) :
    matchingEdgeWeight I.G (I.weight hM) N =
      (Fintype.card A : ℝ) - (I.voteDiff hM hN : ℝ) := by
  classical
  rw [matchingEdgeWeight_def, matchingWeight_def]
  have hrow : ∀ a : A,
      (∑ h : H, if hadj : I.G.Adj (.inl a) (.inr h) then
        I.weight hM ⟨(a, h), hadj⟩ * matchingIndicator I.G N ⟨(a, h), hadj⟩ else 0) =
      I.weight hM ⟨(a, I.matchedHouse hN a), I.g_adj_matchedHouse hN a⟩ := by
    intro a
    rw [Finset.sum_eq_single (I.matchedHouse hN a)]
    · simp only [I.g_adj_matchedHouse hN a, ↓reduceDIte]
      rw [matchingIndicator_eq_one_iff.mpr (I.m_adj_matchedHouse hN a), mul_one]
    · intro h _ hne
      split_ifs with hadj
      · have hnot : ¬ N.Adj (.inl a) (.inr h) := fun hm ↦
          hne ((I.matchedHouse_eq_iff hN).mpr hm).symm
        rw [matchingIndicator_eq_zero_iff.mpr hnot, mul_zero]
      · rfl
    · simp
  have hpt : ∀ a : A,
      I.weight hM ⟨(a, I.matchedHouse hN a), I.g_adj_matchedHouse hN a⟩ =
      (1 : ℝ) + (if I.prefers a (I.matchedHouse hN a) (I.matchedHouse hM a) then 1 else 0) -
        (if I.prefers a (I.matchedHouse hM a) (I.matchedHouse hN a) then 1 else 0) := by
    intro a
    let e : BipartiteEdge I.G := ⟨(a, I.matchedHouse hN a), I.g_adj_matchedHouse hN a⟩
    have hm_adj := I.g_adj_matchedHouse hM a
    have hn_adj := I.g_adj_matchedHouse hN a
    by_cases hnm : I.matchedHouse hN a = I.matchedHouse hM a
    · have hw1 : I.weight hM e = 1 := (I.weight_eq_one_iff hM e).mpr hnm
      have hirr : ¬ I.prefers a (I.matchedHouse hM a) (I.matchedHouse hM a) :=
        I.prefers_irrefl a hm_adj
      change I.weight hM e = _
      simp [hw1, hnm, hirr]
    · rcases I.prefers_total a hn_adj hm_adj hnm with hpN | hpM
      · have hw2 : I.weight hM e = 2 := (I.weight_eq_two_iff hM e).mpr hpN
        have hnotM : ¬ I.prefers a (I.matchedHouse hM a) (I.matchedHouse hN a) :=
          I.prefers_asymm hn_adj hm_adj hpN
        change I.weight hM e = _
        simp [hw2, hpN, hnotM]
        norm_num
      · have hw0 : I.weight hM e = 0 := (I.weight_eq_zero_iff hM e).mpr hpM
        have hnotN : ¬ I.prefers a (I.matchedHouse hN a) (I.matchedHouse hM a) :=
          I.prefers_asymm hm_adj hn_adj hpM
        change I.weight hM e = _
        simp [hw0, hpM, hnotN]
  rw [Finset.sum_congr rfl fun a _ ↦ (hrow a).trans (hpt a)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hvote : (I.voteDiff hM hN : ℝ) =
      ((Finset.univ.filter fun a : A ↦
          I.prefers a (I.matchedHouse hM a) (I.matchedHouse hN a)).card : ℝ) -
        ((Finset.univ.filter fun a : A ↦
          I.prefers a (I.matchedHouse hN a) (I.matchedHouse hM a)).card : ℝ) := by
    exact_mod_cast I.voteDiff_eq hM hN
  rw [hvote]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_boole]
  ring

/-- Optimization-based characterization of popular matchings in HA: a matching `M` is popular if
and only if `M` is a maximum-weight `A`-perfect matching in `(G, w_M)`. -/
theorem thm_opt_ha {M : I.G.Subgraph} : I.IsPopular M ↔ I.OptChar M := by
  rw [I.isPopular_iff, I.optChar_iff]
  refine ⟨fun ⟨hM, hpop⟩ ↦ ⟨hM, (isMaxWeightAPerfectMatching_iff).mpr ⟨hM, fun N hN ↦ ?_⟩⟩,
    fun ⟨hM, hmax⟩ ↦ ⟨hM, fun N hN ↦ ?_⟩⟩
  · have hwM : matchingEdgeWeight I.G (I.weight hM) M = (Fintype.card A : ℝ) := by
      rw [matchingEdgeWeight_def]
      exact (I.lem_prime_ha hM).2
    rw [hwM, I.matchingEdgeWeight_eq_card_sub_voteDiff hM hN]
    have hdiff := hpop N hN
    rw [I.voteDiff_symm hM hN] at hdiff
    have hv0 : 0 ≤ I.voteDiff hM hN := by omega
    have hvR : (0 : ℝ) ≤ (I.voteDiff hM hN : ℝ) := by exact_mod_cast hv0
    linarith
  · have hwM : matchingEdgeWeight I.G (I.weight hM) M = (Fintype.card A : ℝ) := by
      rw [matchingEdgeWeight_def]
      exact (I.lem_prime_ha hM).2
    have hle := (isMaxWeightAPerfectMatching_iff.mp hmax).2 N hN
    rw [hwM, I.matchingEdgeWeight_eq_card_sub_voteDiff hM hN] at hle
    have hvR : (0 : ℝ) ≤ (I.voteDiff hM hN : ℝ) := by linarith
    have hv0 : 0 ≤ I.voteDiff hM hN := by exact_mod_cast hvR
    rw [I.voteDiff_symm hM hN]
    omega

end Popularity

/-- Graph-structural characterization of popular matchings in HA: a matching `M` is popular if and
only if `M` matches every first-choice house in `H_f` and assigns each applicant `a ∈ A` to
`f(a)` or `s(a)`. -/
theorem thm_graph_ha {A H : Type*} [Fintype A] [Finite H] (I : HouseAllocation A H)
    {M : I.G.Subgraph} : I.IsPopular M ↔ I.GraphChar M := by
  let _ := Fintype.ofFinite H
  exact I.thm_opt_ha.trans I.graphChar_iff_optChar.symm

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def witnessAdj : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → Prop
  | .inl a, .inr h | .inr h, .inl a => h.1 < 2 ∨ h.1 = a.1 + 2
  | _, _ => False

/-- Concrete HA instance on `A = Fin 2` and `H = Fin 4`: houses `0, 1` are real houses ranked
`0 ≻ 1` by both applicants, and houses `2, 3` are the attached last-resort houses `l(0) = 2` and
`l(1) = 3`. -/
def witnessHA : HouseAllocation (Fin 2) (Fin 4) where
  G :=
    { Adj := witnessAdj
      symm := ⟨by rintro (a | h) (a' | h') hr <;> exact hr⟩
      loopless := ⟨by rintro (a | h) hr <;> exact hr⟩ }
  isBipartite :=
    { disjoint := Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨h, hh⟩; cases hh)
      mem_of_adj := by
        rintro (a | h) (a' | h') hr
        · cases hr
        · exact Or.inl ⟨⟨a, rfl⟩, ⟨h', rfl⟩⟩
        · exact Or.inr ⟨⟨h, rfl⟩, ⟨a', rfl⟩⟩
        · cases hr }
  lastResort a := ⟨a.1 + 2, by omega⟩
  adj_lastResort_iff a' a := by
    change (a.1 + 2 < 2 ∨ a.1 + 2 = a'.1 + 2) ↔ a' = a
    refine ⟨fun h ↦ Fin.ext (by omega), fun h ↦ Or.inr (by rw [h])⟩
  exists_nonLastResort_adj a :=
    ⟨0, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by decide)⟩
  exists_applicant_adj h := by
    fin_cases h
    · exact ⟨0, Or.inl (by decide)⟩
    · exact ⟨0, Or.inl (by decide)⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, Or.inr rfl⟩
  prefers _ h₁ h₂ := h₁.1 < h₂.1
  prefers_irrefl _ _ _ := Nat.lt_irrefl _
  prefers_trans _ _ _ _ _ _ _ := Nat.lt_trans
  prefers_total _ _ _ _ _ hne := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  prefers_lastResort a {h} hadj hne := by
    have hval_ne : h.1 ≠ a.1 + 2 := fun heq ↦ hne (Fin.ext heq)
    change h.1 < a.1 + 2
    rcases hadj with hlt | heq
    · omega
    · exact absurd heq hval_ne

@[simp] private lemma witnessHA_adj_inl_inr_iff {a : Fin 2} {h : Fin 4} :
    witnessHA.G.Adj (.inl a) (.inr h) ↔ h.1 < 2 ∨ h.1 = a.1 + 2 := by
  rw [witnessHA]; rfl

@[simp] private lemma witnessHA_adj_inr_inl_iff {h : Fin 4} {a : Fin 2} :
    witnessHA.G.Adj (.inr h) (.inl a) ↔ h.1 < 2 ∨ h.1 = a.1 + 2 := by
  rw [witnessHA]; rfl

@[simp] private lemma witnessHA_prefers_iff {a : Fin 2} {h₁ h₂ : Fin 4} :
    witnessHA.prefers a h₁ h₂ ↔ h₁.1 < h₂.1 := by
  rw [witnessHA]

private lemma witnessHA_firstHouse (a : Fin 2) : witnessHA.firstHouse a = 0 := by
  refine witnessHA.firstHouse_eq_iff.mpr
    ⟨witnessHA_adj_inl_inr_iff.mpr (Or.inl (by decide)), fun h' _ hne ↦ ?_⟩
  have hval_ne : h'.1 ≠ 0 := fun heq ↦ hne (Fin.ext heq)
  rw [witnessHA_prefers_iff]
  change (0 : ℕ) < h'.1
  omega

private lemma witnessHA_mem_firstHouseSet_iff (h : Fin 4) :
    h ∈ witnessHA.firstHouseSet ↔ h = 0 := by
  rw [witnessHA.mem_firstHouseSet_iff]
  simp only [witnessHA_firstHouse]
  exact ⟨fun ⟨_, ha⟩ ↦ ha.symm, fun hh ↦ ⟨0, hh.symm⟩⟩

private lemma witnessHA_secondHouse (a : Fin 2) : witnessHA.secondHouse a = 1 := by
  refine witnessHA.secondHouse_eq_iff.mpr
    ⟨witnessHA_adj_inl_inr_iff.mpr (Or.inl (by decide)),
      by rw [witnessHA_mem_firstHouseSet_iff]; decide, fun h' hadj hnf hne ↦ ?_⟩
  have h0 : h'.1 ≠ 0 := fun heq ↦ hnf ((witnessHA_mem_firstHouseSet_iff h').mpr (Fin.ext heq))
  have h1 : h'.1 ≠ 1 := fun heq ↦ hne (Fin.ext heq)
  rw [witnessHA_adj_inl_inr_iff] at hadj
  rw [witnessHA_prefers_iff]
  change (1 : ℕ) < h'.1
  rcases hadj with hlt | heq <;> omega

/-- Popular matching `M₀` on `witnessHA` assigning applicant `0` to `f(0) = 0` and applicant `1`
to `s(1) = 1`. -/
def witnessPopularMatching : witnessHA.G.Subgraph where
  verts := {v : Fin 2 ⊕ Fin 4 | match v with | .inl _ => True | .inr h => h.1 < 2}
  Adj u v := match u, v with
    | .inl a, .inr h | .inr h, .inl a => h.1 = a.1
    | _, _ => False
  adj_sub := by
    rintro (a | h) (a' | h') hr
    · cases hr
    · dsimp at hr; exact witnessHA_adj_inl_inr_iff.mpr (Or.inl (by omega))
    · dsimp at hr; exact witnessHA_adj_inr_inl_iff.mpr (Or.inl (by omega))
    · cases hr
  edge_vert := by
    rintro (a | h) (a' | h') hr
    · cases hr
    · trivial
    · dsimp at hr ⊢; omega
    · cases hr
  symm := ⟨by rintro (a | h) (a' | h') hr <;> exact hr⟩

@[simp] private lemma mem_verts_witnessPopularMatching_inr {h : Fin 4} :
    Sum.inr h ∈ witnessPopularMatching.verts ↔ h.1 < 2 := by
  rw [witnessPopularMatching]; rfl

@[simp] private lemma witnessPopularMatching_adj_inl_inr_iff {a : Fin 2} {h : Fin 4} :
    witnessPopularMatching.Adj (.inl a) (.inr h) ↔ h.1 = a.1 := by
  rw [witnessPopularMatching]

@[simp] private lemma witnessPopularMatching_adj_inr_inl_iff {h : Fin 4} {a : Fin 2} :
    witnessPopularMatching.Adj (.inr h) (.inl a) ↔ h.1 = a.1 := by
  rw [witnessPopularMatching]

@[simp] private lemma witnessPopularMatching_not_adj_inl_inl (a a' : Fin 2) :
    ¬ witnessPopularMatching.Adj (.inl a) (.inl a') := by
  rw [witnessPopularMatching]; simp

@[simp] private lemma witnessPopularMatching_not_adj_inr_inr (h h' : Fin 4) :
    ¬ witnessPopularMatching.Adj (.inr h) (.inr h') := by
  rw [witnessPopularMatching]; simp

/-- Non-popular `A`-perfect matching `M₁` on `witnessHA` assigning each applicant `a` to its
last-resort house `l(a)`. -/
def witnessLastResortMatching : witnessHA.G.Subgraph where
  verts := {v : Fin 2 ⊕ Fin 4 | match v with | .inl _ => True | .inr h => 2 ≤ h.1}
  Adj u v := match u, v with
    | .inl a, .inr h | .inr h, .inl a => h.1 = a.1 + 2
    | _, _ => False
  adj_sub := by
    rintro (a | h) (a' | h') hr
    · cases hr
    · dsimp at hr; exact witnessHA_adj_inl_inr_iff.mpr (Or.inr hr)
    · dsimp at hr; exact witnessHA_adj_inr_inl_iff.mpr (Or.inr hr)
    · cases hr
  edge_vert := by
    rintro (a | h) (a' | h') hr
    · cases hr
    · trivial
    · dsimp at hr ⊢; omega
    · cases hr
  symm := ⟨by rintro (a | h) (a' | h') hr <;> exact hr⟩

@[simp] private lemma mem_verts_witnessLastResortMatching_inl (a : Fin 2) :
    Sum.inl a ∈ witnessLastResortMatching.verts := by
  rw [witnessLastResortMatching]; trivial

@[simp] private lemma mem_verts_witnessLastResortMatching_inr {h : Fin 4} :
    Sum.inr h ∈ witnessLastResortMatching.verts ↔ 2 ≤ h.1 := by
  rw [witnessLastResortMatching]; rfl

@[simp] private lemma witnessLastResortMatching_adj_inl_inr_iff {a : Fin 2} {h : Fin 4} :
    witnessLastResortMatching.Adj (.inl a) (.inr h) ↔ h.1 = a.1 + 2 := by
  rw [witnessLastResortMatching]

@[simp] private lemma witnessLastResortMatching_adj_inr_inl_iff {h : Fin 4} {a : Fin 2} :
    witnessLastResortMatching.Adj (.inr h) (.inl a) ↔ h.1 = a.1 + 2 := by
  rw [witnessLastResortMatching]

@[simp] private lemma witnessLastResortMatching_not_adj_inl_inl (a a' : Fin 2) :
    ¬ witnessLastResortMatching.Adj (.inl a) (.inl a') := by
  rw [witnessLastResortMatching]; simp

@[simp] private lemma witnessLastResortMatching_not_adj_inr_inr (h h' : Fin 4) :
    ¬ witnessLastResortMatching.Adj (.inr h) (.inr h') := by
  rw [witnessLastResortMatching]; simp

/-- `witnessLastResortMatching` is an `A`-perfect matching in `witnessHA.G`. -/
theorem witnessLastResortMatching_isLeftPerfect :
    IsLeftPerfectMatching witnessHA.G witnessLastResortMatching := by
  refine isLeftPerfectMatching_iff.mpr ⟨?_, mem_verts_witnessLastResortMatching_inl⟩
  rintro (a | h) hv
  · refine ⟨.inr ⟨a.1 + 2, by omega⟩, witnessLastResortMatching_adj_inl_inr_iff.mpr rfl, ?_⟩
    rintro (a' | h') hr
    · exact absurd hr (witnessLastResortMatching_not_adj_inl_inl a a')
    · exact congrArg Sum.inr (Fin.ext (witnessLastResortMatching_adj_inl_inr_iff.mp hr))
  · rw [mem_verts_witnessLastResortMatching_inr] at hv
    refine ⟨.inl ⟨h.1 - 2, by omega⟩,
      witnessLastResortMatching_adj_inr_inl_iff.mpr (by dsimp; omega), ?_⟩
    rintro (a' | h') hr
    · rw [witnessLastResortMatching_adj_inr_inl_iff] at hr
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · exact absurd hr (witnessLastResortMatching_not_adj_inr_inr h h')

/-- Non-vacuity witness on `witnessHA`: `witnessPopularMatching` jointly satisfies `GraphChar`,
`OptChar`, and `IsPopular`, with both `firstApplicants` (`0 ∈ A_f`) and `secondApplicants`
(`1 ∈ A_s`) nonempty. -/
theorem witnessPopularMatching_properties :
    witnessHA.GraphChar witnessPopularMatching ∧
      witnessHA.OptChar witnessPopularMatching ∧
      witnessHA.IsPopular witnessPopularMatching ∧
      (witnessHA.firstApplicants witnessPopularMatching).Nonempty ∧
      (witnessHA.secondApplicants witnessPopularMatching).Nonempty := by
  have hmatch : witnessPopularMatching.IsMatching := by
    rintro (a | h) hv
    · refine ⟨.inr ⟨a.1, by omega⟩, witnessPopularMatching_adj_inl_inr_iff.mpr rfl, ?_⟩
      rintro (a' | h') hr
      · exact absurd hr (witnessPopularMatching_not_adj_inl_inl a a')
      · exact congrArg Sum.inr (Fin.ext (witnessPopularMatching_adj_inl_inr_iff.mp hr))
    · rw [mem_verts_witnessPopularMatching_inr] at hv
      refine ⟨.inl ⟨h.1, hv⟩, witnessPopularMatching_adj_inr_inl_iff.mpr rfl, ?_⟩
      rintro (a' | h') hr
      · exact congrArg Sum.inl (Fin.ext (witnessPopularMatching_adj_inr_inl_iff.mp hr).symm)
      · exact absurd hr (witnessPopularMatching_not_adj_inr_inr h h')
  have hG : witnessHA.GraphChar witnessPopularMatching := by
    refine witnessHA.graphChar_iff.mpr ⟨hmatch, ?_, fun a ↦ ?_⟩
    · intro h hh
      rw [witnessHA_mem_firstHouseSet_iff] at hh
      subst hh
      rw [mem_verts_witnessPopularMatching_inr]
      decide
    · fin_cases a
      · left
        rw [witnessHA_firstHouse, witnessPopularMatching_adj_inl_inr_iff]
        rfl
      · right
        rw [witnessHA_secondHouse, witnessPopularMatching_adj_inl_inr_iff]
        rfl
  refine ⟨hG, witnessHA.graphChar_imp_optChar hG, witnessHA.thm_graph_ha.mpr hG, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [witnessHA.mem_firstApplicants_iff, witnessHA_firstHouse,
      witnessPopularMatching_adj_inl_inr_iff]
    rfl
  · refine ⟨1, ?_⟩
    rw [witnessHA.mem_secondApplicants_iff, witnessHA_secondHouse,
      witnessPopularMatching_adj_inl_inr_iff]
    rfl

/-- Sharpness witness on `witnessHA`: the `A`-perfect matching `witnessLastResortMatching` violates
`GraphChar`, is not popular, and its potential pair `(dualStarA, dualStarH)` fails to be a
`w_M`-vertex cover (confirming `GraphChar M` in `cor_wcover_ha` is non-redundant). -/
theorem witnessLastResortMatching_sharpness :
    ¬ witnessHA.GraphChar witnessLastResortMatching ∧
      ¬ witnessHA.IsPopular witnessLastResortMatching ∧
      ¬ IsWVertexCover witnessHA.G
          (witnessHA.weight witnessLastResortMatching_isLeftPerfect)
          (witnessHA.dualStarA witnessLastResortMatching) witnessHA.dualStarH := by
  have hnotG : ¬ witnessHA.GraphChar witnessLastResortMatching := by
    intro hG
    have h0_mem : (0 : Fin 4) ∈ witnessHA.firstHouseSet :=
      (witnessHA_mem_firstHouseSet_iff 0).mpr rfl
    have hv := (witnessHA.graphChar_iff.mp hG).2.1 0 h0_mem
    rw [mem_verts_witnessLastResortMatching_inr] at hv
    exact absurd hv (by decide)
  refine ⟨hnotG, fun hpop ↦ hnotG (witnessHA.thm_graph_ha.mp hpop), fun hcov ↦ ?_⟩
  let hM₁ := witnessLastResortMatching_isLeftPerfect
  let e01 : BipartiteEdge witnessHA.G :=
    ⟨(0, 1), witnessHA_adj_inl_inr_iff.mpr (Or.inl (by decide))⟩
  have hm0 : witnessHA.matchedHouse hM₁ 0 = 2 :=
    (witnessHA.matchedHouse_eq_iff hM₁).mpr (witnessLastResortMatching_adj_inl_inr_iff.mpr rfl)
  have hp01 : witnessHA.prefers 0 1 (witnessHA.matchedHouse hM₁ 0) := by
    rw [hm0, witnessHA_prefers_iff]
    decide
  have hw2 : witnessHA.weight hM₁ e01 = 2 := (witnessHA.weight_eq_two_iff hM₁ e01).mpr hp01
  have hnot_f0 : (0 : Fin 2) ∉ witnessHA.firstApplicants witnessLastResortMatching := by
    rw [witnessHA.mem_firstApplicants_iff, witnessHA_firstHouse,
      witnessLastResortMatching_adj_inl_inr_iff]
    decide
  have hnot_hf1 : (1 : Fin 4) ∉ witnessHA.firstHouseSet := by
    rw [witnessHA_mem_firstHouseSet_iff]
    decide
  have hle := (isWVertexCover_iff.mp hcov).le_add e01
  change witnessHA.weight hM₁ e01 ≤
    witnessHA.dualStarA witnessLastResortMatching 0 + witnessHA.dualStarH 1 at hle
  rw [hw2, witnessHA.dualStarA_of_notMem_firstApplicants hnot_f0,
    witnessHA.dualStarH_of_notMem_firstHouseSet hnot_hf1] at hle
  linarith

end Witnesses

end HouseAllocation

end Papers.arxiv_2508_00349
