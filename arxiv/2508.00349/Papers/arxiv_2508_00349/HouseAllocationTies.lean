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

public import Papers.arxiv_2508_00349.TiedAllocation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Characterizations for House Allocation with Ties (HAT)

Formalizes Section 4 (`\label{SECHAT}`, `main.tex:1123–1493`) and the popularity characterization
theorems of Section 2.3 (`\label{THMgraphHAT}`, `main.tex:577–609`) of
Yuga Kanaya and Kenjiro Takazawa, *On the Equivalence of the Graph-Structural and
Optimization-Based Characterizations of Popular Matchings* (`arXiv:2508.00349v2`), under standard
Lean axioms:

1. **Subsection 4.1 (`GraphChar → OptChar`)**: applicant partition `(firstApplicants,
   secondOnlyApplicants)`, explicit `{0, 1}` dual potentials `(dualStarA, dualStarH)` constructed
   from the Dulmage–Mendelsohn decomposition of `G_f`, dual feasibility and objective identity
   `lem_dual_hat`, direct proof `graphChar_imp_optChar`, minimum `w_M`-vertex cover corollary
   `cor_wcover_hat`, and `{0, 1}` dual-optimality corollary `cor_hat` (all proved without
   referencing popularity or `voteDiff`).
2. **Subsection 4.2 (`OptChar → GraphChar`)**: `{0, 1}` integrality `lem_y01_hat`, bijection
   `|A_0| = |H_1|` (`lem_a0_h1`), first-choice optimality on `A_0` (`lem_a0_hat`), vertex cover
   `A_1' ∪ H_1` of `G_f` (`lem_cover_hat`), tight cardinality `|M_f| = |A_1'| + |H_1|` and
   maximality of `M_f` (`lem_mf_hat`), Dulmage–Mendelsohn alternating-path argument on `A_1`
   (`lem_a1_hat`), and direct equivalence `graphChar_iff_optChar` (without `IsPopular` or
   `voteDiff`).
3. **Section 2.3 popularity theorems & witnesses**: `thm_opt_hat`, `thm_graph_hat`, and concrete
   intended-domain non-vacuity and sharpness witnesses with genuine ties and inhabited even, odd,
   and unreachable Dulmage–Mendelsohn classes in `G_f`.

## Source correspondence

- `\label{THMgraphHAT}` (`main.tex:577–587`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.thm_graph_hat`
- `\label{THMoptHAT}` (`main.tex:603–608`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.thm_opt_hat`
- `\label{SECHAT}` (`main.tex:1123–1493`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.graphChar_iff_optChar`
- `\eqref{EQyaHAT}`, `\eqref{EQyhHAT}` (`main.tex:1145–1169`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.dualStarA`,
  `Papers.arxiv_2508_00349.HouseAllocationTies.dualStarH`
- `\label{LEMdualHAT}` (`main.tex:1171–1176`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_dual_hat`
- Subsection 4.1 (`main.tex:1251–1254`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.graphChar_imp_optChar`
- `\label{CORwcoverHAT}` (`main.tex:1259–1265`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.cor_wcover_hat`
- `\label{CORHAT}` (`main.tex:1280–1283`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.cor_hat`
- Subsection 4.2 (`main.tex:1299–1302`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_y01_hat`
- `\label{LEMA0H1}` (`main.tex:1311–1318`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_a0_h1`
- `\label{LEMA0}` (`main.tex:1338–1343`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_a0_hat`
- `\eqref{EQA1prime}` (`main.tex:1365–1369`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.a1Prime`
- `\label{LEMcover}` (`main.tex:1371–1374`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_cover_hat`
- `\label{LEMmf}` (`main.tex:1402–1405`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_mf_hat`
- `\label{LEMA1}` (`main.tex:1445–1450`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.lem_a1_hat`
- Subsection 4.2 (`main.tex:1286–1492`):
  `Papers.arxiv_2508_00349.HouseAllocationTies.optChar_imp_graphChar`

## Formalization Notes

None.
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349

namespace HouseAllocationTies

/-! ### 1. Subsection 4.1: Deriving `OptChar` from `GraphChar` -/

section GraphImpOpt
variable {A H : Type*} (I : HouseAllocationTies A H)

private lemma sum_of_zero_or_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ x : α, f x = ({x : α | f x = 1}.ncard : ℝ)) ∧
      {x : α | f x = 1}.ncard + {x : α | f x = 0}.ncard = Fintype.card α := by
  classical
  let S₁ := Finset.univ.filter fun x : α ↦ f x = 1
  let S₀ := Finset.univ.filter fun x : α ↦ ¬ f x = 1
  have hsum : ∑ x : α, f x = (S₁.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α ↦ f x = 1)]
    have h1 : ∑ x ∈ S₁, f x = (S₁.card : ℝ) := by
      rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2]; simp [S₁]
    have h0 : ∑ x ∈ S₀, f x = 0 := Finset.sum_eq_zero fun x hx ↦
      (hf x).resolve_right (Finset.mem_filter.mp hx).2
    rw [h1, h0, add_zero]
  have hS₁ : (S₁ : Set α) = {x : α | f x = 1} := by ext x; simp [S₁]
  have hS₀ : (S₀ : Set α) = {x : α | f x = 0} := by
    ext x; simp only [S₀, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ (hf x).resolve_right h, fun h h1 ↦ by linarith⟩
  have hcard₁ : S₁.card = {x : α | f x = 1}.ncard := by rw [← hS₁, Set.ncard_coe_finset]
  have hcard₀ : S₀.card = {x : α | f x = 0}.ncard := by rw [← hS₀, Set.ncard_coe_finset]
  refine ⟨by rw [hsum, hcard₁], ?_⟩
  rw [← hcard₁, ← hcard₀]
  exact Finset.card_filter_add_card_filter_not (fun x : α ↦ f x = 1)

private lemma weight_on_matched_edge {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) :
    I.weight hM e = 1 := by
  rw [I.weight_eq_one_iff hM e, I.indiff_iff, (I.matchedHouse_eq_iff hM).mpr hm]
  exact ⟨I.weakPref_refl e.1.1 e.2, I.weakPref_refl e.1.1 e.2⟩

/-- Primal feasibility and objective value `|A|` of `χ_M` for an `A`-perfect matching `M` in HAT. -/
theorem lem_prime_hat [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) :
    IsLeftPerfectMatchingLPFeasible I.G (matchingIndicator I.G M) ∧
      matchingWeight (I.weight hM) (matchingIndicator I.G M) = (Fintype.card A : ℝ) := by
  refine ⟨isLeftPerfectMatchingLPFeasible_matchingIndicator I.isBipartite hM, ?_⟩
  rw [← matchingEdgeWeight_def,
    matchingEdgeWeight_eq_const_mul_ncard I.isBipartite M (I.weight_on_matched_edge hM),
    ncard_edgeSet_of_isLeftPerfectMatching I.isBipartite hM, one_mul]

/-- Set `A_f` of applicants matched to a first-choice house (`M(a) ∈ f(a)`). -/
def firstApplicants (M : I.G.Subgraph) : Set A :=
  {a : A | ∃ h ∈ I.firstHouses a, M.Adj (.inl a) (.inr h)}

lemma firstApplicants_def (M : I.G.Subgraph) :
    I.firstApplicants M = {a : A | ∃ h ∈ I.firstHouses a, M.Adj (.inl a) (.inr h)} := by
  rw [firstApplicants]

@[simp, grind =] lemma mem_firstApplicants_iff {M : I.G.Subgraph} {a : A} :
    a ∈ I.firstApplicants M ↔ ∃ h ∈ I.firstHouses a, M.Adj (.inl a) (.inr h) := by
  rw [firstApplicants]; rfl

/-- Set `A_s` of applicants matched to a second-choice house outside `f(a)`
(`M(a) ∈ s(a) \ f(a)`). -/
def secondOnlyApplicants (M : I.G.Subgraph) : Set A :=
  {a : A | ∃ h ∈ I.secondHouses a \ I.firstHouses a, M.Adj (.inl a) (.inr h)}

lemma secondOnlyApplicants_def (M : I.G.Subgraph) :
    I.secondOnlyApplicants M =
      {a : A | ∃ h ∈ I.secondHouses a \ I.firstHouses a, M.Adj (.inl a) (.inr h)} := by
  rw [secondOnlyApplicants]

@[simp, grind =] lemma mem_secondOnlyApplicants_iff {M : I.G.Subgraph} {a : A} :
    a ∈ I.secondOnlyApplicants M ↔
      ∃ h ∈ I.secondHouses a \ I.firstHouses a, M.Adj (.inl a) (.inr h) := by
  rw [secondOnlyApplicants]; rfl

lemma inl_mem_verts_firstMatching_iff {M : I.G.Subgraph} {a : A} :
    Sum.inl a ∈ (I.firstMatching M).verts ↔ a ∈ I.firstApplicants M := by
  rw [I.mem_verts_firstMatching_iff, I.mem_firstApplicants_iff]
  refine ⟨fun ⟨y, hMy, hfy⟩ ↦ ?_, fun ⟨h, hh, hMh⟩ ↦ ⟨.inr h, hMh, ?_⟩⟩
  · cases y with
    | inl a' => exact absurd hfy (I.firstGraph_not_adj_inl_inl a a')
    | inr h => exact ⟨h, I.firstGraph_adj_inl_inr_iff.mp hfy, hMy⟩
  · exact I.firstGraph_adj_inl_inr_iff.mpr hh

private lemma partition_of_graphChar {M : I.G.Subgraph} (hG : I.GraphChar M) :
    (∀ a : A, a ∈ I.firstApplicants M ∨ a ∈ I.secondOnlyApplicants M) ∧
      Disjoint (I.firstApplicants M) (I.secondOnlyApplicants M) := by
  have hM := hG.isLeftPerfectMatching
  refine ⟨fun a ↦ ?_, Set.disjoint_left.mpr fun a haf has ↦ ?_⟩
  · obtain ⟨h, hh, hadj⟩ := (I.graphChar_iff.mp hG).2.2 a
    by_cases hmem : h ∈ I.firstHouses a
    · exact Or.inl (I.mem_firstApplicants_iff.mpr ⟨h, hmem, hadj⟩)
    · exact Or.inr (I.mem_secondOnlyApplicants_iff.mpr ⟨h, ⟨hh.resolve_left hmem, hmem⟩, hadj⟩)
  · obtain ⟨h₁, hh₁, hadj₁⟩ := I.mem_firstApplicants_iff.mp haf
    obtain ⟨h₂, hh₂, hadj₂⟩ := I.mem_secondOnlyApplicants_iff.mp has
    have heq : h₁ = h₂ := Sum.inr.inj (hM.isMatching.eq_of_adj_left hadj₁ hadj₂)
    exact hh₂.2 (heq ▸ hh₁)

/-- Dual potential `y^*(a) ∈ {0, 1}` on applicants `A` defined from the Dulmage–Mendelsohn
decomposition of `G_f`. -/
noncomputable def dualStarA (M : I.G.Subgraph) (a : A) : ℝ := by
  classical
  exact if I.firstGraph.IsDMUnreachable (.inl a) ∨
    (I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.firstApplicants M) then 0 else 1

/-- Dual potential `y^*(h) ∈ {0, 1}` on houses `H` defined from the Dulmage–Mendelsohn
decomposition of `G_f`. -/
noncomputable def dualStarH (h : H) : ℝ := by
  classical
  exact if I.firstGraph.IsDMEven (.inr h) then 0 else 1

@[simp, grind =] lemma dualStarA_eq_zero_iff {M : I.G.Subgraph} {a : A} :
    I.dualStarA M a = 0 ↔
      I.firstGraph.IsDMUnreachable (.inl a) ∨
        (I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.firstApplicants M) := by
  classical
  rw [dualStarA]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun hh ↦ absurd hh h⟩

@[simp, grind =] lemma dualStarH_eq_zero_iff {h : H} :
    I.dualStarH h = 0 ↔ I.firstGraph.IsDMEven (.inr h) := by
  classical
  rw [dualStarH]
  split_ifs with h1
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun hh ↦ absurd hh h1⟩

lemma dualStarA_zero_or_one (M : I.G.Subgraph) (a : A) :
    I.dualStarA M a = 0 ∨ I.dualStarA M a = 1 := by
  rw [dualStarA]; split_ifs <;> simp

lemma dualStarH_zero_or_one (h : H) :
    I.dualStarH h = 0 ∨ I.dualStarH h = 1 := by
  rw [dualStarH]; split_ifs <;> simp

lemma isZeroOnePotentials_dualStar (M : I.G.Subgraph) :
    IsZeroOnePotentials (I.dualStarA M) I.dualStarH :=
  isZeroOnePotentials_iff.mpr ⟨I.dualStarA_zero_or_one M, I.dualStarH_zero_or_one⟩

lemma dualStarA_eq_one_iff [Finite A] [Finite H] {M : I.G.Subgraph}
    (hG : I.GraphChar M) {a : A} :
    I.dualStarA M a = 1 ↔
      I.firstGraph.IsDMOdd (.inl a) ∨
        (I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.secondOnlyApplicants M) := by
  have hBip := I.firstGraph_isBipartiteWith.isBipartite
  obtain ⟨hcov, hdisj⟩ := I.partition_of_graphChar hG
  have h1 : I.dualStarA M a = 1 ↔ ¬ I.dualStarA M a = 0 :=
    ⟨fun h h0 ↦ by linarith, fun h ↦ (I.dualStarA_zero_or_one M a).resolve_left h⟩
  rw [h1, I.dualStarA_eq_zero_iff]
  refine ⟨fun hnot ↦ ?_, fun h ↦ ?_⟩
  · rcases hBip.isDMEven_or_isDMOdd_or_isDMUnreachable (.inl a) with hev | hod | hun
    · have hnf : a ∉ I.firstApplicants M := fun hf ↦ hnot (Or.inr ⟨hev, hf⟩)
      exact Or.inr ⟨hev, (hcov a).resolve_left hnf⟩
    · exact Or.inl hod
    · exact absurd (Or.inl hun) hnot
  · rintro (hun | ⟨hev, haf⟩)
    · rcases h with hod | ⟨hev, _⟩
      · exact (hBip.isDMUnreachable_iff (.inl a)).mp hun |>.2 hod
      · exact (hBip.isDMUnreachable_iff (.inl a)).mp hun |>.1 hev
    · rcases h with hod | ⟨_, has⟩
      · exact hBip.not_isDMEven_and_isDMOdd (.inl a) ⟨hev, hod⟩
      · exact Set.disjoint_left.mp hdisj haf has

@[simp] lemma dualStarH_eq_one_iff [Finite A] [Finite H] {h : H} :
    I.dualStarH h = 1 ↔
      I.firstGraph.IsDMOdd (.inr h) ∨ I.firstGraph.IsDMUnreachable (.inr h) := by
  have hBip := I.firstGraph_isBipartiteWith.isBipartite
  have h1 : I.dualStarH h = 1 ↔ ¬ I.dualStarH h = 0 :=
    ⟨fun h0 h1 ↦ by linarith, fun h0 ↦ (I.dualStarH_zero_or_one h).resolve_left h0⟩
  rw [h1, I.dualStarH_eq_zero_iff]
  refine ⟨fun hnev ↦ ?_, fun h hev ↦ ?_⟩
  · exact (hBip.isDMEven_or_isDMOdd_or_isDMUnreachable (.inr h)).resolve_left hnev
  · rcases h with hod | hun
    · exact hBip.not_isDMEven_and_isDMOdd (.inr h) ⟨hev, hod⟩
    · exact (hBip.isDMUnreachable_iff (.inr h)).mp hun |>.1 hev

private lemma dualStar_nonneg_left (M : I.G.Subgraph) (a : A) : 0 ≤ I.dualStarA M a := by
  rcases I.dualStarA_zero_or_one M a with h | h <;> linarith

private lemma dualStar_nonneg_right (h : H) : 0 ≤ I.dualStarH h := by
  rcases I.dualStarH_zero_or_one h with h0 | h1 <;> linarith

private lemma dualStar_edge_le [Finite A] [Finite H] {M : I.G.Subgraph} (hG : I.GraphChar M)
    (e : BipartiteEdge I.G) :
    I.weight hG.isLeftPerfectMatching e ≤ I.dualStarA M e.1.1 + I.dualStarH e.1.2 := by
  let hM := hG.isLeftPerfectMatching
  have hMf := (I.graphChar_iff.mp hG).2.1
  have hBip := I.firstGraph_isBipartiteWith.isBipartite
  obtain ⟨hpart, _⟩ := I.partition_of_graphChar hG
  have ha0 := I.dualStar_nonneg_left M e.1.1
  have hh0 := I.dualStar_nonneg_right e.1.2
  rcases hpart e.1.1 with haf | has
  · obtain ⟨hm, hhm, hadjm⟩ := I.mem_firstApplicants_iff.mp haf
    have hmeq : I.matchedHouse hM e.1.1 = hm := (I.matchedHouse_eq_iff hM).mpr hadjm
    by_cases hef : e.1.2 ∈ I.firstHouses e.1.1
    · have hw1 : I.weight hM e = 1 := by
        rw [I.weight_eq_one_iff hM e, I.indiff_iff, hmeq]
        exact ⟨(I.mem_firstHouses_iff.mp hef).2 hm (I.mem_firstHouses_iff.mp hhm).1,
          (I.mem_firstHouses_iff.mp hhm).2 e.1.2 e.2⟩
      have hadjf : I.firstGraph.Adj (.inl e.1.1) (.inr e.1.2) :=
        I.firstGraph_adj_inl_inr_iff.mpr hef
      rcases hBip.isDMEven_or_isDMOdd_or_isDMUnreachable (.inl e.1.1) with hev | hod | hun
      · have hyh : I.dualStarH e.1.2 = 1 :=
          I.dualStarH_eq_one_iff.mpr (Or.inl (hBip.isDMOdd_of_isDMEven_adj hev hadjf))
        linarith
      · have hya : I.dualStarA M e.1.1 = 1 :=
          (I.dualStarA_eq_one_iff hG).mpr (Or.inl hod)
        linarith
      · have hnev : ¬ I.firstGraph.IsDMEven (.inr e.1.2) := fun hevh ↦
          (hBip.isDMUnreachable_iff (.inl e.1.1)).mp hun |>.2
            (hBip.isDMOdd_of_isDMEven_adj hevh hadjf.symm)
        have hyh : I.dualStarH e.1.2 = 1 :=
          (I.dualStarH_zero_or_one e.1.2).resolve_left (mt I.dualStarH_eq_zero_iff.mp hnev)
        linarith
    · have hw0 : I.weight hM e = 0 := by
        rw [I.weight_eq_zero_iff hM e, I.strictPref_iff, hmeq]
        refine ⟨(I.mem_firstHouses_iff.mp hhm).2 e.1.2 e.2, fun hge ↦ hef ?_⟩
        exact I.mem_firstHouses_iff.mpr ⟨e.2, fun h' hh' ↦
          I.weakPref_trans e.1.1 e.2 (I.mem_firstHouses_iff.mp hhm).1 hh' hge
            ((I.mem_firstHouses_iff.mp hhm).2 h' hh')⟩
      linarith
  · obtain ⟨hm, ⟨hhms, hhmf⟩, hadjm⟩ := I.mem_secondOnlyApplicants_iff.mp has
    have hmeq : I.matchedHouse hM e.1.1 = hm := (I.matchedHouse_eq_iff hM).mpr hadjm
    have hnverts : Sum.inl e.1.1 ∉ (I.firstMatching M).verts := by
      rw [I.inl_mem_verts_firstMatching_iff, I.mem_firstApplicants_iff]
      rintro ⟨h₁, hh₁, hadj₁⟩
      have h1eq : h₁ = hm := ((I.matchedHouse_eq_iff hM).mpr hadj₁).symm.trans hmeq
      exact hhmf (h1eq ▸ hh₁)
    have hev_a : I.firstGraph.IsDMEven (.inl e.1.1) :=
      isDMEven_iff.mpr ⟨I.firstMatching M, hMf, Subgraph.IsEvenVertex.of_notMem_verts hnverts⟩
    have hya : I.dualStarA M e.1.1 = 1 :=
      (I.dualStarA_eq_one_iff hG).mpr (Or.inr ⟨hev_a, has⟩)
    rcases I.weight_cases hM e with hw | hw | hw
    · linarith
    · linarith
    · have hsp : I.strictPref e.1.1 e.1.2 hm :=
        hmeq ▸ (I.weight_eq_two_iff hM e).mp hw
      have hnev_h : ¬ I.firstGraph.IsDMEven (.inr e.1.2) := fun hev_h ↦
        (I.strictPref_iff.mp hsp).2 ((I.mem_secondHouses_iff.mp hhms).2.2 e.1.2 e.2 hev_h)
      have hyh : I.dualStarH e.1.2 = 1 :=
        (I.dualStarH_zero_or_one e.1.2).resolve_left (mt I.dualStarH_eq_zero_iff.mp hnev_h)
      linarith

/-- Dual feasibility and objective value `|A|` of `y^*` under `GraphChar`. -/
theorem lem_dual_hat [Fintype A] [Fintype H] {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsLeftPerfectMatchingLPDualFeasible I.G (I.weight hG.isLeftPerfectMatching)
      (I.dualStarA M) I.dualStarH ∧
      dualCoverObj (I.dualStarA M) I.dualStarH = (Fintype.card A : ℝ) := by
  have hMf := (I.graphChar_iff.mp hG).2.1
  have hAB := I.firstGraph_isBipartiteWith
  have hBip := hAB.isBipartite
  refine ⟨isLeftPerfectMatchingLPDualFeasible_iff.mpr
    ⟨I.dualStar_nonneg_right, I.dualStar_edge_le hG⟩, ?_⟩
  have hU_A : Sum.inl '' {a : A | I.firstGraph.IsDMUnreachable (.inl a)} =
      {v : A ⊕ H | I.firstGraph.IsDMUnreachable v} ∩ Set.range Sum.inl := by
    ext v; cases v <;> simp
  have hU_H : Sum.inr '' {h : H | I.firstGraph.IsDMUnreachable (.inr h)} =
      {v : A ⊕ H | I.firstGraph.IsDMUnreachable v} ∩ Set.range Sum.inr := by
    ext v; cases v <;> simp
  have hcard_unreach : {a : A | I.firstGraph.IsDMUnreachable (.inl a)}.ncard =
      {h : H | I.firstGraph.IsDMUnreachable (.inr h)}.ncard := by
    rw [← Set.ncard_image_of_injective _ Sum.inl_injective, hU_A,
      hAB.ncard_isDMUnreachable_inter_left_eq_right, ← hU_H,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have hE_A : Sum.inl '' {a : A | I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.firstApplicants M} =
      {v : A ⊕ H | I.firstGraph.IsDMEven v} ∩ (I.firstMatching M).verts ∩ Set.range Sum.inl := by
    ext v; cases v with
    | inl a => simp [I.inl_mem_verts_firstMatching_iff, and_assoc]
    | inr h => simp
  have hO_H : Sum.inr '' {h : H | I.firstGraph.IsDMOdd (.inr h)} =
      {v : A ⊕ H | I.firstGraph.IsDMOdd v} ∩ Set.range Sum.inr := by
    ext v; cases v <;> simp
  have hcard_odd : {a : A | I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.firstApplicants M}.ncard =
      {h : H | I.firstGraph.IsDMOdd (.inr h)}.ncard := by
    rw [← Set.ncard_image_of_injective _ Sum.inl_injective, hE_A,
      ← hAB.ncard_isDMOdd_inter_right_eq_isDMEven_left hMf, ← hO_H,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have hsetA0 : {a : A | I.dualStarA M a = 0} =
      {a : A | I.firstGraph.IsDMUnreachable (.inl a)} ∪
        {a : A | I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.firstApplicants M} := by
    ext a; exact I.dualStarA_eq_zero_iff
  have hsetH1 : {h : H | I.dualStarH h = 1} =
      {h : H | I.firstGraph.IsDMOdd (.inr h)} ∪
        {h : H | I.firstGraph.IsDMUnreachable (.inr h)} := by
    ext h; exact I.dualStarH_eq_one_iff
  have hdisjA : Disjoint {a : A | I.firstGraph.IsDMUnreachable (.inl a)}
      {a : A | I.firstGraph.IsDMEven (.inl a) ∧ a ∈ I.firstApplicants M} :=
    Set.disjoint_left.mpr fun a hun ⟨hev, _⟩ ↦
      (hBip.isDMUnreachable_iff (.inl a)).mp hun |>.1 hev
  have hdisjH : Disjoint {h : H | I.firstGraph.IsDMOdd (.inr h)}
      {h : H | I.firstGraph.IsDMUnreachable (.inr h)} :=
    Set.disjoint_left.mpr fun h hod hun ↦
      (hBip.isDMUnreachable_iff (.inr h)).mp hun |>.2 hod
  have hA0_eq_H1 : {a : A | I.dualStarA M a = 0}.ncard = {h : H | I.dualStarH h = 1}.ncard := by
    rw [hsetA0, hsetH1, Set.ncard_union_eq hdisjA (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisjH (Set.toFinite _) (Set.toFinite _), hcard_unreach, hcard_odd,
      add_comm]
  obtain ⟨hsumA, htotA⟩ := sum_of_zero_or_one (I.dualStarA_zero_or_one M)
  obtain ⟨hsumH, _⟩ := sum_of_zero_or_one I.dualStarH_zero_or_one
  rw [dualCoverObj_def, hsumA, hsumH, ← hA0_eq_H1]
  exact_mod_cast htotA

/-- Direct proof that the graph-structural characterization implies the optimization-based
characterization in HAT, without using popularity. -/
theorem graphChar_imp_optChar [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hG : I.GraphChar M) : I.OptChar M := by
  let hM := hG.isLeftPerfectMatching
  obtain ⟨hpFeas, hpObj⟩ := I.lem_prime_hat hM
  obtain ⟨hdFeas, hdObj⟩ := I.lem_dual_hat hG
  have hpOpt := isLeftPerfectMatchingLPPrimalOptimal_of_complementary_slackness
    hpFeas hdFeas (hpObj.trans hdObj.symm)
  exact I.optChar_iff.mpr
    ⟨hM, (isMaxWeightAPerfectMatching_iff_primalOptimal I.isBipartite).mpr ⟨hM, hpOpt⟩⟩

/-- Under `GraphChar`, `(dualStarA M, dualStarH)` is a `{0, 1}` minimum `w_M`-vertex cover. -/
theorem cor_wcover_hat [Fintype A] [Fintype H] {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsMinWVertexCover I.G (I.weight hG.isLeftPerfectMatching) (I.dualStarA M) I.dualStarH ∧
      IsZeroOnePotentials (I.dualStarA M) I.dualStarH := by
  let hM := hG.isLeftPerfectMatching
  obtain ⟨_, hpObj⟩ := I.lem_prime_hat hM
  obtain ⟨hdFeas, hdObj⟩ := I.lem_dual_hat hG
  have hBipFeas : IsBipartiteMatchingLPDualFeasible I.G (I.weight hM)
      (I.dualStarA M) I.dualStarH :=
    isBipartiteMatchingLPDualFeasible_iff.mpr
      ⟨I.dualStar_nonneg_left M, hdFeas.nonneg_right, hdFeas.le_add⟩
  have hMin := isBipartiteMatchingLPDualOptimal_of_complementary_slackness
    (isBipartiteMatchingLPFeasible_matchingIndicator hM.isMatching)
    hBipFeas (hpObj.trans hdObj.symm)
  exact ⟨isMinWVertexCover_iff.mpr hMin, I.isZeroOnePotentials_dualStar M⟩

/-- Under `GraphChar`, the dual LP for `(G, w_M)` admits a `{0, 1}` optimal solution. -/
theorem cor_hat [Fintype A] [Fintype H] {M : I.G.Subgraph} (hG : I.GraphChar M) :
    ∃ (yA : A → ℝ) (yH : H → ℝ),
      IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hG.isLeftPerfectMatching) yA yH ∧
        IsZeroOnePotentials yA yH := by
  let hM := hG.isLeftPerfectMatching
  obtain ⟨hpFeas, hpObj⟩ := I.lem_prime_hat hM
  obtain ⟨hdFeas, hdObj⟩ := I.lem_dual_hat hG
  exact ⟨I.dualStarA M, I.dualStarH,
    isLeftPerfectMatchingLPDualOptimal_of_complementary_slackness
      hpFeas hdFeas (hpObj.trans hdObj.symm),
    I.isZeroOnePotentials_dualStar M⟩

end GraphImpOpt

/-! ### 2. Subsection 4.2: Deriving `GraphChar` from `OptChar` -/

section OptImpGraph
variable {A H : Type*} (I : HouseAllocationTies A H)

private lemma hat_complementary_slackness [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH) :
    (∀ (a : A) (h : H), M.Adj (.inl a) (.inr h) → yA a + yH h = 1) ∧
      (∀ h : H, Sum.inr h ∉ M.verts → yH h = 0) := by
  have hpOpt := ((isMaxWeightAPerfectMatching_iff_primalOptimal I.isBipartite).mp hOpt).2
  obtain ⟨yA₀, yH₀, hy₀, hgap₀⟩ := exists_isLeftPerfectMatchingLPDualOptimal_of_primalOptimal hpOpt
  have hdEq : dualCoverObj yA yH = dualCoverObj yA₀ yH₀ :=
    le_antisymm (hy.le_obj hy₀.feasible) (hy₀.le_obj hy.feasible)
  obtain ⟨hcs1, hcs2⟩ := (leftPerfectMatchingLP_complementary_slackness_iff
    hpOpt.feasible hy.feasible).mp (hgap₀.trans hdEq.symm)
  refine ⟨fun a h hm ↦ ?_, fun h hnm ↦ ?_⟩
  · let e : BipartiteEdge I.G := ⟨(a, h), M.adj_sub hm⟩
    have hx1 : matchingIndicator I.G M e = 1 := matchingIndicator_eq_one_iff.mpr hm
    have hw1 : I.weight hM e = 1 := I.weight_on_matched_edge hM e hm
    have h0 := hcs1 e
    rw [hx1, mul_one, hw1] at h0
    linarith
  · have hr0 := (rightIncidentSum_matchingIndicator I.isBipartite hM.isMatching h).2 hnm
    have h0 := hcs2 h
    rw [hr0, sub_zero, one_mul] at h0
    exact h0

private lemma exists_applicant_of_inr_mem_verts {M : I.G.Subgraph} (hM : M.IsMatching) {h : H}
    (hmem : Sum.inr h ∈ M.verts) : ∃ a : A, M.Adj (.inl a) (.inr h) := by
  obtain ⟨w, hw, _⟩ := hM hmem
  rcases I.isBipartite.mem_of_adj (M.adj_sub hw) with ⟨⟨_, ha⟩, _⟩ | ⟨_, ⟨a, rfl⟩⟩
  · cases ha
  · exact ⟨a, hw.symm⟩

/-- Every integral optimal dual solution `(yA, yH)` for a maximum-weight `A`-perfect matching `M`
in `(G, w_M)` takes values in `{0, 1}`. -/
theorem lem_y01_hat [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) :
    IsZeroOnePotentials yA yH := by
  obtain ⟨hcs_edge, hcs_house⟩ := I.hat_complementary_slackness hM hOpt hy
  obtain ⟨hintA, _⟩ := isIntegralPotentials_iff.mp hint
  have hyA_le_one : ∀ a : A, yA a ≤ 1 := fun a ↦ by
    have hsum := hcs_edge a (I.matchedHouse hM a) (I.m_adj_matchedHouse hM a)
    have hh0 := hy.feasible.nonneg_right (I.matchedHouse hM a)
    linarith
  have hnonLast : ∀ a : A, I.matchedHouse hM a ≠ I.lastResort a → yA a = 0 ∨ yA a = 1 := by
    intro a hne
    have hnm : Sum.inr (I.lastResort a) ∉ M.verts := fun hmem ↦ by
      obtain ⟨a', hadj'⟩ := I.exists_applicant_of_inr_mem_verts hM.isMatching hmem
      have ha' : a' = a := (I.adj_lastResort_iff a' a).mp (M.adj_sub hadj')
      subst ha'
      exact hne ((I.matchedHouse_eq_iff hM).mpr hadj')
    have hyl0 : yH (I.lastResort a) = 0 := hcs_house (I.lastResort a) hnm
    let el : BipartiteEdge I.G := ⟨(a, I.lastResort a), I.adj_lastResort a⟩
    have hwl0 : I.weight hM el = 0 := (I.weight_eq_zero_iff hM el).mpr
      (I.strictPref_iff.mpr (I.strictPref_lastResort a (I.g_adj_matchedHouse hM a) hne))
    have hle := hy.feasible.le_add el
    change I.weight hM el ≤ yA a + yH (I.lastResort a) at hle
    have hyA_ge : 0 ≤ yA a := by linarith
    have hyA_le := hyA_le_one a
    obtain ⟨k, hk⟩ := hintA a
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hyA_ge : (0 : ℝ) ≤ (k : ℝ))
    have hk1 : k ≤ 1 := by exact_mod_cast (hk ▸ hyA_le : (k : ℝ) ≤ (1 : ℝ))
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl <;> simp [hk]
  have hyA_01 : ∀ a : A, yA a = 0 ∨ yA a = 1 := fun a ↦ by
    by_cases hne : I.matchedHouse hM a ≠ I.lastResort a
    · exact hnonLast a hne
    · push Not at hne
      obtain ⟨h', hne', hadj'⟩ := I.exists_nonLastResort_adj a
      let e' : BipartiteEdge I.G := ⟨(a, h'), hadj'⟩
      have hw2 : I.weight hM e' = 2 := by
        rw [I.weight_eq_two_iff hM e', hne, I.strictPref_iff]
        exact I.strictPref_lastResort a hadj' hne'
      have hle := hy.feasible.le_add e'
      change I.weight hM e' ≤ yA a + yH h' at hle
      have hyA_le := hyA_le_one a
      have hyh_ge : 1 ≤ yH h' := by linarith
      have hmem' : Sum.inr h' ∈ M.verts := by
        by_contra hnm
        linarith [hcs_house h' hnm]
      obtain ⟨a', hadja'⟩ := I.exists_applicant_of_inr_mem_verts hM.isMatching hmem'
      have hne_a' : I.matchedHouse hM a' ≠ I.lastResort a' := by
        rw [(I.matchedHouse_eq_iff hM).mpr hadja']
        intro heq
        have haa' : a = a' := (I.adj_lastResort_iff a a').mp (heq ▸ hadj')
        exact hne' (haa' ▸ heq)
      have hsum' := hcs_edge a' h' hadja'
      rcases hnonLast a' hne_a' with ha'0 | ha'1
      · right; linarith
      · exfalso; linarith
  refine isZeroOnePotentials_iff.mpr ⟨hyA_01, fun h ↦ ?_⟩
  by_cases hmem : Sum.inr h ∈ M.verts
  · obtain ⟨a, hadj⟩ := I.exists_applicant_of_inr_mem_verts hM.isMatching hmem
    have hsum := hcs_edge a h hadj
    rcases hyA_01 a with ha0 | ha1
    · right; linarith
    · left; linarith
  · exact Or.inl (hcs_house h hmem)

/-- Matching bijection between `A_0 = {a | yA a = 0}` and `H_1 = {h | yH h = 1}`. -/
theorem lem_a0_h1 [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ}
    (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH) :
    (∀ a : A, yA a = 0 → yH (I.matchedHouse hM a) = 1) ∧
      (∀ h : H, yH h = 1 → ∃ a : A, yA a = 0 ∧ M.Adj (.inl a) (.inr h)) ∧
      {a : A | yA a = 0}.ncard = {h : H | yH h = 1}.ncard := by
  obtain ⟨hcs_edge, hcs_house⟩ := I.hat_complementary_slackness hM hOpt hy
  have hp1 : ∀ a : A, yA a = 0 → yH (I.matchedHouse hM a) = 1 := fun a ha0 ↦ by
    linarith [hcs_edge a (I.matchedHouse hM a) (I.m_adj_matchedHouse hM a)]
  have hp2 : ∀ h : H, yH h = 1 → ∃ a : A, yA a = 0 ∧ M.Adj (.inl a) (.inr h) := fun h hh1 ↦ by
    have hmem : Sum.inr h ∈ M.verts := by
      by_contra hnm; linarith [hcs_house h hnm]
    obtain ⟨a, hadj⟩ := I.exists_applicant_of_inr_mem_verts hM.isMatching hmem
    exact ⟨a, by linarith [hcs_edge a h hadj], hadj⟩
  refine ⟨hp1, hp2, ?_⟩
  let φ : {a : A | yA a = 0} → {h : H | yH h = 1} :=
    fun ⟨a, ha⟩ ↦ ⟨I.matchedHouse hM a, hp1 a ha⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ heq ↦ Subtype.ext ?_, fun ⟨h, hh⟩ ↦ ?_⟩
    · have hm₁ := I.m_adj_matchedHouse hM a₁
      have hm₂ := I.m_adj_matchedHouse hM a₂
      have hval : I.matchedHouse hM a₁ = I.matchedHouse hM a₂ := congrArg Subtype.val heq
      rw [← hval] at hm₂
      exact Sum.inl.inj (hM.isMatching.eq_of_adj_left hm₁.symm hm₂.symm)
    · obtain ⟨a, ha0, hadj⟩ := hp2 h hh
      exact ⟨⟨a, ha0⟩, Subtype.ext ((I.matchedHouse_eq_iff hM).mpr hadj)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective φ hbij)

/-- Every applicant `a ∈ A_0` is matched to a first-choice house `M(a) ∈ f(a)`. -/
theorem lem_a0_hat [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) {a : A} (ha0 : yA a = 0) :
    I.matchedHouse hM a ∈ I.firstHouses a := by
  obtain ⟨_, hyH_01⟩ := isZeroOnePotentials_iff.mp (I.lem_y01_hat hM hOpt hy hint)
  refine I.mem_firstHouses_iff.mpr ⟨I.g_adj_matchedHouse hM a, fun h hadj ↦ ?_⟩
  let e : BipartiteEdge I.G := ⟨(a, h), hadj⟩
  have hle := hy.feasible.le_add e
  change I.weight hM e ≤ yA a + yH h at hle
  have hyh_le : yH h ≤ 1 := by rcases hyH_01 h with h0 | h1 <;> linarith
  have hw_le : I.weight hM e ≤ 1 := by linarith
  by_contra hnw
  have hsp : I.strictPref a h (I.matchedHouse hM a) :=
    I.strictPref_iff.mpr
      ⟨(I.weakPref_total a hadj (I.g_adj_matchedHouse hM a)).resolve_right hnw, hnw⟩
  have hw2 : I.weight hM e = 2 := (I.weight_eq_two_iff hM e).mpr hsp
  linarith

/-- Subset `A_1' = {a ∈ A_1 | f(a) ∩ H_0 ≠ ∅}` of `A_1`. -/
def a1Prime (yA : A → ℝ) (yH : H → ℝ) : Set A :=
  {a : A | yA a = 1 ∧ ∃ h ∈ I.firstHouses a, yH h = 0}

lemma a1Prime_def (yA : A → ℝ) (yH : H → ℝ) :
    I.a1Prime yA yH = {a : A | yA a = 1 ∧ ∃ h ∈ I.firstHouses a, yH h = 0} := by
  rw [a1Prime]

@[simp, grind =] lemma mem_a1Prime_iff {yA : A → ℝ} {yH : H → ℝ} {a : A} :
    a ∈ I.a1Prime yA yH ↔ yA a = 1 ∧ ∃ h ∈ I.firstHouses a, yH h = 0 := by
  rw [a1Prime]; rfl

/-- `A_1' ∪ H_1` forms a vertex cover of `G_f`. -/
theorem lem_cover_hat [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) :
    I.firstGraph.IsVertexCover
      ((Sum.inl '' I.a1Prime yA yH) ∪ (Sum.inr '' {h : H | yH h = 1})) := by
  obtain ⟨hyA_01, hyH_01⟩ := isZeroOnePotentials_iff.mp (I.lem_y01_hat hM hOpt hy hint)
  have hedge : ∀ (a : A) (h : H), h ∈ I.firstHouses a → a ∈ I.a1Prime yA yH ∨ yH h = 1 := by
    intro a h hhf
    rcases hyH_01 h with hh0 | hh1
    · rcases hyA_01 a with ha0 | ha1
      · exfalso
        have hmf := I.lem_a0_hat hM hOpt hy hint ha0
        let e : BipartiteEdge I.G := ⟨(a, h), (I.mem_firstHouses_iff.mp hhf).1⟩
        have hw1 : I.weight hM e = 1 := by
          rw [I.weight_eq_one_iff hM e, I.indiff_iff]
          exact ⟨(I.mem_firstHouses_iff.mp hhf).2 _ (I.g_adj_matchedHouse hM a),
            (I.mem_firstHouses_iff.mp hmf).2 h (I.mem_firstHouses_iff.mp hhf).1⟩
        have hle := hy.feasible.le_add e
        change I.weight hM e ≤ yA a + yH h at hle
        linarith
      · exact Or.inl (I.mem_a1Prime_iff.mpr ⟨ha1, h, hhf, hh0⟩)
    · exact Or.inr hh1
  rintro (a | h) (a' | h') hadj
  · exact absurd hadj (I.firstGraph_not_adj_inl_inl a a')
  · rcases hedge a h' (I.firstGraph_adj_inl_inr_iff.mp hadj) with ha1 | hh1
    · exact Or.inl (Or.inl ⟨a, ha1, rfl⟩)
    · exact Or.inr (Or.inr ⟨h', hh1, rfl⟩)
  · rcases hedge a' h (I.firstGraph_adj_inr_inl_iff.mp hadj) with ha1 | hh1
    · exact Or.inr (Or.inl ⟨a', ha1, rfl⟩)
    · exact Or.inl (Or.inr ⟨h, hh1, rfl⟩)
  · exact absurd hadj (I.firstGraph_not_adj_inr_inr h h')

private lemma matchedHouse_mem_firstHouses_iff [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) (a : A) :
    I.matchedHouse hM a ∈ I.firstHouses a ↔ yA a = 0 ∨ a ∈ I.a1Prime yA yH := by
  obtain ⟨hcs_edge, _⟩ := I.hat_complementary_slackness hM hOpt hy
  obtain ⟨hyA_01, _⟩ := isZeroOnePotentials_iff.mp (I.lem_y01_hat hM hOpt hy hint)
  refine ⟨fun hmf ↦ ?_, fun h ↦ ?_⟩
  · rcases hyA_01 a with ha0 | ha1
    · exact Or.inl ha0
    · have hyh0 : yH (I.matchedHouse hM a) = 0 := by
        linarith [hcs_edge a (I.matchedHouse hM a) (I.m_adj_matchedHouse hM a)]
      exact Or.inr (I.mem_a1Prime_iff.mpr ⟨ha1, I.matchedHouse hM a, hmf, hyh0⟩)
  · rcases h with ha0 | ha1p
    · exact I.lem_a0_hat hM hOpt hy hint ha0
    · obtain ⟨ha1, h, hhf, hh0⟩ := I.mem_a1Prime_iff.mp ha1p
      let e : BipartiteEdge I.G := ⟨(a, h), (I.mem_firstHouses_iff.mp hhf).1⟩
      have hle := hy.feasible.le_add e
      change I.weight hM e ≤ yA a + yH h at hle
      have hw_le : I.weight hM e ≤ 1 := by linarith
      have hw_ne0 : I.weight hM e ≠ 0 := by
        intro hw0
        have hsp := I.strictPref_iff.mp ((I.weight_eq_zero_iff hM e).mp hw0)
        exact hsp.2 ((I.mem_firstHouses_iff.mp hhf).2 _ (I.g_adj_matchedHouse hM a))
      have hw1 : I.weight hM e = 1 := by
        rcases I.weight_cases hM e with h0 | h1 | h2
        · exact absurd h0 hw_ne0
        · exact h1
        · linarith
      have hind := I.indiff_iff.mp ((I.weight_eq_one_iff hM e).mp hw1)
      refine I.mem_firstHouses_iff.mpr ⟨I.g_adj_matchedHouse hM a, fun h' hh' ↦ ?_⟩
      exact I.weakPref_trans a (I.g_adj_matchedHouse hM a) (I.mem_firstHouses_iff.mp hhf).1 hh'
        hind.2 ((I.mem_firstHouses_iff.mp hhf).2 h' hh')

private lemma ncard_edgeSet_le_of_isVertexCover {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hCfin : C.Finite) (hcov : G.IsVertexCover C) {N : G.Subgraph} (hN : N.IsMatching)
    (hNfin : N.edgeSet.Finite) : N.edgeSet.ncard ≤ C.ncard := by
  classical
  let _ : Fintype C := hCfin.fintype
  let _ : Fintype N.edgeSet := hNfin.fintype
  let f : N.edgeSet → C := fun ⟨e, he⟩ ↦
    if h1 : e.out.1 ∈ C then ⟨e.out.1, h1⟩
    else
      have heG : G.Adj e.out.1 e.out.2 := by
        rw [← G.mem_edgeSet, Sym2.mk_fst_out_snd_out e]; exact N.edgeSet_subset he
      ⟨e.out.2, (hcov heG).resolve_left h1⟩
  have hf_mem : ∀ e : N.edgeSet, (f e : V) ∈ (e.1 : Sym2 V) := fun ⟨e, _⟩ ↦ by
    dsimp only [f]; split_ifs; exacts [Sym2.out_fst_mem e, Sym2.out_snd_mem e]
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    obtain ⟨z, hz₁, hz₂⟩ : ∃ z : V, z ∈ (e₁ : Sym2 V) ∧ z ∈ (e₂ : Sym2 V) :=
      ⟨_, hf_mem ⟨e₁, he₁⟩, congrArg Subtype.val heq ▸ hf_mem ⟨e₂, he₂⟩⟩
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have ha₁ : N.Adj a₁ b₁ := he₁
    have ha₂ : N.Adj a₂ b₂ := he₂
    refine Subtype.ext ?_
    change s(a₁, b₁) = s(a₂, b₂)
    simp only [Sym2.mem_iff] at hz₁ hz₂
    rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2
    · have hb : b₁ = b₂ := hN.eq_of_adj_left (h1.symm ▸ ha₁) (h2.symm ▸ ha₂)
      rw [← h1, ← h2, hb]
    · have hb : b₁ = a₂ := hN.eq_of_adj_left (h1.symm ▸ ha₁) (h2.symm ▸ ha₂.symm)
      rw [← h1, ← h2, hb, Sym2.eq_swap]
    · have hb : a₁ = b₂ := hN.eq_of_adj_left (h1.symm ▸ ha₁.symm) (h2.symm ▸ ha₂)
      rw [← h1, ← h2, hb, Sym2.eq_swap]
    · have hb : a₁ = a₂ := hN.eq_of_adj_left (h1.symm ▸ ha₁.symm) (h2.symm ▸ ha₂.symm)
      rw [← h1, ← h2, hb]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf_inj

/-- Tight cardinality identity `|M_f| = |A_1'| + |H_1|` and maximality of `M_f` in `G_f`. -/
theorem lem_mf_hat [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) :
    (I.firstMatching M).edgeSet.ncard = (I.a1Prime yA yH).ncard + {h : H | yH h = 1}.ncard ∧
      (I.firstMatching M).IsMaxMatching := by
  let S : Set A := {a : A | I.matchedHouse hM a ∈ I.firstHouses a}
  let ψ : S → (I.firstMatching M).edgeSet := fun ⟨a, ha⟩ ↦
    ⟨s(.inl a, .inr (I.matchedHouse hM a)),
      I.firstMatching_adj_iff.mpr ⟨I.m_adj_matchedHouse hM a, I.firstGraph_adj_inl_inr_iff.mpr ha⟩⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ heq ↦ Subtype.ext ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs := Sym2.eq_iff.mp (congrArg Subtype.val heq)
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inl.inj h1
      · cases h1
    · induction e using Sym2.ind with | _ x y =>
      obtain ⟨hMx, hfx⟩ := I.firstMatching_adj_iff.mp (he : (I.firstMatching M).Adj x y)
      rcases I.firstGraph_isBipartiteWith.mem_of_adj hfx with
        ⟨⟨a, rfl⟩, ⟨h, rfl⟩⟩ | ⟨⟨h, rfl⟩, ⟨a, rfl⟩⟩
      · have hm : I.matchedHouse hM a = h := (I.matchedHouse_eq_iff hM).mpr hMx
        have haS : a ∈ S := by
          change I.matchedHouse hM a ∈ I.firstHouses a
          rw [hm]
          exact I.firstGraph_adj_inl_inr_iff.mp hfx
        exact ⟨⟨a, haS⟩, Subtype.ext (by simp [ψ, hm])⟩
      · have hm : I.matchedHouse hM a = h := (I.matchedHouse_eq_iff hM).mpr hMx.symm
        have haS : a ∈ S := by
          change I.matchedHouse hM a ∈ I.firstHouses a
          rw [hm]
          exact I.firstGraph_adj_inl_inr_iff.mp hfx.symm
        exact ⟨⟨a, haS⟩, Subtype.ext (by simp [ψ, hm, Sym2.eq_swap])⟩
  have hcard_S : (I.firstMatching M).edgeSet.ncard = S.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm
  have hS_eq : S = {a : A | yA a = 0} ∪ I.a1Prime yA yH :=
    Set.ext (I.matchedHouse_mem_firstHouses_iff hM hOpt hy hint)
  have hdisj : Disjoint {a : A | yA a = 0} (I.a1Prime yA yH) :=
    Set.disjoint_left.mpr fun a ha0 ha1 ↦ by
      change yA a = 0 at ha0
      linarith [(I.mem_a1Prime_iff.mp ha1).1]
  have hA0H1 := (I.lem_a0_h1 hM hOpt hy).2.2
  have hcard_Mf : (I.firstMatching M).edgeSet.ncard =
      (I.a1Prime yA yH).ncard + {h : H | yH h = 1}.ncard := by
    rw [hcard_S, hS_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA0H1,
      add_comm]
  refine ⟨hcard_Mf, Subgraph.isMaxMatching_iff.mpr
    ⟨I.firstMatching_isMatching hM.isMatching, Set.toFinite _, fun M' hM' hM'fin ↦ ?_⟩⟩
  let C : Set (A ⊕ H) := (Sum.inl '' I.a1Prime yA yH) ∪ (Sum.inr '' {h : H | yH h = 1})
  have hdisjC : Disjoint (Sum.inl '' I.a1Prime yA yH) (Sum.inr '' {h : H | yH h = 1}) :=
    Set.disjoint_left.mpr (by rintro _ ⟨a, _, rfl⟩ ⟨h, _, hh⟩; cases hh)
  have hcardC : C.ncard = (I.firstMatching M).edgeSet.ncard := by
    rw [Set.ncard_union_eq hdisjC (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, hcard_Mf]
  have hle := ncard_edgeSet_le_of_isVertexCover (Set.toFinite C)
    (I.lem_cover_hat hM hOpt hy hint) hM' hM'fin
  omega

private lemma walk_start_of_end_inr_aux {x y : A ⊕ H} (q : I.firstGraph.Walk x y)
    (hy : ∃ h : H, y = .inr h) :
    (Even q.length → ∃ h₀ : H, x = .inr h₀) ∧ (Odd q.length → ∃ a₀ : A, x = .inl a₀) := by
  induction q with
  | nil => exact ⟨fun _ ↦ hy, fun hodd ↦ absurd hodd (by simp)⟩
  | @cons u v _ huv r ih =>
    have ih' := ih hy
    refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
    · rw [Walk.length_cons, Nat.even_add_one] at hev
      obtain ⟨a₀, rfl⟩ := ih'.2 (Nat.not_even_iff_odd.mp hev)
      cases u with
      | inl a' => exact absurd huv (I.firstGraph_not_adj_inl_inl a' a₀)
      | inr h₀ => exact ⟨h₀, rfl⟩
    · rw [Walk.length_cons, Nat.odd_add_one] at hod
      obtain ⟨h₀, rfl⟩ := ih'.1 (Nat.not_odd_iff_even.mp hod)
      cases u with
      | inl a₀ => exact ⟨a₀, rfl⟩
      | inr h' => exact absurd huv (I.firstGraph_not_adj_inr_inr h' h₀)

private lemma walk_start_of_end_inr {x : A ⊕ H} {h : H} (q : I.firstGraph.Walk x (.inr h)) :
    (Even q.length → ∃ h₀ : H, x = .inr h₀) ∧ (Odd q.length → ∃ a₀ : A, x = .inl a₀) :=
  I.walk_start_of_end_inr_aux q ⟨h, rfl⟩

/-- Every applicant `a ∈ A_1` is matched to a house in `f(a) ∪ s(a)`. -/
theorem lem_a1_hat [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hOpt : IsMaxWeightAPerfectMatching I.G (I.weight hM) M)
    {yA : A → ℝ} {yH : H → ℝ} (hy : IsLeftPerfectMatchingLPDualOptimal I.G (I.weight hM) yA yH)
    (hint : IsIntegralPotentials yA yH) {a : A} (ha1 : yA a = 1) :
    I.matchedHouse hM a ∈ I.firstHouses a ∪ I.secondHouses a := by
  by_cases ha1p : a ∈ I.a1Prime yA yH
  · exact Or.inl ((I.matchedHouse_mem_firstHouses_iff hM hOpt hy hint a).mpr (Or.inr ha1p))
  · refine Or.inr (I.mem_secondHouses_iff.mpr ⟨I.g_adj_matchedHouse hM a, ?_, ?_⟩)
    · have hMf := (I.lem_mf_hat hM hOpt hy hint).2
      have hnm : Sum.inr (I.matchedHouse hM a) ∉ (I.firstMatching M).verts := by
        rw [I.mem_verts_firstMatching_iff]
        rintro ⟨w, hMw, hfw⟩
        cases w with
        | inl a' =>
          have ha' : a' = a := Sum.inl.inj
            (hM.isMatching.eq_of_adj_left hMw (I.m_adj_matchedHouse hM a).symm)
          subst a'
          have hmemf := I.firstGraph_adj_inr_inl_iff.mp hfw
          rcases (I.matchedHouse_mem_firstHouses_iff hM hOpt hy hint a).mp hmemf with ha0 | hp
          · linarith
          · exact ha1p hp
        | inr h' => exact I.firstGraph_not_adj_inr_inr _ _ hfw
      exact isDMEven_iff.mpr ⟨I.firstMatching M, hMf, Subgraph.IsEvenVertex.of_notMem_verts hnm⟩
    · intro h hadj hev_h
      by_contra hnw
      obtain ⟨hcs_edge, _⟩ := I.hat_complementary_slackness hM hOpt hy
      obtain ⟨hyA_01, hyH_01⟩ := isZeroOnePotentials_iff.mp (I.lem_y01_hat hM hOpt hy hint)
      have hMf := (I.lem_mf_hat hM hOpt hy hint).2
      have hsp : I.strictPref a h (I.matchedHouse hM a) :=
        I.strictPref_iff.mpr
          ⟨(I.weakPref_total a hadj (I.g_adj_matchedHouse hM a)).resolve_right hnw, hnw⟩
      let e : BipartiteEdge I.G := ⟨(a, h), hadj⟩
      have hw2 : I.weight hM e = 2 := (I.weight_eq_two_iff hM e).mpr hsp
      have hle := hy.feasible.le_add e
      change I.weight hM e ≤ yA a + yH h at hle
      have hyh1 : yH h = 1 := (hyH_01 h).resolve_left (by linarith)
      have hev_Mf : (I.firstMatching M).IsEvenVertex (.inr h) :=
        (I.firstGraph_isBipartiteWith.isBipartite.isDMEven_iff_of_isMaxMatching hMf
          (.inr h)).mp hev_h
      obtain ⟨u, hu, p, _, halt, heven⟩ := Subgraph.isEvenVertex_iff.mp hev_Mf
      obtain ⟨h₀, rfl⟩ := (I.walk_start_of_end_inr p).1 heven
      have hyh0 : yH h₀ = 0 := by
        rcases hyH_01 h₀ with hh0 | hh1
        · exact hh0
        · obtain ⟨a₀, ha₀0, hadj₀⟩ := (I.lem_a0_h1 hM hOpt hy).2.1 h₀ hh1
          have hmf₀ : h₀ ∈ I.firstHouses a₀ :=
            (I.matchedHouse_eq_iff hM).mpr hadj₀ ▸ I.lem_a0_hat hM hOpt hy hint ha₀0
          exact absurd (I.mem_verts_firstMatching_iff.mpr
            ⟨.inl a₀, hadj₀.symm, I.firstGraph_adj_inr_inl_iff.mpr hmf₀⟩) hu
      have hstep : ∀ i : ℕ, 2 * i ≤ p.length →
          ∃ hi : H, p.getVert (2 * i) = .inr hi ∧ yH hi = 0 := by
        intro i
        induction i with
        | zero => exact fun _ ↦ ⟨h₀, by simp, hyh0⟩
        | succ k ih =>
          intro hle_k
          obtain ⟨hk, hvk, hyhk⟩ := ih (by omega)
          have hadj1 : I.firstGraph.Adj (.inr hk) (p.getVert (2 * k + 1)) :=
            hvk ▸ p.adj_getVert_succ (by omega)
          have hex_a : ∃ ak : A, p.getVert (2 * k + 1) = .inl ak ∧ hk ∈ I.firstHouses ak := by
            rcases h : p.getVert (2 * k + 1) with ak | h'
            · rw [h] at hadj1; exact ⟨ak, rfl, I.firstGraph_adj_inr_inl_iff.mp hadj1⟩
            · rw [h] at hadj1; exact absurd hadj1 (I.firstGraph_not_adj_inr_inr _ _)
          obtain ⟨ak, hvak, hhk_f⟩ := hex_a
          have hadj2 : (I.firstMatching M).Adj (.inl ak) (p.getVert (2 * (k + 1))) := by
            have hodd_step := halt.adj_of_odd (i := 2 * k + 1) (by omega) ⟨k, rfl⟩
            rwa [hvak] at hodd_step
          obtain ⟨hM_ak, hf_ak⟩ := I.firstMatching_adj_iff.mp hadj2
          have hex_h : ∃ hk1 : H, p.getVert (2 * (k + 1)) = .inr hk1 ∧
              M.Adj (.inl ak) (.inr hk1) ∧ hk1 ∈ I.firstHouses ak := by
            rcases h : p.getVert (2 * (k + 1)) with a' | hk1
            · rw [h] at hf_ak; exact absurd hf_ak (I.firstGraph_not_adj_inl_inl _ _)
            · rw [h] at hM_ak hf_ak
              exact ⟨hk1, rfl, hM_ak, I.firstGraph_adj_inl_inr_iff.mp hf_ak⟩
          obtain ⟨hk1, hvhk1, hMak1, hhk1_f⟩ := hex_h
          have hm_eq : I.matchedHouse hM ak = hk1 := (I.matchedHouse_eq_iff hM).mpr hMak1
          let ek : BipartiteEdge I.G := ⟨(ak, hk), (I.mem_firstHouses_iff.mp hhk_f).1⟩
          have hwk1 : I.weight hM ek = 1 := by
            rw [I.weight_eq_one_iff hM ek, I.indiff_iff, hm_eq]
            exact ⟨(I.mem_firstHouses_iff.mp hhk_f).2 hk1 (I.mem_firstHouses_iff.mp hhk1_f).1,
              (I.mem_firstHouses_iff.mp hhk1_f).2 hk (I.mem_firstHouses_iff.mp hhk_f).1⟩
          have hlek := hy.feasible.le_add ek
          change I.weight hM ek ≤ yA ak + yH hk at hlek
          have hyak1 : yA ak = 1 := (hyA_01 ak).resolve_left (by linarith)
          have hyhk1 : yH hk1 = 0 := by linarith [hcs_edge ak hk1 hMak1]
          exact ⟨hk1, hvhk1, hyhk1⟩
      obtain ⟨K, hK⟩ := heven
      have hlen2K : 2 * K = p.length := by omega
      obtain ⟨hK', hvK', hyhK'⟩ := hstep K hlen2K.le
      rw [hlen2K, Walk.getVert_length] at hvK'
      cases Sum.inr.inj hvK'
      linarith

/-- Direct proof that the optimization-based characterization implies the graph-structural
characterization in HAT, without using popularity. -/
theorem optChar_imp_graphChar [Fintype A] [Fintype H] {M : I.G.Subgraph}
    (hO : I.OptChar M) : I.GraphChar M := by
  obtain ⟨hM, hOpt⟩ := I.optChar_iff.mp hO
  have hfeas : ∃ x, IsLeftPerfectMatchingLPFeasible I.G x :=
    ⟨_, isLeftPerfectMatchingLPFeasible_matchingIndicator I.isBipartite hM⟩
  obtain ⟨yAZ, yHZ, hyDual⟩ := exists_int_isLeftPerfectMatchingLPDualOptimal I.G
    (I.weightZ hM) hfeas
  have hw_eq : (fun e : BipartiteEdge I.G ↦ (I.weightZ hM e : ℝ)) = I.weight hM :=
    funext fun e ↦ (I.weight_eq_coe_weightZ hM e).symm
  rw [hw_eq] at hyDual
  let yA : A → ℝ := fun a ↦ (yAZ a : ℝ)
  let yH : H → ℝ := fun h ↦ (yHZ h : ℝ)
  have hint : IsIntegralPotentials yA yH :=
    isIntegralPotentials_iff.mpr ⟨fun a ↦ ⟨yAZ a, rfl⟩, fun h ↦ ⟨yHZ h, rfl⟩⟩
  obtain ⟨hyA_01, _⟩ := isZeroOnePotentials_iff.mp (I.lem_y01_hat hM hOpt hyDual hint)
  refine I.graphChar_iff.mpr ⟨hM.isMatching, (I.lem_mf_hat hM hOpt hyDual hint).2, fun a ↦ ?_⟩
  rcases hyA_01 a with ha0 | ha1
  · exact ⟨I.matchedHouse hM a, Or.inl (I.lem_a0_hat hM hOpt hyDual hint ha0),
      I.m_adj_matchedHouse hM a⟩
  · exact ⟨I.matchedHouse hM a, I.lem_a1_hat hM hOpt hyDual hint ha1,
      I.m_adj_matchedHouse hM a⟩

/-- Direct equivalence `GraphChar ↔ OptChar` for the HAT problem, proved purely via LP duality
and Dulmage–Mendelsohn structure without referencing popularity. -/
theorem graphChar_iff_optChar [Fintype A] [Fintype H] {M : I.G.Subgraph} :
    I.GraphChar M ↔ I.OptChar M :=
  ⟨I.graphChar_imp_optChar, I.optChar_imp_graphChar⟩

end OptImpGraph

/-! ### 3. Section 2.3: Popularity Characterizations (`thm_opt_hat`, `thm_graph_hat`) -/

section Popularity
variable {A H : Type*} (I : HouseAllocationTies A H)

lemma voteDiff_anticomm [Fintype A] {M N : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hN : IsLeftPerfectMatching I.G N) :
    I.voteDiff hN hM = - I.voteDiff hM hN := by
  classical
  rw [I.voteDiff_eq hN hM, I.voteDiff_eq hM hN]; ring

/-- Exact identity relating `w_M(N)` to `|A| - Δ(M, N)` for `A`-perfect matchings `M` and `N`. -/
theorem matchingEdgeWeight_eq_card_sub_voteDiff [Fintype A] [Fintype H] {M N : I.G.Subgraph}
    (hM : IsLeftPerfectMatching I.G M) (hN : IsLeftPerfectMatching I.G N) :
    matchingEdgeWeight I.G (I.weight hM) N =
      (Fintype.card A : ℝ) - (I.voteDiff hM hN : ℝ) := by
  classical
  rw [matchingEdgeWeight_def, matchingWeight_def, I.voteDiff_eq hM hN]
  have hrow : ∀ a : A,
      (@Finset.sum H ℝ _ Finset.univ fun h ↦
        @dite ℝ (I.G.Adj (.inl a) (.inr h)) (Classical.propDecidable _)
          (fun hadj ↦ I.weight hM ⟨(a, h), hadj⟩ *
            matchingIndicator I.G N ⟨(a, h), hadj⟩) (fun _ ↦ 0)) =
      I.weight hM ⟨(a, I.matchedHouse hN a), I.g_adj_matchedHouse hN a⟩ := fun a ↦ by
    rw [Finset.sum_eq_single (I.matchedHouse hN a)]
    · simp only [I.g_adj_matchedHouse hN a, ↓reduceDIte]
      rw [matchingIndicator_eq_one_iff.mpr (I.m_adj_matchedHouse hN a), mul_one]
    · intro h _ hne
      split_ifs with hadj
      · have hnm : ¬ N.Adj (.inl a) (.inr h) := fun hm ↦
          hne ((I.matchedHouse_eq_iff hN).mpr hm).symm
        rw [matchingIndicator_eq_zero_iff.mpr hnm, mul_zero]
      · rfl
    · simp
  have hpt : ∀ a : A,
      I.weight hM ⟨(a, I.matchedHouse hN a), I.g_adj_matchedHouse hN a⟩ =
        1 - ((if I.strictPref a (I.matchedHouse hM a) (I.matchedHouse hN a) then (1 : ℝ) else 0) -
          (if I.strictPref a (I.matchedHouse hN a) (I.matchedHouse hM a) then (1 : ℝ) else 0)) := by
    intro a
    let e : BipartiteEdge I.G := ⟨(a, I.matchedHouse hN a), I.g_adj_matchedHouse hN a⟩
    rcases I.trichotomous (I.g_adj_matchedHouse hN a) (I.g_adj_matchedHouse hM a) with
      hNM | hind | hMN
    · have hnMN : ¬ I.strictPref a (I.matchedHouse hM a) (I.matchedHouse hN a) := fun h ↦
        (I.strictPref_iff.mp hNM).2 (I.strictPref_iff.mp h).1
      change I.weight hM e = _
      rw [(I.weight_eq_two_iff hM e).mpr hNM]
      simp only [hnMN, hNM, ↓reduceIte]; norm_num
    · have hnMN : ¬ I.strictPref a (I.matchedHouse hM a) (I.matchedHouse hN a) := fun h ↦
        (I.strictPref_iff.mp h).2 (I.indiff_iff.mp hind).1
      have hnNM : ¬ I.strictPref a (I.matchedHouse hN a) (I.matchedHouse hM a) := fun h ↦
        (I.strictPref_iff.mp h).2 (I.indiff_iff.mp hind).2
      change I.weight hM e = _
      rw [(I.weight_eq_one_iff hM e).mpr hind]
      simp only [hnMN, hnNM, ↓reduceIte]; norm_num
    · have hnNM : ¬ I.strictPref a (I.matchedHouse hN a) (I.matchedHouse hM a) := fun h ↦
        (I.strictPref_iff.mp hMN).2 (I.strictPref_iff.mp h).1
      change I.weight hM e = _
      rw [(I.weight_eq_zero_iff hM e).mpr hMN]
      simp only [hMN, hnNM, ↓reduceIte]; norm_num
  rw [Finset.sum_congr rfl fun a _ ↦ (hrow a).trans (hpt a)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_boole, Int.cast_sub, Int.cast_natCast]

/-- Optimization-based characterization of popular matchings in HAT: a matching `M` is popular if
and only if `M` is a maximum-weight `A`-perfect matching in `(G, w_M)`. -/
theorem thm_opt_hat [Fintype A] [Fintype H] {M : I.G.Subgraph} :
    I.IsPopular M ↔ I.OptChar M := by
  rw [I.isPopular_iff, I.optChar_iff]
  refine ⟨fun ⟨hM, hpop⟩ ↦ ⟨hM, isMaxWeightAPerfectMatching_iff.mpr ⟨hM, fun N hN ↦ ?_⟩⟩,
    fun ⟨hM, hmax⟩ ↦ ⟨hM, fun N hN ↦ ?_⟩⟩
  · have hv := hpop N hN
    rw [I.voteDiff_anticomm hM hN] at hv
    have hv0 : (0 : ℝ) ≤ (I.voteDiff hM hN : ℝ) := by
      exact_mod_cast (by omega : 0 ≤ I.voteDiff hM hN)
    have hMwt : matchingEdgeWeight I.G (I.weight hM) M = (Fintype.card A : ℝ) := by
      rw [matchingEdgeWeight_def]; exact (I.lem_prime_hat hM).2
    rw [I.matchingEdgeWeight_eq_card_sub_voteDiff hM hN, hMwt]
    linarith
  · have hle := (isMaxWeightAPerfectMatching_iff.mp hmax).2 N hN
    have hMwt : matchingEdgeWeight I.G (I.weight hM) M = (Fintype.card A : ℝ) := by
      rw [matchingEdgeWeight_def]; exact (I.lem_prime_hat hM).2
    rw [I.matchingEdgeWeight_eq_card_sub_voteDiff hM hN, hMwt] at hle
    have hv0 : 0 ≤ I.voteDiff hM hN := by
      exact_mod_cast (by linarith : (0 : ℝ) ≤ (I.voteDiff hM hN : ℝ))
    rw [I.voteDiff_anticomm hM hN]; omega

/-- Graph-structural characterization of popular matchings in HAT: a matching `M` is popular if
and only if `M_f` is a maximum matching in `G_f` and each applicant `a ∈ A` is matched into
`f(a) ∪ s(a)`. -/
theorem thm_graph_hat [Fintype A] [Finite H] {M : I.G.Subgraph} :
    I.IsPopular M ↔ I.GraphChar M := by
  let _ := Fintype.ofFinite H
  exact I.thm_opt_hat.trans I.graphChar_iff_optChar.symm

end Popularity

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def hatWitnessAdj : Fin 2 → Fin 5 → Prop
  | 0, 0 | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 1, 4 => True
  | _, _ => False

private def hatWitnessScore : Fin 2 → Fin 5 → ℕ
  | 0, 0 => 2
  | 0, 1 => 2
  | 0, 3 => 0
  | 1, 2 => 2
  | 1, 0 => 1
  | 1, 4 => 0
  | _, _ => 0

/-- Concrete HAT instance on `Fin 2` applicants and `Fin 5` houses (`0, 1, 2` real houses and
`3, 4` last resorts) with genuine first-choice tie `0 ∼_0 1` and inhabited DM-even, DM-odd, and
DM-unreachable sets in `G_f`. -/
def hatWitness : HouseAllocationTies (Fin 2) (Fin 5) where
  G :=
    { Adj := fun x y ↦ match x, y with
        | .inl a, .inr h | .inr h, .inl a => hatWitnessAdj a h
        | _, _ => False
      symm := ⟨by rintro (a | h) (a' | h') hr <;> exact hr⟩
      loopless := ⟨by rintro (a | h) hr <;> exact hr⟩ }
  isBipartite :=
    ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨h, hh⟩; cases hh), by
      rintro (a | h) (a' | h') hr
      · cases hr
      · exact Or.inl ⟨⟨a, rfl⟩, ⟨h', rfl⟩⟩
      · exact Or.inr ⟨⟨h, rfl⟩, ⟨a', rfl⟩⟩
      · cases hr⟩
  lastResort a := ⟨a.1 + 3, by omega⟩
  adj_lastResort_iff a' a := by fin_cases a' <;> fin_cases a <;> simp [hatWitnessAdj]
  exists_nonLastResort_adj a := by
    fin_cases a
    · exact ⟨0, by decide, trivial⟩
    · exact ⟨2, by decide, trivial⟩
  exists_applicant_adj h := by
    fin_cases h
    · exact ⟨0, trivial⟩
    · exact ⟨0, trivial⟩
    · exact ⟨1, trivial⟩
    · exact ⟨0, trivial⟩
    · exact ⟨1, trivial⟩
  weakPref a h₁ h₂ := hatWitnessScore a h₂ ≤ hatWitnessScore a h₁
  weakPref_refl _ _ _ := le_rfl
  weakPref_trans _ _ _ _ _ _ _ h12 h23 := le_trans h23 h12
  weakPref_total _ _ _ _ _ := le_total _ _
  strictPref_lastResort a {h} hadj hne := by
    fin_cases a <;> fin_cases h <;> simp_all [hatWitnessAdj, hatWitnessScore]

@[simp] private lemma hatWitness_adj_inl_inr_iff {a : Fin 2} {h : Fin 5} :
    hatWitness.G.Adj (.inl a) (.inr h) ↔ hatWitnessAdj a h := by
  rw [hatWitness]

@[simp] private lemma hatWitness_adj_inr_inl_iff {h : Fin 5} {a : Fin 2} :
    hatWitness.G.Adj (.inr h) (.inl a) ↔ hatWitnessAdj a h := by
  rw [hatWitness]

@[simp] private lemma hatWitness_weakPref_iff {a : Fin 2} {h₁ h₂ : Fin 5} :
    hatWitness.weakPref a h₁ h₂ ↔ hatWitnessScore a h₂ ≤ hatWitnessScore a h₁ := by
  rw [hatWitness]

/-- Popular `A`-perfect matching `M₀ = {(0, 0), (1, 2)}` in `hatWitness`. -/
def hatWitnessPopularMatching : hatWitness.G.Subgraph where
  verts := {.inl 0, .inl 1, .inr 0, .inr 2}
  Adj x y := (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0) ∨
    (x = .inl 1 ∧ y = .inr 2) ∨ (x = .inr 2 ∧ y = .inl 1)
  adj_sub := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hatWitnessAdj]
  edge_vert := by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩

@[simp] private lemma mem_verts_hatWitnessPopularMatching {v : Fin 2 ⊕ Fin 5} :
    v ∈ hatWitnessPopularMatching.verts ↔
      v = .inl 0 ∨ v = .inl 1 ∨ v = .inr 0 ∨ v = .inr 2 := by
  rw [hatWitnessPopularMatching]; simp

@[simp] private lemma hatWitnessPopularMatching_adj_iff {x y : Fin 2 ⊕ Fin 5} :
    hatWitnessPopularMatching.Adj x y ↔
      (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0) ∨
      (x = .inl 1 ∧ y = .inr 2) ∨ (x = .inr 2 ∧ y = .inl 1) := by
  rw [hatWitnessPopularMatching]

/-- Non-popular `A`-perfect matching `M₁ = {(0, 1), (1, 0)}` in `hatWitness`, matching each
applicant into `f(a) ∪ s(a)` while failing maximality of `M_f`. -/
def hatWitnessUnpopularMatching : hatWitness.G.Subgraph where
  verts := {.inl 0, .inl 1, .inr 0, .inr 1}
  Adj x y := (x = .inl 0 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 0) ∨
    (x = .inl 1 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 1)
  adj_sub := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hatWitnessAdj]
  edge_vert := by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩

@[simp] private lemma mem_verts_hatWitnessUnpopularMatching {v : Fin 2 ⊕ Fin 5} :
    v ∈ hatWitnessUnpopularMatching.verts ↔
      v = .inl 0 ∨ v = .inl 1 ∨ v = .inr 0 ∨ v = .inr 1 := by
  rw [hatWitnessUnpopularMatching]; simp

@[simp] private lemma hatWitnessUnpopularMatching_adj_iff {x y : Fin 2 ⊕ Fin 5} :
    hatWitnessUnpopularMatching.Adj x y ↔
      (x = .inl 0 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 0) ∨
      (x = .inl 1 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 1) := by
  rw [hatWitnessUnpopularMatching]

private lemma hatWitness_firstHouses_zero (h : Fin 5) :
    h ∈ hatWitness.firstHouses 0 ↔ h = 0 ∨ h = 1 := by
  rw [hatWitness.mem_firstHouses_iff]
  fin_cases h
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by simp [hatWitnessAdj], fun h' _ ↦ ?_⟩⟩
    rw [hatWitness_weakPref_iff]
    fin_cases h' <;> simp [hatWitnessScore]
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨by simp [hatWitnessAdj], fun h' _ ↦ ?_⟩⟩
    rw [hatWitness_weakPref_iff]
    fin_cases h' <;> simp [hatWitnessScore]
  · simp [hatWitnessAdj]
  · refine ⟨fun ⟨_, hmax⟩ ↦ absurd (hmax 0 (by simp [hatWitnessAdj])) (by simp [hatWitnessScore]),
      fun hh ↦ by exfalso; revert hh; decide⟩
  · simp [hatWitnessAdj]

private lemma hatWitness_firstHouses_one (h : Fin 5) :
    h ∈ hatWitness.firstHouses 1 ↔ h = 2 := by
  rw [hatWitness.mem_firstHouses_iff]
  fin_cases h
  · refine ⟨fun ⟨_, hmax⟩ ↦ absurd (hmax 2 (by simp [hatWitnessAdj])) (by simp [hatWitnessScore]),
      fun hh ↦ by exfalso; revert hh; decide⟩
  · simp [hatWitnessAdj]
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by simp [hatWitnessAdj], fun h' _ ↦ ?_⟩⟩
    rw [hatWitness_weakPref_iff]
    fin_cases h' <;> simp [hatWitnessScore]
  · simp [hatWitnessAdj]
  · refine ⟨fun ⟨_, hmax⟩ ↦ absurd (hmax 2 (by simp [hatWitnessAdj])) (by simp [hatWitnessScore]),
      fun hh ↦ by exfalso; revert hh; decide⟩

private lemma hatWitnessPopularMatching_isMatching : hatWitnessPopularMatching.IsMatching := by
  rintro (a | h) hv
  · fin_cases a
    · refine ⟨.inr 0, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessPopularMatching_adj_iff.mp hr with
        ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rfl
      · cases h1
      · exact absurd (Sum.inl.inj h1) (by decide)
      · cases h1
    · refine ⟨.inr 2, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessPopularMatching_adj_iff.mp hr with
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact absurd (Sum.inl.inj h1) (by decide)
      · cases h1
      · rfl
      · cases h1
  · rw [mem_verts_hatWitnessPopularMatching] at hv
    rcases hv with hv | hv | hv | hv <;> cases hv
    · refine ⟨.inl 0, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessPopularMatching_adj_iff.mp hr with
        ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · rfl
      · cases h1
      · exact absurd (Sum.inr.inj h1) (by decide)
    · refine ⟨.inl 1, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessPopularMatching_adj_iff.mp hr with
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
      · cases h1
      · exact absurd (Sum.inr.inj h1) (by decide)
      · cases h1
      · rfl

/-- `hatWitnessUnpopularMatching` is an `A`-perfect matching in `hatWitness.G`. -/
theorem hatWitnessUnpopularMatching_isLeftPerfect :
    IsLeftPerfectMatching hatWitness.G hatWitnessUnpopularMatching := by
  refine isLeftPerfectMatching_iff.mpr ⟨?_, fun a ↦ by fin_cases a <;> simp⟩
  rintro (a | h) hv
  · fin_cases a
    · refine ⟨.inr 1, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessUnpopularMatching_adj_iff.mp hr with
        ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rfl
      · cases h1
      · exact absurd (Sum.inl.inj h1) (by decide)
      · cases h1
    · refine ⟨.inr 0, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessUnpopularMatching_adj_iff.mp hr with
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact absurd (Sum.inl.inj h1) (by decide)
      · cases h1
      · rfl
      · cases h1
  · rw [mem_verts_hatWitnessUnpopularMatching] at hv
    rcases hv with hv | hv | hv | hv <;> cases hv
    · refine ⟨.inl 1, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessUnpopularMatching_adj_iff.mp hr with
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
      · cases h1
      · exact absurd (Sum.inr.inj h1) (by decide)
      · cases h1
      · rfl
    · refine ⟨.inl 0, by simp, fun w hr ↦ ?_⟩
      rcases hatWitnessUnpopularMatching_adj_iff.mp hr with
        ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · rfl
      · cases h1
      · exact absurd (Sum.inr.inj h1) (by decide)

private lemma hatWitness_firstGraph_cover :
    hatWitness.firstGraph.IsVertexCover ({.inl 0, .inl 1} : Set (Fin 2 ⊕ Fin 5)) := by
  rintro (a | h) (a' | h') hadj
  · exact absurd hadj (hatWitness.firstGraph_not_adj_inl_inl a a')
  · fin_cases a <;> simp
  · fin_cases a' <;> simp
  · exact absurd hadj (hatWitness.firstGraph_not_adj_inr_inr h h')

private lemma hatWitness_popular_firstMatching_isMax :
    2 ≤ (hatWitness.firstMatching hatWitnessPopularMatching).edgeSet.ncard ∧
      (hatWitness.firstMatching hatWitnessPopularMatching).IsMaxMatching := by
  let Mf := hatWitness.firstMatching hatWitnessPopularMatching
  change 2 ≤ Mf.edgeSet.ncard ∧ Mf.IsMaxMatching
  have h0 : Mf.Adj (.inl 0) (.inr 0) := hatWitness.firstMatching_adj_iff.mpr
    ⟨by simp, hatWitness.firstGraph_adj_inl_inr_iff.mpr ((hatWitness_firstHouses_zero 0).mpr
      (Or.inl rfl))⟩
  have h1 : Mf.Adj (.inl 1) (.inr 2) := hatWitness.firstMatching_adj_iff.mpr
    ⟨by simp, hatWitness.firstGraph_adj_inl_inr_iff.mpr ((hatWitness_firstHouses_one 2).mpr rfl)⟩
  have hedge : ({s(.inl 0, .inr 0), s(.inl 1, .inr 2)} : Set (Sym2 (Fin 2 ⊕ Fin 5))) ⊆
      Mf.edgeSet := by
    intro e he; rcases he with rfl | rfl; exacts [h0, h1]
  have hge2 : 2 ≤ Mf.edgeSet.ncard := by
    have h2 : ({s(.inl 0, .inr 0), s(.inl 1, .inr 2)} : Set (Sym2 (Fin 2 ⊕ Fin 5))).ncard = 2 :=
      Set.ncard_pair (by decide)
    have hle := Set.ncard_le_ncard hedge (Set.toFinite _)
    omega
  refine ⟨hge2, Subgraph.isMaxMatching_iff.mpr
    ⟨hatWitness.firstMatching_isMatching hatWitnessPopularMatching_isMatching, Set.toFinite _,
      fun M' hM' hM'fin ↦ ?_⟩⟩
  have hcov_card : ({.inl 0, .inl 1} : Set (Fin 2 ⊕ Fin 5)).ncard = 2 :=
    Set.ncard_pair (by decide)
  have hle := ncard_edgeSet_le_of_isVertexCover (Set.toFinite _)
    hatWitness_firstGraph_cover hM' hM'fin
  omega

private lemma hatWitness_firstGraph_closed {u v : Fin 2 ⊕ Fin 5}
    (hadj : hatWitness.firstGraph.Adj u v) :
    (u = .inl 1 ∨ u = .inr 2) ↔ (v = .inl 1 ∨ v = .inr 2) := by
  rcases u with a | h <;> rcases v with a' | h'
  · exact absurd hadj (hatWitness.firstGraph_not_adj_inl_inl a a')
  · rw [hatWitness.firstGraph_adj_inl_inr_iff] at hadj
    fin_cases a <;> dsimp at hadj ⊢
    · rw [hatWitness_firstHouses_zero] at hadj
      rcases hadj with rfl | rfl <;> decide
    · rw [hatWitness_firstHouses_one] at hadj
      subst hadj; decide
  · rw [hatWitness.firstGraph_adj_inr_inl_iff] at hadj
    fin_cases a' <;> dsimp at hadj ⊢
    · rw [hatWitness_firstHouses_zero] at hadj
      rcases hadj with rfl | rfl <;> decide
    · rw [hatWitness_firstHouses_one] at hadj
      subst hadj; decide
  · exact absurd hadj (hatWitness.firstGraph_not_adj_inr_inr h h')

private lemma hatWitness_firstGraph_walk_closed {u v : Fin 2 ⊕ Fin 5}
    (p : hatWitness.firstGraph.Walk u v) :
    (u = .inl 1 ∨ u = .inr 2) ↔ (v = .inl 1 ∨ v = .inr 2) := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hatWitness_firstGraph_closed hadj).trans ih

/-- Intended-domain non-vacuity and sharpness witness for HAT: `hatWitness` has genuine ties,
inhabited DM-even, DM-odd, and DM-unreachable classes in `G_f`, a popular matching `M₀` satisfying
`GraphChar`, `OptChar`, and `IsPopular`, and an `A`-perfect matching `M₁` failing `GraphChar` for
which `(dualStarA M₁, dualStarH)` is not a `w_{M₁}`-vertex cover. -/
theorem hatWitness_nonvacuity_and_sharpness :
    hatWitness.indiff 0 0 1 ∧ (0 : Fin 5) ≠ 1 ∧
      hatWitness.firstGraph.IsDMEven (.inr 1) ∧
      hatWitness.firstGraph.IsDMOdd (.inl 0) ∧
      hatWitness.firstGraph.IsDMUnreachable (.inl 1) ∧
      hatWitness.firstGraph.IsDMUnreachable (.inr 2) ∧
      hatWitness.GraphChar hatWitnessPopularMatching ∧
      hatWitness.OptChar hatWitnessPopularMatching ∧
      hatWitness.IsPopular hatWitnessPopularMatching ∧
      IsLeftPerfectMatching hatWitness.G hatWitnessUnpopularMatching ∧
      ¬ hatWitness.GraphChar hatWitnessUnpopularMatching ∧
      ¬ hatWitness.IsPopular hatWitnessUnpopularMatching ∧
      ¬ IsWVertexCover hatWitness.G
        (hatWitness.weight hatWitnessUnpopularMatching_isLeftPerfect)
        (hatWitness.dualStarA hatWitnessUnpopularMatching) hatWitness.dualStarH := by
  obtain ⟨hge2, hMf⟩ := hatWitness_popular_firstMatching_isMax
  have hBip := hatWitness.firstGraph_isBipartiteWith.isBipartite
  have h1_notMem : Sum.inr (1 : Fin 5) ∉
      (hatWitness.firstMatching hatWitnessPopularMatching).verts := by
    rw [hatWitness.mem_verts_firstMatching_iff]
    rintro ⟨w, hMw, _⟩
    cases w <;> simp at hMw
  have hev_inr1 : hatWitness.firstGraph.IsDMEven (.inr 1) :=
    isDMEven_iff.mpr ⟨_, hMf, Subgraph.IsEvenVertex.of_notMem_verts h1_notMem⟩
  have hod_inl0 : hatWitness.firstGraph.IsDMOdd (.inl 0) :=
    hBip.isDMOdd_of_isDMEven_adj hev_inr1
      (hatWitness.firstGraph_adj_inr_inl_iff.mpr
        ((hatWitness_firstHouses_zero 1).mpr (Or.inr rfl)))
  have h12_Mf : (hatWitness.firstMatching hatWitnessPopularMatching).Adj (.inl 1) (.inr 2) :=
    hatWitness.firstMatching_adj_iff.mpr
      ⟨by simp, hatWitness.firstGraph_adj_inl_inr_iff.mpr
        ((hatWitness_firstHouses_one 2).mpr rfl)⟩
  have h_not_unm : ∀ u : Fin 2 ⊕ Fin 5,
      u ∉ (hatWitness.firstMatching hatWitnessPopularMatching).verts →
      ¬ (u = .inl 1 ∨ u = .inr 2) := by
    rintro u hu (rfl | rfl)
    · exact hu ((hatWitness.firstMatching hatWitnessPopularMatching).edge_vert h12_Mf)
    · exact hu ((hatWitness.firstMatching hatWitnessPopularMatching).edge_vert h12_Mf.symm)
  have hun_Mf_inl1 :
      (hatWitness.firstMatching hatWitnessPopularMatching).IsUnreachableVertex (.inl 1) := by
    rw [Subgraph.isUnreachableVertex_iff]
    refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
    · obtain ⟨u, hu, p, _, _, _⟩ := Subgraph.isEvenVertex_iff.mp hev
      exact h_not_unm u hu ((hatWitness_firstGraph_walk_closed p).mpr (Or.inl rfl))
    · obtain ⟨u, hu, p, _, _, _⟩ := Subgraph.isOddVertex_iff.mp hod
      exact h_not_unm u hu ((hatWitness_firstGraph_walk_closed p).mpr (Or.inl rfl))
  have hun_Mf_inr2 :
      (hatWitness.firstMatching hatWitnessPopularMatching).IsUnreachableVertex (.inr 2) :=
    hBip.isUnreachableVertex_of_adj hMf.isMatching hun_Mf_inl1 h12_Mf
  have hun_inl1 : hatWitness.firstGraph.IsDMUnreachable (.inl 1) :=
    (hBip.isDMUnreachable_iff_of_isMaxMatching hMf (.inl 1)).mpr hun_Mf_inl1
  have hun_inr2 : hatWitness.firstGraph.IsDMUnreachable (.inr 2) :=
    (hBip.isDMUnreachable_iff_of_isMaxMatching hMf (.inr 2)).mpr hun_Mf_inr2
  have hG0 : hatWitness.GraphChar hatWitnessPopularMatching := by
    refine hatWitness.graphChar_iff.mpr ⟨hatWitnessPopularMatching_isMatching, hMf, fun a ↦ ?_⟩
    fin_cases a
    · exact ⟨0, Or.inl ((hatWitness_firstHouses_zero 0).mpr (Or.inl rfl)), by simp⟩
    · exact ⟨2, Or.inl ((hatWitness_firstHouses_one 2).mpr rfl), by simp⟩
  have hnotG1 : ¬ hatWitness.GraphChar hatWitnessUnpopularMatching := by
    intro hG1
    have hMf1 := (hatWitness.graphChar_iff.mp hG1).2.1
    have hsub1 : (hatWitness.firstMatching hatWitnessUnpopularMatching).edgeSet ⊆
        ({s(.inl 0, .inr 1)} : Set (Sym2 (Fin 2 ⊕ Fin 5))) := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
      obtain ⟨hM1, hf1⟩ := hatWitness.firstMatching_adj_iff.mp
        (he : (hatWitness.firstMatching hatWitnessUnpopularMatching).Adj x y)
      rcases hatWitnessUnpopularMatching_adj_iff.mp hM1 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.mem_singleton _
      · exact Set.mem_singleton_iff.mpr Sym2.eq_swap
      · have h0 := (hatWitness_firstHouses_one 0).mp (hatWitness.firstGraph_adj_inl_inr_iff.mp hf1)
        exact absurd h0 (by decide)
      · have h0 := (hatWitness_firstHouses_one 0).mp (hatWitness.firstGraph_adj_inr_inl_iff.mp hf1)
        exact absurd h0 (by decide)
    have hle1 : (hatWitness.firstMatching hatWitnessUnpopularMatching).edgeSet.ncard ≤ 1 := by
      have hc1 : ({s(.inl 0, .inr 1)} : Set (Sym2 (Fin 2 ⊕ Fin 5))).ncard = 1 :=
        Set.ncard_singleton _
      have hle := Set.ncard_le_ncard hsub1 (Set.toFinite _)
      omega
    have hge1 := hMf1.ncard_edgeSet_le hMf.isMatching hMf.edgeSet_finite
    omega
  refine ⟨hatWitness.indiff_iff.mpr ⟨by simp [hatWitnessScore], by simp [hatWitnessScore]⟩,
    by decide, hev_inr1, hod_inl0, hun_inl1, hun_inr2, hG0,
    hatWitness.graphChar_imp_optChar hG0, hatWitness.thm_graph_hat.mpr hG0,
    hatWitnessUnpopularMatching_isLeftPerfect, hnotG1,
    fun hpop ↦ hnotG1 (hatWitness.thm_graph_hat.mp hpop), fun hcov ↦ ?_⟩
  let hM₁ := hatWitnessUnpopularMatching_isLeftPerfect
  let e12 : BipartiteEdge hatWitness.G := ⟨(1, 2), by simp [hatWitnessAdj]⟩
  have hm1 : hatWitness.matchedHouse hM₁ 1 = 0 :=
    (hatWitness.matchedHouse_eq_iff hM₁).mpr (by simp)
  have hsp12 : hatWitness.strictPref 1 2 (hatWitness.matchedHouse hM₁ 1) := by
    rw [hm1, hatWitness.strictPref_iff]
    exact ⟨by simp [hatWitnessScore], by simp [hatWitnessScore]⟩
  have hw2 : hatWitness.weight hM₁ e12 = 2 := (hatWitness.weight_eq_two_iff hM₁ e12).mpr hsp12
  have hya0 : hatWitness.dualStarA hatWitnessUnpopularMatching 1 = 0 :=
    hatWitness.dualStarA_eq_zero_iff.mpr (Or.inl hun_inl1)
  have hyh1 : hatWitness.dualStarH 2 = 1 :=
    hatWitness.dualStarH_eq_one_iff.mpr (Or.inr hun_inr2)
  have hle := (isWVertexCover_iff.mp hcov).le_add e12
  change hatWitness.weight hM₁ e12 ≤
    hatWitness.dualStarA hatWitnessUnpopularMatching 1 + hatWitness.dualStarH 2 at hle
  rw [hw2, hya0, hyh1] at hle
  linarith

end Witnesses

end HouseAllocationTies

end Papers.arxiv_2508_00349
