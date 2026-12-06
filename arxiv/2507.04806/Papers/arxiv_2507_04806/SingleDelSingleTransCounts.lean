module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04806.TranspositionIntersection

import Mathlib.Tactic.Ring

/-!
# Inclusion-Exclusion Truncation and Run-Class Counts for $1$-Deletion-$1$-Transposition Balls

This module formalizes the first half of Subsection III.B (Equation (7), Lemma III.2,
Definitions III.1 and III.2, Corollary III.1, and Equation (10)) of Zuo Ye and Gennian Ge,
"On the Maximum Size of Codes Under the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`),
under standard Lean axioms.

## Main declarations

- **Inclusion-exclusion formula (Equation (7), `\label{eq_exformula}`) and 4-fold vanishing
  (Lemma III.2, `\label{lem_fourseq}`)**:
  `delRunTransBallInter`, `delTransBall_one_one_eq_biUnion`,
  `card_delTransBall_one_one_eq_sum_powerset`, `card_delTransBall_one_one_eq_sum_Icc`,
  `inter_four_transBall_delRun_eq_empty`, `card_delTransBall_one_one_eq_sum_three`.
- **Run-index classes (Definitions III.1–III.2, `\label{dfn_setofruns}`) and Corollary III.1
  (`\label{cor_oneseq}`, Equation (10), `\label{eq_part1}`)**:
  `runIdxGeTwo`, `rGeTwo`, `runIdxOnePrime`, `rOnePrime`, `runIdxOneDoublePrime`,
  `rOneDoublePrime`, `runIdxOneSide`, `rOneSide`, `runIdxOnePair`, `rOnePair`, `runIdxTwoIn`,
  `rTwoIn`, `runIdxThreeIn`, `rThreeIn`, `rThreeIn_eq_zero_fin_two`,
  `runCount_eq_rGeTwo_add_rOne`, `card_transBall_one_delRun_of_mem_runIdxGeTwo`,
  `card_transBall_one_delRun_of_mem_runIdxOnePrime`,
  `card_transBall_one_delRun_of_mem_runIdxOneDoublePrime`,
  `card_transBall_one_delRun_of_mem_runIdxOneSide`, `sum_card_transBall_one_delRun`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Inclusion-exclusion formula (Equation (7)) -/

private theorem card_biUnion_eq_sum_powerset {ι γ : Type*} [DecidableEq γ]
    (S : Finset ι) (B : ι → Finset γ) :
    (#(S.biUnion B) : ℤ) =
      ∑ I ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (#I - 1) * (#(if hI : I.Nonempty then I.inf' hI B else ∅) : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty =>
    have hemp : (∅ : Finset ι).powerset.filter Finset.Nonempty = ∅ := by ext; simp
    rw [hemp]; simp
  | @insert a S ha ih =>
    let P := S.powerset.filter Finset.Nonempty
    have hsplit : (insert a S).powerset.filter Finset.Nonempty =
        P ∪ insert {a} (P.image (insert a)) := by
      ext I; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
        Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hsub, hne⟩
        by_cases haI : a ∈ I
        · right; by_cases hI : I = {a}
          · exact Or.inl hI
          · right; refine ⟨I.erase a, ⟨fun x hx ↦ ?_, ?_⟩, Finset.insert_erase haI⟩
            · rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx)) with
                (rfl | hxS)
              · exact False.elim (Finset.ne_of_mem_erase hx rfl)
              · exact hxS
            · rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hI
              have h1 := Finset.insert_erase haI; rw [hemp] at h1; exact h1.symm
        · left; refine ⟨fun x hx ↦ ?_, hne⟩
          rcases Finset.mem_insert.mp (hsub hx) with (rfl | hxS)
          · exact False.elim (haI hx)
          · exact hxS
      · rintro (⟨hsub, hne⟩ | rfl | ⟨J, ⟨hsub, _⟩, rfl⟩)
        · exact ⟨hsub.trans (Finset.subset_insert a S), hne⟩
        · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a S),
            Finset.singleton_nonempty a⟩
        · exact ⟨Finset.insert_subset_insert a hsub, Finset.insert_nonempty a J⟩
    have hdisj : Disjoint P (insert {a} (P.image (insert a))) := by
      rw [Finset.disjoint_left]; intro I hI1 hI2
      have ha_not : a ∉ I :=
        fun haI ↦ ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hI1).1) haI)
      simp only [Finset.mem_insert, Finset.mem_image] at hI2
      rcases hI2 with (rfl | ⟨J, _, rfl⟩) <;> simp at ha_not
    have hnotMem_single : {a} ∉ P.image (insert a) := by
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
      rintro ⟨J, ⟨hJS, ⟨x, hxJ⟩⟩, hEq⟩
      have hx_in : x ∈ ({a} : Finset ι) := hEq ▸ Finset.mem_insert_of_mem hxJ
      rw [Finset.mem_singleton] at hx_in; subst hx_in; exact ha (hJS hxJ)
    have hinj : Set.InjOn (insert a) (P : Set (Finset ι)) := by
      intro J₁ hJ₁ J₂ hJ₂ hEq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hJ₁ hJ₂
      have h1 := congrArg (fun T ↦ T.erase a) hEq
      simpa [Finset.erase_insert (fun h ↦ ha (hJ₁.1 h)),
        Finset.erase_insert (fun h ↦ ha (hJ₂.1 h))] using h1
    have hsum_ins :
        ∑ I ∈ P.image (insert a),
          (-1 : ℤ) ^ (#I - 1) * (#(if hI : I.Nonempty then I.inf' hI B else ∅) : ℤ) =
        - ∑ J ∈ P, (-1 : ℤ) ^ (#J - 1) *
            (#(if hJ : J.Nonempty then J.inf' hJ (fun i ↦ B a ∩ B i) else ∅) : ℤ) := by
      rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rcases Finset.mem_filter.mp hJ with ⟨hJS, hJne⟩
      have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp hJS h)
      have hcard : #(insert a J) - 1 = (#J - 1) + 1 := by
        rw [Finset.card_insert_of_notMem haJ]; have := hJne.card_pos; omega
      have hne_ins : (insert a J).Nonempty := Finset.insert_nonempty a J
      have hinter : (insert a J).inf' hne_ins B = J.inf' hJne (fun i ↦ B a ∩ B i) := by
        ext y; rw [Finset.mem_inf', Finset.mem_inf']
        simp only [Finset.mem_insert, forall_eq_or_imp, Finset.mem_inter]
        rcases hJne with ⟨j₀, hj₀⟩
        exact ⟨fun ⟨ha', hJ'⟩ i hi ↦ ⟨ha', hJ' i hi⟩,
          fun h ↦ ⟨(h j₀ hj₀).1, fun i hi ↦ (h i hi).2⟩⟩
      simp only [hne_ins, hJne, ↓reduceDIte, hcard, pow_succ, hinter]; ring
    have hinter_union : B a ∩ S.biUnion B = S.biUnion (fun i ↦ B a ∩ B i) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
    have hcard_union : (#((insert a S).biUnion B) : ℤ) =
        (#(B a) : ℤ) + (#(S.biUnion B) : ℤ) - (#(B a ∩ S.biUnion B) : ℤ) := by
      rw [Finset.biUnion_insert]
      have hcu := Finset.card_union_add_card_inter (B a) (S.biUnion B); omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnotMem_single, hsum_ins, hcard_union,
      hinter_union, ← ih B, ← ih (fun i ↦ B a ∩ B i)]
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton,
      Finset.card_singleton, Nat.sub_self, pow_zero, one_mul]; ring

private theorem sum_powerset_nonempty_eq_sum_Icc {ι : Type*}
    (S : Finset ι) (f : Finset ι → ℤ) :
    ∑ I ∈ S.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (#I - 1) * f I =
      ∑ s ∈ Finset.Icc 1 #S, (-1 : ℤ) ^ (s - 1) * ∑ I ∈ S.powersetCard s, f I := by
  classical
  have hpart : S.powerset.filter Finset.Nonempty =
      (Finset.Icc 1 #S).biUnion (fun s ↦ S.powersetCard s) := by
    ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hsub, hne⟩ ↦ ⟨#I, ⟨Finset.card_pos.mpr hne, Finset.card_le_card hsub⟩, hsub, rfl⟩,
      fun ⟨s, ⟨hs1, _⟩, hsub, hcard⟩ ↦ ⟨hsub, Finset.card_pos.mp (show 0 < #I by omega)⟩⟩
  rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hst ↦ Finset.disjoint_powersetCard_of_ne hst S S)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2]

/-- The intersection $\bigcap_{i \in I} \mathcal{T}_{\le 1}(\mathbf{x}^{(i)})$ of
single-transposition balls centered at run-deleted words indexed by
$I \subseteq \{0, \ldots, r(\mathbf{x}) - 1\}$. -/
def delRunTransBallInter {α : Type*} [DecidableEq α] (x : List α) (I : Finset ℕ) :
    Finset (List α) :=
  if hI : I.Nonempty then I.inf' hI (fun i ↦ transBall 1 (delRun x i)) else ∅

/-- Definitional unfolding of `delRunTransBallInter`. -/
theorem delRunTransBallInter_def {α : Type*} [DecidableEq α] (x : List α) (I : Finset ℕ) :
    delRunTransBallInter x I =
      if hI : I.Nonempty then I.inf' hI (fun i ↦ transBall 1 (delRun x i)) else ∅ := rfl

theorem mem_delRunTransBallInter {α : Type*} [DecidableEq α] {x : List α} {I : Finset ℕ}
    (hI : I.Nonempty) {y : List α} :
    y ∈ delRunTransBallInter x I ↔ ∀ i ∈ I, y ∈ transBall 1 (delRun x i) := by
  simp [delRunTransBallInter, hI, Finset.mem_inf']

@[simp, grind =]
theorem delRunTransBallInter_singleton {α : Type*} [DecidableEq α] (x : List α) (i : ℕ) :
    delRunTransBallInter x {i} = transBall 1 (delRun x i) := by simp [delRunTransBallInter]

theorem delRunTransBallInter_pair {α : Type*} [DecidableEq α] (x : List α) (i j : ℕ) :
    delRunTransBallInter x {i, j} = transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) := by
  ext y; rw [mem_delRunTransBallInter ⟨i, by simp⟩]; simp

theorem delRunTransBallInter_triple {α : Type*} [DecidableEq α] (x : List α) (i j k : ℕ) :
    delRunTransBallInter x {i, j, k} =
      transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩ transBall 1 (delRun x k) := by
  ext y; rw [mem_delRunTransBallInter ⟨i, by simp⟩]; simp

theorem delRunTransBallInter_quad {α : Type*} [DecidableEq α] (x : List α) (i₁ i₂ i₃ i₄ : ℕ) :
    delRunTransBallInter x {i₁, i₂, i₃, i₄} =
      transBall 1 (delRun x i₁) ∩ transBall 1 (delRun x i₂) ∩
        transBall 1 (delRun x i₃) ∩ transBall 1 (delRun x i₄) := by
  ext y; rw [mem_delRunTransBallInter ⟨i₁, by simp⟩]; simp

/-- Decomposition of the $1$-deletion-$1$-transposition ball as the union over all runs of the
single-transposition balls of the run-deleted sequences:
$\mathcal{B}_{1,1}(\mathbf{x}) = \bigcup_{i=0}^{r(\mathbf{x})-1}
\mathcal{T}_{\le 1}(\mathbf{x}^{(i)})$. -/
theorem delTransBall_one_one_eq_biUnion {α : Type*} [DecidableEq α] (x : List α) :
    delTransBall 1 1 x =
      (Finset.range (runCount x)).biUnion (fun i ↦ transBall 1 (delRun x i)) := by
  ext y; simp [delTransBall_eq_transBallSet_delBall, transBallSet_def, delBall_one_eq_image_delRun]

/-- Equation (7) (`\label{eq_exformula}`, powerset form): inclusion-exclusion formula for
$|\mathcal{B}_{1,1}(\mathbf{x})|$. -/
theorem card_delTransBall_one_one_eq_sum_powerset {α : Type*} [DecidableEq α] (x : List α) :
    (#(delTransBall 1 1 x) : ℤ) =
      ∑ I ∈ (Finset.range (runCount x)).powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (#I - 1) * (#(delRunTransBallInter x I) : ℤ) := by
  rw [delTransBall_one_one_eq_biUnion]
  exact card_biUnion_eq_sum_powerset (Finset.range (runCount x))
    (fun i ↦ transBall 1 (delRun x i))

/-- Equation (7) (`\label{eq_exformula}`, indexed by subset size $1 \le s \le r(\mathbf{x})$):
$|\mathcal{B}_{1,1}(\mathbf{x})| = \sum_{s=1}^{r(\mathbf{x})} (-1)^{s-1}
\sum_{I \in \binom{\{0,\ldots,r(\mathbf{x})-1\}}{s}}
|\bigcap_{i \in I} \mathcal{T}_{\le 1}(\mathbf{x}^{(i)})|$. -/
theorem card_delTransBall_one_one_eq_sum_Icc {α : Type*} [DecidableEq α] (x : List α) :
    (#(delTransBall 1 1 x) : ℤ) =
      ∑ s ∈ Finset.Icc 1 (runCount x), (-1 : ℤ) ^ (s - 1) *
        ∑ I ∈ (Finset.range (runCount x)).powersetCard s,
          (#(delRunTransBallInter x I) : ℤ) := by
  rw [card_delTransBall_one_one_eq_sum_powerset, sum_powerset_nonempty_eq_sum_Icc,
    Finset.card_range]

/-! ### Section 2: Vanishing of 4-fold intersections (Lemma III.2) and 3-term truncation -/

/-- If $\mathcal{T}_{\le 1}(\mathbf{x}^{(a)}) \cap \mathcal{T}_{\le 1}(\mathbf{x}^{(b)})$ is
nonempty for $0 \le a < b < r(\mathbf{x})$, then $2 \le b - a \le 4$. -/
theorem gap_bounds_of_mem_transBall_inter {α : Type*} [DecidableEq α] (x : List α)
    {a b : ℕ} (hab : a < b) (hb : b < runCount x) {z : List α}
    (hza : z ∈ transBall 1 (delRun x a)) (hzb : z ∈ transBall 1 (delRun x b)) :
    2 ≤ b - a ∧ b - a ≤ 4 := by
  have hne : delRun x a ≠ delRun x b := fun hEq ↦
    Nat.ne_of_lt hab (delRun_injective x (hab.trans hb) hb hEq)
  have hdist := wordHammingDist_mem_of_transBall_one_inter_nonempty hne
    ⟨z, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩
  rw [wordHammingDist_delRun_eq_sub x (Nat.le_of_lt hab) hb] at hdist
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdist; omega

/-- Lemma III.2 (`\label{lem_fourseq}`): for any $0 \le i_1 < i_2 < i_3 < i_4 < r(\mathbf{x})$,
$\bigcap_{j=1}^4 \mathcal{T}_{\le 1}(\mathbf{x}^{(i_j)}) = \emptyset$. -/
theorem inter_four_transBall_delRun_eq_empty {α : Type*} [DecidableEq α] (x : List α)
    {i₁ i₂ i₃ i₄ : ℕ} (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) (h4 : i₄ < runCount x) :
    transBall 1 (delRun x i₁) ∩ transBall 1 (delRun x i₂) ∩
      transBall 1 (delRun x i₃) ∩ transBall 1 (delRun x i₄) = ∅ := by
  ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩
  have g12 := gap_bounds_of_mem_transBall_inter x h12 (h23.trans (h34.trans h4)) hz1 hz2
  have g23 := gap_bounds_of_mem_transBall_inter x h23 (h34.trans h4) hz2 hz3
  have g34 := gap_bounds_of_mem_transBall_inter x h34 h4 hz3 hz4
  have g14 := gap_bounds_of_mem_transBall_inter x (h12.trans (h23.trans h34)) h4 hz1 hz4
  omega

private lemma exists_four_lt_of_four_le_card {S : Finset ℕ} (hS : 4 ≤ #S) :
    ∃ i₁ ∈ S, ∃ i₂ ∈ S, ∃ i₃ ∈ S, ∃ i₄ ∈ S, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let i₁ := S.min' h1; have hi₁ : i₁ ∈ S := Finset.min'_mem S h1
  let S₁ := S.erase i₁; have hc1 : #S₁ = #S - 1 := Finset.card_erase_of_mem hi₁
  have h2 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let i₂ := S₁.min' h2; have hi₂₁ : i₂ ∈ S₁ := Finset.min'_mem S₁ h2
  have hi₂ : i₂ ∈ S := Finset.mem_of_mem_erase hi₂₁
  let S₂ := S₁.erase i₂; have hc2 : #S₂ = #S₁ - 1 := Finset.card_erase_of_mem hi₂₁
  have h3 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let i₃ := S₂.min' h3; have hi₃₂ : i₃ ∈ S₂ := Finset.min'_mem S₂ h3
  have hi₃₁ : i₃ ∈ S₁ := Finset.mem_of_mem_erase hi₃₂
  have hi₃ : i₃ ∈ S := Finset.mem_of_mem_erase hi₃₁
  let S₃ := S₂.erase i₃; have hc3 : #S₃ = #S₂ - 1 := Finset.card_erase_of_mem hi₃₂
  have h4 : S₃.Nonempty := Finset.card_pos.mp (by omega)
  let i₄ := S₃.min' h4; have hi₄₃ : i₄ ∈ S₃ := Finset.min'_mem S₃ h4
  have hi₄₂ : i₄ ∈ S₂ := Finset.mem_of_mem_erase hi₄₃
  exact ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, i₄, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₄₂),
    lt_of_le_of_ne (Finset.min'_le S i₂ hi₂) (Finset.ne_of_mem_erase hi₂₁).symm,
    lt_of_le_of_ne (Finset.min'_le S₁ i₃ hi₃₁) (Finset.ne_of_mem_erase hi₃₂).symm,
    lt_of_le_of_ne (Finset.min'_le S₂ i₄ hi₄₂) (Finset.ne_of_mem_erase hi₄₃).symm⟩

private lemma delRunTransBallInter_eq_empty_of_four_le {α : Type*} [DecidableEq α] (x : List α)
    {I : Finset ℕ} (hsub : I ⊆ Finset.range (runCount x)) (hcard : 4 ≤ #I) :
    delRunTransBallInter x I = ∅ := by
  rcases exists_four_lt_of_four_le_card hcard with
    ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, i₄, hi₄, h12, h23, h34⟩
  ext z; simp only [Finset.notMem_empty, iff_false]; intro hz
  have hz_all := (mem_delRunTransBallInter (Finset.card_pos.mp (by omega))).mp hz
  have hmem4 : z ∈ transBall 1 (delRun x i₁) ∩ transBall 1 (delRun x i₂) ∩
      transBall 1 (delRun x i₃) ∩ transBall 1 (delRun x i₄) := by
    simp only [Finset.mem_inter]
    exact ⟨⟨⟨hz_all i₁ hi₁, hz_all i₂ hi₂⟩, hz_all i₃ hi₃⟩, hz_all i₄ hi₄⟩
  rw [inter_four_transBall_delRun_eq_empty x h12 h23 h34
    (Finset.mem_range.mp (hsub hi₄))] at hmem4
  exact Finset.notMem_empty z hmem4

private lemma sum_powersetCard_two_eq {f : Finset ℕ → ℤ} (r : ℕ) :
    ∑ I ∈ (Finset.range r).powersetCard 2, f I =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r, f {i, j} := by
  let dom := (Finset.range r).sigma (fun i ↦ Finset.Ico (i + 1) r)
  have himg : dom.image (fun p ↦ ({p.1, p.2} : Finset ℕ)) = (Finset.range r).powersetCard 2 := by
    ext I; simp only [dom, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hir, hij, hjr⟩, rfl⟩; dsimp only at hir hij hjr ⊢
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (by omega)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      rcases hx with (rfl | rfl) <;> omega
    · rintro ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
      have ha : a < r := Finset.mem_range.mp (hsub (by simp))
      have hb : b < r := Finset.mem_range.mp (hsub (by simp))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨a, b⟩, ⟨ha, by dsimp only; omega, hb⟩, rfl⟩
      · exact ⟨⟨b, a⟩, ⟨hb, by dsimp only; omega, ha⟩, Finset.pair_comm b a⟩
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ ↦ ({p.1, p.2} : Finset ℕ)) ↑dom := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
    simp only [dom, Finset.coe_sigma, Finset.coe_range, Finset.coe_Ico, Set.mem_sigma_iff,
      Set.mem_Iio, Set.mem_Ico] at h1 h2; dsimp only at h1 h2 hEq
    have hm1 : i₁ ∈ ({i₂, j₂} : Finset ℕ) := hEq ▸ by simp
    have hm2 : j₁ ∈ ({i₂, j₂} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with (rfl | rfl) <;> rcases hm2 with (h | rfl) <;> try omega
    rfl
  rw [← himg, Finset.sum_image hinj, Finset.sum_sigma]

private lemma sum_powersetCard_three_eq {f : Finset ℕ → ℤ} (r : ℕ) :
    ∑ I ∈ (Finset.range r).powersetCard 3, f I =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Ico (i + 1) r, ∑ k ∈ Finset.Ico (j + 1) r,
        f {i, j, k} := by
  let dom := ((Finset.range r).sigma (fun i ↦ Finset.Ico (i + 1) r)).sigma
    (fun p ↦ Finset.Ico (p.2 + 1) r)
  have himg : dom.image (fun q ↦ ({q.1.1, q.1.2, q.2} : Finset ℕ)) =
      (Finset.range r).powersetCard 3 := by
    ext I; simp only [dom, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨i, j⟩, k⟩, ⟨⟨hir, hij, hjr⟩, hjk, hkr⟩, rfl⟩
      dsimp only at hir hij hjr hjk hkr ⊢
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        rcases hx with (rfl | rfl | rfl) <;> omega
      · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    · rintro ⟨hsub, hcard⟩
      rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have ha : a < r := Finset.mem_range.mp (hsub (by simp))
      have hb : b < r := Finset.mem_range.mp (hsub (by simp))
      have hc : c < r := Finset.mem_range.mp (hsub (by simp))
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨⟨⟨a, b⟩, c⟩, ⟨⟨ha, by dsimp only; omega, hb⟩, by dsimp only; omega, hc⟩, rfl⟩
      · exact ⟨⟨⟨a, c⟩, b⟩, ⟨⟨ha, by dsimp only; omega, hc⟩, by dsimp only; omega, hb⟩,
          by ext w; simp; tauto⟩
      · omega
      · exact ⟨⟨⟨c, a⟩, b⟩, ⟨⟨hc, by dsimp only; omega, ha⟩, by dsimp only; omega, hb⟩,
          by ext w; simp; tauto⟩
      · exact ⟨⟨⟨b, a⟩, c⟩, ⟨⟨hb, by dsimp only; omega, ha⟩, by dsimp only; omega, hc⟩,
          by ext w; simp; tauto⟩
      · omega
      · exact ⟨⟨⟨b, c⟩, a⟩, ⟨⟨hb, by dsimp only; omega, hc⟩, by dsimp only; omega, ha⟩,
          by ext w; simp; tauto⟩
      · exact ⟨⟨⟨c, b⟩, a⟩, ⟨⟨hc, by dsimp only; omega, hb⟩, by dsimp only; omega, ha⟩,
          by ext w; simp; tauto⟩
  have hinj : Set.InjOn (fun q : Σ _ : Σ _ : ℕ, ℕ, ℕ ↦ ({q.1.1, q.1.2, q.2} : Finset ℕ)) ↑dom := by
    rintro ⟨⟨i₁, j₁⟩, k₁⟩ h1 ⟨⟨i₂, j₂⟩, k₂⟩ h2 hEq
    simp only [dom, Finset.coe_sigma, Finset.coe_range, Finset.coe_Ico, Set.mem_sigma_iff,
      Set.mem_Iio, Set.mem_Ico] at h1 h2; dsimp only at h1 h2 hEq
    have hm1 : i₁ ∈ ({i₂, j₂, k₂} : Finset ℕ) := hEq ▸ by simp
    have hm2 : j₁ ∈ ({i₂, j₂, k₂} : Finset ℕ) := hEq ▸ by simp
    have hm3 : k₁ ∈ ({i₂, j₂, k₂} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
    rcases hm1 with (rfl | rfl | rfl) <;>
      rcases hm2 with (h2' | rfl | rfl) <;>
      rcases hm3 with (h3' | h3'' | rfl) <;> try omega
    rfl
  rw [← himg, Finset.sum_image hinj, Finset.sum_sigma, Finset.sum_sigma]

/-- Three-term truncated inclusion-exclusion identity for $|\mathcal{B}_{1,1}(\mathbf{x})|$
obtained by combining Equation (7) with Lemma III.2. -/
theorem card_delTransBall_one_one_eq_sum_three {α : Type*} [DecidableEq α] (x : List α) :
    (#(delTransBall 1 1 x) : ℤ) =
      (∑ i ∈ Finset.range (runCount x), (#(transBall 1 (delRun x i)) : ℤ)) -
        (∑ i ∈ Finset.range (runCount x), ∑ j ∈ Finset.Ico (i + 1) (runCount x),
          (#(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j)) : ℤ)) +
        (∑ i ∈ Finset.range (runCount x), ∑ j ∈ Finset.Ico (i + 1) (runCount x),
          ∑ k ∈ Finset.Ico (j + 1) (runCount x),
            (#(transBall 1 (delRun x i) ∩ transBall 1 (delRun x j) ∩
              transBall 1 (delRun x k)) : ℤ)) := by
  rw [card_delTransBall_one_one_eq_sum_Icc]; set r := runCount x
  have hkeep :
      ∑ s ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (s - 1) *
        ∑ I ∈ (Finset.range r).powersetCard s, (#(delRunTransBallInter x I) : ℤ) =
      ∑ s ∈ (Finset.Icc 1 r).filter (· ∈ ({1, 2, 3} : Finset ℕ)), (-1 : ℤ) ^ (s - 1) *
        ∑ I ∈ (Finset.range r).powersetCard s, (#(delRunTransBallInter x I) : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 r) (· ∈ ({1, 2, 3} : Finset ℕ))]
    have htail : ∑ s ∈ (Finset.Icc 1 r).filter (fun s ↦ s ∉ ({1, 2, 3} : Finset ℕ)),
        (-1 : ℤ) ^ (s - 1) *
          ∑ I ∈ (Finset.range r).powersetCard s, (#(delRunTransBallInter x I) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hs
      have hsum0 :
          ∑ I ∈ (Finset.range r).powersetCard s, (#(delRunTransBallInter x I) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun I hI ↦ ?_
        rcases Finset.mem_powersetCard.mp hI with ⟨hsub, hcard⟩
        rw [delRunTransBallInter_eq_empty_of_four_le x hsub (by omega)]; simp
      rw [hsum0, mul_zero]
    rw [htail, add_zero]
  have hext :
      ∑ s ∈ (Finset.Icc 1 r).filter (· ∈ ({1, 2, 3} : Finset ℕ)), (-1 : ℤ) ^ (s - 1) *
        ∑ I ∈ (Finset.range r).powersetCard s, (#(delRunTransBallInter x I) : ℤ) =
      ∑ s ∈ ({1, 2, 3} : Finset ℕ), (-1 : ℤ) ^ (s - 1) *
        ∑ I ∈ (Finset.range r).powersetCard s, (#(delRunTransBallInter x I) : ℤ) := by
    refine Finset.sum_subset (fun _ h ↦ (Finset.mem_filter.mp h).2) fun s hs hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hs hnot
    rw [Finset.powersetCard_eq_empty.mpr (by simpa using (by omega : r < s))]; simp
  rw [hkeep, hext]
  have h123 : ({1, 2, 3} : Finset ℕ) = insert 1 (insert 2 {3}) := rfl
  rw [h123, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.powersetCard_one, Finset.sum_map, sum_powersetCard_two_eq, sum_powersetCard_three_eq]
  simp [delRunTransBallInter_pair, delRunTransBallInter_triple]; ring

/-! ### Section 3: Run structure, run classes (Definitions III.1–III.2), and Corollary III.1 -/

private inductive IsRunList {α : Type*} : List (List α) → Prop
  | nil : IsRunList []
  | singleton {r : List α} (a : α) (hl : 1 ≤ r.length) (hr : r = List.replicate r.length a) :
      IsRunList [r]
  | cons_cons {r₁ r₂ : List α} {rs : List (List α)} (a : α) (hl : 1 ≤ r₁.length)
      (hr : r₁ = List.replicate r₁.length a) (hne : r₁.head? ≠ r₂.head?)
      (hrest : IsRunList (r₂ :: rs)) : IsRunList (r₁ :: r₂ :: rs)

@[simp]
private lemma head?_replicate_succ {α : Type*} (n : ℕ) (a : α) :
    (List.replicate (n + 1) a).head? = some a := rfl

private lemma runs_replicate_append_of_head_ne {α : Type*} [DecidableEq α] (a : α) :
    ∀ {l : ℕ} {ys : List α}, 1 ≤ l → ys.head? ≠ some a →
      runs (List.replicate l a ++ ys) = List.replicate l a :: runs ys
  | 0, _, hl, _ => by omega
  | 1, [], _, _ => by simp
  | 1, b :: ys, _, hne => by
    have hab : a ≠ b := fun h ↦ hne (by simp [h]); simp [hab]
  | l + 2, ys, _, hne => by
    have ih := runs_replicate_append_of_head_ne a (l := l + 1) (ys := ys) (by omega) hne
    have hcons : List.replicate (l + 2) a ++ ys = a :: a :: (List.replicate l a ++ ys) := rfl
    have htail : a :: (List.replicate l a ++ ys) = List.replicate (l + 1) a ++ ys := rfl
    rw [hcons, runs_cons_cons, htail, ih]; simp [List.replicate_succ]

private lemma isRunList_head_spec {α : Type*} :
    ∀ {r : List α} {rs : List (List α)}, IsRunList (r :: rs) →
      ∃ a, 1 ≤ r.length ∧ r = List.replicate r.length a
  | _, [], IsRunList.singleton a hl hr => ⟨a, hl, hr⟩
  | _, _ :: _, IsRunList.cons_cons a hl hr _ _ => ⟨a, hl, hr⟩

private theorem runs_flatten_of_isRunList {α : Type*} [DecidableEq α] :
    ∀ {L : List (List α)}, IsRunList L → runs L.flatten = L
  | [], IsRunList.nil => rfl
  | [r], IsRunList.singleton a hl hr => by
    rw [List.flatten_singleton, hr]
    simpa using runs_replicate_append_of_head_ne a (ys := []) hl (by simp)
  | r₁ :: r₂ :: rs, IsRunList.cons_cons a₁ hl₁ hr₁ hne12 hrest => by
    have ih := runs_flatten_of_isRunList hrest
    rcases isRunList_head_spec hrest with ⟨a₂, hl₂, hr₂⟩
    have ha2_head : (r₂ :: rs).flatten.head? = some a₂ := by
      cases hl₂_eq : r₂.length with
      | zero => omega
      | succ m => rw [List.flatten_cons, hr₂, hl₂_eq]; rfl
    have ha12 : a₁ ≠ a₂ := by
      intro hEq; apply hne12
      cases hl₁_eq : r₁.length with
      | zero => omega
      | succ m1 =>
        cases hl₂_eq : r₂.length with
        | zero => omega
        | succ m2 => rw [hr₁, hl₁_eq, hr₂, hl₂_eq, hEq]; rfl
    have hhead_ne : (r₂ :: rs).flatten.head? ≠ some a₁ := by
      rw [ha2_head]; exact fun h ↦ ha12 (Option.some.inj h).symm
    have hflat : (r₁ :: r₂ :: rs).flatten =
        List.replicate r₁.length a₁ ++ (r₂ :: rs).flatten := by
      rw [List.flatten_cons]; nth_rw 1 [hr₁]
    rw [hflat, runs_replicate_append_of_head_ne a₁ hl₁ hhead_ne, ← hr₁, ih]

private theorem isRunList_runs {α : Type*} [DecidableEq α] (x : List α) :
    IsRunList (runs x) := by
  induction x using List.twoStepInduction with
  | nil => exact IsRunList.nil
  | singleton a => exact IsRunList.singleton a (by simp) rfl
  | cons_cons a b t _ ih =>
    have hbt := ih b
    rcases List.exists_cons_of_ne_nil (by simp : runs (b :: t) ≠ []) with ⟨r, rs, hrs⟩
    rw [hrs] at hbt; rw [runs_cons_cons]
    split_ifs with hab
    · subst hab; rw [hrs]
      rcases isRunList_head_spec hbt with ⟨c, hl, hr⟩
      have hca : c = a := by
        have hflat := congrArg List.head? (flatten_runs (a :: t)); rw [hrs] at hflat
        cases hlen : r.length with
        | zero => omega
        | succ m => rw [List.flatten_cons, hr, hlen] at hflat; exact Option.some.inj hflat
      subst hca
      have hcons_rep : c :: r = List.replicate (c :: r).length c := by
        rw [hr]; simp [List.replicate_succ]
      cases hbt with
      | singleton _ _ _ => exact IsRunList.singleton c (by simp) hcons_rep
      | cons_cons _ _ _ hne12 hrest =>
        refine IsRunList.cons_cons c (by simp) hcons_rep ?_ hrest
        cases hlen : r.length with
        | zero => omega
        | succ m => rw [hr, hlen] at hne12; simpa using hne12
    · rw [hrs]
      refine IsRunList.cons_cons a (by simp) rfl ?_ hbt
      have hflat := congrArg List.head? (flatten_runs (b :: t)); rw [hrs] at hflat
      rcases isRunList_head_spec hbt with ⟨c, hl, hr⟩
      cases hlen : r.length with
      | zero => omega
      | succ m =>
        rw [List.flatten_cons, hr, hlen] at hflat
        have hcb : c = b := Option.some.inj hflat; subst hcb; rw [hr, hlen]; simp [hab]

private lemma isRunList_mem_spec {α : Type*} :
    ∀ {L : List (List α)}, IsRunList L → ∀ r ∈ L, ∃ a, 1 ≤ r.length ∧ r = List.replicate r.length a
  | [], _, _, h => by simp at h
  | [_], IsRunList.singleton a hl hr, r', hr' => by
    simp only [List.mem_singleton] at hr'; subst hr'; exact ⟨a, hl, hr⟩
  | _ :: _ :: _, IsRunList.cons_cons a hl hr _ hrest, r', hr' => by
    rcases List.mem_cons.mp hr' with (rfl | hr'')
    · exact ⟨a, hl, hr⟩
    · exact isRunList_mem_spec hrest r' hr''

private lemma isRunList_adj_head_ne {α : Type*} :
    ∀ {L : List (List α)}, IsRunList L → ∀ {i : ℕ} (hi : i + 1 < L.length),
      L[i].head? ≠ L[i + 1].head?
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, IsRunList.cons_cons _ _ _ hne12 _, 0, _ => hne12
  | _ :: _ :: _, IsRunList.cons_cons _ _ _ _ hrest, i + 1, hi =>
    isRunList_adj_head_ne hrest (by simp at hi ⊢; omega)

private lemma isRunList_take {α : Type*} :
    ∀ {L : List (List α)}, IsRunList L → ∀ n : ℕ, IsRunList (L.take n)
  | [], _, _ => by simp [IsRunList.nil]
  | _, _, 0 => by simp [IsRunList.nil]
  | [_], hL, _ + 1 => by simpa using hL
  | _ :: _ :: _, IsRunList.cons_cons a hl hr _ _, 1 => IsRunList.singleton a hl hr
  | _ :: _ :: _, IsRunList.cons_cons a hl hr hne12 hrest, n + 2 => by
    have ih := isRunList_take hrest (n + 1)
    simp only [List.take_succ_cons] at ih ⊢; exact IsRunList.cons_cons a hl hr hne12 ih

private lemma isRunList_drop {α : Type*} :
    ∀ {L : List (List α)}, IsRunList L → ∀ n : ℕ, IsRunList (L.drop n)
  | _, hL, 0 => hL
  | [], _, _ + 1 => by simp [IsRunList.nil]
  | [_], _, _ + 1 => by simp [IsRunList.nil]
  | _ :: _ :: _, IsRunList.cons_cons _ _ _ _ hrest, n + 1 => isRunList_drop hrest n

private lemma isRunList_append {α : Type*} :
    ∀ {L₁ L₂ : List (List α)}, IsRunList L₁ → IsRunList L₂ →
      (∀ r₁ ∈ L₁.getLast?, ∀ r₂ ∈ L₂.head?, r₁.head? ≠ r₂.head?) →
      IsRunList (L₁ ++ L₂)
  | [], _, _, h2, _ => h2
  | [_], [], h1, _, _ => by simp only [List.append_nil]; exact h1
  | [_], r₂ :: rs₂, IsRunList.singleton a hl hr, h2, hadj =>
    IsRunList.cons_cons a hl hr (hadj _ (by simp) r₂ (by simp)) h2
  | _ :: _ :: _, L₂, IsRunList.cons_cons a hl hr hne12 hrest, h2, hadj =>
    IsRunList.cons_cons a hl hr hne12
      (isRunList_append hrest h2 (fun r h1' r' h2' ↦ hadj r (by simpa using h1') r' h2'))

/-- Every run in `runs x` has length at least `1`. -/
theorem one_le_run_length {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < runCount x) : 1 ≤ ((runs x)[i]'(runCount_def x ▸ hi)).length :=
  (isRunList_mem_spec (isRunList_runs x) ((runs x)[i]'(runCount_def x ▸ hi))
    (List.getElem_mem (runCount_def x ▸ hi))).choose_spec.1

/-- Each run in `runs x` is a nonempty repetition of a single symbol. -/
theorem run_eq_replicate {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < runCount x) :
    ∃ a : α, ((runs x)[i]'(runCount_def x ▸ hi))[0]? = some a ∧
      (runs x)[i]'(runCount_def x ▸ hi) =
        List.replicate ((runs x)[i]'(runCount_def x ▸ hi)).length a := by
  have hi' : i < (runs x).length := runCount_def x ▸ hi
  rcases isRunList_mem_spec (isRunList_runs x) ((runs x)[i]'hi') (List.getElem_mem hi') with
    ⟨a, hl, hr⟩
  refine ⟨a, ?_, hr⟩
  cases hlen : ((runs x)[i]'hi').length with
  | zero => omega
  | succ m => rw [hr, hlen]; rfl

/-- Adjacent runs in `runs x` have distinct head symbols. -/
theorem run_head_ne_next {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i + 1 < runCount x) :
    ((runs x)[i]'(Nat.lt_of_succ_lt (runCount_def x ▸ hi))).head? ≠
      ((runs x)[i + 1]'(runCount_def x ▸ hi)).head? :=
  isRunList_adj_head_ne (isRunList_runs x) (runCount_def x ▸ hi)

/-- Indexing into `runs x` via `getD` coincides with `getElem` when in bounds. -/
theorem getD_runs_eq {α : Type*} [DecidableEq α] (x : List α) (i : ℕ)
    (hi : i < runCount x) : (runs x).getD i [] = (runs x)[i]'(runCount_def x ▸ hi) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (runCount_def x ▸ hi), Option.getD_some]

/-- Decomposition of `delRun x i` as the flattened list obtained by replacing the $i$-th run with
its tail. -/
theorem delRun_eq_flatten_split {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi : i < runCount x) :
    delRun x i =
      ((runs x).take i ++ ((runs x)[i]'(runCount_def x ▸ hi)).tail ::
        (runs x).drop (i + 1)).flatten := by
  rw [delRun_def, getD_runs_eq x i hi, List.set_eq_take_append_cons_drop]
  have hlt : i < (runs x).length := runCount_def x ▸ hi
  simp [hlt]

/-- Splitting `l.take (i + 1)` into `l.take i ++ [l[i]]` when `i < l.length`. -/
private lemma take_add_one_of_lt {β : Type*} (l : List β) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

/-- Definition III.1 (`\label{dfn_setofruns}`) and Definition III.2: indices $i$ of runs of
length at least $2$. -/
def runIdxGeTwo {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x)).filter fun i ↦ 2 ≤ ((runs x).getD i []).length

/-- The count $r_{\ge 2} = |\mathcal{R}_{\ge 2}|$ of runs of length at least $2$. -/
def rGeTwo {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxGeTwo x)

/-- Definitional unfolding of `rGeTwo`. -/
theorem rGeTwo_def {α : Type*} [DecidableEq α] (x : List α) :
    rGeTwo x = #(runIdxGeTwo x) := rfl

/-- Definition III.1 (`\label{dfn_setofruns}`) and Definition III.2: indices $i$ of interior
length-$1$ runs flanked by runs of the same symbol ($a_{i-1} = a_{i+1}$). -/
def runIdxOnePrime {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x)).filter fun i ↦
    0 < i ∧ i + 1 < runCount x ∧ ((runs x).getD i []).length = 1 ∧
      ((runs x).getD (i - 1) [])[0]? = ((runs x).getD (i + 1) [])[0]?

/-- The count $r_1' = |\mathcal{R}_1'|$ of interior length-$1$ runs with $a_{i-1} = a_{i+1}$. -/
def rOnePrime {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxOnePrime x)

/-- Definitional unfolding of `rOnePrime`. -/
theorem rOnePrime_def {α : Type*} [DecidableEq α] (x : List α) :
    rOnePrime x = #(runIdxOnePrime x) := rfl

/-- Definition III.1 (`\label{dfn_setofruns}`) and Definition III.2: indices $i$ of interior
length-$1$ runs flanked by runs of distinct symbols ($a_{i-1} \ne a_{i+1}$). -/
def runIdxOneDoublePrime {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x)).filter fun i ↦
    0 < i ∧ i + 1 < runCount x ∧ ((runs x).getD i []).length = 1 ∧
      ((runs x).getD (i - 1) [])[0]? ≠ ((runs x).getD (i + 1) [])[0]?

/-- The count $r_1'' = |\mathcal{R}_1''|$ of interior length-$1$ runs with $a_{i-1} \ne a_{i+1}$. -/
def rOneDoublePrime {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxOneDoublePrime x)

/-- Definitional unfolding of `rOneDoublePrime`. -/
theorem rOneDoublePrime_def {α : Type*} [DecidableEq α] (x : List α) :
    rOneDoublePrime x = #(runIdxOneDoublePrime x) := rfl

/-- Definition III.1 (`\label{dfn_setofruns}`) and Definition III.2: indices $i$ of boundary
length-$1$ runs ($i = 0$ or $i = r(\mathbf{x}) - 1$). -/
def runIdxOneSide {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x)).filter fun i ↦
    (i = 0 ∨ i + 1 = runCount x) ∧ ((runs x).getD i []).length = 1

/-- The count $r_1^{\mathrm{side}} = |\mathcal{R}_1^{\mathrm{side}}|$ of boundary length-$1$
runs. -/
def rOneSide {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxOneSide x)

/-- Definitional unfolding of `rOneSide`. -/
theorem rOneSide_def {α : Type*} [DecidableEq α] (x : List α) :
    rOneSide x = #(runIdxOneSide x) := rfl

/-- Definition III.2: indices $0 \le i < r(\mathbf{x}) - 4$ with $l_{i+1} = l_{i+3} = 1$ and
$a_i = a_{i+2} = a_{i+4}$. -/
def runIdxOnePair {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x - 4)).filter fun i ↦
    ((runs x).getD (i + 1) []).length = 1 ∧ ((runs x).getD (i + 3) []).length = 1 ∧
      ((runs x).getD i [])[0]? = ((runs x).getD (i + 2) [])[0]? ∧
      ((runs x).getD (i + 2) [])[0]? = ((runs x).getD (i + 4) [])[0]?

/-- The count $r_1^{\mathrm{pair}}$ of Definition III.2. -/
def rOnePair {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxOnePair x)

/-- Definitional unfolding of `rOnePair`. -/
theorem rOnePair_def {α : Type*} [DecidableEq α] (x : List α) :
    rOnePair x = #(runIdxOnePair x) := rfl

/-- Definition III.2: indices $0 \le i < r(\mathbf{x}) - 2$ with $l_{i+1} = 2$ and
$a_i = a_{i+2}$. -/
def runIdxTwoIn {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x - 2)).filter fun i ↦
    ((runs x).getD (i + 1) []).length = 2 ∧
      ((runs x).getD i [])[0]? = ((runs x).getD (i + 2) [])[0]?

/-- The count $r_2^{\mathrm{in}}$ of Definition III.2. -/
def rTwoIn {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxTwoIn x)

/-- Definitional unfolding of `rTwoIn`. -/
theorem rTwoIn_def {α : Type*} [DecidableEq α] (x : List α) :
    rTwoIn x = #(runIdxTwoIn x) := rfl

/-- Indices $0 \le i < r(\mathbf{x}) - 3$ with $l_{i+1} = l_{i+2} = 1$ and $a_i = a_{i+3}$
(the $q > 2$ triple-rotation overlap configuration omitted in Lemma III.4(iii) and Theorem III.2
of the source preprint). -/
def runIdxThreeIn {α : Type*} [DecidableEq α] (x : List α) : Finset ℕ :=
  (Finset.range (runCount x - 3)).filter fun i ↦
    ((runs x).getD (i + 1) []).length = 1 ∧ ((runs x).getD (i + 2) []).length = 1 ∧
      ((runs x).getD i [])[0]? = ((runs x).getD (i + 3) [])[0]?

/-- The count $r_3^{\mathrm{in}} = |\text{runIdxThreeIn}(\mathbf{x})|$. -/
def rThreeIn {α : Type*} [DecidableEq α] (x : List α) : ℕ := #(runIdxThreeIn x)

/-- Definitional unfolding of `rThreeIn`. -/
theorem rThreeIn_def {α : Type*} [DecidableEq α] (x : List α) :
    rThreeIn x = #(runIdxThreeIn x) := rfl

theorem mem_runIdxGeTwo {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxGeTwo x ↔
      ∃ hi : i < runCount x, 2 ≤ ((runs x)[i]'(runCount_def x ▸ hi)).length := by
  simp only [runIdxGeTwo, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, h⟩ ↦ ⟨hi, by rwa [getD_runs_eq x i hi] at h⟩,
    fun ⟨hi, h⟩ ↦ ⟨hi, by rwa [getD_runs_eq x i hi]⟩⟩

theorem mem_runIdxOnePrime {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxOnePrime x ↔
      ∃ (hi0 : 0 < i) (hi1 : i + 1 < runCount x),
        ((runs x)[i]'(Nat.lt_of_succ_lt (runCount_def x ▸ hi1))).length = 1 ∧
          ((runs x)[i - 1]'(by rw [runCount_def] at hi1; omega))[0]? =
            ((runs x)[i + 1]'(runCount_def x ▸ hi1))[0]? := by
  simp only [runIdxOnePrime, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hi0, hi1, hl, ha⟩ ↦ ?_, fun ⟨hi0, hi1, hl, ha⟩ ↦ ?_⟩
  · have hprev : i - 1 < runCount x := by rw [runCount_def] at hi1 ⊢; omega
    rw [getD_runs_eq x i hi] at hl
    rw [getD_runs_eq x (i - 1) hprev, getD_runs_eq x (i + 1) hi1] at ha
    exact ⟨hi0, hi1, hl, ha⟩
  · have hi : i < runCount x := Nat.lt_of_succ_lt hi1
    have hprev : i - 1 < runCount x := by rw [runCount_def] at hi1 ⊢; omega
    refine ⟨hi, hi0, hi1, ?_, ?_⟩
    · rwa [getD_runs_eq x i hi]
    · rwa [getD_runs_eq x (i - 1) hprev, getD_runs_eq x (i + 1) hi1]

theorem mem_runIdxOneDoublePrime {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxOneDoublePrime x ↔
      ∃ (hi0 : 0 < i) (hi1 : i + 1 < runCount x),
        ((runs x)[i]'(Nat.lt_of_succ_lt (runCount_def x ▸ hi1))).length = 1 ∧
          ((runs x)[i - 1]'(by rw [runCount_def] at hi1; omega))[0]? ≠
            ((runs x)[i + 1]'(runCount_def x ▸ hi1))[0]? := by
  simp only [runIdxOneDoublePrime, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hi0, hi1, hl, ha⟩ ↦ ?_, fun ⟨hi0, hi1, hl, ha⟩ ↦ ?_⟩
  · have hprev : i - 1 < runCount x := by rw [runCount_def] at hi1 ⊢; omega
    rw [getD_runs_eq x i hi] at hl
    rw [getD_runs_eq x (i - 1) hprev, getD_runs_eq x (i + 1) hi1] at ha
    exact ⟨hi0, hi1, hl, ha⟩
  · have hi : i < runCount x := Nat.lt_of_succ_lt hi1
    have hprev : i - 1 < runCount x := by rw [runCount_def] at hi1 ⊢; omega
    refine ⟨hi, hi0, hi1, ?_, ?_⟩
    · rwa [getD_runs_eq x i hi]
    · rwa [getD_runs_eq x (i - 1) hprev, getD_runs_eq x (i + 1) hi1]

theorem mem_runIdxOneSide {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxOneSide x ↔
      ∃ hi : i < runCount x, (i = 0 ∨ i + 1 = runCount x) ∧
        ((runs x)[i]'(runCount_def x ▸ hi)).length = 1 := by
  simp only [runIdxOneSide, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, hs, hl⟩ ↦ ⟨hi, hs, by rwa [getD_runs_eq x i hi] at hl⟩,
    fun ⟨hi, hs, hl⟩ ↦ ⟨hi, hs, by rwa [getD_runs_eq x i hi]⟩⟩

theorem mem_runIdxOnePair {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxOnePair x ↔
      ∃ hi4 : i + 4 < runCount x,
        ((runs x)[i + 1]'(by rw [runCount_def] at hi4; omega)).length = 1 ∧
          ((runs x)[i + 3]'(by rw [runCount_def] at hi4; omega)).length = 1 ∧
          ((runs x)[i]'(by rw [runCount_def] at hi4; omega))[0]? =
            ((runs x)[i + 2]'(by rw [runCount_def] at hi4; omega))[0]? ∧
          ((runs x)[i + 2]'(by rw [runCount_def] at hi4; omega))[0]? =
            ((runs x)[i + 4]'(runCount_def x ▸ hi4))[0]? := by
  simp only [runIdxOnePair, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hl1, hl3, ha02, ha24⟩ ↦ ?_, fun ⟨hi4, hl1, hl3, ha02, ha24⟩ ↦ ?_⟩
  · have hi4 : i + 4 < runCount x := by omega
    have hi0 : i < runCount x := by omega
    have hi1 : i + 1 < runCount x := by omega
    have hi2 : i + 2 < runCount x := by omega
    have hi3 : i + 3 < runCount x := by omega
    rw [getD_runs_eq x (i + 1) hi1] at hl1
    rw [getD_runs_eq x (i + 3) hi3] at hl3
    rw [getD_runs_eq x i hi0, getD_runs_eq x (i + 2) hi2] at ha02
    rw [getD_runs_eq x (i + 2) hi2, getD_runs_eq x (i + 4) hi4] at ha24
    exact ⟨hi4, hl1, hl3, ha02, ha24⟩
  · have hi0 : i < runCount x := by omega
    have hi1 : i + 1 < runCount x := by omega
    have hi2 : i + 2 < runCount x := by omega
    have hi3 : i + 3 < runCount x := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rwa [getD_runs_eq x (i + 1) hi1]
    · rwa [getD_runs_eq x (i + 3) hi3]
    · rwa [getD_runs_eq x i hi0, getD_runs_eq x (i + 2) hi2]
    · rwa [getD_runs_eq x (i + 2) hi2, getD_runs_eq x (i + 4) hi4]

theorem mem_runIdxTwoIn {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxTwoIn x ↔
      ∃ hi2 : i + 2 < runCount x,
        ((runs x)[i + 1]'(by rw [runCount_def] at hi2; omega)).length = 2 ∧
          ((runs x)[i]'(by rw [runCount_def] at hi2; omega))[0]? =
            ((runs x)[i + 2]'(runCount_def x ▸ hi2))[0]? := by
  simp only [runIdxTwoIn, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hl1, ha02⟩ ↦ ?_, fun ⟨hi2, hl1, ha02⟩ ↦ ?_⟩
  · have hi2 : i + 2 < runCount x := by omega
    have hi0 : i < runCount x := by omega
    have hi1 : i + 1 < runCount x := by omega
    rw [getD_runs_eq x (i + 1) hi1] at hl1
    rw [getD_runs_eq x i hi0, getD_runs_eq x (i + 2) hi2] at ha02
    exact ⟨hi2, hl1, ha02⟩
  · have hi0 : i < runCount x := by omega
    have hi1 : i + 1 < runCount x := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rwa [getD_runs_eq x (i + 1) hi1]
    · rwa [getD_runs_eq x i hi0, getD_runs_eq x (i + 2) hi2]

theorem mem_runIdxThreeIn {α : Type*} [DecidableEq α] {x : List α} {i : ℕ} :
    i ∈ runIdxThreeIn x ↔
      ∃ hi3 : i + 3 < runCount x,
        ((runs x)[i + 1]'(by rw [runCount_def] at hi3; omega)).length = 1 ∧
          ((runs x)[i + 2]'(by rw [runCount_def] at hi3; omega)).length = 1 ∧
          ((runs x)[i]'(by rw [runCount_def] at hi3; omega))[0]? =
            ((runs x)[i + 3]'(runCount_def x ▸ hi3))[0]? := by
  simp only [runIdxThreeIn, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hl1, hl2, ha03⟩ ↦ ?_, fun ⟨hi3, hl1, hl2, ha03⟩ ↦ ?_⟩
  · have hi3 : i + 3 < runCount x := by omega
    have hi0 : i < runCount x := by omega
    have hi1 : i + 1 < runCount x := by omega
    have hi2 : i + 2 < runCount x := by omega
    rw [getD_runs_eq x (i + 1) hi1] at hl1
    rw [getD_runs_eq x (i + 2) hi2] at hl2
    rw [getD_runs_eq x i hi0, getD_runs_eq x (i + 3) hi3] at ha03
    exact ⟨hi3, hl1, hl2, ha03⟩
  · have hi0 : i < runCount x := by omega
    have hi1 : i + 1 < runCount x := by omega
    have hi2 : i + 2 < runCount x := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rwa [getD_runs_eq x (i + 1) hi1]
    · rwa [getD_runs_eq x (i + 2) hi2]
    · rwa [getD_runs_eq x i hi0, getD_runs_eq x (i + 3) hi3]

/-- Partition of `{0, ..., r(x) - 1}` into the four disjoint run classes of Definition III.1. -/
theorem runIdx_partition {α : Type*} [DecidableEq α] (x : List α) :
    Finset.range (runCount x) =
      runIdxGeTwo x ∪ (runIdxOnePrime x ∪ (runIdxOneDoublePrime x ∪ runIdxOneSide x)) ∧
    Disjoint (runIdxGeTwo x)
      (runIdxOnePrime x ∪ (runIdxOneDoublePrime x ∪ runIdxOneSide x)) ∧
    Disjoint (runIdxOnePrime x) (runIdxOneDoublePrime x ∪ runIdxOneSide x) ∧
    Disjoint (runIdxOneDoublePrime x) (runIdxOneSide x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp only [Finset.mem_range, Finset.mem_union, mem_runIdxGeTwo, mem_runIdxOnePrime,
      mem_runIdxOneDoublePrime, mem_runIdxOneSide]
    constructor
    · intro hi; have hpos := one_le_run_length x hi
      by_cases h2 : 2 ≤ ((runs x)[i]'(runCount_def x ▸ hi)).length
      · exact Or.inl ⟨hi, h2⟩
      · have h1 : ((runs x)[i]'(runCount_def x ▸ hi)).length = 1 := by omega
        by_cases hside : i = 0 ∨ i + 1 = runCount x
        · exact Or.inr (Or.inr (Or.inr ⟨hi, hside, h1⟩))
        · have hi0 : 0 < i := by omega
          have hi1 : i + 1 < runCount x := by omega
          by_cases ha : ((runs x)[i - 1]'(by rw [runCount_def] at hi1; omega))[0]? =
              ((runs x)[i + 1]'(runCount_def x ▸ hi1))[0]?
          · exact Or.inr (Or.inl ⟨hi0, hi1, h1, ha⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hi0, hi1, h1, ha⟩))
    · rintro (⟨hi, _⟩ | ⟨_, hi1, _, _⟩ | ⟨_, hi1, _, _⟩ | ⟨hi, _, _⟩) <;> omega
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases mem_runIdxGeTwo.mp hi1 with ⟨_, h2⟩
    simp only [Finset.mem_union, mem_runIdxOnePrime, mem_runIdxOneDoublePrime,
      mem_runIdxOneSide] at hi2
    rcases hi2 with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1⟩ <;> omega
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases mem_runIdxOnePrime.mp hi1 with ⟨_, _, _, ha⟩
    simp only [Finset.mem_union, mem_runIdxOneDoublePrime, mem_runIdxOneSide] at hi2
    rcases hi2 with ⟨_, _, _, ha'⟩ | ⟨_, hs, _⟩
    · exact ha' ha
    · omega
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases mem_runIdxOneDoublePrime.mp hi1 with ⟨_, _, _, _⟩
    rcases mem_runIdxOneSide.mp hi2 with ⟨_, hs, _⟩; omega

/-- Partition identity for the four run classes of Definition III.1:
$r(\mathbf{x}) = r_{\ge 2} + r_1' + r_1'' + r_1^{\mathrm{side}}$. -/
theorem runCount_eq_rGeTwo_add_rOne {α : Type*} [DecidableEq α] (x : List α) :
    runCount x = rGeTwo x + rOnePrime x + rOneDoublePrime x + rOneSide x := by
  rcases runIdx_partition x with ⟨hunion, hd1, hd2, hd3⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_range, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd3] at hcard
  dsimp only [rGeTwo, rOnePrime, rOneDoublePrime, rOneSide]; omega

private lemma isRunList_take_append_cons_drop {α : Type*} [DecidableEq α] (x : List α)
    {k : ℕ} (hk : k ≤ runCount x) {m : List α} {rest : List (List α)}
    (hrest : IsRunList (m :: rest))
    (hprev : ∀ p, p + 1 = k → ∀ hp : p < runCount x,
      ((runs x)[p]'(runCount_def x ▸ hp)).head? ≠ m.head?) :
    IsRunList ((runs x).take k ++ m :: rest) := by
  refine isRunList_append (isRunList_take (isRunList_runs x) k) hrest fun r₁ hr₁ r₂ hr₂ ↦ ?_
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr₂; subst hr₂
  cases hk_eq : k with
  | zero => simp [hk_eq] at hr₁
  | succ p =>
    subst hk_eq
    have hp : p < (runs x).length := by rw [runCount_def] at hk; omega
    have hlast : ((runs x).take (p + 1)).getLast? = some ((runs x)[p]'hp) := by
      rw [List.getLast?_take]; simp [hp]
    rw [hlast] at hr₁; simp only [Option.mem_def, Option.some.injEq] at hr₁; subst hr₁
    exact hprev p rfl (runCount_def x ▸ hp)

private lemma isRunList_cons_drop_of_head_ne {α : Type*} [DecidableEq α] (x : List α)
    {k : ℕ} {m : List α} (a : α) (hl : 1 ≤ m.length) (hm : m = List.replicate m.length a)
    (hnext : ∀ hk : k < runCount x, m.head? ≠ ((runs x)[k]'(runCount_def x ▸ hk)).head?) :
    IsRunList (m :: (runs x).drop k) := by
  have hdrop := isRunList_drop (isRunList_runs x) k
  cases hdrop_eq : (runs x).drop k with
  | nil => exact IsRunList.singleton a hl hm
  | cons r₂ rs =>
    rw [hdrop_eq] at hdrop
    refine IsRunList.cons_cons a hl hm ?_ hdrop
    have hk : k < (runs x).length := by
      have h1 := congrArg List.length hdrop_eq; simp at h1; omega
    have hr2_eq : r₂ = (runs x)[k]'hk := by
      have h := congrArg List.head? hdrop_eq
      simp [List.head?_drop, hk] at h; exact h.symm
    rw [hr2_eq]; exact hnext (runCount_def x ▸ hk)

/-- Run-count change when deleting from a run in $\mathcal{R}_{\ge 2}$. -/
theorem runCount_delRun_of_mem_runIdxGeTwo {α : Type*} [DecidableEq α] {x : List α} {i : ℕ}
    (hi : i ∈ runIdxGeTwo x) : runCount (delRun x i) = runCount x := by
  rcases mem_runIdxGeTwo.mp hi with ⟨hlt, hlen⟩
  have hlt' : i < (runs x).length := runCount_def x ▸ hlt
  rcases run_eq_replicate x hlt with ⟨a, _, hr⟩
  have htail_eq : ((runs x)[i]'hlt').tail = List.replicate ((runs x)[i]'hlt').tail.length a := by
    cases h : ((runs x)[i]'hlt').length with | zero => omega | succ _ => rw [hr, h]; simp
  have htail_head : ((runs x)[i]'hlt').tail.head? = ((runs x)[i]'hlt').head? := by
    cases h : ((runs x)[i]'hlt').length with
    | zero => omega
    | succ m => cases m with | zero => omega | succ _ => rw [hr, h]; rfl
  have hmid := isRunList_cons_drop_of_head_ne x (k := i + 1) a (by simp; omega) htail_eq
    fun hi1 ↦ by rw [htail_head]; exact run_head_ne_next x hi1
  have hrun_list := isRunList_take_append_cons_drop x (Nat.le_of_lt hlt) hmid
    fun p hp1 _ ↦ by
      subst hp1; rw [htail_head]; exact run_head_ne_next x hlt
  rw [delRun_eq_flatten_split x hlt, runCount_def, runs_flatten_of_isRunList hrun_list]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_of_lt hlt'), runCount_def]
  omega

private lemma delRun_interior_len_one {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi0 : 0 < i) (hi1 : i + 1 < runCount x)
    (hlen1 : ((runs x)[i]'(Nat.lt_of_succ_lt (runCount_def x ▸ hi1))).length = 1) :
    delRun x i =
      ((runs x).take (i - 1) ++
        ((runs x)[i - 1]'(by rw [runCount_def] at hi1; omega)) ::
        ((runs x)[i + 1]'(runCount_def x ▸ hi1)) :: (runs x).drop (i + 2)).flatten := by
  have hlt : i < runCount x := Nat.lt_of_succ_lt hi1
  have hlt' : i < (runs x).length := runCount_def x ▸ hlt
  have hi1' : i + 1 < (runs x).length := runCount_def x ▸ hi1
  have htail_nil : ((runs x)[i]'hlt').tail = [] := List.length_eq_zero_iff.mp (by simp [hlen1])
  have htake_split : (runs x).take i =
      (runs x).take (i - 1) ++ [(runs x)[i - 1]'(by omega)] := by
    have : i = (i - 1) + 1 := by omega
    conv_lhs => rw [this]; exact take_add_one_of_lt (runs x) (by omega)
  have hdrop_split : (runs x).drop (i + 1) =
      ((runs x)[i + 1]'hi1') :: (runs x).drop (i + 2) :=
    List.drop_eq_getElem_cons hi1'
  rw [delRun_eq_flatten_split x hlt, htail_nil, htake_split, hdrop_split]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.nil_append,
    List.append_nil, List.append_assoc]

/-- Run-count change when deleting from an interior length-$1$ run in $\mathcal{R}_1'$. -/
theorem runCount_delRun_of_mem_runIdxOnePrime {α : Type*} [DecidableEq α] {x : List α} {i : ℕ}
    (hi : i ∈ runIdxOnePrime x) : runCount (delRun x i) = runCount x - 2 := by
  rcases mem_runIdxOnePrime.mp hi with ⟨hi0, hi1, hlen1, ha_eq⟩
  have hlt : i < runCount x := Nat.lt_of_succ_lt hi1
  have hlt' : i < (runs x).length := runCount_def x ▸ hlt
  have hi1' : i + 1 < (runs x).length := runCount_def x ▸ hi1
  have hprev : i - 1 < runCount x := by rw [runCount_def]; omega
  let merged := ((runs x)[i - 1]'(by omega)) ++ ((runs x)[i + 1]'hi1')
  have hdel_eq : delRun x i =
      ((runs x).take (i - 1) ++ merged :: (runs x).drop (i + 2)).flatten := by
    rw [delRun_interior_len_one x hi0 hi1 hlen1]
    simp only [merged, List.flatten_append, List.flatten_cons, List.append_assoc]
  rcases run_eq_replicate x hprev with ⟨a, ha_prev, hr_prev⟩
  rcases run_eq_replicate x hi1 with ⟨b, ha_next, hr_next⟩
  have hab : a = b := Option.some.inj (ha_prev.symm.trans (ha_eq.trans ha_next)); subst hab
  have hmerged_eq : merged = List.replicate merged.length a := by
    dsimp only [merged]; rw [hr_prev, hr_next, ← List.replicate_add]; simp
  have hmerged_len : 1 ≤ merged.length := by
    have := one_le_run_length x hprev
    dsimp only [merged]; simp; omega
  have hmerged_head : merged.head? = ((runs x)[i - 1]'(by omega)).head? := by
    have hne_prev := List.ne_nil_of_length_pos (one_le_run_length x hprev)
    dsimp only [merged]; rw [List.head?_append_of_ne_nil _ hne_prev]
  have hmerged_head_next : merged.head? = ((runs x)[i + 1]'hi1').head? := by
    rw [hmerged_head, List.head?_eq_getElem?, List.head?_eq_getElem?, ha_prev, ha_next]
  have hmid := isRunList_cons_drop_of_head_ne x (k := i + 2) a hmerged_len hmerged_eq
    fun hi2 ↦ by rw [hmerged_head_next]; exact run_head_ne_next x hi2
  have hrun_list := isRunList_take_append_cons_drop x (Nat.le_of_lt hprev) hmid fun p hp1 _ ↦ by
    have heq_run : ((runs x)[i - 1]'(by omega)).head? =
        ((runs x)[p + 1]'(by omega)).head? := by simp only [hp1]
    rw [hmerged_head, heq_run]; exact run_head_ne_next x (by rw [runCount_def]; omega)
  rw [hdel_eq, runCount_def, runs_flatten_of_isRunList hrun_list, runCount_def]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left (show i - 1 ≤ (runs x).length by omega)]
  omega

/-- Run-count change when deleting from an interior length-$1$ run in $\mathcal{R}_1''$. -/
theorem runCount_delRun_of_mem_runIdxOneDoublePrime {α : Type*} [DecidableEq α] {x : List α}
    {i : ℕ} (hi : i ∈ runIdxOneDoublePrime x) : runCount (delRun x i) = runCount x - 1 := by
  rcases mem_runIdxOneDoublePrime.mp hi with ⟨hi0, hi1, hlen1, ha_ne⟩
  have hlt : i < runCount x := Nat.lt_of_succ_lt hi1
  have hlt' : i < (runs x).length := runCount_def x ▸ hlt
  have hi1' : i + 1 < (runs x).length := runCount_def x ▸ hi1
  have hprev : i - 1 < runCount x := by rw [runCount_def]; omega
  let mid := ((runs x)[i - 1]'(by omega)) :: ((runs x)[i + 1]'hi1') :: (runs x).drop (i + 2)
  have hdrop := isRunList_drop (isRunList_runs x) (i + 1)
  rw [List.drop_eq_getElem_cons hi1'] at hdrop
  have hmid : IsRunList mid := by
    rcases isRunList_mem_spec (isRunList_runs x)
      ((runs x)[i - 1]'(by omega)) (List.getElem_mem (by omega)) with ⟨a, hl, hr⟩
    exact IsRunList.cons_cons a hl hr (by simpa only [List.head?_eq_getElem?] using ha_ne) hdrop
  have hrun_list := isRunList_take_append_cons_drop x (Nat.le_of_lt hprev) hmid fun p hp1 _ ↦ by
    have heq_run : ((runs x)[i - 1]'(by omega)).head? =
        ((runs x)[p + 1]'(by omega)).head? := by simp only [hp1]
    rw [heq_run]; exact run_head_ne_next x (by rw [runCount_def]; omega)
  rw [delRun_interior_len_one x hi0 hi1 hlen1, runCount_def, runs_flatten_of_isRunList hrun_list,
    runCount_def]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left (show i - 1 ≤ (runs x).length by omega)]
  omega

/-- Run-count change when deleting from a boundary length-$1$ run in
$\mathcal{R}_1^{\mathrm{side}}$. -/
theorem runCount_delRun_of_mem_runIdxOneSide {α : Type*} [DecidableEq α] {x : List α} {i : ℕ}
    (hi : i ∈ runIdxOneSide x) : runCount (delRun x i) = runCount x - 1 := by
  rcases mem_runIdxOneSide.mp hi with ⟨hlt, hside, hlen1⟩
  have hlt' : i < (runs x).length := runCount_def x ▸ hlt
  have htail_nil : ((runs x)[i]'hlt').tail = [] := List.length_eq_zero_iff.mp (by simp [hlen1])
  rcases hside with rfl | hlast
  · have hdel_eq : delRun x 0 = ((runs x).drop 1).flatten := by
      rw [delRun_eq_flatten_split x hlt, htail_nil]; simp
    rw [hdel_eq, runCount_def, runs_flatten_of_isRunList (isRunList_drop (isRunList_runs x) 1),
      runCount_def, List.length_drop]
  · rw [runCount_def] at hlast
    have hdrop_nil : (runs x).drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hdel_eq : delRun x i = ((runs x).take i).flatten := by
      rw [delRun_eq_flatten_split x hlt, htail_nil, hdrop_nil]; simp
    rw [hdel_eq, runCount_def, runs_flatten_of_isRunList (isRunList_take (isRunList_runs x) i),
      runCount_def, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt')]
    omega

/-- Corollary III.1 (`\label{cor_oneseq}`, case $\mathcal{R}_{\ge 2}$): for $|\mathbf{x}| \ge 2$ and
$i \in \mathcal{R}_{\ge 2}$, $|\mathcal{T}_{\le 1}(\mathbf{x}^{(i)})| = r(\mathbf{x})$. -/
theorem card_transBall_one_delRun_of_mem_runIdxGeTwo {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) {i : ℕ} (hi : i ∈ runIdxGeTwo x) :
    #(transBall 1 (delRun x i)) = runCount x := by
  have hlt := (mem_runIdxGeTwo.mp hi).1
  have hne : delRun x i ≠ [] := List.ne_nil_of_length_pos (by have := length_delRun x hlt; omega)
  rw [card_transBall_one_eq_runCount hne, runCount_delRun_of_mem_runIdxGeTwo hi]

/-- Corollary III.1 (`\label{cor_oneseq}`, case $\mathcal{R}_1'$): for $|\mathbf{x}| \ge 2$ and
$i \in \mathcal{R}_1'$, $|\mathcal{T}_{\le 1}(\mathbf{x}^{(i)})| = r(\mathbf{x}) - 2$. -/
theorem card_transBall_one_delRun_of_mem_runIdxOnePrime {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) {i : ℕ} (hi : i ∈ runIdxOnePrime x) :
    #(transBall 1 (delRun x i)) = runCount x - 2 := by
  rcases mem_runIdxOnePrime.mp hi with ⟨_, hi1, _, _⟩
  have hne : delRun x i ≠ [] :=
    List.ne_nil_of_length_pos (by have := length_delRun x (Nat.lt_of_succ_lt hi1); omega)
  rw [card_transBall_one_eq_runCount hne, runCount_delRun_of_mem_runIdxOnePrime hi]

/-- Corollary III.1 (`\label{cor_oneseq}`, case $\mathcal{R}_1''$): for $|\mathbf{x}| \ge 2$ and
$i \in \mathcal{R}_1''$, $|\mathcal{T}_{\le 1}(\mathbf{x}^{(i)})| = r(\mathbf{x}) - 1$. -/
theorem card_transBall_one_delRun_of_mem_runIdxOneDoublePrime {α : Type*} [DecidableEq α]
    {x : List α} (hx : 2 ≤ x.length) {i : ℕ} (hi : i ∈ runIdxOneDoublePrime x) :
    #(transBall 1 (delRun x i)) = runCount x - 1 := by
  rcases mem_runIdxOneDoublePrime.mp hi with ⟨_, hi1, _, _⟩
  have hne : delRun x i ≠ [] :=
    List.ne_nil_of_length_pos (by have := length_delRun x (Nat.lt_of_succ_lt hi1); omega)
  rw [card_transBall_one_eq_runCount hne, runCount_delRun_of_mem_runIdxOneDoublePrime hi]

/-- Corollary III.1 (`\label{cor_oneseq}`, case $\mathcal{R}_1^{\mathrm{side}}$): for
$|\mathbf{x}| \ge 2$ and $i \in \mathcal{R}_1^{\mathrm{side}}$,
$|\mathcal{T}_{\le 1}(\mathbf{x}^{(i)})| = r(\mathbf{x}) - 1$. -/
theorem card_transBall_one_delRun_of_mem_runIdxOneSide {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) {i : ℕ} (hi : i ∈ runIdxOneSide x) :
    #(transBall 1 (delRun x i)) = runCount x - 1 := by
  have hlt := (mem_runIdxOneSide.mp hi).1
  have hne : delRun x i ≠ [] := List.ne_nil_of_length_pos (by have := length_delRun x hlt; omega)
  rw [card_transBall_one_eq_runCount hne, runCount_delRun_of_mem_runIdxOneSide hi]

/-- Equation (10) (`\label{eq_part1}`):
$\sum_{i=0}^{r(\mathbf{x})-1} |\mathcal{T}_{\le 1}(\mathbf{x}^{(i)})| =
r \cdot r_{\ge 2} + (r - 2) r_1' + (r - 1)(r_1^{\mathrm{side}} + r_1'')$. -/
theorem sum_card_transBall_one_delRun {α : Type*} [DecidableEq α] {x : List α}
    (hx : 2 ≤ x.length) :
    ∑ i ∈ Finset.range (runCount x), #(transBall 1 (delRun x i)) =
      runCount x * rGeTwo x + (runCount x - 2) * rOnePrime x +
        (runCount x - 1) * (rOneSide x + rOneDoublePrime x) := by
  rcases runIdx_partition x with ⟨hunion, hd1, hd2, hd3⟩
  rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
  have s1 : ∑ i ∈ runIdxGeTwo x, #(transBall 1 (delRun x i)) = runCount x * rGeTwo x := by
    rw [Finset.sum_congr rfl (fun i hi ↦ card_transBall_one_delRun_of_mem_runIdxGeTwo hx hi),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]; rfl
  have s2 : ∑ i ∈ runIdxOnePrime x, #(transBall 1 (delRun x i)) =
      (runCount x - 2) * rOnePrime x := by
    rw [Finset.sum_congr rfl (fun i hi ↦ card_transBall_one_delRun_of_mem_runIdxOnePrime hx hi),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]; rfl
  have s3 : ∑ i ∈ runIdxOneDoublePrime x, #(transBall 1 (delRun x i)) =
      (runCount x - 1) * rOneDoublePrime x := by
    rw [Finset.sum_congr rfl (fun i hi ↦
      card_transBall_one_delRun_of_mem_runIdxOneDoublePrime hx hi),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]; rfl
  have s4 : ∑ i ∈ runIdxOneSide x, #(transBall 1 (delRun x i)) =
      (runCount x - 1) * rOneSide x := by
    rw [Finset.sum_congr rfl (fun i hi ↦ card_transBall_one_delRun_of_mem_runIdxOneSide hx hi),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]; rfl
  rw [s1, s2, s3, s4]; ring

/-- Over a binary alphabet (`Fin 2`), adjacent runs strictly alternate between `0` and `1`, so
$a_i \ne a_{i+3}$ whenever $i + 3 < r(\mathbf{x})$; hence $r_3^{\mathrm{in}}(\mathbf{x}) = 0$. -/
theorem rThreeIn_eq_zero_fin_two (x : List (Fin 2)) : rThreeIn x = 0 := by
  rw [rThreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [runIdxThreeIn, Finset.mem_filter, Finset.mem_range] at hi
  rcases hi with ⟨hi_lt, -, -, hEq03⟩
  have h0 : i < runCount x := by omega
  have h1 : i + 1 < runCount x := by omega
  have h2 : i + 2 < runCount x := by omega
  have h3 : i + 3 < runCount x := by omega
  rcases run_eq_replicate x h0 with ⟨a0, ha0, _⟩
  rcases run_eq_replicate x h1 with ⟨a1, ha1, _⟩
  rcases run_eq_replicate x h2 with ⟨a2, ha2, _⟩
  rcases run_eq_replicate x h3 with ⟨a3, ha3, _⟩
  have hadj01 := run_head_ne_next x h1
  have hadj12 := run_head_ne_next x h2
  have hadj23 := run_head_ne_next x h3
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?, ha0, ha1] at hadj01
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?, ha1, ha2] at hadj12
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?, ha2, ha3] at hadj23
  rw [getD_runs_eq x i h0, getD_runs_eq x (i + 3) h3, ha0, ha3] at hEq03
  simp only [ne_eq, Option.some.injEq] at hadj01 hadj12 hadj23 hEq03
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
    first | exact hadj01 rfl | exact hadj12 rfl | exact hadj23 rfl |
      exact absurd hEq03 (by decide)

end Papers.arxiv_2507_04806
