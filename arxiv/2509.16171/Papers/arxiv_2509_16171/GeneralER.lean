module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16171.ImprovedAlgorithm
public import Papers.arxiv_2509_16171.RandomGraphs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General Erdős–Rényi Random Graphs: Definition 4 and Lemmas 13–14

Formalization of Definition 4 and Lemmas 13 and 14 of `arXiv:2509.16171v1` (`main.tex:597-668`):

- `erdosRenyiMeasure`, `erdosRenyi_prob_isClique`: Definition 4 (`main.tex:601-604`).
- `isAllButOneAdj`, `isAllAdj`, `erVertexContrib`,
  `simplexDeg_sub_upDegree_eq_sum_erVertexContrib`, `generalER_erVertexContrib_iIndepFun`,
  `generalER_erVertexContrib_prob_one`, `generalER_erVertexContrib_prob_neg_one`,
  `generalER_erVertexContrib_prob_zero`, `generalER_cond_erVertexContrib_law`:
  Lemma 13 (`main.tex:608-626`).
- `generalER_cond_expectation_deg_sub_upDegree`, `generalER_prob_exists_dev_ge_le`,
  `generalER_almostAlways_deg_sub_upDegree_near_mean`:
  Lemma 14 (`main.tex:629-667`).
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics

/-! ### Definition 4: Erdős–Rényi Random Graph `G_{n,p}` -/

/-- Definition 4 (`main.tex:601-604`): the Erdős–Rényi random graph measure
`G_{n,p}` on `SimpleGraph (Fin n)`, where every unordered pair of distinct vertices is included
independently with probability `p`. -/
@[nolint defsWithUnderscore]
noncomputable def erdosRenyiMeasure (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Measure (SimpleGraph (Fin n)) :=
  indepEdgeGraphMeasure (fun _ ↦ p)

/-- Unfolding `erdosRenyiMeasure` as an `indepEdgeGraphMeasure`. -/
theorem erdosRenyiMeasure_eq (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    erdosRenyiMeasure n p = indepEdgeGraphMeasure (fun _ ↦ p) := by
  rfl

/-- `erdosRenyiMeasure n p` is a probability measure. -/
instance isProbabilityMeasure_erdosRenyiMeasure (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (erdosRenyiMeasure n p) := by
  rw [erdosRenyiMeasure_eq]
  infer_instance

/-- In `G_{n,p}`, any vertex subset `σ ⊆ Fin n` forms a clique with probability
`p^{\binom{|\sigma|}{2}}`. -/
theorem erdosRenyi_prob_isClique {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (σ : Finset (Fin n)) :
    (erdosRenyiMeasure n p).real {G : SimpleGraph (Fin n) | G.IsClique (σ : Set (Fin n))} =
      (p : ℝ) ^ (σ.card.choose 2) := by
  rw [erdosRenyiMeasure_eq, indepEdgeGraphMeasure_isClique, Finset.prod_const, card_cliqueEdges]

/-! ### Lemma 13: Decomposition and Law of `\deg(\sigma) - d_{\mathrm{up}}(\sigma)` -/

/-- Predicate `Y_t`: vertex `t` is adjacent to all but exactly one vertex of `σ`
(`main.tex:618-620`). -/
@[nolint defsWithUnderscore]
def isAllButOneAdj {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Finset (Fin n)) (t : Fin n) : Prop :=
  ∃! u : Fin n, u ∈ σ ∧ ¬ G.Adj t u

/-- Characterization of `isAllButOneAdj`. -/
theorem isAllButOneAdj_iff {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Finset (Fin n)} {t : Fin n} :
    isAllButOneAdj G σ t ↔ ∃! u : Fin n, u ∈ σ ∧ ¬ G.Adj t u := by
  rfl

/-- Predicate `Z_t`: vertex `t` is adjacent to every vertex of `σ` (`main.tex:618-620`). -/
@[nolint defsWithUnderscore]
def isAllAdj {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Finset (Fin n)) (t : Fin n) : Prop :=
  ∀ u ∈ σ, G.Adj t u

/-- Characterization of `isAllAdj`. -/
theorem isAllAdj_iff {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Finset (Fin n)} {t : Fin n} :
    isAllAdj G σ t ↔ ∀ u ∈ σ, G.Adj t u := by
  rfl

/-- `isAllButOneAdj` and `isAllAdj` are mutually exclusive. -/
theorem not_isAllAdj_of_isAllButOneAdj {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Finset (Fin n)}
    {t : Fin n} (h : isAllButOneAdj G σ t) :
    ¬ isAllAdj G σ t := by
  intro hall
  obtain ⟨u, ⟨huσ, hna⟩, _⟩ := isAllButOneAdj_iff.mp h
  exact hna (isAllAdj_iff.mp hall u huσ)

/-- Vertex contribution `X_t = Y_t - Z_t` from Lemma 13 (`main.tex:612-625`): `1` if `t` is
adjacent to all but one vertex of `σ`, `-1` if `t` is adjacent to every vertex of `σ`, and `0`
otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def erVertexContrib {n : ℕ} (σ : Finset (Fin n)) (t : Fin n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  @ite ℝ (isAllButOneAdj G σ t) (Classical.propDecidable _) 1
    (@ite ℝ (isAllAdj G σ t) (Classical.propDecidable _) (-1) 0)

/-- `erVertexContrib σ t G = 1` iff `isAllButOneAdj G σ t`. -/
theorem erVertexContrib_eq_one_iff {n : ℕ} {σ : Finset (Fin n)} {t : Fin n}
    {G : SimpleGraph (Fin n)} :
    erVertexContrib σ t G = 1 ↔ isAllButOneAdj G σ t := by
  classical
  unfold erVertexContrib
  by_cases h1 : isAllButOneAdj G σ t
  · simp [h1]
  · by_cases h2 : isAllAdj G σ t
    · simp [h1, h2]; norm_num
    · simp [h1, h2]

/-- `erVertexContrib σ t G = -1` iff `isAllAdj G σ t`. -/
theorem erVertexContrib_eq_neg_one_iff {n : ℕ} {σ : Finset (Fin n)} {t : Fin n}
    {G : SimpleGraph (Fin n)} :
    erVertexContrib σ t G = -1 ↔ isAllAdj G σ t := by
  classical
  unfold erVertexContrib
  by_cases h1 : isAllButOneAdj G σ t
  · have hnot : ¬ isAllAdj G σ t := not_isAllAdj_of_isAllButOneAdj h1
    simp only [h1, ↓reduceIte, hnot, iff_false]
    norm_num
  · by_cases h2 : isAllAdj G σ t <;> simp [h1, h2]

/-- `erVertexContrib σ t G = 0` iff neither `isAllButOneAdj G σ t` nor `isAllAdj G σ t`. -/
theorem erVertexContrib_eq_zero_iff {n : ℕ} {σ : Finset (Fin n)} {t : Fin n}
    {G : SimpleGraph (Fin n)} :
    erVertexContrib σ t G = 0 ↔ ¬ isAllButOneAdj G σ t ∧ ¬ isAllAdj G σ t := by
  classical
  unfold erVertexContrib
  by_cases h1 : isAllButOneAdj G σ t
  · simp [h1]
  · by_cases h2 : isAllAdj G σ t <;> simp [h1, h2]

/-- `erVertexContrib σ t G` always lies in `[-1, 1]`. -/
theorem erVertexContrib_mem_Icc {n : ℕ} (σ : Finset (Fin n)) (t : Fin n)
    (G : SimpleGraph (Fin n)) :
    erVertexContrib σ t G ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  unfold erVertexContrib
  split_ifs <;> norm_num

/-- Lemma 13, pointwise identity (`main.tex:612, 622`):
for any graph `G` and any `k`-simplex `σ` of its clique complex,
`\deg(\sigma) - d_{\mathrm{up}}(\sigma) = \sum_{t \in V \setminus \sigma} X_t`. -/
theorem simplexDeg_sub_upDegree_eq_sum_erVertexContrib {n k : ℕ} (G : SimpleGraph (Fin n))
    (σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) :
    (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) -
        (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) =
      ∑ t ∈ σ.valᶜ, erVertexContrib σ.val t G := by
  classical
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  have hclσ : G.IsClique (σ.val : Set (Fin n)) :=
    ((mem_cliqueComplex_toPre_iff G σ.val).mp σ.mem_faces).2
  -- Step 1: `simplexDeg Γ k σ = (σ.valᶜ.filter (isAllButOneAdj G σ.val)).card`.
  have hdeg_eq : simplexDeg Γ k σ = (σ.valᶜ.filter fun t ↦ isAllButOneAdj G σ.val t).card := by
    rw [simplexDeg_eq_card_filter]
    refine Finset.card_bij
      (fun τ hτ ↦ (τ.val \ σ.val).min' <| by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ
        have hc : (τ.val \ σ.val).card = 1 := by
          have := Finset.card_sdiff_add_card_inter τ.val σ.val
          rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
        exact Finset.card_pos.mp (by omega))
      ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ
      have hc1 : (τ.val \ σ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter τ.val σ.val
        rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
      have hc2 : (σ.val \ τ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter σ.val τ.val
        rw [hτ.1, σ.card_eq] at this; omega
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
      have hmin : (τ.val \ σ.val).min' (Finset.card_pos.mp (by omega)) = t := by simp [ht]
      rw [hmin, Finset.mem_filter, Finset.mem_compl]
      have ht_mem : t ∈ τ.val \ σ.val := by rw [ht]; simp
      have hu_mem : u ∈ σ.val \ τ.val := by rw [hu]; simp
      have ht_not : t ∉ σ.val := (Finset.mem_sdiff.mp ht_mem).2
      have ht_τ : t ∈ τ.val := (Finset.mem_sdiff.mp ht_mem).1
      have hu_σ : u ∈ σ.val := (Finset.mem_sdiff.mp hu_mem).1
      have hclτ : G.IsClique (τ.val : Set (Fin n)) :=
        ((mem_cliqueComplex_toPre_iff G τ.val).mp τ.mem_faces).2
      have hadj_other : ∀ w ∈ σ.val, w ≠ u → G.Adj t w := by
        intro w hw hwu
        have hw_τ : w ∈ τ.val := by
          by_contra hw_not
          have : w ∈ σ.val \ τ.val := Finset.mem_sdiff.mpr ⟨hw, hw_not⟩
          rw [hu, Finset.mem_singleton] at this
          exact hwu this
        exact hclτ ht_τ hw_τ (fun h ↦ ht_not (h ▸ hw))
      have hna_u : ¬ G.Adj t u := by
        intro hadj_tu
        apply hτ.2
        have hunion_eq : σ.val ∪ τ.val = insert t σ.val := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (hx | hx)
            · exact Or.inr hx
            · by_cases hxσ : x ∈ σ.val
              · exact Or.inr hxσ
              · left
                have : x ∈ τ.val \ σ.val := Finset.mem_sdiff.mpr ⟨hx, hxσ⟩
                rw [ht, Finset.mem_singleton] at this; exact this
          · rintro (rfl | hx)
            · exact Or.inr ht_τ
            · exact Or.inl hx
        rw [hunion_eq, mem_cliqueComplex_toPre_iff]
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        rw [Finset.coe_insert]
        refine hclσ.insert fun w hw _ ↦ ?_
        by_cases hwu : w = u
        · rwa [hwu]
        · exact hadj_other w hw hwu
      refine ⟨ht_not, (isAllButOneAdj_iff).mpr ⟨u, ⟨hu_σ, hna_u⟩, fun w ⟨hwσ, hna_w⟩ ↦ ?_⟩⟩
      by_contra hwu
      exact hna_w (hadj_other w hwσ hwu)
    · intro τ₁ hτ₁ τ₂ hτ₂ hmin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ₁ hτ₂
      have get_t_u : ∀ τ : KSimplex Γ k,
          (σ.val ∩ τ.val).card = k → σ.val ∪ τ.val ∉ Γ →
          ∃ (t u : Fin n), t ∉ σ.val ∧ u ∈ σ.val ∧ ¬ G.Adj t u ∧
            (∀ w ∈ σ.val, w ≠ u → G.Adj t w) ∧ τ.val \ σ.val = {t} ∧
            τ.val = insert t (σ.val.erase u) := by
        intro τ hinter hnotu
        have hc1 : (τ.val \ σ.val).card = 1 := by
          have := Finset.card_sdiff_add_card_inter τ.val σ.val
          rw [Finset.inter_comm, hinter, τ.card_eq] at this; omega
        have hc2 : (σ.val \ τ.val).card = 1 := by
          have := Finset.card_sdiff_add_card_inter σ.val τ.val
          rw [hinter, σ.card_eq] at this; omega
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
        have ht_mem : t ∈ τ.val \ σ.val := by rw [ht]; simp
        have hu_mem : u ∈ σ.val \ τ.val := by rw [hu]; simp
        have ht_not : t ∉ σ.val := (Finset.mem_sdiff.mp ht_mem).2
        have ht_τ : t ∈ τ.val := (Finset.mem_sdiff.mp ht_mem).1
        have hu_σ : u ∈ σ.val := (Finset.mem_sdiff.mp hu_mem).1
        have hclτ : G.IsClique (τ.val : Set (Fin n)) :=
          ((mem_cliqueComplex_toPre_iff G τ.val).mp τ.mem_faces).2
        have hadj_other : ∀ w ∈ σ.val, w ≠ u → G.Adj t w := by
          intro w hw hwu
          have hw_τ : w ∈ τ.val := by
            by_contra hw_not
            have : w ∈ σ.val \ τ.val := Finset.mem_sdiff.mpr ⟨hw, hw_not⟩
            rw [hu, Finset.mem_singleton] at this; exact hwu this
          exact hclτ ht_τ hw_τ (fun h ↦ ht_not (h ▸ hw))
        have hτ_eq : τ.val = insert t (σ.val.erase u) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hxτ
            by_cases hxσ : x ∈ σ.val
            · right; exact ⟨fun hxu ↦ (Finset.mem_sdiff.mp hu_mem).2 (hxu ▸ hxτ), hxσ⟩
            · left
              have : x ∈ τ.val \ σ.val := Finset.mem_sdiff.mpr ⟨hxτ, hxσ⟩
              rw [ht, Finset.mem_singleton] at this; exact this
          · rintro (rfl | ⟨hxu, hxσ⟩)
            · exact ht_τ
            · by_contra hxτ
              have : x ∈ σ.val \ τ.val := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
              rw [hu, Finset.mem_singleton] at this; exact hxu this
        have hna_u : ¬ G.Adj t u := by
          intro hadj_tu
          apply hnotu
          have hunion_eq : σ.val ∪ τ.val = insert t σ.val := by
            ext x; simp only [hτ_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hunion_eq, mem_cliqueComplex_toPre_iff]
          refine ⟨Finset.insert_nonempty _ _, ?_⟩
          rw [Finset.coe_insert]
          refine hclσ.insert fun w hw _ ↦ ?_
          by_cases hwu : w = u
          · rwa [hwu]
          · exact hadj_other w hw hwu
        exact ⟨t, u, ht_not, hu_σ, hna_u, hadj_other, ht, hτ_eq⟩
      obtain ⟨t₁, u₁, _, hu₁, hna₁, hadj₁, ht₁, heq₁⟩ := get_t_u τ₁ hτ₁.1 hτ₁.2
      obtain ⟨t₂, u₂, _, hu₂, hna₂, _, ht₂, heq₂⟩ := get_t_u τ₂ hτ₂.1 hτ₂.2
      have ht : t₁ = t₂ := by simpa [ht₁, ht₂] using hmin
      subst ht
      have hu : u₁ = u₂ := by
        by_contra hne
        exact hna₂ (hadj₁ u₂ hu₂ (Ne.symm hne))
      exact KSimplex.ext (by rw [heq₁, heq₂, hu])
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_compl] at ht
      obtain ⟨ht_not, hbo⟩ := ht
      obtain ⟨u, ⟨hu_σ, hna_u⟩, huniq⟩ := isAllButOneAdj_iff.mp hbo
      let τval : Finset (Fin n) := insert t (σ.val.erase u)
      have ht_not_e : t ∉ σ.val.erase u := fun h ↦ ht_not (Finset.mem_erase.mp h).2
      have hcard : τval.card = k + 1 := by
        rw [Finset.card_insert_of_notMem ht_not_e, Finset.card_erase_of_mem hu_σ, σ.card_eq]
        omega
      have hclτ : G.IsClique (τval : Set (Fin n)) := by
        rw [Finset.coe_insert]
        refine (hclσ.subset (Finset.coe_subset.mpr (Finset.erase_subset u σ.val))).insert ?_
        intro w hw _
        have hw' := Finset.mem_erase.mp hw
        by_contra hna_w
        exact hw'.1 (huniq w ⟨hw'.2, hna_w⟩)
      let τ : KSimplex Γ k :=
        ⟨τval, (mem_cliqueComplex_toPre_iff G τval).mpr ⟨Finset.insert_nonempty _ _, hclτ⟩, hcard⟩
      have hinter : (σ.val ∩ τ.val).card = k := by
        have heq : σ.val ∩ τ.val = σ.val.erase u := by
          ext x
          simp only [τ, τval, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hxσ, rfl | hxe⟩
            · exact absurd hxσ ht_not
            · exact hxe
          · rintro ⟨hxu, hxσ⟩
            exact ⟨hxσ, Or.inr ⟨hxu, hxσ⟩⟩
        rw [heq, Finset.card_erase_of_mem hu_σ, σ.card_eq]; omega
      have hunion_not : σ.val ∪ τ.val ∉ Γ := by
        intro hmem
        have hcl_u := ((mem_cliqueComplex_toPre_iff G _).mp hmem).2
        have ht_u : t ∈ (σ.val ∪ τ.val : Finset (Fin n)) :=
          Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        have hu_u : u ∈ (σ.val ∪ τ.val : Finset (Fin n)) := Finset.mem_union_left _ hu_σ
        have htu : t ≠ u := fun h ↦ ht_not (h ▸ hu_σ)
        exact hna_u (hcl_u ht_u hu_u htu)
      refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (simplexGraph_adj_iff Γ σ τ).mpr ⟨hinter, hunion_not⟩⟩, ?_⟩
      have hsdiff : τ.val \ σ.val = {t} := by
        ext x
        simp only [τ, τval, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, hxσ⟩, hnx⟩
          · rfl
          · exact absurd hxσ hnx
        · rintro rfl; exact ⟨Or.inl rfl, ht_not⟩
      simp [hsdiff]
  -- Step 2: `upDegree Γ σ.val = (σ.valᶜ.filter (isAllAdj G σ.val)).card`.
  have hup_eq : upDegree Γ σ.val = (σ.valᶜ.filter fun t ↦ isAllAdj G σ.val t).card := by
    rw [upDegree_eq_card_insert]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      mem_cliqueComplex_toPre_iff, Γ]
    refine and_congr_right fun ht_not ↦ ?_
    rw [Finset.coe_insert, isAllAdj_iff]
    constructor
    · rintro ⟨_, hcl⟩ u hu
      exact hcl (Set.mem_insert _ _) (Set.mem_insert_of_mem t hu) (fun h ↦ ht_not (h ▸ hu))
    · intro hall
      exact ⟨Finset.insert_nonempty _ _, hclσ.insert fun u hu _ ↦ hall u hu⟩
  -- Step 3: Subtract counts and match termwise with `erVertexContrib`.
  rw [hdeg_eq, hup_eq, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold erVertexContrib
  by_cases h1 : isAllButOneAdj G σ.val t
  · have h2 : ¬ isAllAdj G σ.val t := not_isAllAdj_of_isAllButOneAdj h1
    simp [h1, h2]
  · by_cases h2 : isAllAdj G σ.val t <;> simp [h1, h2]

/-- Edge star connecting a vertex `t ∉ σ` to every vertex `u ∈ σ`. -/
private def starEdges {n : ℕ} (σ : Finset (Fin n)) (t : Fin n) : Finset (EdgeIdx n) :=
  Finset.univ.filter fun e : EdgeIdx n ↦ ∃ u ∈ σ, e.1 = s(t, u)

/-- Cardinality of `starEdges σ t` is `σ.card` whenever `t ∉ σ`. -/
private lemma card_starEdges {n : ℕ} {σ : Finset (Fin n)} {t : Fin n} (ht : t ∉ σ) :
    (starEdges σ t).card = σ.card := by
  classical
  refine (Finset.card_bij
    (fun u hu ↦ (⟨s(t, u), not_isDiag_mk_iff.mpr (fun h ↦ ht (h ▸ hu))⟩ : EdgeIdx n))
    ?_ ?_ ?_).symm
  · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩
  · intro u₁ hu₁ u₂ _ hEq
    have hs : s(t, u₁) = s(t, u₂) := congrArg Subtype.val hEq
    have hmem : u₁ ∈ s(t, u₂) := by rw [← hs]; exact Sym2.mem_mk_right t u₁
    rcases Sym2.mem_iff.mp hmem with rfl | hEq'
    · exact absurd hu₁ ht
    · exact hEq'
  · intro ⟨e, _⟩ he
    obtain ⟨u, huσ, hEq⟩ := (Finset.mem_filter.mp he).2
    exact ⟨u, huσ, Subtype.ext hEq.symm⟩

/-- `starEdges σ t` are pairwise disjoint over `t ∈ σᶜ`. -/
private lemma starEdges_pairwise_disjoint {n : ℕ} (σ : Finset (Fin n)) :
    Pairwise fun t₁ t₂ : (σᶜ : Finset (Fin n)) ↦ Disjoint (starEdges σ t₁.1) (starEdges σ t₂.1)
      := by
  intro t₁ t₂ hne
  rw [Finset.disjoint_left]
  intro ⟨e, _⟩ he₁ he₂
  obtain ⟨u₁, _, hEq₁⟩ := (Finset.mem_filter.mp he₁).2
  obtain ⟨u₂, hu₂, hEq₂⟩ := (Finset.mem_filter.mp he₂).2
  have hs : s(t₁.1, u₁) = s(t₂.1, u₂) := hEq₁.symm.trans hEq₂
  have hmem : t₁.1 ∈ s(t₂.1, u₂) := by rw [← hs]; exact Sym2.mem_mk_left t₁.1 u₁
  rcases Sym2.mem_iff.mp hmem with h1 | h2
  · exact hne (Subtype.ext h1)
  · exact (Finset.mem_compl.mp t₁.2) (h2 ▸ hu₂)

/-- `starEdges σ t` is disjoint from `cliqueEdges σ` whenever `t ∉ σ`. -/
private lemma starEdges_disjoint_cliqueEdges {n : ℕ} {σ : Finset (Fin n)} {t : Fin n}
    (ht : t ∉ σ) :
    Disjoint (starEdges σ t) (cliqueEdges σ) := by
  rw [Finset.disjoint_left]
  intro ⟨e, _⟩ he₁ he₂
  obtain ⟨u, _, hEq⟩ := (Finset.mem_filter.mp he₁).2
  have hmem := mem_cliqueEdges_iff.mp he₂
  have htσ : t ∈ σ := hmem t (hEq ▸ Sym2.mem_mk_left t u)
  exact ht htσ

/-- `erVertexContrib σ t (edgeBoolToGraph ω)` depends solely on `ω|_{starEdges σ t}`. -/
private lemma erVertexContrib_depends_starEdges {n : ℕ} (σ : Finset (Fin n)) {t : Fin n}
    (ht : t ∉ σ) :
    ∃ f : ({e : EdgeIdx n // e ∈ starEdges σ t} → Bool) → ℝ,
      ∀ ω : EdgeIdx n → Bool, erVertexContrib σ t (edgeBoolToGraph ω) = f (fun e ↦ ω e.1) := by
  classical
  let f : ({e : EdgeIdx n // e ∈ starEdges σ t} → Bool) → ℝ := fun ω₁ ↦
    if (∃! e : {e : EdgeIdx n // e ∈ starEdges σ t}, ω₁ e = false) then 1
    else if (∀ e : {e : EdgeIdx n // e ∈ starEdges σ t}, ω₁ e = true) then -1
    else 0
  refine ⟨f, fun ω ↦ ?_⟩
  have h1_iff : isAllButOneAdj (edgeBoolToGraph ω) σ t ↔
      ∃! e : {e : EdgeIdx n // e ∈ starEdges σ t}, ω e.1 = false := by
    rw [isAllButOneAdj_iff]
    constructor
    · rintro ⟨u, ⟨huσ, hna⟩, huniq⟩
      have htu : t ≠ u := fun h ↦ ht (h ▸ huσ)
      let eu : {e : EdgeIdx n // e ∈ starEdges σ t} :=
        ⟨⟨s(t, u), not_isDiag_mk_iff.mpr htu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huσ,
          rfl⟩⟩
      refine ⟨eu, ?_, ?_⟩
      · have hnt : ω eu.1 ≠ true :=
        fun htrue ↦ hna ((edgeBoolToGraph_adj_iff ω t u).mpr ⟨htu, htrue⟩)
        exact Bool.eq_false_iff.mpr hnt
      · rintro ⟨⟨e, hnd⟩, he⟩ hfalse
        obtain ⟨w, hwσ, rfl⟩ := (Finset.mem_filter.mp he).2
        have hna_w : ¬ (edgeBoolToGraph ω).Adj t w := by
          intro hadj
          obtain ⟨_, htrue⟩ := (edgeBoolToGraph_adj_iff ω t w).mp hadj
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        have hwu : w = u := huniq w ⟨hwσ, hna_w⟩
        apply Subtype.ext; apply Subtype.ext
        dsimp only [eu]
        rw [hwu]
    · rintro ⟨⟨⟨e, hnd⟩, he⟩, hfalse, huniq⟩
      obtain ⟨u, huσ, rfl⟩ := (Finset.mem_filter.mp he).2
      refine ⟨u, ⟨huσ, ?_⟩, ?_⟩
      · intro hadj
        obtain ⟨_, htrue⟩ := (edgeBoolToGraph_adj_iff ω t u).mp hadj
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      · intro w ⟨hwσ, hna_w⟩
        have htw : t ≠ w := fun h ↦ ht (h ▸ hwσ)
        let ew : {e : EdgeIdx n // e ∈ starEdges σ t} :=
          ⟨⟨s(t, w), not_isDiag_mk_iff.mpr htw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwσ, rfl⟩⟩
        have hw_false : ω ew.1 = false := by
          have hnt : ω ew.1 ≠ true :=
            fun htrue ↦ hna_w ((edgeBoolToGraph_adj_iff ω t w).mpr ⟨htw, htrue⟩)
          exact Bool.eq_false_iff.mpr hnt
        have heq := huniq ew hw_false
        have hs : s(t, w) = s(t, u) := congrArg (fun x ↦ x.1.1) heq
        have hmem : w ∈ s(t, u) := by rw [← hs]; exact Sym2.mem_mk_right t w
        rcases Sym2.mem_iff.mp hmem with rfl | hwu
        · exact absurd hwσ ht
        · exact hwu
  have h2_iff : isAllAdj (edgeBoolToGraph ω) σ t ↔
      ∀ e : {e : EdgeIdx n // e ∈ starEdges σ t}, ω e.1 = true := by
    rw [isAllAdj_iff]
    constructor
    · intro hall ⟨⟨e, hnd⟩, he⟩
      obtain ⟨u, huσ, rfl⟩ := (Finset.mem_filter.mp he).2
      exact ((edgeBoolToGraph_adj_iff ω t u).mp (hall u huσ)).2
    · intro hall u huσ
      have htu : t ≠ u := fun h ↦ ht (h ▸ huσ)
      have he : (⟨s(t, u), not_isDiag_mk_iff.mpr htu⟩ : EdgeIdx n) ∈ starEdges σ t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huσ, rfl⟩
      exact (edgeBoolToGraph_adj_iff ω t u).mpr ⟨htu, hall ⟨_, he⟩⟩
  unfold erVertexContrib
  dsimp only [f]
  simp only [h1_iff, h2_iff]

/-- Lemma 13, mutual independence (`main.tex:624`): the vertex contributions
`{erVertexContrib σ t}_{t ∈ σᶜ}` are mutually independent under `erdosRenyiMeasure n p`. -/
theorem generalER_erVertexContrib_iIndepFun {n : ℕ} (p : Set.Icc (0 : ℝ) 1) (σ : Finset (Fin n)) :
    iIndepFun (fun (t : (σᶜ : Finset (Fin n))) G ↦ erVertexContrib σ t.1 G)
      (erdosRenyiMeasure n p) := by
  rw [erdosRenyiMeasure_eq]
  exact iIndepFun_indepEdgeGraphMeasure_of_disjoint (fun _ ↦ p)
    (fun t : (σᶜ : Finset (Fin n)) ↦ starEdges σ t.1)
    (starEdges_pairwise_disjoint σ)
    (fun t G ↦ erVertexContrib σ t.1 G)
    (fun t ↦ erVertexContrib_depends_starEdges σ (Finset.mem_compl.mp t.2))

/-- Lemma 13, probability of `+1` (`main.tex:614, 625`):
`\Pr[X_t = 1] = (k + 1) p^k (1 - p)`. -/
theorem generalER_erVertexContrib_prob_one {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {σ : Finset (Fin n)} (hσ : σ.card = k + 1) {t : Fin n} (ht : t ∉ σ) :
    (erdosRenyiMeasure n p).real {G : SimpleGraph (Fin n) | erVertexContrib σ t G = 1} =
      (k + 1 : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) := by
  classical
  let E := starEdges σ t
  have hE_card : E.card = k + 1 := by rw [card_starEdges ht, hσ]
  let g₁ : ({e : EdgeIdx n // e ∈ E} → Bool) → ℝ :=
    fun ω₁ ↦ if ∃! e : {e : EdgeIdx n // e ∈ E}, ω₁ e = false then 1 else 0
  have hiff : ∀ ω : EdgeIdx n → Bool,
      erVertexContrib σ t (edgeBoolToGraph ω) = 1 ↔
        ∃! e : {e : EdgeIdx n // e ∈ E}, ω e.1 = false := by
    intro ω
    rw [erVertexContrib_eq_one_iff, isAllButOneAdj_iff]
    constructor
    · rintro ⟨u, ⟨huσ, hna⟩, huniq⟩
      have htu : t ≠ u := fun h ↦ ht (h ▸ huσ)
      let eu : {e : EdgeIdx n // e ∈ E} :=
        ⟨⟨s(t, u), not_isDiag_mk_iff.mpr htu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huσ,
          rfl⟩⟩
      refine ⟨eu, Bool.eq_false_iff.mpr fun ht' ↦ hna ((edgeBoolToGraph_adj_iff ω t u).mpr ⟨htu,
        ht'⟩),
        ?_⟩
      rintro ⟨⟨e, _⟩, he⟩ hf
      obtain ⟨w, hwσ, rfl⟩ := (Finset.mem_filter.mp he).2
      have hna_w : ¬ (edgeBoolToGraph ω).Adj t w := fun hadj ↦ by
        have ht' := ((edgeBoolToGraph_adj_iff ω t w).mp hadj).2
        rw [ht'] at hf; exact Bool.noConfusion hf
      have hwu : w = u := huniq w ⟨hwσ, hna_w⟩
      apply Subtype.ext; apply Subtype.ext; dsimp only [eu]; rw [hwu]
    · rintro ⟨⟨⟨e, _⟩, he⟩, hf, huniq⟩
      obtain ⟨u, huσ, rfl⟩ := (Finset.mem_filter.mp he).2
      refine ⟨u, ⟨huσ, fun hadj ↦ by
        have ht' := ((edgeBoolToGraph_adj_iff ω t u).mp hadj).2
        rw [ht'] at hf; exact Bool.noConfusion hf⟩, ?_⟩
      intro w ⟨hwσ, hna_w⟩
      have htw : t ≠ w := fun h ↦ ht (h ▸ hwσ)
      let ew : {e : EdgeIdx n // e ∈ E} :=
        ⟨⟨s(t, w), not_isDiag_mk_iff.mpr htw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwσ,
          rfl⟩⟩
      have hfw : ω ew.1 = false :=
        Bool.eq_false_iff.mpr fun ht' ↦ hna_w ((edgeBoolToGraph_adj_iff ω t w).mpr ⟨htw, ht'⟩)
      have hs : s(t, w) = s(t, u) := congrArg (fun x ↦ x.1.1) (huniq ew hfw)
      have hmem : w ∈ s(t, u) := by rw [← hs]; exact Sym2.mem_mk_right t w
      rcases Sym2.mem_iff.mp hmem with rfl | hwu
      · exact absurd hwσ ht
      · exact hwu
  rw [erdosRenyiMeasure_eq, indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply,
    Finset.sum_filter]
  have hrew :
      ∑ ω : EdgeIdx n → Bool,
          (if ω ∈ edgeBoolToGraph ⁻¹' {G | erVertexContrib σ t G = 1} then
            edgeWeight (fun _ ↦ p) ω else 0) =
        ∑ ω : EdgeIdx n → Bool, edgeWeight (fun _ ↦ p) ω * g₁ (fun e ↦ ω e.1) * (1 : ℝ) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hiff ω, g₁, mul_one]
    split_ifs <;> ring
  rw [hrew, sum_edgeWeight_mul_split (fun _ ↦ p) E g₁ (fun _ ↦ 1)]
  have h1 : (∑ ω₂ : {e : EdgeIdx n // e ∉ E} → Bool,
      (∏ e : {e : EdgeIdx n // e ∉ E}, singleEdgeWeight p (ω₂ e)) * 1) = 1 := by
    simp_rw [mul_one]
    exact sum_prod_singleEdgeWeight_compl_eq_one (fun _ ↦ p) E
  rw [h1, mul_one]
  -- Sum over the `k + 1` configurations with exactly one `false` coordinate.
  let cfg (e₀ : {e : EdgeIdx n // e ∈ E}) : {e : EdgeIdx n // e ∈ E} → Bool :=
    fun e ↦ decide (e ≠ e₀)
  have hcfg_inj : Function.Injective cfg := by
    intro e₁ e₂ hEq
    have h1 := congrFun hEq e₁
    simp only [cfg, ne_eq, not_true_eq_false, decide_false] at h1
    by_contra hne
    have h2 : decide (e₁ ≠ e₂) = true := decide_eq_true hne
    rw [h2] at h1
    exact Bool.noConfusion h1
  have hsum_img :
      ∑ ω₁ : {e : EdgeIdx n // e ∈ E} → Bool,
          (∏ e : {e : EdgeIdx n // e ∈ E}, singleEdgeWeight p (ω₁ e)) * g₁ ω₁ =
        ∑ ω₁ ∈ Finset.univ.image cfg,
          (∏ e : {e : EdgeIdx n // e ∈ E}, singleEdgeWeight p (ω₁ e)) * g₁ ω₁ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun ω₁ _ hnot ↦ ?_).symm
    dsimp only [g₁]
    have hnot_u : ¬ ∃! e : {e : EdgeIdx n // e ∈ E}, ω₁ e = false := by
      rintro ⟨e₀, hf, huniq⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨e₀, Finset.mem_univ _, ?_⟩
      funext e
      by_cases he : e = e₀
      · subst he; simp [cfg, hf]
      · simp only [cfg, ne_eq, he, not_false_eq_true, decide_true]
        by_contra hnt
        exact he (huniq e (Bool.eq_false_iff.mpr (Ne.symm hnt)))
    simp [hnot_u]
  rw [hsum_img, Finset.sum_image (fun a _ b _ h ↦ hcfg_inj h)]
  have hterm : ∀ e₀ : {e : EdgeIdx n // e ∈ E},
      (∏ e : {e : EdgeIdx n // e ∈ E}, singleEdgeWeight p (cfg e₀ e)) * g₁ (cfg e₀) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) := by
    intro e₀
    have hg1 : g₁ (cfg e₀) = 1 := by
      dsimp only [g₁]
      have hu : ∃! e : {e : EdgeIdx n // e ∈ E}, cfg e₀ e = false :=
        ⟨e₀, by simp [cfg], fun e he ↦ by simpa [cfg] using he⟩
      simp [hu]
    rw [hg1, mul_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have he0 : singleEdgeWeight p (cfg e₀ e₀) = 1 - (p : ℝ) := by
      simp only [cfg, ne_eq, not_true_eq_false, decide_false, singleEdgeWeight_false]
    have hrest : ∀ e ∈ Finset.univ.erase e₀, singleEdgeWeight p (cfg e₀ e) = (p : ℝ) := by
      intro e he
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      simp only [cfg, ne_eq, hne, not_false_eq_true, decide_true, singleEdgeWeight_true]
    rw [he0, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_coe, hE_card, Nat.add_sub_cancel, mul_comm]
  rw [Finset.sum_congr rfl fun e₀ _ ↦ hterm e₀, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe,
    hE_card, nsmul_eq_mul]
  push_cast
  ring

/-- Lemma 13, probability of `-1` (`main.tex:614, 625`):
`\Pr[X_t = -1] = p^{k + 1}`. -/
theorem generalER_erVertexContrib_prob_neg_one {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {σ : Finset (Fin n)} (hσ : σ.card = k + 1) {t : Fin n} (ht : t ∉ σ) :
    (erdosRenyiMeasure n p).real {G : SimpleGraph (Fin n) | erVertexContrib σ t G = -1} =
      (p : ℝ) ^ (k + 1) := by
  classical
  let E := starEdges σ t
  have hE_card : E.card = k + 1 := by rw [card_starEdges ht, hσ]
  let g₁ : ({e : EdgeIdx n // e ∈ E} → Bool) → ℝ :=
    fun ω₁ ↦ if ∀ e : {e : EdgeIdx n // e ∈ E}, ω₁ e = true then 1 else 0
  have hiff : ∀ ω : EdgeIdx n → Bool,
      erVertexContrib σ t (edgeBoolToGraph ω) = -1 ↔
        ∀ e : {e : EdgeIdx n // e ∈ E}, ω e.1 = true := by
    intro ω
    rw [erVertexContrib_eq_neg_one_iff, isAllAdj_iff]
    constructor
    · intro hall ⟨⟨e, _⟩, he⟩
      obtain ⟨u, huσ, rfl⟩ := (Finset.mem_filter.mp he).2
      exact ((edgeBoolToGraph_adj_iff ω t u).mp (hall u huσ)).2
    · intro hall u huσ
      have htu : t ≠ u := fun h ↦ ht (h ▸ huσ)
      have he : (⟨s(t, u), not_isDiag_mk_iff.mpr htu⟩ : EdgeIdx n) ∈ E :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huσ, rfl⟩
      exact (edgeBoolToGraph_adj_iff ω t u).mpr ⟨htu, hall ⟨_, he⟩⟩
  rw [erdosRenyiMeasure_eq, indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply,
    Finset.sum_filter]
  have hrew :
      ∑ ω : EdgeIdx n → Bool,
          (if ω ∈ edgeBoolToGraph ⁻¹' {G | erVertexContrib σ t G = -1} then
            edgeWeight (fun _ ↦ p) ω else 0) =
        ∑ ω : EdgeIdx n → Bool, edgeWeight (fun _ ↦ p) ω * g₁ (fun e ↦ ω e.1) * (1 : ℝ) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hiff ω, g₁, mul_one]
    split_ifs <;> ring
  rw [hrew, sum_edgeWeight_mul_split (fun _ ↦ p) E g₁ (fun _ ↦ 1)]
  have h1 : (∑ ω₂ : {e : EdgeIdx n // e ∉ E} → Bool,
      (∏ e : {e : EdgeIdx n // e ∉ E}, singleEdgeWeight p (ω₂ e)) * 1) = 1 := by
    simp_rw [mul_one]
    exact sum_prod_singleEdgeWeight_compl_eq_one (fun _ ↦ p) E
  rw [h1, mul_one, Finset.sum_eq_single (fun _ ↦ true)]
  · dsimp only [g₁]
    simp only [implies_true, ↓reduceIte, mul_one, singleEdgeWeight_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hE_card]
  · intro ω₁ _ hne
    have hnot : ¬ ∀ e, ω₁ e = true := fun h ↦ hne (funext h)
    dsimp only [g₁]
    simp only [hnot, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lemma 13, probability of `0` (`main.tex:614, 625`):
`\Pr[X_t = 0] = 1 - (k + 1) p^k (1 - p) - p^{k + 1}`. -/
theorem generalER_erVertexContrib_prob_zero {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {σ : Finset (Fin n)} (hσ : σ.card = k + 1) {t : Fin n} (ht : t ∉ σ) :
    (erdosRenyiMeasure n p).real {G : SimpleGraph (Fin n) | erVertexContrib σ t G = 0} =
      1 - (k + 1 : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) - (p : ℝ) ^ (k + 1) := by
  let A1 : Set (SimpleGraph (Fin n)) := {G | erVertexContrib σ t G = 1}
  let A2 : Set (SimpleGraph (Fin n)) := {G | erVertexContrib σ t G = -1}
  let A0 : Set (SimpleGraph (Fin n)) := {G | erVertexContrib σ t G = 0}
  have hd12 : Disjoint A1 A2 :=
    Set.disjoint_left.mpr fun G h1 h2 ↦ by
      rw [Set.mem_ofPred_eq] at h1 h2; linarith
  have hd0 : Disjoint (A1 ∪ A2) A0 :=
    Set.disjoint_left.mpr fun G h12 h0 ↦ by
      rw [Set.mem_ofPred_eq] at h0
      rcases h12 with h1 | h2 <;> (rw [Set.mem_ofPred_eq] at *; linarith)
  have hunion : (A1 ∪ A2) ∪ A0 = Set.univ := by
    ext G
    simp only [Set.mem_union, Set.mem_univ, iff_true, A1, A2, A0, Set.mem_ofPred_eq]
    by_cases h1 : isAllButOneAdj G σ t
    · exact Or.inl (Or.inl (erVertexContrib_eq_one_iff.mpr h1))
    · by_cases h2 : isAllAdj G σ t
      · exact Or.inl (Or.inr (erVertexContrib_eq_neg_one_iff.mpr h2))
      · exact Or.inr (erVertexContrib_eq_zero_iff.mpr ⟨h1, h2⟩)
  have h1 := measureReal_union (μ := erdosRenyiMeasure n p) hd0 (measurableSet_simpleGraph_fin A0)
  have h2 := measureReal_union (μ := erdosRenyiMeasure n p) hd12 (measurableSet_simpleGraph_fin A2)
  rw [hunion, probReal_univ, h2, generalER_erVertexContrib_prob_one p hσ ht,
    generalER_erVertexContrib_prob_neg_one p hσ ht] at h1
  linarith

/-- Lemma 13, conditional law given `G.IsClique σ` (`main.tex:610-625`):
when `0 < (p : ℝ)`, conditioning on `σ` being a `(k + 1)`-clique preserves the exact 3-point
distribution of `X_t = erVertexContrib σ t` for every `t ∉ σ`. -/
theorem generalER_cond_erVertexContrib_law {n k : ℕ} (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ))
    {σ : Finset (Fin n)} (hσ : σ.card = k + 1) {t : Fin n} (ht : t ∉ σ) :
    (erdosRenyiMeasure n p).real ({G | G.IsClique (σ : Set (Fin n))} ∩
        {G | erVertexContrib σ t G = 1}) /
        (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} =
      (k + 1 : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ∧
    (erdosRenyiMeasure n p).real ({G | G.IsClique (σ : Set (Fin n))} ∩
        {G | erVertexContrib σ t G = -1}) /
        (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} =
      (p : ℝ) ^ (k + 1) ∧
    (erdosRenyiMeasure n p).real ({G | G.IsClique (σ : Set (Fin n))} ∩
        {G | erVertexContrib σ t G = 0}) /
        (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} =
      1 - (k + 1 : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) - (p : ℝ) ^ (k + 1) := by
  have hindep_val : ∀ v : ℝ,
      (erdosRenyiMeasure n p).real ({G | G.IsClique (σ : Set (Fin n))} ∩
          {G | erVertexContrib σ t G = v}) /
        (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} =
      (erdosRenyiMeasure n p).real {G | erVertexContrib σ t G = v} := by
    intro v
    obtain ⟨f, hf⟩ := erVertexContrib_depends_starEdges σ ht
    have hdisj := starEdges_disjoint_cliqueEdges ht
    have hB : ∃ P : ({e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool) → Prop,
        ∀ ω : EdgeIdx n → Bool,
          edgeBoolToGraph ω ∈ {G : SimpleGraph (Fin n) | erVertexContrib σ t G = v} ↔
            P (fun e ↦ ω e.1) := by
      refine ⟨fun ω₂ ↦ f (fun e ↦ ω₂ ⟨e.1, Finset.disjoint_left.mp hdisj e.2⟩) = v, fun ω ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, hf ω]
    rw [erdosRenyiMeasure_eq, indepEdgeGraphMeasure_isClique_and_compl _ σ _ hB,
      indepEdgeGraphMeasure_isClique]
    have hpos : 0 < ∏ _e ∈ cliqueEdges σ, (p : ℝ) := by
      rw [Finset.prod_const]; exact pow_pos hp _
    rw [mul_div_cancel_left₀ _ hpos.ne', ← erdosRenyiMeasure_eq]
  rw [hindep_val 1, hindep_val (-1), hindep_val 0]
  exact ⟨generalER_erVertexContrib_prob_one p hσ ht,
    generalER_erVertexContrib_prob_neg_one p hσ ht,
    generalER_erVertexContrib_prob_zero p hσ ht⟩

/-! ### Lemma 14: Expectation and Concentration of `\deg(\sigma) - d_{\mathrm{up}}(\sigma)` -/

/-- Expectation of a single vertex contribution `X_t` in `G_{n,p}`:
`\mathbb{E}[X_t] = p^k ((k + 1) - (k + 2) p)`. -/
theorem generalER_erVertexContrib_integral {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {σ : Finset (Fin n)} (hσ : σ.card = k + 1) {t : Fin n} (ht : t ∉ σ) :
    (erdosRenyiMeasure n p)[erVertexContrib σ t] =
      (p : ℝ) ^ k * ((k + 1 : ℝ) - (k + 2 : ℝ) * (p : ℝ)) := by
  classical
  have hpt : ∀ G : SimpleGraph (Fin n),
      erVertexContrib σ t G =
        (if erVertexContrib σ t G = 1 then (1 : ℝ) else 0) -
        (if erVertexContrib σ t G = -1 then (1 : ℝ) else 0) := by
    intro G
    by_cases h1 : isAllButOneAdj G σ t
    · have hEq := erVertexContrib_eq_one_iff.mpr h1
      rw [hEq]; norm_num
    · by_cases h2 : isAllAdj G σ t
      · have hEq := erVertexContrib_eq_neg_one_iff.mpr h2
        rw [hEq]; norm_num
      · have hEq := erVertexContrib_eq_zero_iff.mpr ⟨h1, h2⟩
        rw [hEq]; norm_num
  have hfun : erVertexContrib σ t = fun G ↦
      (Set.indicator {G : SimpleGraph (Fin n) | erVertexContrib σ t G = 1}
        (1 : SimpleGraph (Fin n) → ℝ) G) -
      (Set.indicator {G : SimpleGraph (Fin n) | erVertexContrib σ t G = -1}
        (1 : SimpleGraph (Fin n) → ℝ) G) := by
    funext G
    simp only [Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
    exact hpt G
  have hint_ind : ∀ A : Set (SimpleGraph (Fin n)),
      Integrable (Set.indicator A (1 : SimpleGraph (Fin n) → ℝ)) (erdosRenyiMeasure n p) := by
    intro A
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_simpleGraph_fin A)
  rw [hfun, integral_sub (hint_ind _) (hint_ind _),
    integral_indicator_one (measurableSet_simpleGraph_fin _),
    integral_indicator_one (measurableSet_simpleGraph_fin _),
    generalER_erVertexContrib_prob_one p hσ ht,
    generalER_erVertexContrib_prob_neg_one p hσ ht]
  ring

/-- Lemma 14, conditional expectation (`main.tex:631-634`):
for any `(k + 1)`-subset `σ ⊆ Fin n` and `0 < (p : ℝ)`, the conditional expectation of
`\deg(\sigma) - d_{\mathrm{up}}(\sigma)` given that `σ` is a clique in `G_{n,p}` equals
`(n - k - 1) p^k ((k + 1) - (k + 2) p)`. -/
theorem generalER_cond_expectation_deg_sub_upDegree {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (hp : 0 < (p : ℝ)) {σ : Finset (Fin n)} (hσ : σ.card = k + 1) :
    (∫ G, (@dite ℝ (G.IsClique (σ : Set (Fin n))) (Classical.propDecidable _) (fun hcl ↦
        let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
        let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
          ⟨Finset.card_pos.mp (by rw [hσ]; omega), hcl⟩, hσ⟩
        (simplexDeg Γ k σ' : ℝ) - (upDegree Γ σ : ℝ))
      (fun _ ↦ 0)) ∂(erdosRenyiMeasure n p)) /
      (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} =
      ((n - k - 1 : ℕ) : ℝ) * (p : ℝ) ^ k * ((k + 1 : ℝ) - (k + 2 : ℝ) * (p : ℝ)) := by
  classical
  -- Rewrite the integrand via Lemma 13 and factor out `Pr[IsClique σ]` by edge disjointness.
  have hsum_eq :
      ∫ G, (if hcl : G.IsClique (σ : Set (Fin n)) then
        let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
        let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
          ⟨Finset.card_pos.mp (by rw [hσ]; omega), hcl⟩, hσ⟩
        (simplexDeg Γ k σ' : ℝ) - (upDegree Γ σ : ℝ)
      else 0) ∂(erdosRenyiMeasure n p) =
      (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} *
        ∑ t ∈ σᶜ, (erdosRenyiMeasure n p)[erVertexContrib σ t] := by
    rw [erdosRenyiMeasure_eq, integral_indepEdgeGraphMeasure]
    have hrew :
        ∑ ω : EdgeIdx n → Bool,
            edgeWeight (fun _ ↦ p) ω *
              (if hcl : (edgeBoolToGraph ω).IsClique (σ : Set (Fin n)) then
                let Γ := (cliqueComplex (edgeBoolToGraph ω)).toPreAbstractSimplicialComplex
                let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff _ σ).mpr
                  ⟨Finset.card_pos.mp (by rw [hσ]; omega), hcl⟩, hσ⟩
                (simplexDeg Γ k σ' : ℝ) - (upDegree Γ σ : ℝ)
              else 0) =
          ∑ t ∈ σᶜ, ∑ ω : EdgeIdx n → Bool,
            edgeWeight (fun _ ↦ p) ω *
              (if (edgeBoolToGraph ω).IsClique (σ : Set (Fin n)) then (1 : ℝ) else 0) *
              erVertexContrib σ t (edgeBoolToGraph ω) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hcl : (edgeBoolToGraph ω).IsClique (σ : Set (Fin n))
      · simp only [hcl, ↓reduceDIte, ↓reduceIte, mul_one]
        let Γ := (cliqueComplex (edgeBoolToGraph ω)).toPreAbstractSimplicialComplex
        let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff _ σ).mpr
          ⟨Finset.card_pos.mp (by rw [hσ]; omega), hcl⟩, hσ⟩
        rw [simplexDeg_sub_upDegree_eq_sum_erVertexContrib (edgeBoolToGraph ω) σ',
          Finset.mul_sum]
      · simp [hcl]
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨f, hf⟩ := erVertexContrib_depends_starEdges σ (Finset.mem_compl.mp ht)
    have hdisj := starEdges_disjoint_cliqueEdges (Finset.mem_compl.mp ht)
    let f1 : ({e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool) → ℝ :=
      fun ω₁ ↦ if ∀ e, ω₁ e = true then 1 else 0
    let g2 : ({e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool) → ℝ :=
      fun ω₂ ↦ f (fun e ↦ ω₂ ⟨e.1, Finset.disjoint_left.mp hdisj e.2⟩)
    have hsplit :
        ∑ ω : EdgeIdx n → Bool,
            edgeWeight (fun _ ↦ p) ω *
              (if (edgeBoolToGraph ω).IsClique (σ : Set (Fin n)) then (1 : ℝ) else 0) *
              erVertexContrib σ t (edgeBoolToGraph ω) =
          ∑ ω : EdgeIdx n → Bool,
            edgeWeight (fun _ ↦ p) ω * f1 (fun e ↦ ω e.1) * g2 (fun e ↦ ω e.1) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hcl_iff : (edgeBoolToGraph ω).IsClique (σ : Set (Fin n)) ↔
          ∀ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, ω e.1 = true := by
        rw [isClique_edgeBoolToGraph_iff]
        exact ⟨fun h e ↦ h e.1 e.2, fun h e he ↦ h ⟨e, he⟩⟩
      simp only [f1, g2, hcl_iff, hf ω]
    have hcl_sum :
        (∑ ω₁ : {e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool,
            (∏ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, singleEdgeWeight p (ω₁ e)) * f1 ω₁) =
          (indepEdgeGraphMeasure (fun _ ↦ p)).real {G | G.IsClique (σ : Set (Fin n))} := by
      rw [indepEdgeGraphMeasure_isClique, Finset.sum_eq_single (fun _ ↦ true)]
      · dsimp only [f1]
        simp only [implies_true, ↓reduceIte, mul_one, singleEdgeWeight_true]
        exact Finset.prod_coe_sort (cliqueEdges σ) (fun _ ↦ (p : ℝ))
      · intro ω₁ _ hne
        have hnot : ¬ ∀ e, ω₁ e = true := fun h ↦ hne (funext h)
        dsimp only [f1]
        simp only [hnot, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hg2_sum :
        (∑ ω₂ : {e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool,
            (∏ e : {e : EdgeIdx n // e ∉ cliqueEdges σ}, singleEdgeWeight p (ω₂ e)) * g2 ω₂) =
          (indepEdgeGraphMeasure (fun _ ↦ p))[erVertexContrib σ t] := by
      rw [integral_indepEdgeGraphMeasure]
      have hrew2 :
          ∑ ω : EdgeIdx n →
            Bool, edgeWeight (fun _ ↦ p) ω * erVertexContrib σ t (edgeBoolToGraph ω) =
            ∑ ω : EdgeIdx n → Bool, edgeWeight (fun _ ↦ p) ω * (1 : ℝ) * g2 (fun e ↦ ω e.1) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp only [g2, hf ω, mul_one]
      rw [hrew2, sum_edgeWeight_mul_split (fun _ ↦ p) (cliqueEdges σ) (fun _ ↦ 1) g2]
      have h1 : (∑ ω₁ : {e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool,
          (∏ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, singleEdgeWeight p (ω₁ e)) * 1) = 1 := by
        simp_rw [mul_one]
        exact sum_prod_singleEdgeWeight_eq_one (fun _ ↦ p) (cliqueEdges σ)
      rw [h1, one_mul]
    rw [hsplit, sum_edgeWeight_mul_split (fun _ ↦ p) (cliqueEdges σ) f1 g2, hcl_sum, hg2_sum]
  have hcongr :
      (∫ G, (@dite ℝ (G.IsClique (σ : Set (Fin n))) (Classical.propDecidable _) (fun hcl ↦
          let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
          let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
            ⟨Finset.card_pos.mp (by rw [hσ]; omega), hcl⟩, hσ⟩
          (simplexDeg Γ k σ' : ℝ) - (upDegree Γ σ : ℝ))
        (fun _ ↦ 0)) ∂(erdosRenyiMeasure n p)) =
      ∫ G, (if hcl : G.IsClique (σ : Set (Fin n)) then
        let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
        let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
          ⟨Finset.card_pos.mp (by rw [hσ]; omega), hcl⟩, hσ⟩
        (simplexDeg Γ k σ' : ℝ) - (upDegree Γ σ : ℝ)
      else 0) ∂(erdosRenyiMeasure n p) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    by_cases hcl : G.IsClique (σ : Set (Fin n)) <;> simp [hcl]
  rw [hcongr, hsum_eq]
  have hcl_pos : 0 < (erdosRenyiMeasure n p).real {G | G.IsClique (σ : Set (Fin n))} := by
    rw [erdosRenyi_prob_isClique]; exact pow_pos hp _
  rw [mul_div_cancel_left₀ _ hcl_pos.ne']
  have hterm : ∀ t ∈ σᶜ,
      (erdosRenyiMeasure n p)[erVertexContrib σ t] =
        (p : ℝ) ^ k * ((k + 1 : ℝ) - (k + 2 : ℝ) * (p : ℝ)) :=
    fun t ht ↦ generalER_erVertexContrib_integral p hσ (Finset.mem_compl.mp ht)
  have hcard_c : σᶜ.card = n - k - 1 := by
    have h := Finset.card_compl_add_card σ
    rw [Fintype.card_fin, hσ] at h
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_c, nsmul_eq_mul]
  ring

/-- Finite-`n` Hoeffding + union bound for Lemma 14 (`main.tex:656-665`):
for `k + 1 < n`, `0 < ε`, and `\mu = (n - k - 1) p^k ((k + 1) - (k + 2) p)`,
`\Pr[\exists \sigma \in S_k, |\deg(\sigma) - d_{\mathrm{up}}(\sigma) - \mu| \ge \epsilon]
\le \binom{n}{k + 1} p^{\binom{k+1}{2}} \cdot 2 \exp(-\epsilon^2 / (2 (n - k - 1)))`. -/
theorem generalER_prob_exists_dev_ge_le {n k : ℕ} (hkn : k + 1 < n)
    (p : Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    let μ : ℝ := ((n - k - 1 : ℕ) : ℝ) * (p : ℝ) ^ k * ((k + 1 : ℝ) - (k + 2 : ℝ) * (p : ℝ))
    (erdosRenyiMeasure n p).real
        {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            ε ≤ |(simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) -
              (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - μ|} ≤
      (n.choose (k + 1) : ℝ) * (p : ℝ) ^ ((k + 1).choose 2) *
        (2 * Real.exp (-(ε ^ 2 / (2 * ((n - k - 1 : ℕ) : ℝ))))) := by
  classical
  intro μ
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
  let bad (σ : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | G.IsClique (σ : Set (Fin n))} ∩
      {G | ε ≤ |(∑ t ∈ σᶜ, erVertexContrib σ t G) - μ|}
  have hsub :
      {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            ε ≤ |(simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) -
              (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - μ|} ⊆
        ⋃ σ ∈ S, bad σ := by
    intro G ⟨σ, hdev⟩
    have hcl := ((mem_cliqueComplex_toPre_iff G σ.val).mp σ.mem_faces).2
    refine Set.mem_iUnion₂.mpr ⟨σ.val,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.card_eq⟩, hcl, ?_⟩
    rw [Set.mem_ofPred_eq, ← simplexDeg_sub_upDegree_eq_sum_erVertexContrib G σ]
    exact hdev
  have hbad_le : ∀ σ ∈ S,
      (erdosRenyiMeasure n p).real (bad σ) ≤
        (p : ℝ) ^ ((k + 1).choose 2) * (2 * Real.exp (-(ε ^ 2 / (2 * ((n - k - 1 : ℕ) : ℝ))))) := by
    intro σ hσS
    have hσ : σ.card = k + 1 := (Finset.mem_powersetCard.mp hσS).2
    have hcard_c : σᶜ.card = n - k - 1 := by
      have h := Finset.card_compl_add_card σ
      rw [Fintype.card_fin, hσ] at h
      omega
    have hq_pos : 0 < n - k - 1 := by omega
    have hq_real : (0 : ℝ) < ((n - k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
    -- Independence between `G.IsClique σ` and `{ε ≤ |∑_{t ∈ σᶜ} X_t - μ|}`.
    have hdep_all : ∀ t : (σᶜ : Finset (Fin n)),
        ∃ f : ({e : EdgeIdx n // e ∈ starEdges σ t.1} → Bool) → ℝ,
          ∀ ω : EdgeIdx n → Bool, erVertexContrib σ t.1 (edgeBoolToGraph ω) = f (fun e ↦ ω e.1) :=
      fun t ↦ erVertexContrib_depends_starEdges σ (Finset.mem_compl.mp t.2)
    choose f hf using hdep_all
    have hB : ∃ P : ({e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool) → Prop,
        ∀ ω : EdgeIdx n → Bool,
          edgeBoolToGraph ω ∈ {G : SimpleGraph (Fin n) | ε ≤
            |(∑ t ∈ σᶜ, erVertexContrib σ t G) - μ|} ↔
            P (fun e ↦ ω e.1) := by
      refine ⟨fun ω₂ ↦ ε ≤ |(∑ t : (σᶜ : Finset (Fin n)),
        f t (fun e ↦ ω₂ ⟨e.1, Finset.disjoint_left.mp
          (starEdges_disjoint_cliqueEdges (Finset.mem_compl.mp t.2)) e.2⟩)) - μ|, fun ω ↦ ?_⟩
      simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ t ∈ σᶜ, erVertexContrib σ t (edgeBoolToGraph ω) =
          ∑ t : (σᶜ : Finset (Fin n)), f t (fun e ↦ ω e.1) := by
        rw [← Finset.sum_coe_sort σᶜ (fun t ↦ erVertexContrib σ t (edgeBoolToGraph ω))]
        exact Finset.sum_congr rfl fun t _ ↦ hf t ω
      rw [hsum_eq]
    have hfact : (erdosRenyiMeasure n p).real (bad σ) =
        (p : ℝ) ^ ((k + 1).choose 2) *
          (erdosRenyiMeasure n p).real {G | ε ≤ |(∑ t ∈ σᶜ, erVertexContrib σ t G) - μ|} := by
      rw [erdosRenyiMeasure_eq, indepEdgeGraphMeasure_isClique_and_compl _ σ _ hB,
        Finset.prod_const, card_cliqueEdges, hσ, ← erdosRenyiMeasure_eq]
    rw [hfact]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.2.1 _)
    -- Apply Theorem 2 (`hoeffding_inequality`) on `q = n - k - 1` independent bounded variables.
    let e : Fin (n - k - 1) ≃ (σᶜ : Finset (Fin n)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_c])).symm
    let X : Fin (n - k - 1) → SimpleGraph (Fin n) → ℝ :=
      fun i G ↦ erVertexContrib σ (e i).1 G
    have hindep : iIndepFun X (erdosRenyiMeasure n p) :=
      (generalER_erVertexContrib_iIndepFun p σ).precomp e.injective
    have hmeas : ∀ i : Fin (n - k - 1), AEMeasurable (X i) (erdosRenyiMeasure n p) := by
      intro i
      refine Measurable.aemeasurable fun s _ ↦ measurableSet_simpleGraph_fin _
    have hbound : ∀ i : Fin (n - k -
      1), ∀ᵐ G ∂(erdosRenyiMeasure n p), X i G ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ Filter.Eventually.of_forall fun G ↦ erVertexContrib_mem_Icc σ (e i).1 G
    have hhoeff := hoeffding_inequality hq_pos (div_pos hε hq_real) hindep hmeas hbound
    have hsum_X : ∀ G : SimpleGraph (Fin n),
        ∑ i : Fin (n - k - 1), X i G = ∑ t ∈ σᶜ, erVertexContrib σ t G := by
      intro G
      rw [← Finset.sum_coe_sort σᶜ (fun t ↦ erVertexContrib σ t G)]
      exact Equiv.sum_comp e (fun t : (σᶜ : Finset (Fin n)) ↦ erVertexContrib σ t.1 G)
    have hmean : (erdosRenyiMeasure n p)[fun G ↦ ((n - k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - k -
      1), X i G] =
        ((n - k - 1 : ℕ) : ℝ)⁻¹ * μ := by
      have hint_i : ∀ i : Fin (n - k - 1), Integrable (X i) (erdosRenyiMeasure n p) := by
        intro i
        exact Integrable.of_bound (hmeas i).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun G ↦ by
            have hb := erVertexContrib_mem_Icc σ (e i).1 G
            rw [Real.norm_eq_abs, abs_le]; exact hb)
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
      have hterm : ∀ i : Fin (n - k - 1),
          (erdosRenyiMeasure n p)[X i] = (p : ℝ) ^ k * ((k + 1 : ℝ) - (k + 2 : ℝ) * (p : ℝ)) :=
        fun i ↦ generalER_erVertexContrib_integral p hσ (Finset.mem_compl.mp (e i).2)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [μ]
      ring
    have hset_eq :
        {G : SimpleGraph (Fin n) | ε ≤ |(∑ t ∈ σᶜ, erVertexContrib σ t G) - μ|} =
          {G : SimpleGraph (Fin n) |
            ε / ((n - k - 1 : ℕ) : ℝ) ≤
              |((n - k - 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n - k - 1), X i G) -
                (erdosRenyiMeasure n p)[fun G ↦ ((n - k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - k -
                  1), X i G]|} := by
      ext G
      simp only [Set.mem_ofPred_eq, hsum_X G, hmean, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hq_real), div_eq_inv_mul]
      exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_pos.mpr hq_real).le,
        fun h ↦ by
          have := mul_le_mul_of_nonneg_left h hq_real.le
          rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq_real.ne', one_mul, one_mul] at this⟩
    have hexp_eq :
        -2 * ((n - k - 1 : ℕ) : ℝ) * (ε / ((n - k - 1 : ℕ) : ℝ)) ^ 2 / (1 - (-1 : ℝ)) ^ 2 =
          -(ε ^ 2 / (2 * ((n - k - 1 : ℕ) : ℝ))) := by
      field_simp [hq_real.ne']
      ring
    rw [hset_eq, ← hexp_eq]
    exact hhoeff
  calc
    (erdosRenyiMeasure n p).real
        {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            ε ≤ |(simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) -
              (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - μ|}
      ≤ (erdosRenyiMeasure n p).real (⋃ σ ∈ S, bad σ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ σ ∈ S, (erdosRenyiMeasure n p).real (bad σ) := measureReal_finset_biUnion_le S bad
    _ ≤ ∑ _σ ∈ S, (p : ℝ) ^ ((k + 1).choose 2) *
          (2 * Real.exp (-(ε ^ 2 / (2 * ((n - k - 1 : ℕ) : ℝ))))) := Finset.sum_le_sum hbad_le
    _ = (n.choose (k + 1) : ℝ) * (p : ℝ) ^ ((k + 1).choose 2) *
          (2 * Real.exp (-(ε ^ 2 / (2 * ((n - k - 1 : ℕ) : ℝ))))) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- Elementary binomial upper bound `n.choose r ≤ n ^ r`. -/
private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  have h1 : n.choose r ≤ n.descFactorial r := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact Nat.div_le_self _ _
  exact h1.trans (Nat.descFactorial_le_pow n r)

/-- Lemma 14, asymptotic concentration (`main.tex:635-667`):
if `k_n \in o(n / (\log n)^2)` and `\epsilon_n = n / \sqrt{\log n}`, then `G_{n, p_n}` almost
always satisfies `|\deg(\sigma) - d_{\mathrm{up}}(\sigma) - \mu_n| \le \epsilon_n` simultaneously
for every `(k_n + 1)`-clique `\sigma`. -/
theorem generalER_almostAlways_deg_sub_upDegree_near_mean
    (k : ℕ → ℕ) (p : ℕ → Set.Icc (0 : ℝ) 1)
    (hk_o : (fun n : ℕ ↦ (k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2)) :
    let ε : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.sqrt (Real.log (n : ℝ))
    let μ : ℕ → ℝ := fun n ↦
      ((n - k n - 1 : ℕ) : ℝ) * (p n : ℝ) ^ (k n) * ((k n + 1 : ℝ) - (k n + 2 : ℝ) * (p n : ℝ))
    Tendsto (fun n ↦ (erdosRenyiMeasure n (p n)).real
      {G : SimpleGraph (Fin n) |
        ∀ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
          |(simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ : ℝ) -
            (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - μ n| ≤ ε n})
      atTop (nhds 1) := by
  intro ε μ
  -- Show `(k n + 1) * (log n)^2 / n → 0`.
  have hklog2 : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0)
      := by
      refine (hk_o.tendsto_div_nhds_zero).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [div_div_eq_mul_div]
    have h2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring
  have hkn_tendsto : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hklog2
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    have hlog2_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmul : ((k n : ℝ) + 1) * 1 ≤ ((k n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
    rw [mul_one] at hmul
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
  -- Show `err n := 2 * exp(-(1/4) * n / log n) → 0`.
  have hnlog_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
        (Nat.cast_pos.mpr (by omega))
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div hpos)
    refine hinv.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Pi.inv_apply]
    rw [inv_div]
  have herr_tendsto :
      Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))))
      atTop (nhds 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -(1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) hnlog_atTop
    have hexp := Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul (2 : ℝ)
  -- Squeeze good-event probability between `1 - err n` and `1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_tendsto)
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun n ↦ by
      calc
        (erdosRenyiMeasure n (p n)).real _ ≤ (erdosRenyiMeasure n (p n)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ)
  filter_upwards [eventually_ge_atTop 3,
    hkn_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hklog2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with n hn hkn_half hklog2_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hkn_lt : k n + 1 < n := by
    have h1 : ((k n : ℝ) + 1) ≤ (1 / 2 : ℝ) * (n : ℝ) := by rwa [div_le_iff₀ hn_pos] at hkn_half
    have h2 : ((k n + 1 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hε_pos : 0 < ε n := div_pos hn_pos (Real.sqrt_pos.mpr hlog_pos)
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | ∀ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
      |(simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ : ℝ) -
        (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - μ n| ≤ ε n}
  let Bad : Set (SimpleGraph (Fin n)) :=
    {G | ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex (k n),
      ε n ≤ |(simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex (k n) σ : ℝ) -
        (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - μ n|}
  have hcover : Set.univ ⊆ Good ∪ Bad := by
    intro G _
    by_cases h : G ∈ Bad
    · exact Or.inr h
    · left
      intro σ
      by_contra hgt
      push Not at hgt
      exact h ⟨σ, hgt.le⟩
  have hunion_le : (1 : ℝ) ≤ (erdosRenyiMeasure n (p n)).real Good +
      (erdosRenyiMeasure n (p n)).real Bad := by
    calc
      (1 : ℝ) = (erdosRenyiMeasure n (p n)).real Set.univ := probReal_univ.symm
      _ ≤ (erdosRenyiMeasure n (p n)).real (Good ∪ Bad) := measureReal_mono hcover
      _ ≤ (erdosRenyiMeasure n (p n)).real Good + (erdosRenyiMeasure n (p n)).real Bad :=
          measureReal_union_le _ _
  have hbad := generalER_prob_exists_dev_ge_le hkn_lt (p n) hε_pos
  have hchoose_le : (n.choose (k n + 1) : ℝ) ≤ Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) := by
    calc
      (n.choose (k n + 1) : ℝ)
        ≤ (n : ℝ) ^ (k n + 1) := by exact_mod_cast choose_le_pow n (k n + 1)
      _ = (Real.exp (Real.log (n : ℝ))) ^ (k n + 1) := by rw [Real.exp_log hn_pos]
      _ = Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
  have hp_le1 : (p n : ℝ) ^ ((k n + 1).choose 2) ≤ 1 := pow_le_one₀ (p n).2.1 (p n).2.2
  have hsub_le_n : ((n - k n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : n - k n - 1 ≤ n)
  have hsub_pos : (0 : ℝ) < ((n - k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_arg : (1 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
      (ε n) ^ 2 / (2 * ((n - k n - 1 : ℕ) : ℝ)) := by
    have hε2 : (ε n) ^ 2 = (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      dsimp only [ε]
      rw [div_pow, Real.sq_sqrt hlog_pos.le]
    rw [hε2]
    have h1 : (n : ℝ) ^ 2 / Real.log (n : ℝ) / (2 * (n : ℝ)) ≤
        (n : ℝ) ^ 2 / Real.log (n : ℝ) / (2 * ((n - k n - 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) =
        (n : ℝ) ^ 2 / Real.log (n : ℝ) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne', hlog_pos.ne']
    linarith
  have hk_bound : ((k n : ℝ) + 1) * Real.log (n : ℝ) ≤
      (1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
    have h1 : ((k n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      rwa [div_le_iff₀ hn_pos] at hklog2_small
    rw [show (1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) =
        (1 / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) by ring, le_div_iff₀ hlog_pos]
    nlinarith [sq (Real.log (n : ℝ))]
  have hbad_final : (erdosRenyiMeasure n (p n)).real Bad ≤
      2 * Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) := by
    calc
      (erdosRenyiMeasure n (p n)).real Bad
        ≤ (n.choose (k n + 1) : ℝ) * (p n : ℝ) ^ ((k n + 1).choose 2) *
            (2 * Real.exp (-((ε n) ^ 2 / (2 * ((n - k n - 1 : ℕ) : ℝ))))) := hbad
      _ ≤ Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) * 1 *
            (2 * Real.exp (-((ε n) ^ 2 / (2 * ((n - k n - 1 : ℕ) : ℝ))))) := by
          refine mul_le_mul
            (mul_le_mul hchoose_le hp_le1 (pow_nonneg (p n).2.1 _) (Real.exp_nonneg _))
            le_rfl (by positivity) (by positivity)
      _ = 2 * Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ) -
            (ε n) ^ 2 / (2 * ((n - k n - 1 : ℕ) : ℝ))) := by
          rw [mul_one, show Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) *
              (2 * Real.exp (-((ε n) ^ 2 / (2 * ((n - k n - 1 : ℕ) : ℝ))))) =
              2 * (Real.exp (((k n : ℝ) + 1) * Real.log (n : ℝ)) *
                Real.exp (-((ε n) ^ 2 / (2 * ((n - k n - 1 : ℕ) : ℝ))))) by ring,
            ← Real.exp_add, sub_eq_add_neg]
      _ ≤ 2 * Real.exp (-(1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          linarith
  have h4 : (-(1 / 4 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) =
      -(4⁻¹ * ((n : ℝ) / Real.log (n : ℝ))) := by ring
  rw [h4] at hbad_final
  dsimp only [Good, Bad] at hunion_le hbad_final
  linarith

end Papers.arxiv_2509_16171
