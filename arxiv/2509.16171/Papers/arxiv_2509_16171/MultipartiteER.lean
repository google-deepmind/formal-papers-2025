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

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2509_16171.RandomGraphs
public import Papers.arxiv_2509_16171.VarianceBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multipartite Erdős–Rényi Random Graphs: Definition 3 and Lemmas 10–11

Formalization of Definition 3 and Lemmas 10 and 11 of `arXiv:2509.16171v1` (`main.tex:491-557`):

- `multipartiteERMeasure`: Definition 3 (`main.tex:494-497`).
- `multipartiteER_cond_simplexDeg_eq_binomial`: Lemma 10 (`main.tex:501-519`), showing that the
  degree of a `(k + 1)`-clique in `G_{n,k,p}` given it is a clique is distributed as
  `\mathrm{Binom}(n - k - 1, p^k)`.
- `multipartiteER_prob_exists_low_deg_le`: finite-`n` first-moment + Chernoff degree
  concentration bound for Lemma 11 (`main.tex:523-555`).
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics

/-! ### Definition 3: Multipartite Erdős–Rényi Random Graph `G_{n,k,p}` -/

/-- Edge probabilities of the `(k + 1)`-partite Erdős–Rényi model `G_{n,k,p}` on `Fin n` with
parts defined by vertex residue modulo `k + 1` (equal sizes when `(k + 1) ∣ n`, `main.tex:496`). -/
@[nolint defsWithUnderscore]
def multipartiteEdgeProb (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) (e : EdgeIdx n) : Set.Icc (0 : ℝ) 1 :=
  if e.1.lift ⟨fun u v ↦ decide (u.val % (k + 1) ≠ v.val % (k + 1)),
      fun _ _ ↦ by simp [ne_comm]⟩ then p else ⟨0, le_rfl, zero_le_one⟩

/-- Value of `multipartiteEdgeProb` on an edge connecting vertices in distinct residue classes. -/
theorem multipartiteEdgeProb_of_mod_ne {n k : ℕ} (p : Set.Icc (0 : ℝ) 1) {u v : Fin n}
    (huv : u ≠ v) (hmod : u.val % (k + 1) ≠ v.val % (k + 1)) :
    (multipartiteEdgeProb n k p ⟨s(u, v), not_isDiag_mk_iff.mpr huv⟩ : ℝ) = (p : ℝ) := by
  simp [multipartiteEdgeProb, hmod]

/-- Definition 3 (`main.tex:494-497`): the `(k + 1)`-partite
Erdős–Rényi random graph measure `G_{n,k,p}` on `SimpleGraph (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def multipartiteERMeasure (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Measure (SimpleGraph (Fin n)) :=
  indepEdgeGraphMeasure (multipartiteEdgeProb n k p)

/-- Unfolding `multipartiteERMeasure` as an `indepEdgeGraphMeasure`. -/
theorem multipartiteERMeasure_eq (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    multipartiteERMeasure n k p = indepEdgeGraphMeasure (multipartiteEdgeProb n k p) := by
  rfl

/-- `multipartiteERMeasure n k p` is a probability measure. -/
instance isProbabilityMeasure_multipartiteERMeasure (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (multipartiteERMeasure n k p) := by
  unfold multipartiteERMeasure
  infer_instance

/-- A graph `G` on `Fin n` is `(k + 1)`-partite with respect to residue classes modulo `k + 1`
if all edges join vertices in distinct residue classes. -/
@[nolint defsWithUnderscore]
def IsKPartiteGraph (n k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u.val % (k + 1) ≠ v.val % (k + 1)

/-- Characterization of `IsKPartiteGraph`. -/
theorem isKPartiteGraph_iff {n k : ℕ} {G : SimpleGraph (Fin n)} :
    IsKPartiteGraph n k G ↔ ∀ u v : Fin n, G.Adj u v → u.val % (k + 1) ≠ v.val % (k + 1) := by
  rfl

/-- A `(k + 1)`-subset `σ ⊆ Fin n` is transversal if it contains exactly one vertex from each
residue class modulo `k + 1`. -/
@[nolint defsWithUnderscore]
def IsTransversal (n k : ℕ) (σ : Finset (Fin n)) : Prop :=
  σ.card = k + 1 ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → u.val % (k + 1) ≠ v.val % (k + 1)

/-- Characterization of `IsTransversal`. -/
theorem isTransversal_iff {n k : ℕ} {σ : Finset (Fin n)} :
    IsTransversal n k σ ↔
      σ.card = k + 1 ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → u.val % (k + 1) ≠ v.val % (k + 1) := by
  rfl

/-- A transversal `(k + 1)`-subset has cardinality `k + 1`. -/
theorem IsTransversal.card_eq {n k : ℕ} {σ : Finset (Fin n)} (hσ : IsTransversal n k σ) :
    σ.card = k + 1 :=
  (isTransversal_iff.mp hσ).1

/-- In a `(k + 1)`-partite graph, every clique has cardinality at most `k + 1`. -/
theorem IsKPartiteGraph.card_le_of_isClique {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKPartiteGraph n k G) {s : Finset (Fin n)} (hcl : G.IsClique (s : Set (Fin n))) :
    s.card ≤ k + 1 := by
  have hinj : Function.Injective (fun x : s ↦
      (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1))) := by
    intro x y hxy
    by_contra hne
    exact hG x.1 y.1 (hcl x.2 y.2 (fun h ↦ hne (Subtype.ext h))) (congrArg Fin.val hxy)
  simpa using Fintype.card_le_of_injective _ hinj

/-- Every `(k + 1)`-partite graph with at least one `k`-simplex has clique-complex dimension `k`. -/
theorem IsKPartiteGraph.hasComplexDim {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKPartiteGraph n k G)
    (hne : Nonempty (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k)) :
    HasComplexDim (cliqueComplex G).toPreAbstractSimplicialComplex k := by
  rw [hasComplexDim_iff]
  refine ⟨KSimplex.nonempty_iff_finset_nonempty.mp hne, fun s hs ↦ ?_⟩
  exact hG.card_le_of_isClique ((mem_cliqueComplex_toPre_iff G s).mp hs).2

/-- A transversal `(k + 1)`-set meets every residue class modulo `k + 1` in a unique vertex. -/
private lemma isTransversal_bijective {n k : ℕ} {σ : Finset (Fin n)} (hσ : IsTransversal n k σ) :
    Function.Bijective (fun x : σ ↦
      (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1))) := by
  have hinj : Function.Injective (fun x : σ ↦
      (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1))) := by
    intro x y hxy
    by_contra hne
    exact hσ.2 x.1 x.2 y.1 y.2 (fun h ↦ hne (Subtype.ext h)) (congrArg Fin.val hxy)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hσ.1]⟩

/-- For a `(k + 1)`-partite graph `G` and a transversal `(k + 1)`-clique `σ`, the degree of `σ` in
the `k`-simplex graph equals the number of vertices `t ∉ σ` adjacent to all `k` vertices of `σ`
lying in parts different from `t`'s part. -/
private lemma simplexDeg_eq_card_ext_of_isKPartite {n k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : IsKPartiteGraph n k G) {σ : Finset (Fin n)} (hσ : IsTransversal n k σ)
    (hcl : G.IsClique (σ : Set (Fin n))) :
    let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
    let σ' : KSimplex Γ k := ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
      ⟨Finset.card_pos.mp (by rw [hσ.1]; omega), hcl⟩, hσ.1⟩
    simplexDeg Γ k σ' =
      (σᶜ.filter fun t : Fin n ↦
        ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card := by
  classical
  intro Γ σ'
  rw [simplexDeg_eq_card_filter]
  refine Finset.card_bij
    (fun τ hτ ↦ (τ.val \ σ).min' <| by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ
      have hc : (τ.val \ σ).card = 1 := by
        have := Finset.card_sdiff_add_card_inter τ.val σ
        rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
      exact Finset.card_pos.mp (by omega))
    ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ
    have hc : (τ.val \ σ).card = 1 := by
      have := Finset.card_sdiff_add_card_inter τ.val σ
      rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc
    have hmin_eq : (τ.val \ σ).min' (Finset.card_pos.mp (by omega)) = t := by simp [ht]
    rw [hmin_eq, Finset.mem_filter, Finset.mem_compl]
    have ht_mem : t ∈ τ.val \ σ := by rw [ht]; simp
    have ht_not : t ∉ σ := (Finset.mem_sdiff.mp ht_mem).2
    have ht_τ : t ∈ τ.val := (Finset.mem_sdiff.mp ht_mem).1
    have hc2 : (σ \ τ.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter σ τ.val
      rw [hτ.1, hσ.1] at this; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
    have hu_mem : u ∈ σ \ τ.val := by rw [hu]; simp
    have hu_σ : u ∈ σ := (Finset.mem_sdiff.mp hu_mem).1
    have hu_not_τ : u ∉ τ.val := (Finset.mem_sdiff.mp hu_mem).2
    have hclτ := ((mem_cliqueComplex_toPre_iff G τ.val).mp τ.mem_faces).2
    have hmod_ut : u.val % (k + 1) = t.val % (k + 1) := by
      obtain ⟨⟨u', hu'⟩, hu't⟩ := (isTransversal_bijective hσ).2
        ⟨t.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      by_contra hne_mod
      have hu'u : u' ≠ u := fun h ↦ hne_mod (by rw [← h]; exact congrArg Fin.val hu't)
      have hu'_τ : u' ∈ τ.val := by
        by_contra hu'_not
        have : u' ∈ σ \ τ.val := Finset.mem_sdiff.mpr ⟨hu', hu'_not⟩
        rw [hu, Finset.mem_singleton] at this
        exact hu'u this
      have hadj := hclτ hu'_τ ht_τ (fun h ↦ ht_not (h ▸ hu'))
      exact hG u' t hadj (congrArg Fin.val hu't)
    refine ⟨ht_not, fun w hw hmod_wt ↦ ?_⟩
    have hwu : w ≠ u := fun h ↦ hmod_wt (h ▸ hmod_ut)
    have hw_τ : w ∈ τ.val := by
      by_contra hw_not
      have : w ∈ σ \ τ.val := Finset.mem_sdiff.mpr ⟨hw, hw_not⟩
      rw [hu, Finset.mem_singleton] at this
      exact hwu this
    exact hclτ ht_τ hw_τ (fun h ↦ ht_not (h ▸ hw))
  · intro τ₁ hτ₁ τ₂ hτ₂ hmin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ₁ hτ₂
    have getEq : ∀ τ : KSimplex Γ k, (σ ∩ τ.val).card = k →
        ∃ (t u : Fin n), t ∉ σ ∧ u ∈ σ ∧ u.val % (k + 1) = t.val % (k + 1) ∧
          τ.val \ σ = {t} ∧ τ.val = insert t (σ.erase u) := by
      intro τ hinter
      have hc1 : (τ.val \ σ).card = 1 := by
        have := Finset.card_sdiff_add_card_inter τ.val σ
        rw [Finset.inter_comm, hinter, τ.card_eq] at this; omega
      have hc2 : (σ \ τ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter σ τ.val
        rw [hinter, hσ.1] at this; omega
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
      have htmem : t ∈ τ.val \ σ := by rw [ht]; simp
      have humem : u ∈ σ \ τ.val := by rw [hu]; simp
      have hτ_eq : τ.val = insert t (σ.erase u) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hxτ
          by_cases hxσ : x ∈ σ
          · right; exact ⟨fun hxu ↦ (Finset.mem_sdiff.mp humem).2 (hxu ▸ hxτ), hxσ⟩
          · left
            have : x ∈ τ.val \ σ := Finset.mem_sdiff.mpr ⟨hxτ, hxσ⟩
            rw [ht, Finset.mem_singleton] at this; exact this
        · intro hx
          rcases hx with hxt | ⟨hxu, hxσ⟩
          · rw [hxt]; exact (Finset.mem_sdiff.mp htmem).1
          · by_contra hxτ
            have : x ∈ σ \ τ.val := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
            rw [hu, Finset.mem_singleton] at this; exact hxu this
      have hmod : u.val % (k + 1) = t.val % (k + 1) := by
        obtain ⟨⟨u', hu'⟩, hu't⟩ := (isTransversal_bijective hσ).2
          ⟨t.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
        by_contra hne_mod
        have hu'u : u' ≠ u := fun h ↦ hne_mod (by rw [← h]; exact congrArg Fin.val hu't)
        have hu'_τ : u' ∈ τ.val := by
          rw [hτ_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu'u, hu'⟩)
        have ht_τ : t ∈ τ.val := by rw [hτ_eq]; exact Finset.mem_insert_self _ _
        have hclτ := ((mem_cliqueComplex_toPre_iff G τ.val).mp τ.mem_faces).2
        have hadj := hclτ hu'_τ ht_τ (fun h ↦ (Finset.mem_sdiff.mp htmem).2 (h ▸ hu'))
        exact hG u' t hadj (congrArg Fin.val hu't)
      exact ⟨t, u, (Finset.mem_sdiff.mp htmem).2, (Finset.mem_sdiff.mp humem).1, hmod, ht, hτ_eq⟩
    obtain ⟨t₁, u₁, _, hu₁, hm₁, ht₁, heq₁⟩ := getEq τ₁ hτ₁.1
    obtain ⟨t₂, u₂, _, hu₂, hm₂, ht₂, heq₂⟩ := getEq τ₂ hτ₂.1
    have ht : t₁ = t₂ := by simpa [ht₁, ht₂] using hmin
    subst ht
    have hu_eq : u₁ = u₂ := by
      have hinj := (isTransversal_bijective hσ).1
      have hsub := hinj (a₁ := ⟨u₁, hu₁⟩) (a₂ := ⟨u₂, hu₂⟩)
        (Fin.ext (by simp [hm₁, hm₂]))
      exact congrArg Subtype.val hsub
    exact KSimplex.ext (by rw [heq₁, heq₂, hu_eq])
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_compl] at ht
    obtain ⟨ht_not, ht_adj⟩ := ht
    obtain ⟨⟨u, hu⟩, hut⟩ := (isTransversal_bijective hσ).2
      ⟨t.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    let τval : Finset (Fin n) := insert t (σ.erase u)
    have ht_not_e : t ∉ σ.erase u := fun h ↦ ht_not (Finset.mem_erase.mp h).2
    have hcard : τval.card = k + 1 := by
      rw [Finset.card_insert_of_notMem ht_not_e, Finset.card_erase_of_mem hu, hσ.1]
      omega
    have hclτ : G.IsClique (τval : Set (Fin n)) := by
      rw [Finset.coe_insert]
      refine (hcl.subset (Finset.coe_subset.mpr (Finset.erase_subset u σ))).insert ?_
      intro w hw _
      have hw' := Finset.mem_erase.mp hw
      have hmod_ne : w.val % (k + 1) ≠ t.val % (k + 1) := by
        have hut' : u.val % (k + 1) = t.val % (k + 1) := congrArg Fin.val hut
        rw [← hut']
        exact hσ.2 w hw'.2 u hu hw'.1
      exact ht_adj w hw'.2 hmod_ne
    let τ : KSimplex Γ k :=
      ⟨τval, (mem_cliqueComplex_toPre_iff G τval).mpr ⟨Finset.insert_nonempty _ _, hclτ⟩, hcard⟩
    have hinter : (σ ∩ τ.val).card = k := by
      have heq : σ ∩ τ.val = σ.erase u := by
        ext x
        simp only [τ, τval, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxσ, rfl | hxe⟩
          · exact absurd hxσ ht_not
          · exact hxe
        · rintro ⟨hxu, hxσ⟩
          exact ⟨hxσ, Or.inr ⟨hxu, hxσ⟩⟩
      rw [heq, Finset.card_erase_of_mem hu, hσ.1]; omega
    have hunion_not : σ ∪ τ.val ∉ Γ := by
      intro hmem
      have hle := hG.card_le_of_isClique ((mem_cliqueComplex_toPre_iff G _).mp hmem).2
      have hcard_u : (σ ∪ τ.val).card = k + 2 := by
        have hEq : σ ∪ τ.val = insert t σ := by
          ext x
          simp only [τ, τval, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hEq, Finset.card_insert_of_notMem ht_not, hσ.1]
      omega
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (simplexGraph_adj_iff Γ σ' τ).mpr ⟨hinter, hunion_not⟩⟩, ?_⟩
    have hsdiff : τ.val \ σ = {t} := by
      ext x
      simp only [τ, τval, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hxσ⟩, hnx⟩
        · rfl
        · exact absurd hxσ hnx
      · intro hx; rw [hx]; exact ⟨Or.inl rfl, ht_not⟩
    simp [hsdiff]

/-- Every edge configuration with positive `edgeWeight` under `multipartiteEdgeProb` produces a
`(k + 1)`-partite graph. -/
theorem isKPartiteGraph_of_edgeWeight_pos {n k : ℕ} {p : Set.Icc (0 : ℝ) 1}
    {ω : EdgeIdx n → Bool} (hpos : 0 < edgeWeight (multipartiteEdgeProb n k p) ω) :
    IsKPartiteGraph n k (edgeBoolToGraph ω) := by
  intro u v hadj hmod
  rw [edgeBoolToGraph_adj_iff] at hadj
  obtain ⟨huv, htrue⟩ := hadj
  let e : EdgeIdx n := ⟨s(u, v), not_isDiag_mk_iff.mpr huv⟩
  have hprob0 : (multipartiteEdgeProb n k p e : ℝ) = 0 := by
    simp [multipartiteEdgeProb, e, hmod]
  have hwt0 : singleEdgeWeight (multipartiteEdgeProb n k p e) (ω e) = 0 := by
    have : ω e = true := htrue
    rw [this, singleEdgeWeight_true, hprob0]
  have heq0 : edgeWeight (multipartiteEdgeProb n k p) ω = 0 := by
    rw [edgeWeight_eq]
    exact Finset.prod_eq_zero (Finset.mem_univ e) hwt0
  linarith

/-- Under `multipartiteERMeasure`, the complement of `IsKPartiteGraph n k` has probability `0`. -/
private lemma multipartiteER_prob_not_isKPartiteGraph (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (multipartiteERMeasure n k p).real
      {G : SimpleGraph (Fin n) | ¬ IsKPartiteGraph n k G} = 0 := by
  classical
  rw [multipartiteERMeasure, indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply]
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
    Set.mem_ofPred_eq] at hω
  by_contra hne
  have hpos : 0 < edgeWeight (multipartiteEdgeProb n k p) ω :=
    lt_of_le_of_ne (edgeWeight_nonneg _ ω) (Ne.symm hne)
  exact hω (isKPartiteGraph_of_edgeWeight_pos hpos)

/-- Under `multipartiteERMeasure`, intersecting any event with `IsKPartiteGraph n k` preserves its
probability. -/
private lemma multipartiteER_measureReal_inter_isKPartiteGraph (n k : ℕ)
    (p : Set.Icc (0 : ℝ) 1) (A : Set (SimpleGraph (Fin n))) :
    (multipartiteERMeasure n k p).real A =
      (multipartiteERMeasure n k p).real (A ∩ {G | IsKPartiteGraph n k G}) := by
  have h0 := multipartiteER_prob_not_isKPartiteGraph n k p
  have hle1 : (multipartiteERMeasure n k p).real (A ∩ {G | IsKPartiteGraph n k G}) ≤
      (multipartiteERMeasure n k p).real A :=
    measureReal_mono Set.inter_subset_left
  have hsub : A ⊆ (A ∩ {G | IsKPartiteGraph n k G}) ∪ {G | ¬ IsKPartiteGraph n k G} := by
    intro G hG
    by_cases hkp : IsKPartiteGraph n k G
    · exact Or.inl ⟨hG, hkp⟩
    · exact Or.inr hkp
  have hle2 := (measureReal_mono (μ := multipartiteERMeasure n k p) hsub).trans
    (measureReal_union_le _ _)
  linarith

/-- Under `multipartiteERMeasure`, the event `IsKPartiteGraph n k` has probability `1`. -/
theorem multipartiteER_prob_isKPartiteGraph (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (multipartiteERMeasure n k p).real {G : SimpleGraph (Fin n) | IsKPartiteGraph n k G} = 1 := by
  have h0 := multipartiteER_prob_not_isKPartiteGraph n k p
  have hdisj : Disjoint {G : SimpleGraph (Fin n) | IsKPartiteGraph n k G}
      {G : SimpleGraph (Fin n) | ¬ IsKPartiteGraph n k G} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
  have hunion : {G : SimpleGraph (Fin n) | IsKPartiteGraph n k G} ∪
      {G : SimpleGraph (Fin n) | ¬ IsKPartiteGraph n k G} = Set.univ := by
    ext G; simp [em]
  have hsum := measureReal_union (μ := multipartiteERMeasure n k p) hdisj
    (measurableSet_simpleGraph_fin _)
  rw [hunion, probReal_univ] at hsum
  linarith

/-! ### Lemma 10: Conditional Degree Distribution in `G_{n,k,p}` -/

/-- For a transversal `(k + 1)`-subset `σ` in `G_{n,k,p}`, the probability that `σ` forms a clique
is `p^{\binom{k+1}{2}}`. -/
theorem multipartiteER_prob_isClique {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    {σ : Finset (Fin n)} (hσ : IsTransversal n k σ) :
    (multipartiteERMeasure n k p).real {G : SimpleGraph (Fin n) | G.IsClique (σ : Set (Fin n))} =
      (p : ℝ) ^ ((k + 1).choose 2) := by
  rw [multipartiteERMeasure, indepEdgeGraphMeasure_isClique]
  have hall : ∀ e ∈ cliqueEdges σ, (multipartiteEdgeProb n k p e : ℝ) = (p : ℝ) := by
    intro ⟨e, hnd⟩ he
    have hmem := mem_cliqueEdges_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := not_isDiag_mk_iff.mp hnd
      have hu : u ∈ σ := hmem u (Sym2.mem_mk_left u v)
      have hv : v ∈ σ := hmem v (Sym2.mem_mk_right u v)
      have hmod : u.val % (k + 1) ≠ v.val % (k + 1) := hσ.2 u hu v hv huv
      simp [multipartiteEdgeProb, hmod]
  rw [Finset.prod_congr rfl hall, Finset.prod_const, card_cliqueEdges, hσ.1]

/-- For a transversal `(k + 1)`-subset `σ` in `G_{n,k,p}`, the count of vertices `t ∉ σ` adjacent
to all `k` vertices of `σ` in other parts is distributed as `\mathrm{Binom}(n - k - 1, p^k)`. -/
private lemma multipartiteER_extCount_prob {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    [∀ G : SimpleGraph (Fin n), DecidableRel G.Adj]
    {σ : Finset (Fin n)} (hσ : IsTransversal n k σ) (i : ℕ) :
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) |
          (σᶜ.filter fun t : Fin n ↦
            ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i} =
      ((n - k - 1).choose i : ℝ) * ((p : ℝ) ^ k) ^ i * (1 - (p : ℝ) ^ k) ^ (n - k - 1 - i) := by
  classical
  -- For each `t ∈ σᶜ`, let `E t` be the `k` edges from `t` to `σ` in distinct parts.
  let extEdges (t : Fin n) : Finset (EdgeIdx n) :=
    Finset.univ.filter fun e : EdgeIdx n ↦
      ∃ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) ∧ e.1 = s(t, w)
  have hcard_ext : ∀ t ∈ σᶜ, (extEdges t).card = k := by
    intro t ht
    rw [Finset.mem_compl] at ht
    obtain ⟨⟨u, hu⟩, hut⟩ := (isTransversal_bijective hσ).2
      ⟨t.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have hcard_erase : (σ.erase u).card = k := by
      rw [Finset.card_erase_of_mem hu, hσ.1]; omega
    rw [← hcard_erase]
    refine (Finset.card_bij
      (fun w hw ↦ (⟨s(t, w), not_isDiag_mk_iff.mpr
        (fun h ↦ ht (h ▸ (Finset.mem_erase.mp hw).2))⟩ : EdgeIdx n))
      ?_ ?_ ?_).symm
    · intro w hw
      have hw' := Finset.mem_erase.mp hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, w, hw'.2, ?_, rfl⟩
      have hut' : u.val % (k + 1) = t.val % (k + 1) := congrArg Fin.val hut
      rw [← hut']
      exact hσ.2 w hw'.2 u hu hw'.1
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hs : s(t, w₁) = s(t, w₂) := congrArg Subtype.val hEq
      have hmem : w₁ ∈ s(t, w₂) := by rw [← hs]; exact Sym2.mem_mk_right t w₁
      rcases Sym2.mem_iff.mp hmem with rfl | hEq'
      · exact absurd (Finset.mem_erase.mp hw₁).2 ht
      · exact hEq'
    · intro ⟨e, hnd⟩ he
      obtain ⟨w, hwσ, hmod, hEq⟩ := (Finset.mem_filter.mp he).2
      have hwu : w ≠ u := fun h ↦ hmod (h ▸ congrArg Fin.val hut)
      refine ⟨w, Finset.mem_erase.mpr ⟨hwu, hwσ⟩, Subtype.ext hEq.symm⟩
  let σc : Finset (Fin n) := σᶜ
  have hdisj : Pairwise fun t₁ t₂ : σc ↦ Disjoint (extEdges t₁.1) (extEdges t₂.1) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro ⟨e, hnd⟩ he₁ he₂
    obtain ⟨w₁, hw₁, _, hEq₁⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨w₂, hw₂, _, hEq₂⟩ := (Finset.mem_filter.mp he₂).2
    have hs : s(t₁.1, w₁) = s(t₂.1, w₂) := hEq₁.symm.trans hEq₂
    have ht1_mem : t₁.1 ∈ s(t₂.1, w₂) := by rw [← hs]; exact Sym2.mem_mk_left t₁.1 w₁
    rcases Sym2.mem_iff.mp ht1_mem with hEq | hEq
    · exact hne (Subtype.ext hEq)
    · exact (Finset.mem_compl.mp t₁.2) (hEq ▸ hw₂)
  -- For each `t : σc`, define indicator `A_t(G) : Bool`.
  let ind (t : σc) (G : SimpleGraph (Fin n)) : Bool :=
    @decide (∀ w ∈ σ, w.val % (k + 1) ≠ t.1.val % (k + 1) → G.Adj t.1 w)
      (Classical.propDecidable _)
  have hind_dep : ∀ t : σc,
      ∃ f : ({e : EdgeIdx n // e ∈ extEdges t.1} → Bool) → Bool,
        ∀ ω : EdgeIdx n → Bool, ind t (edgeBoolToGraph ω) = f (fun e ↦ ω e.1) := by
    intro t
    refine ⟨fun ω₁ ↦ @decide (∀ e : {e : EdgeIdx n // e ∈ extEdges t.1}, ω₁ e = true)
        (Classical.propDecidable _), fun ω ↦ ?_⟩
    simp only [ind]
    congr 1
    refine propext ⟨fun h ⟨⟨e, hnd⟩, he⟩ ↦ ?_, fun h w hw hmod ↦ ?_⟩
    · obtain ⟨w, hw, hmod, rfl⟩ := (Finset.mem_filter.mp he).2
      exact ((edgeBoolToGraph_adj_iff ω t.1 w).mp (h w hw hmod)).2
    · have htw : t.1 ≠ w := fun heq ↦ (Finset.mem_compl.mp t.2) (heq ▸ hw)
      have he : (⟨s(t.1, w), not_isDiag_mk_iff.mpr htw⟩ : EdgeIdx n) ∈
          extEdges t.1 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, w, hw, hmod, rfl⟩
      exact (edgeBoolToGraph_adj_iff ω t.1 w).mpr ⟨htw, h ⟨_, he⟩⟩
  have hindep : iIndepFun ind (multipartiteERMeasure n k p) :=
    iIndepFun_indepEdgeGraphMeasure_of_disjoint (multipartiteEdgeProb n k p)
      (fun t : σc ↦ extEdges t.1) hdisj ind hind_dep
  -- Compute `Pr[ind t = true] = p ^ k` for each `t : σc`.
  have hprob_true : ∀ t : σc,
      (multipartiteERMeasure n k p).real {G | ind t G = true} = (p : ℝ) ^ k := by
    intro t
    obtain ⟨f, hf⟩ := hind_dep t
    rw [multipartiteERMeasure, indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply,
      Finset.sum_filter]
    let g₁ : ({e : EdgeIdx n // e ∈ extEdges t.1} → Bool) → ℝ :=
      fun ω₁ ↦ if ∀ e, ω₁ e = true then 1 else 0
    have hrew :
        ∑ ω : EdgeIdx n → Bool,
            (if ω ∈ edgeBoolToGraph ⁻¹' {G | ind t G = true} then
              edgeWeight (multipartiteEdgeProb n k p) ω else 0) =
          ∑ ω : EdgeIdx n → Bool,
            edgeWeight (multipartiteEdgeProb n k p) ω * g₁ (fun e ↦ ω e.1) * (1 : ℝ) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hiff : ind t (edgeBoolToGraph ω) = true ↔
          ∀ e : {e : EdgeIdx n // e ∈ extEdges t.1}, ω e.1 = true := by
        simp only [ind, decide_eq_true_eq]
        constructor
        · intro h ⟨⟨e, hnd⟩, he⟩
          obtain ⟨w, hw, hmod, rfl⟩ := (Finset.mem_filter.mp he).2
          exact ((edgeBoolToGraph_adj_iff ω t.1 w).mp (h w hw hmod)).2
        · intro h w hw hmod
          have htw : t.1 ≠ w := fun heq ↦ (Finset.mem_compl.mp t.2) (heq ▸ hw)
          have he : (⟨s(t.1, w), not_isDiag_mk_iff.mpr htw⟩ : EdgeIdx n) ∈
              extEdges t.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hmod, rfl⟩
          exact (edgeBoolToGraph_adj_iff ω t.1 w).mpr ⟨htw, h ⟨_, he⟩⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hiff, g₁, mul_one]
      split_ifs <;> ring
    rw [hrew, sum_edgeWeight_mul_split (multipartiteEdgeProb n k p) (extEdges t.1) g₁ (fun _ ↦ 1)]
    have h1 : (∑ ω₂ : {e : EdgeIdx n // e ∉ extEdges t.1} → Bool,
        (∏ e : {e : EdgeIdx n // e ∉ extEdges t.1},
          singleEdgeWeight (multipartiteEdgeProb n k p e.1) (ω₂ e)) * 1) = 1 := by
      simp_rw [mul_one]
      exact sum_prod_singleEdgeWeight_compl_eq_one (multipartiteEdgeProb n k p) (extEdges t.1)
    rw [h1, mul_one, Finset.sum_eq_single (fun _ ↦ true)]
    · dsimp only [g₁]
      simp only [implies_true, ↓reduceIte, mul_one, singleEdgeWeight_true]
      have hall : ∀ e : {e : EdgeIdx n // e ∈ extEdges t.1},
          (multipartiteEdgeProb n k p e.1 : ℝ) = (p : ℝ) := by
        rintro ⟨⟨e, hnd⟩, he⟩
        obtain ⟨w, _, hmod, rfl⟩ := (Finset.mem_filter.mp he).2
        simp [multipartiteEdgeProb, hmod.symm]
      rw [Finset.prod_congr rfl fun e _ ↦ hall e, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hcard_ext t.1 t.2]
    · intro ω₁ _ hne
      have hnot : ¬ ∀ e, ω₁ e = true := fun h ↦ hne (funext h)
      dsimp only [g₁]
      simp only [hnot, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprob_false : ∀ t : σc,
      (multipartiteERMeasure n k p).real {G | ind t G = false} = 1 - (p : ℝ) ^ k := by
    intro t
    have hdisj_tf : Disjoint {G : SimpleGraph (Fin n) | ind t G = true}
        {G : SimpleGraph (Fin n) | ind t G = false} :=
      Set.disjoint_left.mpr fun G h1 h2 ↦ by
        rw [Set.mem_ofPred_eq] at h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
    have hunion : {G : SimpleGraph (Fin n) | ind t G = true} ∪
        {G : SimpleGraph (Fin n) | ind t G = false} = Set.univ := by
      ext G; cases ind t G <;> simp
    have hsum := measureReal_union (μ := multipartiteERMeasure n k p) hdisj_tf
      (measurableSet_simpleGraph_fin _)
    rw [hunion, probReal_univ, hprob_true t] at hsum
    linarith
  -- Decompose `{count = i}` as a disjoint union over `i`-subsets `τ ⊆ σc`.
  have hcard_compl : σc.card = n - k - 1 := by
    dsimp only [σc]
    have h := Finset.card_compl_add_card σ
    rw [Fintype.card_fin, hσ.1] at h
    omega
  have hdecomp :
      {G : SimpleGraph (Fin n) |
          (σᶜ.filter fun t : Fin n ↦
            ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i} =
        ⋃ τ ∈ (Finset.univ : Finset σc).powersetCard i,
          ⋂ t : σc, {G | ind t G = decide (t ∈ τ)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Set.mem_iInter]
    constructor
    · intro hcard
      let τ : Finset σc := Finset.univ.filter fun t : σc ↦ ind t G = true
      refine ⟨τ, ⟨Finset.subset_univ _, ?_⟩, fun t ↦ ?_⟩
      · rw [← hcard]
        refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
        · intro t ht
          simp only [τ, Finset.mem_filter, Finset.mem_univ, true_and, ind, decide_eq_true_eq] at ht
          exact Finset.mem_filter.mpr ⟨t.2, ht⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          exact ⟨⟨t, ht'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [ind] using ht'.2⟩, rfl⟩
      · by_cases ht : t ∈ τ
        · simp only [ht, decide_true]
          exact (Finset.mem_filter.mp ht).2
        · simp only [ht, decide_false]
          have hnt : ind t G ≠ true := fun h ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact Bool.eq_false_iff.mpr hnt
    · rintro ⟨τ, ⟨_, hτcard⟩, hmatch⟩
      rw [← hτcard]
      refine (Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_).symm
      · intro t ht
        have hm := hmatch t
        simp only [ht, decide_true, ind, decide_eq_true_eq] at hm
        exact Finset.mem_filter.mpr ⟨t.2, hm⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        refine ⟨⟨t, ht'.1⟩, ?_, rfl⟩
        have hm := hmatch ⟨t, ht'.1⟩
        have htrue : ind ⟨t, ht'.1⟩ G = true := by simpa [ind] using ht'.2
        rw [htrue] at hm
        exact of_decide_eq_true hm.symm
  rw [hdecomp, measureReal_biUnion_finset]
  · have hterm : ∀ τ ∈ (Finset.univ : Finset σc).powersetCard i,
        (multipartiteERMeasure n k p).real (⋂ t : σc, {G | ind t G = decide (t ∈ τ)}) =
          ((p : ℝ) ^ k) ^ i * (1 - (p : ℝ) ^ k) ^ (n - k - 1 - i) := by
      intro τ hτ
      have hτcard : τ.card = i := (Finset.mem_powersetCard.mp hτ).2
      have hprod_enn :
          (multipartiteERMeasure n k p) (⋂ t ∈ (Finset.univ : Finset σc),
              ind t ⁻¹' {decide (t ∈ τ)}) =
            ∏ t ∈ (Finset.univ : Finset σc),
              (multipartiteERMeasure n k p) (ind t ⁻¹' {decide (t ∈ τ)}) := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep
        exact hindep Finset.univ fun _ _ ↦ MeasurableSet.of_discrete
      have hset_eq : (⋂ t : σc, {G | ind t G = decide (t ∈ τ)}) =
          ⋂ t ∈ (Finset.univ : Finset σc), ind t ⁻¹' {decide (t ∈ τ)} := by
        ext G; simp
      rw [hset_eq, measureReal_def, hprod_enn, ENNReal.toReal_prod]
      have hfac : ∀ t : σc,
          ((multipartiteERMeasure n k p) (ind t ⁻¹' {decide (t ∈ τ)})).toReal =
            if t ∈ τ then (p : ℝ) ^ k else 1 - (p : ℝ) ^ k := by
        intro t
        rw [← measureReal_def]
        by_cases ht : t ∈ τ
        · simp only [ht, decide_true, ↓reduceIte]
          exact hprob_true t
        · simp only [ht, decide_false, ↓reduceIte]
          exact hprob_false t
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hf1 : (Finset.univ.filter (· ∈ τ)).card = i := by
        have : Finset.univ.filter (· ∈ τ) = τ := by ext x; simp
        rw [this, hτcard]
      have hf2 : (Finset.univ.filter (· ∉ τ)).card = n - k - 1 - i := by
        have h1 : (Finset.univ.filter (· ∈ τ)).card + (Finset.univ.filter (· ∉ τ)).card =
            (Finset.univ : Finset σc).card := by
          rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
            show Finset.univ.filter (· ∈ τ) ∪ Finset.univ.filter (· ∉ τ) = Finset.univ by
              ext x; simp [em]]
        rw [hf1, Finset.card_univ, Fintype.card_coe, hcard_compl] at h1
        omega
      rw [hf1, hf2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_coe, hcard_compl, nsmul_eq_mul]
    ring
  · intro τ₁ _ τ₂ _ hne
    exact Set.disjoint_left.mpr fun G h1 h2 ↦ by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1 h2
      apply hne
      ext t
      have hEq : decide (t ∈ τ₁) = decide (t ∈ τ₂) := (h1 t).symm.trans (h2 t)
      simpa using hEq
  · intro _ _; exact measurableSet_simpleGraph_fin _

/-- Lemma 10 (`main.tex:501-519`): in `G_{n,k,p}` with `0 < (p : ℝ)`, for any transversal
`(k + 1)`-subset `σ ⊆ Fin n` and any `i : ℕ`, the conditional probability that `σ` has degree `i`
in the `k`-simplex graph given that `σ` is a clique equals `\Pr[\mathrm{Binom}(n - k - 1, p^k) =
  i]`. -/
theorem multipartiteER_cond_simplexDeg_eq_binomial {n k : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (hp : 0 < (p : ℝ)) {σ : Finset (Fin n)} (hσ : IsTransversal n k σ) (i : ℕ) :
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) | ∃ hcl : G.IsClique (σ : Set (Fin n)),
          simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k
            ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
              ⟨Finset.card_pos.mp (by rw [hσ.card_eq]; omega), hcl⟩, hσ.card_eq⟩ = i} /
      (multipartiteERMeasure n k p).real {G : SimpleGraph (Fin n) | G.IsClique (σ : Set (Fin n))} =
      (ProbabilityTheory.binomial (n - k - 1)
        ⟨(p : ℝ) ^ k, pow_nonneg p.2.1 k, pow_le_one₀ p.2.1 p.2.2⟩).real {i} := by
  classical
  let B : Set (SimpleGraph (Fin n)) :=
    {G | (σᶜ.filter fun t : Fin n ↦
      ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i}
  have hB_compl : ∃ P : ({e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool) → Prop,
      ∀ ω : EdgeIdx n → Bool, edgeBoolToGraph ω ∈ B ↔ P (fun e ↦ ω e.1) := by
    refine ⟨fun ω₂ ↦ (σᶜ.filter fun t : Fin n ↦
      ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) →
        ∃ (htw : t ≠ w) (hnot : (⟨s(t, w), not_isDiag_mk_iff.mpr htw⟩ : EdgeIdx n) ∉
          cliqueEdges σ), ω₂ ⟨_, hnot⟩ = true).card = i, fun ω ↦ ?_⟩
    simp only [B, Set.mem_ofPred_eq]
    suffices hEq :
        (σᶜ.filter fun t : Fin n ↦
          ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → (edgeBoolToGraph ω).Adj t w) =
        (σᶜ.filter fun t : Fin n ↦
          ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) →
            ∃ (htw : t ≠ w) (hnot : (⟨s(t, w), not_isDiag_mk_iff.mpr htw⟩ : EdgeIdx n) ∉
              cliqueEdges σ), ω ⟨s(t, w), not_isDiag_mk_iff.mpr htw⟩ = true) by
      rw [hEq]
    ext t
    simp only [Finset.mem_filter, Finset.mem_compl]
    refine and_congr_right fun ht_not ↦ ?_
    refine forall_congr' fun w ↦ forall_congr' fun hw ↦ forall_congr' fun _ ↦ ?_
    have htw : t ≠ w := fun h ↦ ht_not (h ▸ hw)
    have hnot : (⟨s(t, w), not_isDiag_mk_iff.mpr htw⟩ : EdgeIdx n) ∉
        cliqueEdges σ := by
      intro hmem
      have := mem_cliqueEdges_iff.mp hmem t (Sym2.mem_mk_left t w)
      exact ht_not this
    simp [edgeBoolToGraph_adj_iff, htw, hnot]
  have hjoint : (multipartiteERMeasure n k p).real
      {G : SimpleGraph (Fin n) | ∃ hcl : G.IsClique (σ : Set (Fin n)),
        simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k
          ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
            ⟨Finset.card_pos.mp (by rw [hσ.card_eq]; omega), hcl⟩, hσ.card_eq⟩ = i} =
      (multipartiteERMeasure n k p).real ({G | G.IsClique (σ : Set (Fin n))} ∩ B) := by
    rw [multipartiteERMeasure, indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply,
      indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hwt0 : edgeWeight (multipartiteEdgeProb n k p) ω = 0
    · simp [hwt0]
    · have hpos : 0 < edgeWeight (multipartiteEdgeProb n k p) ω :=
        lt_of_le_of_ne (edgeWeight_nonneg _ ω) (Ne.symm hwt0)
      have hkp : IsKPartiteGraph n k (edgeBoolToGraph ω) :=
        isKPartiteGraph_of_edgeWeight_pos hpos
      have hiff : edgeBoolToGraph ω ∈
          {G : SimpleGraph (Fin n) | ∃ hcl : G.IsClique (σ : Set (Fin n)),
            simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k
              ⟨σ, (mem_cliqueComplex_toPre_iff G σ).mpr
                ⟨Finset.card_pos.mp (by rw [hσ.card_eq]; omega), hcl⟩, hσ.card_eq⟩ = i} ↔
          edgeBoolToGraph ω ∈ ({G | G.IsClique (σ : Set (Fin n))} ∩ B) := by
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B]
        constructor
        · rintro ⟨hcl, hdeg⟩
          refine ⟨hcl, ?_⟩
          rwa [simplexDeg_eq_card_ext_of_isKPartite hkp hσ hcl] at hdeg
        · rintro ⟨hcl, hcnt⟩
          refine ⟨hcl, ?_⟩
          rwa [simplexDeg_eq_card_ext_of_isKPartite hkp hσ hcl]
      simp only [Set.mem_preimage, hiff]
  rw [hjoint, multipartiteERMeasure, indepEdgeGraphMeasure_isClique_and_compl _ σ B hB_compl,
    indepEdgeGraphMeasure_isClique]
  have hcl_pos : 0 < ∏ e ∈ cliqueEdges σ, (multipartiteEdgeProb n k p e : ℝ) := by
    rw [← indepEdgeGraphMeasure_isClique, ← multipartiteERMeasure,
      multipartiteER_prob_isClique p hσ]
    exact pow_pos hp _
  rw [mul_div_cancel_left₀ _ hcl_pos.ne', ← multipartiteERMeasure,
    multipartiteER_extCount_prob p hσ i, ProbabilityTheory.binomial_real_singleton]

/-! ### Lemma 11: Degree Concentration and Nonemptiness of `S_k` in `G_{n,k,p}` -/

/-- Number of transversal `(k + 1)`-subsets of `Fin n` when `(k + 1) ∣ n` is
`(n / (k + 1))^{k + 1}`. -/
private lemma card_transversal_eq {n k : ℕ} [DecidablePred (IsTransversal n k)]
    (hdvd : k + 1 ∣ n) :
    (Finset.univ.filter fun σ : Finset (Fin n) ↦ IsTransversal n k σ).card =
      (n / (k + 1)) ^ (k + 1) := by
  classical
  let m := n / (k + 1)
  have hm : m * (k + 1) = n := Nat.div_mul_cancel hdvd
  have hcard_fn : Fintype.card (Fin (k + 1) → Fin m) = m ^ (k + 1) := by
    simp [Fintype.card_pi]
  rw [← hcard_fn, ← Finset.card_univ]
  refine Finset.card_bij
    (fun σ hσ (r : Fin (k + 1)) ↦
      let u := ((isTransversal_bijective (Finset.mem_filter.mp hσ).2).2 r).choose
      (⟨u.1.val / (k + 1), by
        have hlt : u.1.val < m * (k + 1) := hm.symm ▸ u.1.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin m))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have ht₁ := (Finset.mem_filter.mp hσ₁).2
    have ht₂ := (Finset.mem_filter.mp hσ₂).2
    ext v
    constructor
    · intro hv
      let r : Fin (k + 1) := ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      have hfun := congrFun hEq r
      have hdiv_eq : (((isTransversal_bijective ht₁).2 r).choose).1.val / (k + 1) =
          (((isTransversal_bijective ht₂).2 r).choose).1.val / (k + 1) := congrArg Fin.val hfun
      have hmod1 : (((isTransversal_bijective ht₁).2 r).choose).1.val % (k + 1) = r.val :=
        congrArg Fin.val ((isTransversal_bijective ht₁).2 r).choose_spec
      have hmod2 : (((isTransversal_bijective ht₂).2 r).choose).1.val % (k + 1) = r.val :=
        congrArg Fin.val ((isTransversal_bijective ht₂).2 r).choose_spec
      have hchoose1_eq : (((isTransversal_bijective ht₁).2 r).choose).1 = v := by
        have hinj := (isTransversal_bijective ht₁).1
        have hsub := hinj (a₁ := ((isTransversal_bijective ht₁).2 r).choose) (a₂ := ⟨v, hv⟩)
          (Fin.ext (by dsimp only; exact hmod1))
        exact congrArg Subtype.val hsub
      have hveq : (((isTransversal_bijective ht₂).2 r).choose).1 = v := by
        apply Fin.ext
        rw [← hchoose1_eq]
        have h1 := (Nat.div_add_mod (((isTransversal_bijective ht₁).2 r).choose).1.val (k + 1)).symm
        have h2 := (Nat.div_add_mod (((isTransversal_bijective ht₂).2 r).choose).1.val (k + 1)).symm
        rw [hdiv_eq, hmod1] at h1
        rw [hmod2] at h2
        omega
      exact hveq ▸ (((isTransversal_bijective ht₂).2 r).choose).2
    · intro hv
      let r : Fin (k + 1) := ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      have hfun := congrFun hEq r
      have hdiv_eq : (((isTransversal_bijective ht₁).2 r).choose).1.val / (k + 1) =
          (((isTransversal_bijective ht₂).2 r).choose).1.val / (k + 1) := congrArg Fin.val hfun
      have hmod1 : (((isTransversal_bijective ht₁).2 r).choose).1.val % (k + 1) = r.val :=
        congrArg Fin.val ((isTransversal_bijective ht₁).2 r).choose_spec
      have hmod2 : (((isTransversal_bijective ht₂).2 r).choose).1.val % (k + 1) = r.val :=
        congrArg Fin.val ((isTransversal_bijective ht₂).2 r).choose_spec
      have hchoose2_eq : (((isTransversal_bijective ht₂).2 r).choose).1 = v := by
        have hinj := (isTransversal_bijective ht₂).1
        have hsub := hinj (a₁ := ((isTransversal_bijective ht₂).2 r).choose) (a₂ := ⟨v, hv⟩)
          (Fin.ext (by dsimp only; exact hmod2))
        exact congrArg Subtype.val hsub
      have hveq : (((isTransversal_bijective ht₁).2 r).choose).1 = v := by
        apply Fin.ext
        rw [← hchoose2_eq]
        have h1 := (Nat.div_add_mod (((isTransversal_bijective ht₁).2 r).choose).1.val (k + 1)).symm
        have h2 := (Nat.div_add_mod (((isTransversal_bijective ht₂).2 r).choose).1.val (k + 1)).symm
        rw [hdiv_eq, hmod1] at h1
        rw [hmod2] at h2
        omega
      exact hveq ▸ (((isTransversal_bijective ht₁).2 r).choose).2
  · intro g _
    let f : Fin (k + 1) → Fin n := fun r ↦
      ⟨(g r).val * (k + 1) + r.val, by
        have h1 : ((g r).val + 1) * (k + 1) ≤ m * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) (g r).isLt
        linarith [r.isLt]⟩
    have hfinj : Function.Injective f := by
      intro r₁ r₂ hEq
      have hval : (g r₁).val * (k + 1) + r₁.val = (g r₂).val * (k + 1) + r₂.val :=
        congrArg Fin.val hEq
      have hmod := congrArg (· % (k + 1)) hval
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.isLt,
        Nat.mod_eq_of_lt r₂.isLt] at hmod
      exact Fin.ext hmod
    let σ : Finset (Fin n) := Finset.univ.image f
    have hσ_tr : IsTransversal n k σ := by
      rw [isTransversal_iff]
      refine ⟨by rw [Finset.card_image_of_injective _ hfinj]; simp, fun u hu v hv huv ↦ ?_⟩
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hv
      have hr : r₁ ≠ r₂ := fun h ↦ huv (congrArg f h)
      simp only [f, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt]
      exact fun h ↦ hr (Fin.ext h)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_tr⟩, ?_⟩
    funext r
    apply Fin.ext
    dsimp only
    have hmod : (((isTransversal_bijective hσ_tr).2 r).choose).1.val % (k + 1) = r.val :=
      congrArg Fin.val ((isTransversal_bijective hσ_tr).2 r).choose_spec
    have hfr_mem : f r ∈ σ := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    have hfr_mod : (f r).val % (k + 1) = r.val := by
      simp [f, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hEq : (((isTransversal_bijective hσ_tr).2 r).choose).1 = f r := by
      have hinj := (isTransversal_bijective hσ_tr).1
      have hsub := hinj (a₁ := ((isTransversal_bijective hσ_tr).2 r).choose) (a₂ := ⟨f r, hfr_mem⟩)
        (Fin.ext (by simp [hmod, hfr_mod]))
      exact congrArg Subtype.val hsub
    rw [hEq]
    dsimp only [f]
    rw [Nat.mul_comm (g r).val (k + 1), Nat.mul_add_div (Nat.succ_pos k),
      Nat.div_eq_of_lt r.isLt, add_zero]

/-- Finite-`n` first-moment + Chernoff bound for Lemma 11 (`main.tex:552`):
for `(k + 1) ∣ n`, `0 ≤ δ`, and `d = (n - k - 1) p^k`, the probability that `G_{n,k,p}` has any
`(k + 1)`-clique of degree at most `(1 - δ) d` in the `k`-simplex graph is at most
`(n / (k + 1))^{k + 1} \exp(-\delta^2 d / 2)`. -/
theorem multipartiteER_prob_exists_low_deg_le {n k : ℕ} (hdvd : k + 1 ∣ n)
    (p : Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let d : ℝ := ((n - k - 1 : ℕ) : ℝ) * (p : ℝ) ^ k
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤
              (1 - δ) * d} ≤
      ((n / (k + 1) : ℕ) : ℝ) ^ (k + 1) * Real.exp (-(δ ^ 2 * d / 2)) := by
  classical
  intro d
  let T : Finset (Finset (Fin n)) := Finset.univ.filter fun σ : Finset (Fin n) ↦ IsTransversal n k σ
  let bad (σ : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | G.IsClique (σ : Set (Fin n)) ∧
      ((σᶜ.filter fun t : Fin n ↦
        ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card : ℝ) ≤ (1 - δ) * d}
  -- First, bound the bad event inside `IsKPartiteGraph` by the union over transversal `σ ∈ T`.
  have hsub :
      ({G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d} ∩
          {G | IsKPartiteGraph n k G}) ⊆
        ⋃ σ ∈ T, bad σ := by
    intro G ⟨⟨σ, hdeg⟩, hkp⟩
    have hcl := ((mem_cliqueComplex_toPre_iff G σ.val).mp σ.mem_faces).2
    have htr : IsTransversal n k σ.val := by
      rw [isTransversal_iff]
      exact ⟨σ.card_eq, fun u hu v hv huv ↦ hkp u v (hcl hu hv huv)⟩
    refine Set.mem_iUnion₂.mpr ⟨σ.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, hcl, ?_⟩
    have hEq := simplexDeg_eq_card_ext_of_isKPartite hkp htr hcl
    dsimp only at hEq
    have hσeq : (⟨σ.val, (mem_cliqueComplex_toPre_iff G σ.val).mpr
        ⟨Finset.card_pos.mp (by rw [htr.1]; omega), hcl⟩, htr.1⟩ :
        KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) = σ := KSimplex.ext rfl
    rw [hσeq] at hEq
    rwa [← hEq]
  -- Measure of `A` equals measure of `A ∩ IsKPartiteGraph` since `IsKPartiteGraph` has prob 1.
  have hmeas_eq := multipartiteER_measureReal_inter_isKPartiteGraph n k p
    {G : SimpleGraph (Fin n) |
      ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
        (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d}
  -- Bound each `bad σ` by `exp(-δ^2 d / 2)`.
  have hbad_le : ∀ σ ∈ T, (multipartiteERMeasure n k p).real (bad σ) ≤
      Real.exp (-(δ ^ 2 * d / 2)) := by
    intro σ hσT
    have hσ : IsTransversal n k σ := (Finset.mem_filter.mp hσT).2
    let B : Set (SimpleGraph (Fin n)) :=
      {G | ((σᶜ.filter fun t : Fin n ↦
        ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card : ℝ) ≤ (1 - δ) * d}
    have hsub_B : bad σ ⊆ B := fun _ h ↦ h.2
    have hcard_compl : σᶜ.card = n - k - 1 := by
      have h := Finset.card_compl_add_card σ
      rw [Fintype.card_fin, hσ.1] at h
      omega
    have hB_decomp : B = ⋃ i ∈ (Finset.range (n - k - 1 + 1)).filter
        (fun (i : ℕ) ↦ (i : ℝ) ≤ (1 - δ) * d),
        {G : SimpleGraph (Fin n) |
          (σᶜ.filter fun t : Fin n ↦
            ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i} := by
      ext G
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hle
        refine ⟨(σᶜ.filter fun t : Fin n ↦
          ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card, ⟨?_, hle⟩, rfl⟩
        have hle_c := Finset.card_filter_le σᶜ (fun t : Fin n ↦
          ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w)
        rw [hcard_compl] at hle_c
        omega
      · rintro ⟨i, ⟨_, hle⟩, hEq⟩
        rwa [hEq]
    have hB_le : (multipartiteERMeasure n k p).real B ≤ Real.exp (-(δ ^ 2 * d / 2)) := by
      rw [hB_decomp, measureReal_biUnion_finset]
      · rw [Finset.sum_filter]
        have hterm : ∀ i ∈ Finset.range (n - k - 1 + 1),
            (if (i : ℝ) ≤ (1 - δ) * d then
              (multipartiteERMeasure n k p).real {G | (σᶜ.filter fun t : Fin n ↦
                ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i} else 0) =
            (if (i : ℝ) ≤ (1 - δ) * (((n - k - 1 : ℕ) : ℝ) * (p : ℝ) ^ k) then
              ((n - k - 1).choose i : ℝ) * ((p : ℝ) ^ k) ^ i *
                (1 - (p : ℝ) ^ k) ^ (n - k - 1 - i) else 0) := by
          intro i _
          rw [multipartiteER_extCount_prob p hσ i]
        rw [Finset.sum_congr rfl hterm]
        exact binomial_lower_tail_chernoff (n - k - 1) (pow_nonneg p.2.1 k)
          (pow_le_one₀ p.2.1 p.2.2) hδ0
      · intro i₁ _ i₂ _ hne
        exact Set.disjoint_left.mpr fun G h1 h2 ↦ hne (h1.symm.trans h2)
      · intro _ _; exact measurableSet_simpleGraph_fin _
    exact (measureReal_mono hsub_B).trans hB_le
  calc
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d}
      = (multipartiteERMeasure n k p).real
          ({G | ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d} ∩
            {G | IsKPartiteGraph n k G}) := hmeas_eq
    _ ≤ (multipartiteERMeasure n k p).real (⋃ σ ∈ T, bad σ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ σ ∈ T, (multipartiteERMeasure n k p).real (bad σ) := measureReal_finset_biUnion_le T bad
    _ ≤ ∑ _σ ∈ T, Real.exp (-(δ ^ 2 * d / 2)) := Finset.sum_le_sum hbad_le
    _ = ((n / (k + 1) : ℕ) : ℝ) ^ (k + 1) * Real.exp (-(δ ^ 2 * d / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_transversal_eq hdvd]
        push_cast; rfl

/-- General upper bound on the number of transversal `(k + 1)`-subsets of `Fin n` without any
divisibility hypothesis: there are at most `n^{k + 1}` transversal subsets. -/
private lemma card_transversal_le (n k : ℕ) [DecidablePred (IsTransversal n k)] :
    (Finset.univ.filter fun σ : Finset (Fin n) ↦ IsTransversal n k σ).card ≤ n ^ (k + 1) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : (Finset.univ.filter fun σ : Finset (Fin 0) ↦ IsTransversal 0 k σ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hcard := (Finset.mem_filter.mp hσ).2.card_eq
      have hle := σ.card_le_univ
      simp only [Fintype.card_fin] at hle
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  have hcard_fn : Fintype.card (Fin (k + 1) → Fin n) = n ^ (k + 1) := by
    simp [Fintype.card_pi]
  rw [← hcard_fn, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun σ (r : Fin (k + 1)) ↦
      if hσ : IsTransversal n k σ then ((isTransversal_bijective hσ).2 r).choose.1
      else ⟨0, Nat.pos_of_ne_zero hn0⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_
  intro σ₁ hσ₁ σ₂ hσ₂ hEq
  have ht₁ := (Finset.mem_filter.mp hσ₁).2
  have ht₂ := (Finset.mem_filter.mp hσ₂).2
  ext v
  constructor
  · intro hv
    let r : Fin (k + 1) := ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have hfun := congrFun hEq r
    simp only [ht₁, ht₂, ↓reduceDIte] at hfun
    have hmod1 : (((isTransversal_bijective ht₁).2 r).choose).1.val % (k + 1) = r.val :=
      congrArg Fin.val ((isTransversal_bijective ht₁).2 r).choose_spec
    have hchoose1_eq : (((isTransversal_bijective ht₁).2 r).choose).1 = v := by
      have hinj := (isTransversal_bijective ht₁).1
      have hsub := hinj (a₁ := ((isTransversal_bijective ht₁).2 r).choose) (a₂ := ⟨v, hv⟩)
        (Fin.ext (by dsimp only; exact hmod1))
      exact congrArg Subtype.val hsub
    rw [hchoose1_eq] at hfun
    exact hfun ▸ (((isTransversal_bijective ht₂).2 r).choose).2
  · intro hv
    let r : Fin (k + 1) := ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have hfun := congrFun hEq r
    simp only [ht₁, ht₂, ↓reduceDIte] at hfun
    have hmod2 : (((isTransversal_bijective ht₂).2 r).choose).1.val % (k + 1) = r.val :=
      congrArg Fin.val ((isTransversal_bijective ht₂).2 r).choose_spec
    have hchoose2_eq : (((isTransversal_bijective ht₂).2 r).choose).1 = v := by
      have hinj := (isTransversal_bijective ht₂).1
      have hsub := hinj (a₁ := ((isTransversal_bijective ht₂).2 r).choose) (a₂ := ⟨v, hv⟩)
        (Fin.ext (by dsimp only; exact hmod2))
      exact congrArg Subtype.val hsub
    rw [hchoose2_eq] at hfun
    exact hfun.symm ▸ (((isTransversal_bijective ht₁).2 r).choose).2

/-- Divisibility-free finite-`n` first-moment + Chernoff bound for Lemma 11 (`main.tex:523-555`):
for all `n, k : ℕ`, `0 ≤ δ`, and `d = (n - k - 1) p^k`, the probability that `G_{n,k,p}` has any
`(k + 1)`-clique of degree at most `(1 - δ) d` in the `k`-simplex graph is at most
`n^{k + 1} \exp(-\delta^2 d / 2)`. -/
theorem multipartiteER_prob_exists_low_deg_le_general {n k : ℕ}
    (p : Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let d : ℝ := ((n - k - 1 : ℕ) : ℝ) * (p : ℝ) ^ k
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤
              (1 - δ) * d} ≤
      (n : ℝ) ^ (k + 1) * Real.exp (-(δ ^ 2 * d / 2)) := by
  classical
  intro d
  let T : Finset (Finset (Fin n)) := Finset.univ.filter fun σ : Finset (Fin n) ↦ IsTransversal n k σ
  let bad (σ : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | G.IsClique (σ : Set (Fin n)) ∧
      ((σᶜ.filter fun t : Fin n ↦
        ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card : ℝ) ≤ (1 - δ) * d}
  have hsub :
      ({G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d} ∩
          {G | IsKPartiteGraph n k G}) ⊆
        ⋃ σ ∈ T, bad σ := by
    intro G ⟨⟨σ, hdeg⟩, hkp⟩
    have hcl := ((mem_cliqueComplex_toPre_iff G σ.val).mp σ.mem_faces).2
    have htr : IsTransversal n k σ.val := by
      rw [isTransversal_iff]
      exact ⟨σ.card_eq, fun u hu v hv huv ↦ hkp u v (hcl hu hv huv)⟩
    refine Set.mem_iUnion₂.mpr ⟨σ.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, hcl, ?_⟩
    have hEq := simplexDeg_eq_card_ext_of_isKPartite hkp htr hcl
    dsimp only at hEq
    have hσeq : (⟨σ.val, (mem_cliqueComplex_toPre_iff G σ.val).mpr
        ⟨Finset.card_pos.mp (by rw [htr.card_eq]; omega), hcl⟩, htr.card_eq⟩ :
        KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) = σ := KSimplex.ext rfl
    rw [hσeq] at hEq
    rwa [← hEq]
  have hmeas_eq := multipartiteER_measureReal_inter_isKPartiteGraph n k p
    {G : SimpleGraph (Fin n) |
      ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
        (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d}
  have hbad_le : ∀ σ ∈ T, (multipartiteERMeasure n k p).real (bad σ) ≤
      Real.exp (-(δ ^ 2 * d / 2)) := by
    intro σ hσT
    have hσ : IsTransversal n k σ := (Finset.mem_filter.mp hσT).2
    let B : Set (SimpleGraph (Fin n)) :=
      {G | ((σᶜ.filter fun t : Fin n ↦
        ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card : ℝ) ≤ (1 - δ) * d}
    have hsub_B : bad σ ⊆ B := fun _ h ↦ h.2
    have hcard_compl : σᶜ.card = n - k - 1 := by
      have h := Finset.card_compl_add_card σ
      rw [Fintype.card_fin, hσ.card_eq] at h
      omega
    have hB_decomp : B = ⋃ i ∈ (Finset.range (n - k - 1 + 1)).filter
        (fun (i : ℕ) ↦ (i : ℝ) ≤ (1 - δ) * d),
        {G : SimpleGraph (Fin n) |
          (σᶜ.filter fun t : Fin n ↦
            ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i} := by
      ext G
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hle
        refine ⟨(σᶜ.filter fun t : Fin n ↦
          ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card, ⟨?_, hle⟩, rfl⟩
        have hle_c := Finset.card_filter_le σᶜ (fun t : Fin n ↦
          ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w)
        rw [hcard_compl] at hle_c
        omega
      · rintro ⟨i, ⟨_, hle⟩, hEq⟩
        rwa [hEq]
    have hB_le : (multipartiteERMeasure n k p).real B ≤ Real.exp (-(δ ^ 2 * d / 2)) := by
      rw [hB_decomp, measureReal_biUnion_finset]
      · rw [Finset.sum_filter]
        have hterm : ∀ i ∈ Finset.range (n - k - 1 + 1),
            (if (i : ℝ) ≤ (1 - δ) * d then
              (multipartiteERMeasure n k p).real {G | (σᶜ.filter fun t : Fin n ↦
                ∀ w ∈ σ, w.val % (k + 1) ≠ t.val % (k + 1) → G.Adj t w).card = i} else 0) =
            (if (i : ℝ) ≤ (1 - δ) * (((n - k - 1 : ℕ) : ℝ) * (p : ℝ) ^ k) then
              ((n - k - 1).choose i : ℝ) * ((p : ℝ) ^ k) ^ i *
                (1 - (p : ℝ) ^ k) ^ (n - k - 1 - i) else 0) := by
          intro i _
          rw [multipartiteER_extCount_prob p hσ i]
        rw [Finset.sum_congr rfl hterm]
        exact binomial_lower_tail_chernoff (n - k - 1) (pow_nonneg p.2.1 k)
          (pow_le_one₀ p.2.1 p.2.2) hδ0
      · intro i₁ _ i₂ _ hne
        exact Set.disjoint_left.mpr fun G h1 h2 ↦ hne (h1.symm.trans h2)
      · intro _ _; exact measurableSet_simpleGraph_fin _
    exact (measureReal_mono hsub_B).trans hB_le
  have hT_le : (T.card : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
    exact_mod_cast card_transversal_le n k
  calc
    (multipartiteERMeasure n k p).real
        {G : SimpleGraph (Fin n) |
          ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d}
      = (multipartiteERMeasure n k p).real
          ({G | ∃ σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k,
            (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤ (1 - δ) * d} ∩
            {G | IsKPartiteGraph n k G}) := hmeas_eq
    _ ≤ (multipartiteERMeasure n k p).real (⋃ σ ∈ T, bad σ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ σ ∈ T, (multipartiteERMeasure n k p).real (bad σ) := measureReal_finset_biUnion_le T bad
    _ ≤ ∑ _σ ∈ T, Real.exp (-(δ ^ 2 * d / 2)) := Finset.sum_le_sum hbad_le
    _ = (T.card : ℝ) * Real.exp (-(δ ^ 2 * d / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (k + 1) * Real.exp (-(δ ^ 2 * d / 2)) :=
        mul_le_mul_of_nonneg_right hT_le (Real.exp_nonneg _)

end Papers.arxiv_2509_16171
