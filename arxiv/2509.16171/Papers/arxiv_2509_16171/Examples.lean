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

public import Papers.arxiv_2509_16171.VarianceBounds

/-!
# Examples 1 and 2: Complete Multipartite Graphs and Disjoint Clique Unions

Formalization of Examples 1 and 2 of `arXiv:2509.16171v1` (`main.tex:321-341`):

- `completeKPartiteGraph`, `completeKPartiteGraph_adj_iff`, `completeKPartite_upDegree_eq_zero`,
  `completeKPartite_simplexDeg_eq`, `completeKPartite_colOneNormH`,
  `completeKPartite_secondMoment_bounds`: Example 1.
- `disjointCliqueUnionGraph`, `disjointCliqueUnionGraph_adj_iff`,
  `disjointCliqueUnion_secondMoment_eq`: Example 2.
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset

/-! ### Example 1: Complete `(k + 1)`-Partite Graph (`main.tex:321-332`) -/

/-- Complete `(k + 1)`-partite graph with `m` vertices in each part on `Fin (m * (k + 1))`
(`main.tex:321-332`). -/
@[nolint defsWithUnderscore]
def completeKPartiteGraph (k m : ℕ) : SimpleGraph (Fin (m * (k + 1))) where
  Adj u v := u.val % (k + 1) ≠ v.val % (k + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Adjacency characterization for `completeKPartiteGraph`. -/
theorem completeKPartiteGraph_adj_iff (k m : ℕ) (u v : Fin (m * (k + 1))) :
    (completeKPartiteGraph k m).Adj u v ↔ u.val % (k + 1) ≠ v.val % (k + 1) :=
  Iff.rfl

/-- Every `k`-simplex of `completeKPartiteGraph k m` hits each of the `k + 1` parts exactly once. -/
private lemma completeKPartite_clique_bijective {k m : ℕ}
    (σ : KSimplex (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k) :
    Function.Bijective (fun x : σ.val ↦ (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
      Fin (k + 1))) := by
  have hinj : Function.Injective (fun x : σ.val ↦
      (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1))) := by
    intro x y hxy
    by_contra hne
    have hcl := ((mem_cliqueComplex_toPre_iff _ _).mp σ.mem_faces).2
    have hadj := hcl x.2 y.2 (fun h ↦ hne (Subtype.ext h))
    rw [completeKPartiteGraph_adj_iff] at hadj
    exact hadj (congrArg Fin.val hxy)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [σ.card_eq]⟩

/-- The clique complex of `completeKPartiteGraph k m` has dimension `k` whenever `0 < m`. -/
theorem completeKPartite_hasComplexDim {k m : ℕ} (hm : 0 < m) :
    HasComplexDim (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k := by
  let Γ := (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex
  rw [hasComplexDim_iff]
  refine ⟨?_, fun σ hσ ↦ ?_⟩
  · let f : Fin (k + 1) → Fin (m * (k + 1)) :=
      fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left (k + 1) hm)⟩
    have hfinj : Function.Injective f := fun i j h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
    have hcard : (Finset.univ.image f).card = k + 1 := by
      rw [Finset.card_image_of_injective Finset.univ hfinj]
      simp
    have hmem : Finset.univ.image f ∈ Γ := by
      rw [mem_cliqueComplex_toPre_iff]
      refine ⟨by simp, ?_⟩
      intro u hu v hv hne
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨iu, rfl⟩ := hu
      obtain ⟨iv, rfl⟩ := hv
      rw [completeKPartiteGraph_adj_iff]
      simp only [f, Nat.mod_eq_of_lt iu.isLt, Nat.mod_eq_of_lt iv.isLt]
      intro hval
      exact hne (congrArg f (Fin.ext hval))
    exact ⟨Finset.univ.image f, KSimplex.mem_finset.mpr ⟨hmem, hcard⟩⟩
  · have hcl := ((mem_cliqueComplex_toPre_iff _ _).mp hσ).2
    have hinj : Function.Injective (fun x : σ ↦
        (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1))) := by
      intro x y hxy
      by_contra hne_xy
      have hadj := hcl x.2 y.2 (fun h ↦ hne_xy (Subtype.ext h))
      rw [completeKPartiteGraph_adj_iff] at hadj
      exact hadj (congrArg Fin.val hxy)
    simpa using Fintype.card_le_of_injective _ hinj

/-- Every `k`-simplex of `completeKPartiteGraph k m` has up-degree `0` (`main.tex:323`). -/
theorem completeKPartite_upDegree_eq_zero (k m : ℕ)
    (σ : KSimplex (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k) :
    upDegree (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex σ.val =
      0 := by
  rw [upDegree_eq_zero_iff]
  intro v hv hmem
  have hcl := ((mem_cliqueComplex_toPre_iff _ _).mp hmem).2
  obtain ⟨⟨u, hu⟩, huv⟩ := (completeKPartite_clique_bijective σ).2
    ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hadj := hcl (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self v σ.val) hne
  rw [completeKPartiteGraph_adj_iff] at hadj
  exact hadj (congrArg Fin.val huv)

/-- Every `k`-simplex of `completeKPartiteGraph k m` has degree `(m - 1)(k + 1)` in `G(S_k)`
(`main.tex:323`). -/
theorem completeKPartite_simplexDeg_eq (k m : ℕ)
    (σ : KSimplex (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k) :
    simplexDeg (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k σ =
      (m - 1) * (k + 1) := by
  classical
  let G := completeKPartiteGraph k m
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  rw [simplexDeg_eq_card_filter]
  have hcompl : σ.valᶜ.card = (m - 1) * (k + 1) := by
    have h := Finset.card_compl_add_card σ.val
    rw [Fintype.card_fin, σ.card_eq] at h
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      subst hm0'
      have := σ.val.card_le_univ
      rw [σ.card_eq, Fintype.card_fin] at this
      omega
    have hmul : (m - 1) * (k + 1) + (k + 1) = m * (k + 1) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (k + 1) (by omega))]
    omega
  rw [← hcompl]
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
    have hc : (τ.val \ σ.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter τ.val σ.val
      rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
    have hne : (τ.val \ σ.val).Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
  · intro τ₁ hτ₁ τ₂ hτ₂ hmin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexGraph_adj_iff] at hτ₁ hτ₂
    have getEq : ∀ τ : KSimplex Γ k, (σ.val ∩ τ.val).card = k →
        ∃ (v u : Fin (m * (k + 1))), v ∉ σ.val ∧ u ∈ σ.val ∧
          u.val % (k + 1) = v.val % (k + 1) ∧ τ.val \ σ.val = {v} ∧
          τ.val = insert v (σ.val.erase u) := by
      intro τ hinter
      have hc1 : (τ.val \ σ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter τ.val σ.val
        rw [Finset.inter_comm, hinter, τ.card_eq] at this; omega
      have hc2 : (σ.val \ τ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter σ.val τ.val
        rw [hinter, σ.card_eq] at this; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
      have hvmem : v ∈ τ.val \ σ.val := by rw [hv]; simp
      have humem : u ∈ σ.val \ τ.val := by rw [hu]; simp
      have hτ_eq : τ.val = insert v (σ.val.erase u) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hxτ
          by_cases hxσ : x ∈ σ.val
          · right; exact ⟨fun hxu ↦ (Finset.mem_sdiff.mp humem).2 (hxu ▸ hxτ), hxσ⟩
          · left
            have : x ∈ τ.val \ σ.val := Finset.mem_sdiff.mpr ⟨hxτ, hxσ⟩
            rw [hv, Finset.mem_singleton] at this; exact this
        · intro hx
          rcases hx with hxv | ⟨hxu, hxσ⟩
          · rw [hxv]; exact (Finset.mem_sdiff.mp hvmem).1
          · by_contra hxτ
            have : x ∈ σ.val \ τ.val := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
            rw [hu, Finset.mem_singleton] at this; exact hxu this
      have hmod : u.val % (k + 1) = v.val % (k + 1) := by
        obtain ⟨⟨u', hu'⟩, hu'v⟩ := (completeKPartite_clique_bijective σ).2
          ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
        by_contra hne_mod
        have hu'u : u' ≠ u := fun h ↦ hne_mod (by rw [← h]; exact congrArg Fin.val hu'v)
        have hu'_τ : u' ∈ τ.val := by
          rw [hτ_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu'u, hu'⟩)
        have hv_τ : v ∈ τ.val := by rw [hτ_eq]; exact Finset.mem_insert_self _ _
        have hcl := ((mem_cliqueComplex_toPre_iff _ _).mp τ.mem_faces).2
        have hadj := hcl hu'_τ hv_τ (fun h ↦ (Finset.mem_sdiff.mp hvmem).2 (h ▸ hu'))
        rw [completeKPartiteGraph_adj_iff] at hadj
        exact hadj (congrArg Fin.val hu'v)
      exact ⟨v, u, (Finset.mem_sdiff.mp hvmem).2, (Finset.mem_sdiff.mp humem).1, hmod, hv, hτ_eq⟩
    obtain ⟨v₁, u₁, _, hu₁, hm₁, hv₁, heq₁⟩ := getEq τ₁ hτ₁.1
    obtain ⟨v₂, u₂, _, hu₂, hm₂, hv₂, heq₂⟩ := getEq τ₂ hτ₂.1
    have hv : v₁ = v₂ := by simpa [hv₁, hv₂] using hmin
    subst hv
    have hu_eq : u₁ = u₂ := by
      have hinj := (completeKPartite_clique_bijective σ).1
      have hsub := hinj (a₁ := ⟨u₁, hu₁⟩) (a₂ := ⟨u₂, hu₂⟩)
        (Fin.ext (by simp [hm₁, hm₂]))
      exact congrArg Subtype.val hsub
    exact KSimplex.ext (by rw [heq₁, heq₂, hu_eq])
  · intro v hv
    rw [Finset.mem_compl] at hv
    obtain ⟨⟨u, hu⟩, huv⟩ := (completeKPartite_clique_bijective σ).2
      ⟨v.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    let τval : Finset (Fin (m * (k + 1))) := insert v (σ.val.erase u)
    have hv_not : v ∉ σ.val.erase u := fun h ↦ hv (Finset.mem_erase.mp h).2
    have hcard : τval.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu, σ.card_eq]
      omega
    have hcl : G.IsClique (τval : Set (Fin (m * (k + 1)))) := by
      have hclσ := ((mem_cliqueComplex_toPre_iff _ _).mp σ.mem_faces).2
      rw [Finset.coe_insert]
      refine (hclσ.subset (Finset.coe_subset.mpr (Finset.erase_subset u σ.val))).insert ?_
      intro w hw _
      have hw' := Finset.mem_erase.mp hw
      have hadj_uw := hclσ hu hw'.2 hw'.1.symm
      rw [completeKPartiteGraph_adj_iff] at hadj_uw ⊢
      have hm : u.val % (k + 1) = v.val % (k + 1) := congrArg Fin.val huv
      rw [← hm]
      exact hadj_uw
    let τ : KSimplex Γ k :=
      ⟨τval, (mem_cliqueComplex_toPre_iff G τval).mpr ⟨Finset.insert_nonempty _ _, hcl⟩, hcard⟩
    have hinter : (σ.val ∩ τ.val).card = k := by
      have heq : σ.val ∩ τ.val = σ.val.erase u := by
        ext x
        simp only [τ, τval, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxσ, rfl | hxe⟩
          · exact absurd hxσ hv
          · exact hxe
        · rintro ⟨hxu, hxσ⟩
          exact ⟨hxσ, Or.inr ⟨hxu, hxσ⟩⟩
      rw [heq, Finset.card_erase_of_mem hu, σ.card_eq]; omega
    have hunion_not : σ.val ∪ τ.val ∉ Γ := by
      intro hmem
      have hcl_u := ((mem_cliqueComplex_toPre_iff _ _).mp hmem).2
      have hadj := hcl_u (Finset.mem_union_left _ hu)
        (Finset.mem_union_right _ (Finset.mem_insert_self v _)) (fun h ↦ hv (h ▸ hu))
      rw [completeKPartiteGraph_adj_iff] at hadj
      exact hadj (congrArg Fin.val huv)
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (simplexGraph_adj_iff Γ σ τ).mpr ⟨hinter, hunion_not⟩⟩, ?_⟩
    have hsdiff : τ.val \ σ.val = {v} := by
      ext x
      simp only [τ, τval, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hxσ⟩, hnx⟩
        · rfl
        · exact absurd hxσ hnx
      · intro hx; rw [hx]; exact ⟨Or.inl rfl, hv⟩
    simp [hsdiff]

/-- Example 1 (`main.tex:325`): for the complete `(k + 1)`-partite
graph with `m` vertices per part (`n = m(k + 1)`), every `k`-simplex satisfies
`\|H\ket{\sigma}\|_1 = 2(1 - \frac{k+1}{n})`. -/
theorem completeKPartite_colOneNormH {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (σ : KSimplex (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k) :
    colOneNormH (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex k σ =
      2 * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) := by
  rw [colOneNormH_eq _ hk σ, completeKPartite_simplexDeg_eq, completeKPartite_upDegree_eq_zero]
  have hn_pos : (0 : ℝ) < ((m * (k + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hm (Nat.succ_pos k))
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  push_cast
  rw [hm_cast]
  field_simp [hn_pos.ne']
  ring

/-- Example 1 (`main.tex:329`): second moment bounds for the
complete `(k + 1)`-partite graph:
`2^\ell (1 - \frac{k+1}{n})^{2\ell} \le \mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2] \le
4^\ell (1 - \frac{k+1}{n})^{2\ell}`. -/
theorem completeKPartite_secondMoment_bounds {k m ℓ : ℕ} (hk : 0 < k) (hm : 0 < m) :
    let Γ := (cliqueComplex (completeKPartiteGraph k m)).toPreAbstractSimplicialComplex
    have : Nonempty (KSimplex Γ k) := (completeKPartite_hasComplexDim hm).nonempty
    (2 : ℝ) ^ ℓ * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) ≤
      ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) ∧
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) ≤
      (4 : ℝ) ^ ℓ * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) := by
  intro Γ
  have hdim : HasComplexDim Γ k := completeKPartite_hasComplexDim hm
  have : Nonempty (KSimplex Γ k) := hdim.nonempty
  have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmaxUp : maxUpDegree Γ k = 0 := hdim.maxUpDegree_eq_zero
  have hlo := secondMoment_ge_lower_bound Γ hk (ℓ := ℓ)
  have hhi := secondMoment_le_upper_bound Γ (k := k) (ℓ := ℓ)
  have hnorm : ∀ σ : KSimplex Γ k,
      colOneNormH Γ k σ = 2 * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) :=
    fun σ ↦ completeKPartite_colOneNormH hk hm σ
  simp_rw [hnorm, hmaxUp, Nat.cast_zero, zero_add] at hlo hhi
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard_ne, one_mul] at hlo hhi
  constructor
  · have hEq : (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ ℓ *
        (2 * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ))) ^ ℓ =
        (2 : ℝ) ^ ℓ * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) := by
      rw [mul_pow]
      have h2 : (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) =
          (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ ℓ *
            (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ ℓ := by
        rw [two_mul, pow_add]
      rw [h2]; ring
    linarith
  · have hEq : (2 * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ))) ^ (2 * ℓ) =
        (4 : ℝ) ^ ℓ * (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) := by
      rw [mul_pow, pow_mul]
      norm_num
    linarith

/-! ### Example 2: Disjoint Union of Cliques (`main.tex:334-341`) -/

/-- Disjoint union of `m` `(k + 1)`-cliques on `Fin (m * (k + 1))`
(`main.tex:334-341`). -/
@[nolint defsWithUnderscore]
def disjointCliqueUnionGraph (k m : ℕ) : SimpleGraph (Fin (m * (k + 1))) where
  Adj u v := u ≠ v ∧ u.val / (k + 1) = v.val / (k + 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `disjointCliqueUnionGraph`. -/
theorem disjointCliqueUnionGraph_adj_iff (k m : ℕ) (u v : Fin (m * (k + 1))) :
    (disjointCliqueUnionGraph k m).Adj u v ↔ u ≠ v ∧ u.val / (k + 1) = v.val / (k + 1) :=
  Iff.rfl

/-- The clique complex of `disjointCliqueUnionGraph k m` has dimension `k` whenever `0 < m`. -/
theorem disjointCliqueUnion_hasComplexDim {k m : ℕ} (hm : 0 < m) :
    HasComplexDim (cliqueComplex (disjointCliqueUnionGraph k m)).toPreAbstractSimplicialComplex k
      := by
  let Γ := (cliqueComplex (disjointCliqueUnionGraph k m)).toPreAbstractSimplicialComplex
  rw [hasComplexDim_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · let f : Fin (k + 1) → Fin (m * (k + 1)) :=
      fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left (k + 1) hm)⟩
    have hfinj : Function.Injective f := fun i j h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
    have hcard : (Finset.univ.image f).card = k + 1 := by
      rw [Finset.card_image_of_injective Finset.univ hfinj]
      simp
    have hmem : Finset.univ.image f ∈ Γ := by
      rw [mem_cliqueComplex_toPre_iff]
      refine ⟨by simp, ?_⟩
      intro u hu v hv hne
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨iu, rfl⟩ := hu
      obtain ⟨iv, rfl⟩ := hv
      rw [disjointCliqueUnionGraph_adj_iff]
      exact ⟨hne, by simp [f, Nat.div_eq_of_lt iu.isLt, Nat.div_eq_of_lt iv.isLt]⟩
    exact ⟨Finset.univ.image f, KSimplex.mem_finset.mpr ⟨hmem, hcard⟩⟩
  · obtain ⟨⟨u₀, hu₀⟩, hcl⟩ := (mem_cliqueComplex_toPre_iff _ _).mp hs
    have hq : ∀ u ∈ s, u.val / (k + 1) = u₀.val / (k + 1) := by
      intro u hu
      by_cases h : u = u₀
      · rw [h]
      · exact ((disjointCliqueUnionGraph_adj_iff k m u u₀).mp (hcl hu hu₀ h)).2
    have hinj : Function.Injective (fun x : s ↦
        (⟨x.1.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1))) := by
      intro x y hxy
      apply Subtype.ext
      apply Fin.ext
      have hdiv : x.1.val / (k + 1) = y.1.val / (k + 1) := by rw [hq x.1 x.2, hq y.1 y.2]
      have hmod : x.1.val % (k + 1) = y.1.val % (k + 1) := congrArg Fin.val hxy
      rw [← Nat.div_add_mod x.1.val (k + 1), ← Nat.div_add_mod y.1.val (k + 1), hdiv, hmod]
    simpa using Fintype.card_le_of_injective _ hinj

/-- Example 2 (`main.tex:338`): for a disjoint union of `m`
`(k + 1)`-cliques on `n = m(k + 1)` vertices,
`\mathbb{E}[|f_k(\overline{\bm{\sigma}})|^2] = (1 - \frac{k+1}{n})^{2\ell}`. -/
theorem disjointCliqueUnion_secondMoment_eq {k m ℓ : ℕ} (hk : 0 < k) (hm : 0 < m) :
    let Γ := (cliqueComplex (disjointCliqueUnionGraph k m)).toPreAbstractSimplicialComplex
    have : Nonempty (KSimplex Γ k) := (disjointCliqueUnion_hasComplexDim hm).nonempty
    ∫ ω, (pathEstimator Γ k ℓ ω) ^ 2 ∂(pathMeasure Γ k ℓ) =
      (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) := by
  intro Γ
  have hdim : HasComplexDim Γ k := disjointCliqueUnion_hasComplexDim hm
  have : Nonempty (KSimplex Γ k) := hdim.nonempty
  have hclique_block : ∀ (s : Finset (Fin (m * (k + 1)))),
      s ∈ Γ → ∃ q : ℕ, ∀ u ∈ s, u.val / (k + 1) = q := by
    intro s hs
    obtain ⟨⟨u₀, hu₀⟩, hcl⟩ := (mem_cliqueComplex_toPre_iff _ _).mp hs
    refine ⟨u₀.val / (k + 1), fun u hu ↦ ?_⟩
    by_cases h : u = u₀
    · rw [h]
    · exact ((disjointCliqueUnionGraph_adj_iff k m u u₀).mp (hcl hu hu₀ h)).2
  have hdeg0 : ∀ σ : KSimplex Γ k, simplexDeg Γ k σ = 0 := by
    intro σ
    classical
    rw [simplexDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hadj
    rw [simplexGraph_adj_iff] at hadj
    obtain ⟨q₁, hq₁⟩ := hclique_block σ.val σ.mem_faces
    obtain ⟨q₂, hq₂⟩ := hclique_block τ.val τ.mem_faces
    have hinter_ne : (σ.val ∩ τ.val).Nonempty := Finset.card_pos.mp (by rw [hadj.1]; omega)
    obtain ⟨w, hw⟩ := hinter_ne
    have hqeq : q₁ = q₂ := by
      rw [← hq₁ w (Finset.mem_inter.mp hw).1, hq₂ w (Finset.mem_inter.mp hw).2]
    subst hqeq
    have hunion_cl : (disjointCliqueUnionGraph k m).IsClique
        ((σ.val ∪ τ.val : Finset _) : Set _) := by
      intro u hu v hv hne_uv
      rw [disjointCliqueUnionGraph_adj_iff]
      refine ⟨hne_uv, ?_⟩
      have hu' : u.val / (k + 1) = q₁ := by
        rcases Finset.mem_union.mp hu with h | h
        · exact hq₁ u h
        · exact hq₂ u h
      have hv' : v.val / (k + 1) = q₁ := by
        rcases Finset.mem_union.mp hv with h | h
        · exact hq₁ v h
        · exact hq₂ v h
      rw [hu', hv']
    exact hadj.2 ((mem_cliqueComplex_toPre_iff _ _).mpr
      ⟨σ.nonempty.mono Finset.subset_union_left, hunion_cl⟩)
  have hnorm : ∀ σ : KSimplex Γ k,
      colOneNormH Γ k σ = 1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ) := by
    intro σ
    rw [colOneNormH_eq Γ hk σ, hdeg0 σ, hdim.upDegree_eq_zero σ]
    ring
  have hcard_ne : (Fintype.card (KSimplex Γ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlo := secondMoment_ge_lower_bound Γ hk (ℓ := ℓ)
  have hhi := secondMoment_le_upper_bound Γ (k := k) (ℓ := ℓ)
  simp_rw [hnorm, hdim.maxUpDegree_eq_zero, Nat.cast_zero, zero_add] at hlo hhi
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard_ne, one_mul] at hlo hhi
  have hpow : (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ ℓ *
      (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ ℓ =
      (1 - ((k : ℝ) + 1) / ((m * (k + 1) : ℕ) : ℝ)) ^ (2 * ℓ) := by
    rw [two_mul, pow_add]
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness certifying non-vacuity of Corollary 7
(`cor_var_bounds_asymp`), including the repaired `\delta(S_{k_j}) \in \Omega(n_j)` condition:
the sequence of complete bipartite graphs `K_{j+1, j+1}` (`k_j = 1`, `n_j = 2(j+1)`) has
dimension `1`, `k_j \in o(n_j)`, and `\delta(S_1) = 2j \ge \frac{1}{2} n_j` for all `j \ge 1`. -/
theorem witness_cor_var_bounds_asymp :
    let n : ℕ → ℕ := fun j ↦ (j + 1) * (1 + 1)
    let k : ℕ → ℕ := fun _ ↦ 1
    let Γ : ∀ j, PreAbstractSimplicialComplex (Fin (n j)) :=
      fun j ↦ (cliqueComplex (completeKPartiteGraph 1 (j + 1))).toPreAbstractSimplicialComplex
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    (∀ j, 0 < k j) ∧
    (∀ j, HasComplexDim (Γ j) (k j)) ∧
    ((fun j : ℕ ↦ (k j : ℝ)) =o[Filter.atTop] (fun j : ℕ ↦ (n j : ℝ))) ∧
    (∃ c > (0 : ℝ), ∀ᶠ j in Filter.atTop, c * (n j : ℝ) ≤ (minSimplexDeg (Γ j) (k j) : ℝ)) := by
  intro n k Γ
  have hn_atTop : Filter.Tendsto n Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun j hj ↦ by dsimp only [n]; omega⟩
  refine ⟨hn_atTop, fun _ ↦ one_pos,
    fun j ↦ completeKPartite_hasComplexDim (k := 1) (m := j + 1) (Nat.succ_pos j),
    ?_, ⟨1 / 2, by norm_num, ?_⟩⟩
  · rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun j h0 ↦ by
      have : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (by dsimp only [n]; omega)
      linarith)]
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn_atTop
    simpa [k, Function.comp_def] using h
  · filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hdim := completeKPartite_hasComplexDim (k := 1) (m := j + 1) (Nat.succ_pos j)
    have : Nonempty (KSimplex (Γ j) 1) := hdim.nonempty
    have hdeg : ∀ σ : KSimplex (Γ j) 1, 2 * j ≤ simplexDeg (Γ j) 1 σ := by
      intro σ
      rw [completeKPartite_simplexDeg_eq 1 (j + 1) σ]
      omega
    have hmin : 2 * j ≤ minSimplexDeg (Γ j) 1 := le_minSimplexDeg_of_forall (Γ j) hdeg
    have hmin_r : (2 * (j : ℝ)) ≤ (minSimplexDeg (Γ j) 1 : ℝ) := by exact_mod_cast hmin
    have hnj : (n j : ℝ) = 2 * ((j : ℝ) + 1) := by dsimp only [n]; push_cast; ring
    have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [hnj]
    linarith

end Papers.arxiv_2509_16171
