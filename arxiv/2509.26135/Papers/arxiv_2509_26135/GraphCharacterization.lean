module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26135.TensorBridges

/-!
# Graph-Theoretic Characterization of GUPBs

Formalization of Section II.C (`\label{graph-character}`, Fact 1, Fact 2, and Eq. (2)-(3)
lower-bound specializations) of `arXiv:2509.26135v3` under standard Lean axioms.

## Source correspondence

* Eq. (2), Eq. (3), Section II.C,
  Fact 1, and Fact 2 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace TensorProduct
open Finset Module

private theorem span_range_ne_top_of_lt {E : Type*} [AddCommGroup E] [Module ℂ E]
    {k : ℕ} (v : Fin k → E) (hlt : k < Module.finrank ℂ E) :
    Submodule.span ℂ (Set.range v) ≠ ⊤ := fun htop ↦ by
  classical
  have hle := finrank_span_le_card (R := ℂ) (Set.range v)
  have hc : (Set.range v).toFinset.card ≤ k := by simpa using card_image_le (s := univ) (f := v)
  rw [htop, finrank_top] at hle; omega

private theorem mem_orth_span_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (S : Finset ι) (f : ι → E) (x : E) :
    x ∈ (Submodule.span ℂ (f '' (S : Set ι)))ᗮ ↔ ∀ i ∈ S, ⟪f i, x⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i hi ↦ h _ (Submodule.subset_span ⟨i, mem_coe.mpr hi, rfl⟩), fun h _ hy ↦
    Submodule.span_induction (fun _ ⟨i, hi, he⟩ ↦ he ▸ h i (mem_coe.mp hi)) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hy⟩

private theorem exists_orth_of_card_lt_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ι : Type*} (S : Finset ι) (w : ι → H)
    (hcard : S.card < Module.finrank ℂ H) : ∃ w₀ : H, w₀ ≠ 0 ∧ ∀ i ∈ S, ⟪w i, w₀⟫_ℂ = 0 := by
  classical
  have h1 := finrank_span_le_card (R := ℂ) (w '' (S : Set ι))
  have h2 : (w '' (S : Set ι)).toFinset.card ≤ S.card := by simpa using card_image_le
  have hne : Submodule.span ℂ (w '' (S : Set ι)) ≠ ⊤ := fun ht ↦ by
    rw [ht, finrank_top] at h1; omega
  obtain ⟨w₀, hw₀, hw₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((Submodule.orthogonal_eq_bot_iff).not.mpr hne)
  exact ⟨w₀, hw₀_ne, (mem_orth_span_image S w w₀).mp hw₀⟩

private theorem finrank_lt_of_orth_proper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {k : ℕ} {v : Fin k → E} (hne : ∀ j, v j ≠ 0)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hpr : Submodule.span ℂ (Set.range v) ≠ ⊤) :
    k < Module.finrank ℂ E := by
  have hsp : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = k := by
    rw [finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth),
      Fintype.card_fin]
  exact lt_of_le_of_ne (hsp ▸ Submodule.finrank_le _)
    fun heq ↦ hpr (Submodule.eq_top_of_finrank_eq (hsp.trans heq))

private theorem card_compl_fin {N : ℕ} (S : Finset (Fin N)) :
    (Sᶜ : Finset (Fin N)).card = N - S.card := by rw [card_compl, Fintype.card_fin]

/-! ### 3. Graph-Theoretic Characterization of GUPBs -/

noncomputable instance instDecidableRelOrthogonalityGraph {V : Type*} {d : ℕ}
    (f : V → QuditSpace d) : DecidableRel (orthogonalityGraph f).Adj :=
  fun _ _ ↦ Classical.propDecidable _

noncomputable instance instDecidableRelLocalOrthogonalityGraph {k N d : ℕ}
    (φ : Fin k → Fin N → QuditSpace d) (m : Fin N) :
    DecidableRel (localOrthogonalityGraph φ m).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- The union of local orthogonality graphs is complete iff the product vectors are pairwise
orthogonal. -/
theorem iSup_localOrthogonalityGraph_eq_top_iff {k N d : ℕ} (φ : Fin k → Fin N → QuditSpace d) :
    ⨆ m : Fin N, localOrthogonalityGraph φ m = ⊤ ↔
      ∀ i j : Fin k, i ≠ j → ⟪productVec (φ i), productVec (φ j)⟫_ℂ = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hadj : (⨆ m : Fin N, localOrthogonalityGraph φ m).Adj i j := by rw [h]; exact hij
    rcases SimpleGraph.iSup_adj.mp hadj with ⟨m, _, hm⟩
    rw [inner_productVec, prod_eq_zero_iff]; exact ⟨m, mem_univ m, hm⟩
  · ext i j; simp only [SimpleGraph.iSup_adj, localOrthogonalityGraph_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨_, hne, _⟩ ↦ hne, fun hij ↦ ?_⟩
    have h0 := h i j hij; rw [inner_productVec, prod_eq_zero_iff] at h0
    rcases h0 with ⟨m, _, hm⟩; exact ⟨m, hij, hm⟩

private theorem two_le_of_bipartition {N : ℕ} (P : Bipartition N) : 2 ≤ N := by
  have h1 := card_pos.mpr P.left_nonempty
  have h2 := card_pos.mpr P.compl_nonempty; rw [card_compl_fin] at h2; omega

private theorem singleton_bipartition {N : ℕ} (hN : 2 ≤ N) (m : Fin N) :
    ∃ P : Bipartition N, P.left = {m} := by
  let m' : Fin N := if m.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : m' ≠ m := fun h ↦ by
    have hv := congrArg Fin.val h; by_cases hm0 : m.1 = 0 <;> simp [m', hm0] at hv
    exact hm0 hv.symm
  exact ⟨⟨{m}, singleton_nonempty m, ⟨m', by simp [hne]⟩⟩, rfl⟩

/-- Any indexed GUPB on `N ≥ 2` subsystems is nonempty (`0 < k`). -/
theorem IsIndexedGUPB.pos_card {k N d : ℕ} (hN : 2 ≤ N)
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso; rcases Nat.eq_zero_or_pos d with rfl | hd
    · have _ : IsEmpty (Fin N → Fin 0) := ⟨fun σ ↦ Fin.elim0 (σ ⟨0, by omega⟩)⟩
      exact hφ.2.2.1 (Subsingleton.elim _ _)
    · obtain ⟨P, _⟩ := singleton_bipartition hN ⟨0, by omega⟩
      exact hφ.2.2.2 ⟨P, EuclideanSpace.single (fun _ ↦ ⟨0, hd⟩) 1,
        EuclideanSpace.single (fun _ ↦ ⟨0, hd⟩) 1, by simp, by simp, fun j ↦ Fin.elim0 j⟩
  · exact hk

/-- Any indexed GUPB on `N ≥ 2` subsystems has local dimension `2 ≤ d`. -/
theorem IsIndexedGUPB.two_le_d {k N d : ℕ} (hN : 2 ≤ N)
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) : 2 ≤ d := by
  have hk := hφ.pos_card hN
  have hlt := finrank_lt_of_orth_proper
    (fun j ↦ by rw [ne_eq, productVec_eq_zero_iff, not_exists]; exact hφ.1 j) hφ.2.1 hφ.2.2.1
  by_contra hd; interval_cases d
  · simp [finrank_euclideanSpace, zero_pow (by omega : N ≠ 0)] at hlt
  · simp [finrank_euclideanSpace] at hlt; omega

/-- For any bipartition `P` and indexed GUPB `φ`, `d ^ (N - P.left.card) < k`. -/
theorem IsIndexedGUPB.pow_compl_lt_card {k N d : ℕ}
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) (P : Bipartition N) :
    d ^ (N - P.left.card) < k := by
  have hN := two_le_of_bipartition P; have hd := hφ.two_le_d hN
  let j₀ : Fin k := ⟨0, hφ.pos_card hN⟩
  by_contra hle
  have hdimL : 2 ≤ Module.finrank ℂ (SubpartySpace P.left d) := by
    rw [finrank_subparty]; exact (pow_one 2).symm ▸ (Nat.pow_le_pow_left hd _).trans
      (Nat.pow_le_pow_right (by omega) (card_pos.mpr P.left_nonempty))
  obtain ⟨u₀, hu₀, hu₀_o⟩ := exists_orth_of_card_lt_finrank ({j₀} : Finset (Fin k))
    (fun j ↦ subpartyProductVec P.left (φ j)) (by rw [card_singleton]; omega)
  obtain ⟨w₀, hw₀, hw₀_o⟩ := exists_orth_of_card_lt_finrank (univ.erase j₀)
    (fun j ↦ subpartyProductVec (P.leftᶜ : Finset (Fin N)) (φ j))
    (by rw [card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin, finrank_subparty,
          card_compl_fin]; have := j₀.2; omega)
  refine hφ.2.2.2 ⟨P, u₀, w₀, hu₀, hw₀, fun j ↦ ?_⟩
  rw [inner_productVec_biproductVec]
  by_cases hj : j = j₀
  · subst hj; rw [hu₀_o j₀ (mem_singleton_self j₀), zero_mul]
  · rw [hw₀_o j (mem_erase.mpr ⟨hj, mem_univ j⟩), mul_zero]

/-- For `N ≥ 2`, any indexed GUPB `φ` satisfies `d ^ (N - 1) < k`. -/
theorem IsIndexedGUPB.pow_pred_lt_card {k N d : ℕ} (hN : 2 ≤ N)
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) : d ^ (N - 1) < k := by
  obtain ⟨P, hP⟩ := singleton_bipartition hN ⟨0, by omega⟩
  simpa [hP] using hφ.pow_compl_lt_card P

/-- General subsystem spanning condition for GUPBs across any nontrivial bipartition `P`. -/
theorem IsIndexedGUPB.hasSubpartySpanning {k N d : ℕ}
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ)
    (P : Bipartition N) (S : Finset (Fin k)) (hS : S.card = k - d ^ (N - P.left.card) + 1) :
    Submodule.span ℂ ((fun j ↦ subpartyProductVec P.left (φ j)) '' (S : Set (Fin k))) = ⊤ := by
  have hpow := hφ.pow_compl_lt_card P; by_contra hne_top
  obtain ⟨u₀, hu₀_m, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Submodule.orthogonal_eq_bot_iff).not.mpr hne_top)
  have hSle : S.card ≤ k := by simpa using S.card_le_univ
  obtain ⟨w₀, hw₀, hw₀_o⟩ := exists_orth_of_card_lt_finrank (Sᶜ : Finset (Fin k))
    (fun j ↦ subpartyProductVec (P.leftᶜ : Finset (Fin N)) (φ j))
    (by rw [card_compl_fin, finrank_subparty, card_compl_fin]; omega)
  refine hφ.2.2.2 ⟨P, u₀, w₀, hu₀, hw₀, fun j ↦ ?_⟩
  rw [inner_productVec_biproductVec]
  by_cases hj : j ∈ S
  · rw [(mem_orth_span_image S _ u₀).mp hu₀_m j hj, zero_mul]
  · rw [hw₀_o j (mem_compl.mpr hj), mul_zero]

/-- Single-subsystem local spanning property of GUPBs (`N ≥ 2`). -/
theorem IsIndexedGUPB.hasLocalSpanning {k N d : ℕ} (hN : 2 ≤ N)
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) (m : Fin N) :
    HasLocalSpanning (k - d ^ (N - 1) + 1) (fun j ↦ φ j m) := by
  intro S hS; obtain ⟨P, hP⟩ := singleton_bipartition hN m
  have htop := hφ.hasSubpartySpanning P S (by simpa [hP] using hS); rw [hP] at htop
  let e := (subpartySingleEquiv m d).symm.toLinearEquiv
  have himg : ((fun j ↦ φ j m) '' (S : Set (Fin k))) = e.toLinearMap ''
      ((fun j ↦ subpartyProductVec ({m} : Finset (Fin N)) (φ j)) '' (S : Set (Fin k))) := by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and, ← subpartySingleEquiv_ket]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by simp [e, h]⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by simpa [e] using h⟩⟩
  rw [himg, ← Submodule.map_span, htop, Submodule.map_top, LinearEquiv.range]

/-- Sufficiency of local 5-tuple spanning and two-party 9-tuple spanning for a 13-element family of
pairwise orthogonal nonzero product vectors in `(ℂ^3)^{⊗ 3}` to form a GUPB. -/
theorem isIndexedGUPB_of_threeQutrit_spanning {φ : Fin 13 → Fin 3 → QuditSpace 3}
    (hne : ∀ j m, φ j m ≠ 0)
    (horth : ∀ i j : Fin 13, i ≠ j → ⟪productVec (φ i), productVec (φ j)⟫_ℂ = 0)
    (hspan1 : ∀ m : Fin 3, HasLocalSpanning 5 (fun j ↦ φ j m))
    (hspan2 : ∀ S : Finset (Fin 3), S.card = 2 → ∀ T : Finset (Fin 13), T.card = 9 →
      Submodule.span ℂ ((fun j ↦ subpartyProductVec S (φ j)) '' (T : Set (Fin 13))) = ⊤) :
    IsIndexedGUPB φ := by
  refine ⟨hne, horth, span_range_ne_top_of_lt _ (by simp [finrank_euclideanSpace]), ?_⟩
  classical
  rintro ⟨P, u, w, hu, hw, hbi⟩
  let A : Finset (Fin 13) := univ.filter fun j ↦ ⟪subpartyProductVec P.left (φ j), u⟫_ℂ = 0
  let B : Finset (Fin 13) :=
    univ.filter fun j ↦ ⟪subpartyProductVec (P.leftᶜ : Finset (Fin 3)) (φ j), w⟫_ℂ = 0
  have hsum : 13 ≤ A.card + B.card := by
    have hunion : A ∪ B = univ := Finset.ext fun j ↦ by
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, A, B]
      exact mul_eq_zero.mp (by simpa [inner_productVec_biproductVec] using hbi j)
    have h := card_union_le A B; rwa [hunion, card_univ, Fintype.card_fin] at h
  have hkill : ∀ (S : Finset (Fin 3)) (x : SubpartySpace S 3) (F : Finset (Fin 13)) (r : ℕ),
      x ≠ 0 → (∀ j ∈ F, ⟪subpartyProductVec S (φ j), x⟫_ℂ = 0) → r ≤ F.card →
      (∀ T : Finset (Fin 13), T.card = r →
        Submodule.span ℂ ((fun j ↦ subpartyProductVec S (φ j)) '' (T : Set (Fin 13))) = ⊤) →
      False := fun S x F r hx hF hr hsp ↦ by
    obtain ⟨T, hTF, hTc⟩ := exists_subset_card_eq hr
    have hxm :
        x ∈ (Submodule.span ℂ ((fun j ↦ subpartyProductVec S (φ j)) '' (T : Set (Fin 13))))ᗮ :=
      (mem_orth_span_image T _ x).mpr fun j hj ↦ hF j (hTF hj)
    rw [hsp T hTc, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hxm; exact hx hxm
  have h1_sp : ∀ S : Finset (Fin 3), S.card = 1 → ∀ T : Finset (Fin 13), T.card = 5 →
      Submodule.span ℂ ((fun j ↦ subpartyProductVec S (φ j)) '' (T : Set (Fin 13))) = ⊤ := by
    intro S hSc T hTc; obtain ⟨m, rfl⟩ := card_eq_one.mp hSc
    let e := (subpartySingleEquiv m 3).toLinearEquiv
    have himg : ((fun j ↦ subpartyProductVec ({m} : Finset (Fin 3)) (φ j)) '' (T : Set (Fin 13))) =
        e.toLinearMap '' ((fun j ↦ φ j m) '' (T : Set (Fin 13))) := by
      ext v; simp [e, subpartySingleEquiv_ket]
    rw [himg, ← Submodule.map_span, hspan1 m T hTc, Submodule.map_top, LinearEquiv.range]
  have hP1 := card_pos.mpr P.left_nonempty
  have hP2 := card_pos.mpr P.compl_nonempty; rw [card_compl_fin] at hP2
  rcases (by omega : P.left.card = 1 ∨ P.left.card = 2) with hc1 | hc2
  · by_cases hA : 5 ≤ A.card
    · exact hkill P.left u A 5 hu (fun j hj ↦ (mem_filter.mp hj).2) hA (h1_sp P.left hc1)
    · exact hkill _ w B 9 hw (fun j hj ↦ (mem_filter.mp hj).2) (by omega)
        (hspan2 _ (by rw [card_compl_fin, hc1]))
  · by_cases hA : 9 ≤ A.card
    · exact hkill P.left u A 9 hu (fun j hj ↦ (mem_filter.mp hj).2) hA (hspan2 P.left hc2)
    · exact hkill _ w B 5 hw (fun j hj ↦ (mem_filter.mp hj).2) (by omega)
        (h1_sp _ (by rw [card_compl_fin, hc2]))

/-- Degree upper bound `(localOrthogonalityGraph φ m).degree j ≤ k - d ^ (N - 1)` for GUPBs. -/
theorem IsIndexedGUPB.degree_localOrthogonalityGraph_le {k N d : ℕ} (hN : 2 ≤ N)
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) (m : Fin N) (j : Fin k) :
    (localOrthogonalityGraph φ m).degree j ≤ k - d ^ (N - 1) := by
  by_contra hgt
  obtain ⟨S, hSub, hScard⟩ := exists_subset_card_eq
    (s := (localOrthogonalityGraph φ m).neighborFinset j) (n := k - d ^ (N - 1) + 1)
    (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
  have hmem : φ j m ∈ (Submodule.span ℂ ((fun i ↦ φ i m) '' (S : Set (Fin k))))ᗮ :=
    (mem_orth_span_image S _ (φ j m)).mpr fun i hi ↦ inner_eq_zero_symm.mp
      (((localOrthogonalityGraph φ m).mem_neighborFinset j i).mp (hSub hi)).2
  rw [hφ.hasLocalSpanning hN m S hScard, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  exact hφ.1 j m hmem

private theorem pair_adj_count_pos {k N d : ℕ} {φ : Fin k → Fin N → QuditSpace d}
    (horth : ∀ i j : Fin k, i ≠ j → ⟪productVec (φ i), productVec (φ j)⟫_ℂ = 0)
    {i j : Fin k} (hij : j ∈ univ.erase i) :
    1 ≤ ∑ m : Fin N, if (localOrthogonalityGraph φ m).Adj i j then 1 else 0 := by
  have hne : i ≠ j := (mem_erase.mp hij).1.symm
  have h0 := horth i j hne; rw [inner_productVec, prod_eq_zero_iff] at h0
  rcases h0 with ⟨m, _, hm⟩
  have hle := single_le_sum (f := fun m' : Fin N ↦
    if (localOrthogonalityGraph φ m').Adj i j then 1 else 0) (fun _ _ ↦ Nat.zero_le _) (mem_univ m)
  rwa [ite_eq_left_iff.mpr fun h ↦ (h ⟨hne, hm⟩).elim] at hle

private theorem double_sum_adj_eq_sum_degree {k N d : ℕ} (φ : Fin k → Fin N → QuditSpace d) :
    (∑ i : Fin k, ∑ j ∈ univ.erase i,
      ∑ m : Fin N, if (localOrthogonalityGraph φ m).Adj i j then 1 else 0) =
    ∑ m : Fin N, ∑ i : Fin k, (localOrthogonalityGraph φ m).degree i := by
  calc
    _ = ∑ m : Fin N, ∑ i : Fin k,
          ∑ j ∈ univ.erase i, if (localOrthogonalityGraph φ m).Adj i j then 1 else 0 := by
        rw [← sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_congr rfl fun m _ ↦ sum_congr rfl fun i _ ↦ by
        rw [sum_boole, Nat.cast_id, ← SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.neighborFinset_eq_filter]
        congr 1; ext j; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨And.right,
          fun h ↦ ⟨fun hji ↦ (localOrthogonalityGraph φ m).loopless.irrefl i (hji ▸ h), h⟩⟩

/-- Lower bound `N * d ^ (N - 1) - 1 ≤ (N - 1) * k` on the size of any indexed GUPB (`N ≥ 2`). -/
theorem kiribela_bound_isIndexedGUPB {k N d : ℕ} (hN : 2 ≤ N)
    {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ) :
    N * d ^ (N - 1) - 1 ≤ (N - 1) * k := by
  have hk_pos := hφ.pos_card hN; have hpow := hφ.pow_pred_lt_card hN
  have hlow : k * (k - 1) ≤ ∑ i : Fin k, ∑ j ∈ univ.erase i,
      ∑ m : Fin N, if (localOrthogonalityGraph φ m).Adj i j then 1 else 0 :=
    (by simp [card_erase_of_mem] : k * (k - 1) = ∑ i : Fin k, ∑ _j ∈ univ.erase i, 1).trans_le
      (sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ pair_adj_count_pos hφ.2.1 hj)
  have hhigh : (∑ m : Fin N, ∑ i : Fin k, (localOrthogonalityGraph φ m).degree i) ≤
      k * (N * (k - d ^ (N - 1))) :=
    (sum_le_sum fun m _ ↦ sum_le_sum fun i _ ↦ hφ.degree_localOrthogonalityGraph_le hN m i).trans_eq
      (by simp; ring)
  have hdiv := Nat.le_of_mul_le_mul_left
    ((hlow.trans_eq (double_sum_adj_eq_sum_degree φ)).trans hhigh) hk_pos
  have hd_pos : 1 ≤ N * d ^ (N - 1) :=
    Nat.mul_pos (by omega) (pow_pos (by have := hφ.two_le_d hN; omega) _)
  zify [show 1 ≤ k by omega, show d ^ (N - 1) ≤ k by omega, hd_pos, show 1 ≤ N by omega] at hdiv ⊢
  linarith

/-- Set-based cardinality lower bound `N * d ^ (N - 1) - 1 ≤ (N - 1) * B.ncard` (`N ≥ 2`). -/
theorem kiribela_bound_isGUPB {N d : ℕ} (hN : 2 ≤ N) {B : Set (MultipartiteSpace N d)}
    (hB : IsGUPB B) : N * d ^ (N - 1) - 1 ≤ (N - 1) * B.ncard :=
  let ⟨_, hφ⟩ := exists_set_isGUPB_ncard_iff_exists_isIndexedGUPB.mp ⟨B, rfl, hB⟩
  kiribela_bound_isIndexedGUPB hN hφ

/-- Fractional cardinality lower bound `(N * d ^ (N - 1) - 1) / (N - 1) ≤ B.ncard` (`N ≥ 2`). -/
theorem kiribela_bound_real {N d : ℕ} (hN : 2 ≤ N) {B : Set (MultipartiteSpace N d)}
    (hB : IsGUPB B) : ((N : ℝ) * (d : ℝ) ^ (N - 1) - 1) / ((N : ℝ) - 1) ≤ (B.ncard : ℝ) := by
  obtain ⟨φ, hφ⟩ := exists_set_isGUPB_ncard_iff_exists_isIndexedGUPB.mp ⟨B, rfl, hB⟩
  have hd_pos : 1 ≤ N * d ^ (N - 1) :=
    Nat.mul_pos (by omega) (pow_pos (by have := hφ.two_le_d hN; omega) _)
  have h1 : ((N * d ^ (N - 1) - 1 : ℕ) : ℝ) ≤ (((N - 1) * B.ncard : ℕ) : ℝ) := by
    exact_mod_cast kiribela_bound_isIndexedGUPB hN hφ
  rw [Nat.cast_sub hd_pos, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one] at h1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- Every GUPB in `MultipartiteSpace 3 3` has at least `13` vectors. -/
theorem card_threeQutrit_gupb_ge_13 {B : Set (MultipartiteSpace 3 3)} (hB : IsGUPB B) :
    13 ≤ B.ncard := by have h := kiribela_bound_isGUPB (by decide : 2 ≤ 3) hB; omega

/-- Every GUPB in `MultipartiteSpace 3 4` has at least `24` vectors. -/
theorem card_threeQuquart_gupb_ge_24 {B : Set (MultipartiteSpace 3 4)} (hB : IsGUPB B) :
    24 ≤ B.ncard := by have h := kiribela_bound_isGUPB (by decide : 2 ≤ 3) hB; omega

private theorem eq_of_sum_eq_of_le {α : Type*} (s : Finset α) (f g : α → ℕ)
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := fun x hx ↦ by
  by_contra hne; exact (sum_lt_sum hle ⟨x, hx, Nat.lt_of_le_of_ne (hle x hx) hne⟩).ne hsum

/-- Regularity, faithfulness, and pairwise edge-disjointness of local orthogonality graphs for any
indexed GUPB (`N ≥ 2`) saturating `(N - 1) * k = N * d ^ (N - 1) - 1`. -/
theorem IsIndexedGUPB.isRegular_localOrthogonalityGraph_of_saturating {k N d : ℕ}
    (hN : 2 ≤ N) {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ)
    (hsat : (N - 1) * k = N * d ^ (N - 1) - 1) :
    (∀ m : Fin N, (localOrthogonalityGraph φ m).IsRegularOfDegree (k - d ^ (N - 1))) ∧
      (∀ m : Fin N, IsFaithfulOrthogonalRep (localOrthogonalityGraph φ m) d (fun j ↦ φ j m)) ∧
      (∀ m₁ m₂ : Fin N, m₁ ≠ m₂ →
        Disjoint (localOrthogonalityGraph φ m₁) (localOrthogonalityGraph φ m₂)) := by
  have hk_pos := hφ.pos_card hN; have hpow := hφ.pow_pred_lt_card hN
  have hd_pos : 1 ≤ N * d ^ (N - 1) :=
    Nat.mul_pos (by omega) (pow_pos (by have := hφ.two_le_d hN; omega) _)
  have hkeq : k - 1 = N * (k - d ^ (N - 1)) := by
    zify [show 1 ≤ k by omega, show d ^ (N - 1) ≤ k by omega, hd_pos, show 1 ≤ N by omega]
      at hsat ⊢; linarith
  have hend : k * (k - 1) = N * (k * (k - d ^ (N - 1))) := by rw [hkeq]; ring
  let c : Fin k → Fin k → ℕ :=
    fun i j ↦ ∑ m : Fin N, if (localOrthogonalityGraph φ m).Adj i j then 1 else 0
  have hlow : (∑ i : Fin k, ∑ _j ∈ univ.erase i, 1) ≤ ∑ i : Fin k, ∑ j ∈ univ.erase i, c i j :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ pair_adj_count_pos hφ.2.1 hj
  have hmid : (∑ i : Fin k, ∑ j ∈ univ.erase i, c i j) =
      ∑ m : Fin N, ∑ i : Fin k, (localOrthogonalityGraph φ m).degree i :=
    double_sum_adj_eq_sum_degree φ
  have hhigh : (∑ m : Fin N, ∑ i : Fin k, (localOrthogonalityGraph φ m).degree i) ≤
      ∑ _m : Fin N, ∑ _i : Fin k, (k - d ^ (N - 1)) :=
    sum_le_sum fun m _ ↦ sum_le_sum fun i _ ↦ hφ.degree_localOrthogonalityGraph_le hN m i
  have hL : (∑ i : Fin k, ∑ _j ∈ univ.erase i, 1) = k * (k - 1) := by simp [card_erase_of_mem]
  have hR : (∑ _m : Fin N, ∑ _i : Fin k, (k - d ^ (N - 1))) = k * (k - 1) := by simp [← hend]
  have hEqR := le_antisymm hhigh (by rw [hR, ← hL, ← hmid]; exact hlow)
  have hEqL := le_antisymm hlow (by rw [hmid, hL, ← hR]; exact hhigh)
  refine ⟨fun m i ↦ ?_, fun m ↦ isFaithfulOrthogonalRep_orthogonalityGraph (fun j ↦ hφ.1 j m),
    fun m₁ m₂ hne_m ↦ ?_⟩
  · have hm := eq_of_sum_eq_of_le univ
      (fun m' ↦ ∑ i' : Fin k, (localOrthogonalityGraph φ m').degree i')
      (fun _ ↦ ∑ _i' : Fin k, (k - d ^ (N - 1)))
      (fun m' _ ↦ sum_le_sum fun i' _ ↦ hφ.degree_localOrthogonalityGraph_le hN m' i')
      hEqR m (mem_univ m)
    exact eq_of_sum_eq_of_le univ (fun i' ↦ (localOrthogonalityGraph φ m).degree i')
      (fun _ ↦ k - d ^ (N - 1))
      (fun i' _ ↦ hφ.degree_localOrthogonalityGraph_le hN m i') hm i (mem_univ i)
  · rw [disjoint_iff_inf_le]; intro i j hij; rw [SimpleGraph.inf_adj] at hij
    have hi_eq := eq_of_sum_eq_of_le univ (fun i' ↦ ∑ _j' ∈ univ.erase i', 1)
      (fun i' ↦ ∑ j' ∈ univ.erase i', c i' j')
      (fun i' _ ↦ sum_le_sum fun j' hj' ↦ pair_adj_count_pos hφ.2.1 hj') hEqL i (mem_univ i)
    have hcij : 1 = c i j := eq_of_sum_eq_of_le (univ.erase i) (fun _ ↦ 1) (fun j' ↦ c i j')
      (fun j' hj' ↦ pair_adj_count_pos hφ.2.1 hj') hi_eq j
      (mem_erase.mpr ⟨hij.1.1.symm, mem_univ j⟩)
    have hp := sum_le_sum_of_subset (f := fun m : Fin N ↦
      if (localOrthogonalityGraph φ m).Adj i j then 1 else 0)
      (subset_univ ({m₁, m₂} : Finset (Fin N)))
    rw [sum_pair hne_m, ite_eq_left_iff.mpr fun h ↦ (h hij.1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hij.2).elim] at hp
    change 2 ≤ c i j at hp; omega

/-- Any orthogonal representation `fun j ↦ φ j m` of a `(k - d ^ (N - 1))`-regular candidate graph
`G` coming from a bound-saturating indexed GUPB `φ` is automatically faithful. -/
theorem isFaithfulOrthogonalRep_of_isOrthogonalRep_of_saturating {k N d : ℕ}
    (hN : 2 ≤ N) {φ : Fin k → Fin N → QuditSpace d} (hφ : IsIndexedGUPB φ)
    (hsat : (N - 1) * k = N * d ^ (N - 1) - 1) {G : SimpleGraph (Fin k)} [DecidableRel G.Adj]
    (hGreg : G.IsRegularOfDegree (k - d ^ (N - 1)))
    {m : Fin N} (hor : IsOrthogonalRep G d (fun j ↦ φ j m)) :
    G = localOrthogonalityGraph φ m ∧ IsFaithfulOrthogonalRep G d (fun j ↦ φ j m) := by
  obtain ⟨hLreg, hfor, _⟩ := hφ.isRegular_localOrthogonalityGraph_of_saturating hN hsat
  have hle : G ≤ localOrthogonalityGraph φ m := fun _ _ hij ↦ ⟨G.ne_of_adj hij, hor.2 hij⟩
  have hsub : ∀ i, G.neighborFinset i = (localOrthogonalityGraph φ m).neighborFinset i :=
    fun i ↦ eq_of_subset_of_card_le
      (fun j hj ↦ ((localOrthogonalityGraph φ m).mem_neighborFinset i j).mpr
        (hle ((G.mem_neighborFinset i j).mp hj)))
      (by rw [SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree, hGreg i, hLreg m i])
  have hEq : G = localOrthogonalityGraph φ m := by
    ext i j; exact (G.mem_neighborFinset i j).symm.trans
      ((Finset.ext_iff.mp (hsub i) j).trans ((localOrthogonalityGraph φ m).mem_neighborFinset i j))
  exact ⟨hEq, hEq ▸ hfor m⟩

end Papers.arxiv_2509_26135
