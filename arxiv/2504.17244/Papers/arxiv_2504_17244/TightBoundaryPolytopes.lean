module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Service Rate
   Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs", arXiv:2504.17244
   (v2), https://arxiv.org/abs/2504.17244. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17244.BoundingSimplices
public import Papers.arxiv_2504_17244.Errata

/-!
# Tight Boundary Polytopes for `S_i(k + i - 1, k)`

This module formalizes Section 6.4 (`\mathcal{S}_i(n, k)` when `n = k + i - 1`) of Ly and
Soljanin (*Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs*,
`arXiv:2504.17244v2`) under standard Lean axioms.

## Main declarations

- `sum_le_of_mem_serviceRateRegion_sub_one`: sum-rate upper bound `∑ j, d j ≤ i` (`Lemma 3`).
- `successiveTiling_mem_serviceRateRegion`: constructive fractional-matching sufficiency under the
  successive-tiling hypothesis (`Lemma 4`).
- `mem_convexHull_powersetCard_indicator`, `exists_powersetCard_weights_of_sum_eq`: hypersimplex
  convex-hull decomposition into `k`-element indicator vectors on any finite set.
- `serviceRateRegion_iff_of_add_one_eq`, `serviceRateRegion_iff_of_add_one_eq_forall`: exact
  polytope characterization of `S_i(k + i - 1, k)` (`Theorem 6`), proved
  constructively via hypersimplex fractional matching (avoiding the two-point convex-combination
  gap documented in `Papers/arxiv_2504_17244/Errata.lean`).
- `figureSeven_successive_tiling`, `figureEight_right_G353`: concrete `G_3(5, 3)` witnesses over
  `ZMod 11`, H-representation equivalence, redundant inequality elimination, and all 10 vertices
  of `S_3(5, 3)`.

## Formalization Notes

No new errata in this module; the sufficiency proof of Theorem 6 bypasses the Case-2 convex
decomposition issue isolated in `Papers/arxiv_2504_17244/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

/-! ### Private fractional-matching, partition, and greedy+non-systematic builders -/

section Helpers

private lemma mem_serviceRateRegion_of_edges {F α : Type*} [Field F] [Fintype α] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (es : α → TauCeti.RecoveryEdge G)
    (c : α → ℝ) (hc : ∀ t, 0 ≤ c t) {d : Fin k → ℝ}
    (hd : ∀ j : Fin k, (∑ t : α, if (es t).1.1 = j then c t else 0) = d j)
    (hcap : ∀ l : Fin n, (∑ t : α, if l ∈ (es t).1.2 then c t else 0) ≤ 1) :
    d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  classical
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦ ∑ t : α, if e = es t then c t else 0
  have hsum_filter : ∀ (P : TauCeti.RecoveryEdge G → Prop) [DecidablePred P],
      ∑ e ∈ @Finset.filter (TauCeti.RecoveryEdge G) P (Classical.decPred _)
          (TauCeti.recoveryHypergraph G).edges, w e =
        ∑ t : α, if P (es t) then c t else 0 := by
    intro P _
    have hfilt : @Finset.filter (TauCeti.RecoveryEdge G) P (Classical.decPred _)
          (TauCeti.recoveryHypergraph G).edges =
        (TauCeti.recoveryHypergraph G).edges.filter P := by congr!
    rw [hfilt]
    simp only [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_ite_eq']
    by_cases hPt : P (es t)
    · simp [hPt]
    · simp [hPt]
  refine ⟨w, fun e ↦ Finset.sum_nonneg fun t _ ↦ ?_, ?_, fun l ↦ ?_⟩
  · split_ifs
    · exact hc t
    · exact le_rfl
  · ext j
    rw [TauCeti.serviceRateVec_apply, hsum_filter (fun e ↦ e.1.1 = j)]
    exact hd j
  · rw [hsum_filter (fun e ↦ l ∈ e.1.2)]
    exact hcap l

private lemma sum_fin_split_partition {k i : ℕ} (hi : i ≤ k) (A : Finset (Fin i))
    (u : Fin k → ℝ) :
    ∑ j : Fin k, u j =
      ∑ j ∈ A, u (Fin.castLE hi j) +
        ∑ j ∈ Finset.univ \ A, u (Fin.castLE hi j) +
        ∑ j : Fin k with i ≤ j.1, u j := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun j : Fin k ↦ j.1 < i) u
  have hfilt_lt : Finset.univ.filter (fun j : Fin k ↦ j.1 < i) =
      Finset.univ.map ⟨Fin.castLE hi, Fin.castLE_injective hi⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  have hfilt_ge : Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < i) =
      Finset.univ.filter (fun j : Fin k ↦ i ≤ j.1) := by
    ext j; simp
  rw [← hsplit, hfilt_lt, Finset.sum_map, hfilt_ge]
  dsimp only [Function.Embedding.coeFn_mk]
  have hA : ∑ a : Fin i, u (Fin.castLE hi a) =
      ∑ a ∈ A, u (Fin.castLE hi a) + ∑ a ∈ Finset.univ \ A, u (Fin.castLE hi a) := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
  rw [hA]

private noncomputable def sysEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, {⟨j.1, lt_of_lt_of_le j.2 hk⟩}),
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨hj, rfl⟩)⟩

private noncomputable def nonSysEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (R : Finset (Fin n))
    (havoid : j.1 < i → ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∉ R) (hcard : R.card = k) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inr ⟨havoid, hcard⟩)⟩

private lemma greedy_plus_nonsys_mem_serviceRateRegion {F β : Type*} [Field F] [Fintype β]
    {k n i : ℕ} (hi : i ≤ k) (hk : k ≤ n)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} (hd0 : ∀ j, 0 ≤ d j)
    (T : β → Finset (Fin n)) (wT : β → ℝ)
    (hcard : ∀ b, (T b).card = k)
    (havoid : ∀ b,
      ∀ a ∈ @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
        Finset.univ,
      Fin.castLE (hi.trans hk) a ∉ T b)
    (hw0 : ∀ b, 0 ≤ wT b)
    (hwsum :
      (let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
        Finset.univ
      ∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j) = 0 ∨
        ∑ b : β, wT b = 1)
    (hcap_l : ∀ l : Fin n,
      let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
        Finset.univ
      (∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j) *
          (∑ b : β, if l ∈ T b then wT b else 0) ≤
        if hl : l.1 < i then
          (if ⟨l.1, hl⟩ ∈ A then 0 else 1 - d (Fin.castLE hi ⟨l.1, hl⟩))
        else 1) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) := by
  classical
  let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
    Finset.univ
  let I_rem : Finset (Fin k) :=
    Finset.univ.filter (fun j : Fin k ↦ ∀ hj : j.1 < i, ⟨j.1, hj⟩ ∈ A)
  let rem : Fin k → ℝ := fun j ↦
    if hj : j.1 < i then (if ⟨j.1, hj⟩ ∈ A then d j - 1 else 0) else d j
  have hrem0 : ∀ j : Fin k, 0 ≤ rem j := fun j ↦ by
    dsimp only [rem]
    split_ifs with hj hA
    · have h1 : 1 ≤ d (Fin.castLE hi ⟨j.1, hj⟩) := (Finset.mem_filter.mp hA).2
      have heq : Fin.castLE hi ⟨j.1, hj⟩ = j := Fin.ext rfl
      rw [heq] at h1
      linarith
    · exact le_rfl
    · exact hd0 j
  have hR_eq :
      ∑ j ∈ I_rem, rem j =
        ∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j := by
    rw [Finset.sum_filter, sum_fin_split_partition hi A
      (fun j ↦ if ∀ hj : j.1 < i, ⟨j.1, hj⟩ ∈ A then rem j else 0)]
    have hA_sum :
        ∑ a ∈ A, (if ∀ hj : (Fin.castLE hi a).1 < i, ⟨(Fin.castLE hi a).1, hj⟩ ∈ A then
            rem (Fin.castLE hi a) else 0) =
          ∑ a ∈ A, (d (Fin.castLE hi a) - 1) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hcond : ∀ hj : (Fin.castLE hi a).1 < i, ⟨(Fin.castLE hi a).1, hj⟩ ∈ A :=
        fun _ ↦ ha
      simp [rem, a.2, ha]
    have hB_sum :
        ∑ a ∈ Finset.univ \ A,
          (if ∀ hj : (Fin.castLE hi a).1 < i, ⟨(Fin.castLE hi a).1, hj⟩ ∈ A then
              rem (Fin.castLE hi a) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_not : a ∉ A := (Finset.mem_sdiff.mp ha).2
      have hnot : ¬ ∀ hj : (Fin.castLE hi a).1 < i, ⟨(Fin.castLE hi a).1, hj⟩ ∈ A :=
        fun h ↦ ha_not (h a.2)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hC_sum :
        ∑ j : Fin k with i ≤ j.1,
          (if ∀ hj : j.1 < i, ⟨j.1, hj⟩ ∈ A then rem j else 0) =
          ∑ j : Fin k with i ≤ j.1, d j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hge : i ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hnot : ¬ j.1 < i := Nat.not_lt.mpr hge
      simp [rem, hnot]
    rw [hA_sum, hB_sum, hC_sum, add_zero]
  let G := mdsInterpMatrix M i hi
  let es : Fin i ⊕ (↥I_rem × β) → TauCeti.RecoveryEdge G := fun t ↦ match t with
    | Sum.inl m => sysEdge hM hi hk (Fin.castLE hi m) m.2
    | Sum.inr (j, b) =>
        nonSysEdge hM hi hk j.1 (T b) (fun hj ↦ by
          have ha : ⟨j.1.1, hj⟩ ∈ A := (Finset.mem_filter.mp j.2).2 hj
          simpa using havoid b ⟨j.1.1, hj⟩ ha) (hcard b)
  let c : Fin i ⊕ (↥I_rem × β) → ℝ := fun t ↦ match t with
    | Sum.inl m => min (d (Fin.castLE hi m)) 1
    | Sum.inr (j, b) => rem j.1 * wT b
  refine mem_serviceRateRegion_of_edges es c (fun t ↦ ?_) (fun j₀ ↦ ?_) (fun l ↦ ?_)
  · rcases t with m | ⟨j, b⟩
    · exact le_min (hd0 _) zero_le_one
    · exact mul_nonneg (hrem0 j.1) (hw0 b)
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsys :
        ∑ m : Fin i, (if (es (Sum.inl m)).1.1 = j₀ then c (Sum.inl m) else 0) =
          if j₀.1 < i then min (d j₀) 1 else 0 := by
      by_cases hj₀ : j₀.1 < i
      · let m₀ : Fin i := ⟨j₀.1, hj₀⟩
        rw [Finset.sum_eq_single m₀]
        · have heq : (es (Sum.inl m₀)).1.1 = j₀ := Fin.ext rfl
          have hcast : Fin.castLE hi m₀ = j₀ := Fin.ext rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          simp [c, hj₀, hcast]
        · intro m _ hm
          have hne : (es (Sum.inl m)).1.1 ≠ j₀ := fun h ↦
            hm (Fin.ext (by simpa [es, sysEdge, m₀] using congrArg Fin.val h))
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj₀]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : (es (Sum.inl m)).1.1 ≠ j₀ := fun h ↦ by
          have hm : m.1 = j₀.1 := congrArg Fin.val h
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have hns :
        ∑ j : ↥I_rem, ∑ b : β,
            (if (es (Sum.inr (j, b))).1.1 = j₀ then c (Sum.inr (j, b)) else 0) =
          rem j₀ := by
      have hinner : ∀ j : ↥I_rem,
          ∑ b : β, (if (es (Sum.inr (j, b))).1.1 = j₀ then c (Sum.inr (j, b)) else 0) =
            if j.1 = j₀ then rem j.1 else 0 := fun j ↦ by
        by_cases hj : j.1 = j₀
        · have hif : ∀ b : β,
              (if (es (Sum.inr (j, b))).1.1 = j₀ then c (Sum.inr (j, b)) else 0) =
                rem j.1 * wT b := fun b ↦ by
            have heq : (es (Sum.inr (j, b))).1.1 = j₀ := hj
            rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          simp_rw [hif, ← Finset.mul_sum]
          rcases hwsum with hR0 | hwb
          · have hzero : rem j.1 = 0 := by
              rw [← hR_eq] at hR0
              exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hrem0 x).mp hR0 j.1 j.2
            rw [← hj, hzero, zero_mul]
            simp
          · simp [hj, hwb]
        · have hne : ∀ b : β, (es (Sum.inr (j, b))).1.1 ≠ j₀ := fun _ ↦ hj
          simp [hne, hj]
      simp_rw [hinner]
      change ∑ j : ↥I_rem, (fun x : Fin k ↦ if x = j₀ then rem x else 0) j.1 = rem j₀
      rw [Finset.sum_coe_sort I_rem (fun x ↦ if x = j₀ then rem x else 0), Finset.sum_ite_eq']
      by_cases hjmem : j₀ ∈ I_rem
      · simp [hjmem]
      · simp only [hjmem, ↓reduceIte]
        have hnot : ¬ ∀ hj : j₀.1 < i, ⟨j₀.1, hj⟩ ∈ A := by
          simpa [I_rem] using hjmem
        push Not at hnot
        rcases hnot with ⟨hjlt, hjA⟩
        simp [rem, hjlt, hjA]
    rw [hsys, hns]
    dsimp only [rem]
    by_cases hj₀ : j₀.1 < i
    · by_cases hA : ⟨j₀.1, hj₀⟩ ∈ A
      · have h1 : 1 ≤ d j₀ := by
          have hmem := (Finset.mem_filter.mp hA).2
          simpa [Fin.castLE] using hmem
        simp [hj₀, hA, min_eq_right h1]
      · have hlt : d j₀ < 1 := by
          by_contra hge
          push Not at hge
          apply hA
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castLE] using hge⟩
        simp [hj₀, hA, min_eq_left hlt.le]
    · simp [hj₀]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hsys :
        ∑ m : Fin i, (if l ∈ (es (Sum.inl m)).1.2 then c (Sum.inl m) else 0) =
          if hl : l.1 < i then min (d (Fin.castLE hi ⟨l.1, hl⟩)) 1 else 0 := by
      by_cases hl : l.1 < i
      · let m₀ : Fin i := ⟨l.1, hl⟩
        rw [Finset.sum_eq_single m₀]
        · have hmem : l ∈ (es (Sum.inl m₀)).1.2 := by
            simp [es, sysEdge, m₀]
          simp [c, hl, hmem, m₀]
        · intro m _ hm
          have hnot : l ∉ (es (Sum.inl m)).1.2 := fun h ↦ by
            simp only [es, sysEdge, Finset.mem_singleton, Fin.ext_iff] at h
            exact hm (Fin.ext h.symm)
          simp [hnot]
        · simp
      · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hl]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : l ∉ (es (Sum.inl m)).1.2 := fun h ↦ by
          simp only [es, sysEdge, Finset.mem_singleton, Fin.ext_iff] at h
          have hm : m.1 < i := m.2
          have hval : m.1 = l.1 := by simpa using h.symm
          omega
        simp [hnot]
    have hns :
        ∑ j : ↥I_rem, ∑ b : β,
            (if l ∈ (es (Sum.inr (j, b))).1.2 then c (Sum.inr (j, b)) else 0) =
          (∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j) *
            ∑ b : β, if l ∈ T b then wT b else 0 := by
      have hterm : ∀ j : ↥I_rem,
          ∑ b : β, (if l ∈ (es (Sum.inr (j, b))).1.2 then c (Sum.inr (j, b)) else 0) =
            rem j.1 * ∑ b : β, if l ∈ T b then wT b else 0 := fun j ↦ by
        calc ∑ b : β, (if l ∈ (es (Sum.inr (j, b))).1.2 then c (Sum.inr (j, b)) else 0)
            = ∑ b : β, rem j.1 * (if l ∈ T b then wT b else 0) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              change (if l ∈ T b then rem j.1 * wT b else 0) = _
              split_ifs <;> ring
          _ = rem j.1 * ∑ b : β, if l ∈ T b then wT b else 0 := (Finset.mul_sum _ _ _).symm
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_coe_sort I_rem rem, hR_eq]
    rw [hsys, hns]
    have hcl := hcap_l l
    by_cases hl : l.1 < i
    · simp only [hl, ↓reduceDIte] at hcl ⊢
      by_cases hA : ⟨l.1, hl⟩ ∈ A
      · have h1 : 1 ≤ d (Fin.castLE hi ⟨l.1, hl⟩) := (Finset.mem_filter.mp hA).2
        simp only [A] at hA hcl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hA h] at hcl
        rw [min_eq_right h1]
        linarith
      · have hlt : d (Fin.castLE hi ⟨l.1, hl⟩) < 1 := by
          by_contra hge
          push Not at hge
          exact hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        simp only [A] at hA hcl
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA] at hcl
        rw [min_eq_left hlt.le]
        linarith
    · simp only [hl, ↓reduceDIte] at hcl ⊢
      linarith

end Helpers

/-! ### Section 6.4 (`n = k + i - 1`): Lemma 3, Lemma 4, Hypersimplex Lemma, Theorem 6 -/

section TightBoundaryPolytopes

/-- In the boundary regime `n + 1 = k + i` (`2 ≤ k`, `1 ≤ i ≤ k`), every demand vector in the
unit-capacity service rate region of `G_i(n, k)` has total rate at most `i`. -/
theorem sum_le_of_mem_serviceRateRegion_sub_one {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi1 : 1 ≤ i) (hi : i ≤ k) (hn : n + 1 = k + i)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ}
    (hd : d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1)) :
    ∑ j : Fin k, d j ≤ (i : ℝ) := by
  have hk : k ≤ n := by omega
  have hsub := serviceRateRegion_subset_maximalMatchingSimplex hM hk2 hi hk hd
  rw [mem_maximalMatchingSimplex_iff, maximalMatchingBound_of_lt (by omega)] at hsub
  exact hsub.2

/-- In `G_i(k + i - 1, k)` (`1 ≤ k`), the equality `∑ d = i` together with residual demand
`R ≤ 1` algebraically implies the node-capacity inequality of `\label{eq:n=k+i-1:successive}`. -/
lemma successiveTiling_nodeCap_of_rem_le_one {k i : ℕ} (hk1 : 1 ≤ k) (hi : i ≤ k) {d : Fin k → ℝ}
    (hsum : ∑ j : Fin k, d j = (i : ℝ))
    (hrem :
      let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
        Finset.univ
      ∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j ≤ 1) :
    let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
      Finset.univ
    (k : ℝ) * (∑ j ∈ A, (d (Fin.castLE hi j) - 1) +
        ∑ j : Fin k with i ≤ j.1, d j) +
      ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤ (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ) := by
  classical
  dsimp only at hrem ⊢
  let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
    Finset.univ
  have hsplit := sum_fin_split_partition hi A d
  have hA_sub : ∑ j ∈ A, (d (Fin.castLE hi j) - 1) =
      ∑ j ∈ A, d (Fin.castLE hi j) - (A.card : ℝ) := by
    simp [Finset.sum_sub_distrib]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  nlinarith

/-- Constructive successive-tiling achievability in `G_i(k + i - 1, k)`: any nonnegative demand
vector with total sum rate `∑ d = i` and remaining demand at most `1` belongs to
`serviceRateRegion (G_i(n, k)) 1`. Note that `successiveTiling_nodeCap_of_rem_le_one` deduces
the node-capacity inequality of `\label{eq:n=k+i-1:successive}` automatically from `hsum` and
`hrem`, generalizing Lemma 4 (`k ≥ 1`). -/
theorem successiveTiling_mem_serviceRateRegion {F : Type*} [Field F] {k n i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ k) (hn : n + 1 = k + i)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} (hd0 : ∀ j, 0 ≤ d j)
    (hsum : ∑ j : Fin k, d j = (i : ℝ))
    (hrem :
      let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
        Finset.univ
      ∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j ≤ 1) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) := by
  classical
  have hk : k ≤ n := by omega
  have hin : i ≤ n := hi.trans hk
  let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _)
    Finset.univ
  let B := Finset.univ \ A
  let R : ℝ := ∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j
  have hsplit := sum_fin_split_partition hi A d
  have hA_card : (A.card : ℝ) + (B.card : ℝ) = (i : ℝ) := by
    have hc : B.card + A.card = i := by
      simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hcR : (B.card : ℝ) + (A.card : ℝ) = (i : ℝ) := by exact_mod_cast hc
    linarith
  have hA_sub : ∑ j ∈ A, (d (Fin.castLE hi j) - 1) =
      ∑ j ∈ A, d (Fin.castLE hi j) - (A.card : ℝ) := by
    simp [Finset.sum_sub_distrib]
  have hB_sub : ∑ j ∈ B, (1 - d (Fin.castLE hi j)) =
      (B.card : ℝ) - ∑ j ∈ B, d (Fin.castLE hi j) := by
    simp [Finset.sum_sub_distrib]
  have hR_B : R = ∑ j ∈ B, (1 - d (Fin.castLE hi j)) := by
    dsimp only [R]; linarith
  have hB_pos : ∀ b ∈ B, 0 < 1 - d (Fin.castLE hi b) := fun b hb ↦ by
    have hnot : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hlt : d (Fin.castLE hi b) < 1 := by
      by_contra hge
      push Not at hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    linarith
  by_cases hR0 : R = 0
  · refine greedy_plus_nonsys_mem_serviceRateRegion (β := Empty) hi hk hM hd0
      (fun b ↦ Empty.elim b) (fun b ↦ Empty.elim b) (fun b ↦ Empty.elim b)
      (fun b ↦ Empty.elim b) (fun b ↦ Empty.elim b) (Or.inl hR0) (fun l ↦ ?_)
    change R * (0 : ℝ) ≤ _
    rw [mul_zero]
    split_ifs with hl hA
    · exact le_rfl
    · have hb : ⟨l.1, hl⟩ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩
      exact (hB_pos ⟨l.1, hl⟩ hb).le
    · exact zero_le_one
  · have hR_nonneg : 0 ≤ R := by
      rw [hR_B]
      exact Finset.sum_nonneg fun b hb ↦ (hB_pos b hb).le
    have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
    let P : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)
    have hP_card : P.card = k - 1 := by
      rw [card_filter_ge_fin n i hin]
      omega
    let T : ↥B → Finset (Fin n) := fun b ↦ insert (Fin.castLE hin b.1) P
    let wT : ↥B → ℝ := fun b ↦ (1 - d (Fin.castLE hi b.1)) / R
    refine greedy_plus_nonsys_mem_serviceRateRegion hi hk hM hd0 T wT
      (fun b ↦ ?_) (fun b a ha ↦ ?_) (fun b ↦ ?_) (Or.inr ?_) (fun l ↦ ?_)
    · have hnot : Fin.castLE hin b.1 ∉ P := fun hmem ↦ by
        have hge : i ≤ b.1.1 := (Finset.mem_filter.mp hmem).2
        omega
      rw [Finset.card_insert_of_notMem hnot, hP_card]
      omega
    · rw [Finset.mem_insert, not_or]
      refine ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩
      · have hval : a.1 = b.1.1 := by simpa using congrArg Fin.val heq
        have hab : a = b.1 := Fin.ext hval
        exact (Finset.mem_sdiff.mp b.2).2 (hab ▸ ha)
      · have hge : i ≤ a.1 := (Finset.mem_filter.mp hmem).2
        omega
    · exact div_nonneg (hB_pos b.1 b.2).le hR_pos.le
    · change ∑ b : ↥B, (fun x : Fin i ↦ (1 - d (Fin.castLE hi x)) / R) b.1 = 1
      rw [Finset.sum_coe_sort B (fun x ↦ (1 - d (Fin.castLE hi x)) / R), ← Finset.sum_div,
        ← hR_B, div_self hR_pos.ne']
    · change R * ∑ b : ↥B, (if l ∈ T b then wT b else 0) ≤ _
      by_cases hl : l.1 < i
      · simp only [hl, ↓reduceDIte]
        by_cases hA : ⟨l.1, hl⟩ ∈ A
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hA h]
          have hnot : ∀ b : ↥B, l ∉ T b := fun b hmem ↦ by
            rw [Finset.mem_insert] at hmem
            rcases hmem with rfl | hP
            · exact (Finset.mem_sdiff.mp b.2).2 hA
            · have hge := (Finset.mem_filter.mp hP).2
              omega
          simp [hnot]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA]
          let b₀ : ↥B := ⟨⟨l.1, hl⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩⟩
          rw [Finset.sum_eq_single b₀]
          · have hmem : l ∈ T b₀ := Finset.mem_insert_self _ _
            simp only [hmem, ↓reduceIte, wT]
            rw [mul_div_cancel₀ _ hR_pos.ne']
          · intro b _ hb
            have hnot : l ∉ T b := fun hmem ↦ by
              rw [Finset.mem_insert] at hmem
              rcases hmem with heq | hP
              · exact hb (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val heq.symm)))
              · have hge := (Finset.mem_filter.mp hP).2
                omega
            simp [hnot]
          · simp
      · simp only [hl, ↓reduceDIte]
        have hlP : l ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hl⟩
        have hmem : ∀ b : ↥B, l ∈ T b := fun b ↦ Finset.mem_insert_of_mem hlP
        have hsum_eq : ∑ b : ↥B, (if l ∈ T b then wT b else 0) =
            ∑ b : ↥B, (fun x : Fin i ↦ (1 - d (Fin.castLE hi x)) / R) b.1 :=
          Finset.sum_congr rfl fun b _ ↦ by simp [hmem b, wT]
        rw [hsum_eq, Finset.sum_coe_sort B (fun x ↦ (1 - d (Fin.castLE hi x)) / R),
          ← Finset.sum_div, ← hR_B, div_self hR_pos.ne', mul_one]
        exact hrem

/-- **Hypersimplex convex-hull lemma**: every vector `y : α → [0, 1]` on a finite type `α` with
integer coordinate sum `k` belongs to the convex hull of the indicator vectors of `k`-element
subsets of `α`. -/
theorem mem_convexHull_powersetCard_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) {y : α → ℝ} (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (hsum : ∑ a : α, y a = (k : ℝ)) :
    y ∈ convexHull ℝ
      ((((Finset.univ : Finset α).powersetCard k).image
        (fun T : Finset α ↦ fun a : α ↦ if a ∈ T then (1 : ℝ) else 0) :
        Finset (α → ℝ)) : Set (α → ℝ)) := by
  classical
  let S : (α → ℝ) → Finset α := fun f ↦ Finset.univ.filter (fun a ↦ 0 < f a ∧ f a < 1)
  suffices h : ∀ m : ℕ, ∀ f : α → ℝ, (S f).card = m →
      (∀ a, 0 ≤ f a ∧ f a ≤ 1) → ∑ a : α, f a = (k : ℝ) →
      f ∈ convexHull ℝ
        ((((Finset.univ : Finset α).powersetCard k).image
          (fun T : Finset α ↦ fun a : α ↦ if a ∈ T then (1 : ℝ) else 0) :
          Finset (α → ℝ)) : Set (α → ℝ)) from h (S y).card y rfl hy hsum
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hcard hf hsum_f
    by_cases hm0 : m = 0
    · subst hm0
      have hS_empty : S f = ∅ := Finset.card_eq_zero.mp hcard
      have h01 : ∀ a, f a = 0 ∨ f a = 1 := fun a ↦ by
        have hnot : ¬ (0 < f a ∧ f a < 1) := fun h ↦ by
          have hmem : a ∈ S f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hS_empty] at hmem
          exact Finset.notMem_empty a hmem
        rcases (hf a).1.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · right
          have hnotlt : ¬ f a < 1 := fun hlt ↦ hnot ⟨h0, hlt⟩
          exact le_antisymm (hf a).2 (le_of_not_gt hnotlt)
      let T : Finset α := Finset.univ.filter (fun a ↦ f a = 1)
      have hf_ind : f = fun a ↦ if a ∈ T then 1 else 0 := by
        ext a
        rcases h01 a with h0 | h1
        · have hnot : a ∉ T := fun h ↦ by
            have := (Finset.mem_filter.mp h).2
            linarith
          simp [h0, hnot]
        · have hmem : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          simp [h1, hmem]
      have hT_card : T.card = k := by
        have hsumT : ∑ a : α, f a = (T.card : ℝ) := by
          rw [hf_ind, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one]
        rw [hsumT] at hsum_f
        exact_mod_cast hsum_f
      refine subset_convexHull ℝ _ ?_
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩, hf_ind.symm⟩
    · have hS_pos : 0 < (S f).card := hcard.symm ▸ Nat.pos_of_ne_zero hm0
      have hS_ne : (S f).Nonempty := Finset.card_pos.mp hS_pos
      let T₁ : Finset α := Finset.univ.filter (fun a ↦ f a = 1)
      have hcompl : ∑ a ∈ Finset.univ \ S f, f a = (T₁.card : ℝ) := by
        have hsub : T₁ ⊆ Finset.univ \ S f := fun a ha ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hs ↦ by
            have h1 := (Finset.mem_filter.mp ha).2
            have hlt := (Finset.mem_filter.mp hs).2.2
            linarith⟩
        have hzero : ∀ a ∈ Finset.univ \ S f, a ∉ T₁ → f a = 0 := fun a ha haT ↦ by
          have hnotS : ¬ (0 < f a ∧ f a < 1) := fun h ↦
            (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne1 : f a ≠ 1 := fun h ↦ haT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rcases (hf a).1.eq_or_lt with h0 | h0
          · exact h0.symm
          · exfalso
            have hnotlt : ¬ f a < 1 := fun hlt ↦ hnotS ⟨h0, hlt⟩
            exact hne1 (le_antisymm (hf a).2 (le_of_not_gt hnotlt))
        rw [← Finset.sum_subset hsub hzero, Finset.sum_congr rfl fun a ha ↦
          (Finset.mem_filter.mp ha).2, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hS_sum : ∑ a ∈ S f, f a = (k : ℝ) - (T₁.card : ℝ) := by
        have hadd := Finset.sum_sdiff (Finset.subset_univ (S f)) (f := f)
        rw [hcompl, hsum_f] at hadd
        linarith
      have hS_gt : 0 < ∑ a ∈ S f, f a :=
        Finset.sum_pos (fun a ha ↦ (Finset.mem_filter.mp ha).2.1) hS_ne
      have hS_lt : ∑ a ∈ S f, f a < ((S f).card : ℝ) := by
        have h := Finset.sum_lt_sum_of_nonempty hS_ne
          (fun a ha ↦ (Finset.mem_filter.mp ha).2.2)
        simpa using h
      have hS_two : 2 ≤ (S f).card := by
        have h1 : (0 : ℤ) < (k : ℤ) - (T₁.card : ℤ) := by exact_mod_cast hS_sum ▸ hS_gt
        have h2 : (k : ℤ) - (T₁.card : ℤ) < ((S f).card : ℤ) := by
          exact_mod_cast hS_sum ▸ hS_lt
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (S f).card)
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      let t₁ : ℝ := min (1 - f u) (f v)
      let t₂ : ℝ := min (f u) (1 - f v)
      have ht₁ : 0 < t₁ := lt_min (by linarith) hv'.1
      have ht₂ : 0 < t₂ := lt_min hu'.1 (by linarith)
      let f₁ : α → ℝ := fun a ↦ f a + (if a = u then t₁ else 0) - (if a = v then t₁ else 0)
      let f₂ : α → ℝ := fun a ↦ f a - (if a = u then t₂ else 0) + (if a = v then t₂ else 0)
      have hf₁_bounds : ∀ a, 0 ≤ f₁ a ∧ f₁ a ≤ 1 := fun a ↦ by
        dsimp only [f₁]
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h huv, sub_zero]
          exact ⟨by linarith [hu'.1], by linarith [min_le_left (1 - f a) (f v)]⟩
        · by_cases hav : a = v
          · subst hav
            simp only [hau, ↓reduceIte, add_zero]
            exact ⟨by linarith [min_le_right (1 - f u) (f a)], by linarith [hv'.2]⟩
          · simp only [hau, hav, ↓reduceIte, add_zero, sub_zero]
            exact hf a
      have hf₂_bounds : ∀ a, 0 ≤ f₂ a ∧ f₂ a ≤ 1 := fun a ↦ by
        dsimp only [f₂]
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h huv, add_zero]
          exact ⟨by linarith [min_le_left (f a) (1 - f v)], by linarith [hu'.2]⟩
        · by_cases hav : a = v
          · subst hav
            simp only [hau, ↓reduceIte, sub_zero]
            exact ⟨by linarith [hv'.1], by linarith [min_le_right (f u) (1 - f a)]⟩
          · simp only [hau, hav, ↓reduceIte, sub_zero, add_zero]
            exact hf a
      have hf₁_sum : ∑ a : α, f₁ a = (k : ℝ) := by
        simp only [f₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        linarith
      have hf₂_sum : ∑ a : α, f₂ a = (k : ℝ) := by
        simp only [f₂, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        linarith
      have hS₁_sub : S f₁ ⊂ S f := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩
        · have ha' := (Finset.mem_filter.mp ha).2
          by_cases hau : a = u
          · exact hau ▸ hu
          · by_cases hav : a = v
            · exact hav ▸ hv
            · have hfa : f₁ a = f a := by simp [f₁, hau, hav]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa ▸ ha'⟩
        · rcases min_cases (1 - f u) (f v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hlt := (Finset.mem_filter.mp (heq ▸ hu)).2.2
            have hval : f₁ u = 1 := by simp [f₁, huv, t₁, hmin]
            linarith
          · have hgt := (Finset.mem_filter.mp (heq ▸ hv)).2.1
            have hval : f₁ v = 0 := by simp [f₁, huv.symm, t₁, hmin]
            linarith
      have hS₂_sub : S f₂ ⊂ S f := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩
        · have ha' := (Finset.mem_filter.mp ha).2
          by_cases hau : a = u
          · exact hau ▸ hu
          · by_cases hav : a = v
            · exact hav ▸ hv
            · have hfa : f₂ a = f a := by simp [f₂, hau, hav]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa ▸ ha'⟩
        · rcases min_cases (f u) (1 - f v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hgt := (Finset.mem_filter.mp (heq ▸ hu)).2.1
            have hval : f₂ u = 0 := by simp [f₂, huv, t₂, hmin]
            linarith
          · have hlt := (Finset.mem_filter.mp (heq ▸ hv)).2.2
            have hval : f₂ v = 1 := by simp [f₂, huv.symm, t₂, hmin]
            linarith
      have hmem₁ := ih (S f₁).card (hcard ▸ Finset.card_lt_card hS₁_sub) f₁ rfl hf₁_bounds hf₁_sum
      have hmem₂ := ih (S f₂).card (hcard ▸ Finset.card_lt_card hS₂_sub) f₂ rfl hf₂_bounds hf₂_sum
      let c₁ : ℝ := t₂ / (t₁ + t₂)
      let c₂ : ℝ := t₁ / (t₁ + t₂)
      have hden : 0 < t₁ + t₂ := add_pos ht₁ ht₂
      have hcomb : c₁ • f₁ + c₂ • f₂ = f := by
        ext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, c₁, c₂]
        by_cases hau : a = u
        · subst hau
          simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
          field_simp [hden.ne']; ring
        · by_cases hav : a = v
          · subst hav
            simp only [hau, ↓reduceIte]
            field_simp [hden.ne']; ring
          · simp only [hau, hav, ↓reduceIte]
            field_simp [hden.ne']; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hmem₁ hmem₂
        (div_nonneg ht₂.le hden.le) (div_nonneg ht₁.le hden.le)
        (by dsimp only [c₁, c₂]; field_simp [hden.ne']; ring)

/-- Explicit hypersimplex weight extraction: any `y : α → [0, 1]` with `∑ a, y a = k` is a
convex combination of `k`-element subset indicators with nonnegative weights summing to `1`. -/
theorem exists_powersetCard_weights_of_sum_eq {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) {y : α → ℝ} (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (hsum : ∑ a : α, y a = (k : ℝ)) :
    ∃ w : Finset α → ℝ,
      (∀ T ∈ (Finset.univ : Finset α).powersetCard k, 0 ≤ w T) ∧
      ∑ T ∈ (Finset.univ : Finset α).powersetCard k, w T = 1 ∧
      ∀ a : α, ∑ T ∈ (Finset.univ : Finset α).powersetCard k with a ∈ T, w T = y a := by
  classical
  let ind : Finset α → (α → ℝ) := fun T a ↦ if a ∈ T then 1 else 0
  have hind_inj : Function.Injective ind := fun T₁ T₂ h ↦ by
    ext a
    have ha := congrFun h a
    by_cases h1 : a ∈ T₁ <;> by_cases h2 : a ∈ T₂ <;> simp [ind, h1, h2] at ha ⊢
  let P : Finset (Finset α) := Finset.univ.powersetCard k
  have hch := mem_convexHull_powersetCard_indicator k hy hsum
  rw [Finset.mem_convexHull'] at hch
  obtain ⟨w', hw'0, hw'sum, hw'eq⟩ := hch
  let w : Finset α → ℝ := fun T ↦ w' (ind T)
  refine ⟨w, fun T hT ↦ hw'0 (ind T) (Finset.mem_image_of_mem ind hT), ?_, fun a ↦ ?_⟩
  · rw [← hw'sum, Finset.sum_image (fun T₁ _ T₂ _ h ↦ hind_inj h)]
  · have ha := congrFun hw'eq a
    rw [Finset.sum_image (fun T₁ _ T₂ _ h ↦ hind_inj h)] at ha
    rw [← ha, Finset.sum_filter]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind, w]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> ring

/-- **Polytope characterization of `S_i(k + i - 1, k)`**: for `2 ≤ k`, `1 ≤ i ≤ k`, and
`n + 1 = k + i`, a demand vector `d` lies in `serviceRateRegion (G_i(n, k)) 1` iff `d` is
nonnegative, has sum rate at most `i`, and satisfies the node-capacity inequality at the
systematic threshold set `A = {j : Fin i | 1 ≤ d j}`. -/
theorem serviceRateRegion_iff_of_add_one_eq {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi1 : 1 ≤ i) (hi : i ≤ k) (hn : n + 1 = k + i)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ (∑ j : Fin k, d j ≤ (i : ℝ)) ∧
        let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j))
          (Classical.decPred _) Finset.univ
        (k : ℝ) * (∑ j ∈ A, (d (Fin.castLE hi j) - 1) +
            ∑ j : Fin k with i ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤ (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ) := by
  classical
  have hk : k ≤ n := by omega
  have hin : i ≤ n := hi.trans hk
  constructor
  · intro hd
    refine ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd,
      sum_le_of_mem_serviceRateRegion_sub_one hk2 hi1 hi hn hM hd, ?_⟩
    dsimp only
    let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j))
      (Classical.decPred _) Finset.univ
    have hb := sharp_capacity_bound_mdsInterpMatrix hM hi hk hd A
    have hn_real : (n : ℝ) = (k : ℝ) + (i : ℝ) - 1 := by
      have h1 : (n : ℝ) + 1 = (k : ℝ) + (i : ℝ) := by exact_mod_cast hn
      linarith
    have hA_sub : ∑ j ∈ A, (d (Fin.castLE hi j) - 1) =
        ∑ j ∈ A, d (Fin.castLE hi j) - (A.card : ℝ) := by
      simp [Finset.sum_sub_distrib]
    rw [hA_sub]
    rw [hn_real] at hb
    linarith
  · rintro ⟨hd0, hdsum, hcap⟩
    dsimp only at hcap
    let A := @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j))
      (Classical.decPred _) Finset.univ
    let B := Finset.univ \ A
    let R : ℝ := ∑ j ∈ A, (d (Fin.castLE hi j) - 1) + ∑ j : Fin k with i ≤ j.1, d j
    have hsplit := sum_fin_split_partition hi A d
    have hA_card : (A.card : ℝ) + (B.card : ℝ) = (i : ℝ) := by
      have hc : B.card + A.card = i := by
        simpa [B] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      have hcR : (B.card : ℝ) + (A.card : ℝ) = (i : ℝ) := by exact_mod_cast hc
      linarith
    have hA_sub : ∑ j ∈ A, (d (Fin.castLE hi j) - 1) =
        ∑ j ∈ A, d (Fin.castLE hi j) - (A.card : ℝ) := by
      simp [Finset.sum_sub_distrib]
    have hB_sub : ∑ j ∈ B, (1 - d (Fin.castLE hi j)) =
        (B.card : ℝ) - ∑ j ∈ B, d (Fin.castLE hi j) := by
      simp [Finset.sum_sub_distrib]
    have hB_pos : ∀ b ∈ B, 0 < 1 - d (Fin.castLE hi b) := fun b hb ↦ by
      have hnot : b ∉ A := (Finset.mem_sdiff.mp hb).2
      have hlt : d (Fin.castLE hi b) < 1 := by
        by_contra hge
        push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      linarith
    have hR_nonneg : 0 ≤ R := add_nonneg
      (Finset.sum_nonneg fun a ha ↦ by
        have h1 : 1 ≤ d (Fin.castLE hi a) := (Finset.mem_filter.mp ha).2
        linarith)
      (Finset.sum_nonneg fun j _ ↦ hd0 j)
    by_cases hR0 : R = 0
    · refine greedy_plus_nonsys_mem_serviceRateRegion (β := Empty) hi hk hM hd0
        (fun b ↦ Empty.elim b) (fun b ↦ Empty.elim b) (fun b ↦ Empty.elim b)
        (fun b ↦ Empty.elim b) (fun b ↦ Empty.elim b) (Or.inl hR0) (fun l ↦ ?_)
      change R * (0 : ℝ) ≤ _
      rw [mul_zero]
      split_ifs with hl hA
      · exact le_rfl
      · have hb : ⟨l.1, hl⟩ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩
        exact (hB_pos ⟨l.1, hl⟩ hb).le
      · exact zero_le_one
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      let P : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)
      have hP_card : P.card = k - 1 := by
        rw [card_filter_ge_fin n i hin]
        omega
      let V_rem : Finset (Fin n) :=
        B.map ⟨Fin.castLE hin, Fin.castLE_injective hin⟩ ∪ P
      have hdisj_BP : Disjoint (B.map ⟨Fin.castLE hin, Fin.castLE_injective hin⟩) P := by
        rw [Finset.disjoint_left]
        intro l hlB hlP
        rcases Finset.mem_map.mp hlB with ⟨b, _, rfl⟩
        have hge : i ≤ b.1 := (Finset.mem_filter.mp hlP).2
        omega
      let cap : Fin n → ℝ := fun l ↦
        if hl : l.1 < i then
          (if ⟨l.1, hl⟩ ∈ A then 0 else 1 - d (Fin.castLE hi ⟨l.1, hl⟩))
        else 1
      have hcap_mem : ∀ l ∈ V_rem, 0 < cap l ∧ cap l ≤ 1 := fun l hl ↦ by
        rcases Finset.mem_union.mp hl with hlB | hlP
        · rcases Finset.mem_map.mp hlB with ⟨b, hb, rfl⟩
          change 0 < cap (Fin.castLE hin b) ∧ cap (Fin.castLE hin b) ≤ 1
          have hnot : b ∉ A := (Finset.mem_sdiff.mp hb).2
          have hlt : (Fin.castLE hin b).1 < i := b.2
          have hfin : (⟨(Fin.castLE hin b).1, hlt⟩ : Fin i) = b := Fin.ext rfl
          have hcap_eq : cap (Fin.castLE hin b) = 1 - d (Fin.castLE hi b) := by
            dsimp only [cap]
            simp only [hlt, ↓reduceDIte, hfin, hnot, ↓reduceIte]
          rw [hcap_eq]
          exact ⟨hB_pos b hb, by linarith [hd0 (Fin.castLE hi b)]⟩
        · have hge : i ≤ l.1 := (Finset.mem_filter.mp hlP).2
          have hnot : ¬ l.1 < i := Nat.not_lt.mpr hge
          simp [cap, hnot]
      have hnotV_mem : ∀ a ∈ A, Fin.castLE hin a ∉ V_rem := fun a ha hmem ↦ by
        rcases Finset.mem_union.mp hmem with hB | hP
        · rcases Finset.mem_map.mp hB with ⟨b, hb, heq⟩
          have hval : b.1 = a.1 := by simpa using congrArg Fin.val heq
          have hab : b = a := Fin.ext hval
          exact (Finset.mem_sdiff.mp hb).2 (hab ▸ ha)
        · have hge : i ≤ a.1 := (Finset.mem_filter.mp hP).2
          omega
      let u : Fin n → ℝ := fun l ↦ min (cap l) R
      have hu_pos : ∀ l ∈ V_rem, 0 < u l := fun l hl ↦
        lt_min (hcap_mem l hl).1 hR_pos
      have hu_le_cap : ∀ l, u l ≤ cap l := fun l ↦ min_le_left _ _
      have hu_le_R : ∀ l, u l ≤ R := fun l ↦ min_le_right _ _
      let S_u : ℝ := ∑ l ∈ V_rem, u l
      have hS_u_split :
          S_u = (∑ b ∈ B, min (1 - d (Fin.castLE hi b)) R) + ((k : ℝ) - 1) * min 1 R := by
        dsimp only [S_u]
        rw [Finset.sum_union hdisj_BP, Finset.sum_map]
        congr 1
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          change u (Fin.castLE hin b) = min (1 - d (Fin.castLE hi b)) R
          have hnot : b ∉ A := (Finset.mem_sdiff.mp hb).2
          have hlt : (Fin.castLE hin b).1 < i := b.2
          have hfin : (⟨(Fin.castLE hin b).1, hlt⟩ : Fin i) = b := Fin.ext rfl
          dsimp only [u, cap]
          simp only [hlt, ↓reduceDIte, hfin, hnot, ↓reduceIte]
        · have hconst : ∑ l ∈ P, u l = ∑ _l ∈ P, min 1 R := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hge : i ≤ l.1 := (Finset.mem_filter.mp hl).2
            simp [u, cap, Nat.not_lt.mpr hge]
          rw [hconst, Finset.sum_const, hP_card, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hkR_le : (k : ℝ) * R ≤ S_u := by
        rw [hS_u_split]
        by_cases hR1 : R ≤ 1
        · rw [min_eq_right hR1]
          have hR_le_B : R ≤ ∑ b ∈ B, min (1 - d (Fin.castLE hi b)) R := by
            by_cases hex : ∃ b₀ ∈ B, R ≤ 1 - d (Fin.castLE hi b₀)
            · rcases hex with ⟨b₀, hb₀, hle⟩
              calc R = min (1 - d (Fin.castLE hi b₀)) R := (min_eq_right hle).symm
                _ ≤ ∑ b ∈ B, min (1 - d (Fin.castLE hi b)) R :=
                    Finset.single_le_sum (fun b hb ↦ le_min (hB_pos b hb).le hR_pos.le) hb₀
            · push Not at hex
              have hsumB : ∑ b ∈ B, min (1 - d (Fin.castLE hi b)) R =
                  ∑ b ∈ B, (1 - d (Fin.castLE hi b)) :=
                Finset.sum_congr rfl fun b hb ↦ min_eq_left (hex b hb).le
              rw [hsumB]
              dsimp only [R]
              linarith
          linarith
        · push Not at hR1
          rw [min_eq_left hR1.le]
          have hsumB : ∑ b ∈ B, min (1 - d (Fin.castLE hi b)) R =
              ∑ b ∈ B, (1 - d (Fin.castLE hi b)) :=
            Finset.sum_congr rfl fun b hb ↦
              min_eq_left (by linarith [hd0 (Fin.castLE hi b)])
          rw [hsumB]
          dsimp only [R] at hcap ⊢
          linarith
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hS_u_pos : 0 < S_u := lt_of_lt_of_le (mul_pos hkpos hR_pos) hkR_le
      let y : ↥V_rem → ℝ := fun v ↦ (k : ℝ) * u v.1 / S_u
      have hy_bounds : ∀ v : ↥V_rem, 0 ≤ y v ∧ y v ≤ 1 := fun v ↦ by
        refine ⟨div_nonneg (mul_nonneg hkpos.le (hu_pos v.1 v.2).le) hS_u_pos.le, ?_⟩
        rw [div_le_one hS_u_pos]
        exact (mul_le_mul_of_nonneg_left (hu_le_R v.1) hkpos.le).trans hkR_le
      have hy_sum : ∑ v : ↥V_rem, y v = (k : ℝ) := by
        calc ∑ v : ↥V_rem, (k : ℝ) * u v.1 / S_u
            = ((k : ℝ) / S_u) * ∑ v : ↥V_rem, u v.1 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ = ((k : ℝ) / S_u) * S_u := by
              rw [Finset.sum_coe_sort V_rem u]
          _ = (k : ℝ) := div_mul_cancel₀ _ hS_u_pos.ne'
      obtain ⟨w, hw0, hwsum, hw_deg⟩ := exists_powersetCard_weights_of_sum_eq k hy_bounds hy_sum
      let P_k := (Finset.univ : Finset ↥V_rem).powersetCard k
      let T_map : ↥P_k → Finset (Fin n) := fun S ↦ S.1.map ⟨Subtype.val, Subtype.coe_injective⟩
      let wT : ↥P_k → ℝ := fun S ↦ w S.1
      refine greedy_plus_nonsys_mem_serviceRateRegion hi hk hM hd0 T_map wT
        (fun S ↦ ?_) (fun S a ha lmem ↦ ?_) (fun S ↦ hw0 S.1 S.2) (Or.inr ?_) (fun l ↦ ?_)
      · rw [Finset.card_map, (Finset.mem_powersetCard.mp S.2).2]
      · rcases Finset.mem_map.mp lmem with ⟨v, _, heq⟩
        exact hnotV_mem a ha (heq ▸ v.2)
      · rw [Finset.sum_coe_sort P_k w]
        exact hwsum
      · change R * ∑ S : ↥P_k, (if l ∈ T_map S then wT S else 0) ≤ cap l
        by_cases hl : l ∈ V_rem
        · let v₀ : ↥V_rem := ⟨l, hl⟩
          have hsum_eq : ∑ S : ↥P_k, (if l ∈ T_map S then wT S else 0) = y v₀ := by
            have hif : ∀ S : ↥P_k,
                (if l ∈ T_map S then wT S else 0) = if v₀ ∈ S.1 then w S.1 else 0 := fun S ↦ by
              have hm : l ∈ T_map S ↔ v₀ ∈ S.1 := by
                rw [Finset.mem_map]
                exact ⟨fun ⟨v, hv, hvl⟩ ↦ (show v₀ = v from Subtype.ext hvl.symm) ▸ hv,
                  fun hv ↦ ⟨v₀, hv, rfl⟩⟩
              simp [hm, wT]
            simp_rw [hif, Finset.sum_coe_sort P_k (fun S ↦ if v₀ ∈ S then w S else 0),
              ← Finset.sum_filter]
            exact hw_deg v₀
          rw [hsum_eq]
          have hmul : R * y v₀ ≤ u l := by
            dsimp only [y, v₀]
            have heq : R * ((k : ℝ) * u l / S_u) = ((k : ℝ) * R / S_u) * u l := by ring
            have hfac : (k : ℝ) * R / S_u ≤ 1 := (div_le_one hS_u_pos).mpr hkR_le
            rw [heq]
            calc ((k : ℝ) * R / S_u) * u l
                ≤ 1 * u l := mul_le_mul_of_nonneg_right hfac (hu_pos l hl).le
              _ = u l := one_mul _
          exact hmul.trans (hu_le_cap l)
        · have hnot : ∀ S : ↥P_k, l ∉ T_map S := fun S hmem ↦ by
            rcases Finset.mem_map.mp hmem with ⟨v, _, rfl⟩
            exact hl v.2
          simp only [hnot, ↓reduceIte, Finset.sum_const_zero, mul_zero]
          dsimp only [cap]
          split_ifs with hlt hA
          · exact le_rfl
          · exfalso
            apply hl
            exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨⟨l.1, hlt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩, Fin.ext rfl⟩)
          · exact zero_le_one

/-- Universal-subset form of the polytope characterization of `S_i(k + i - 1, k)`: the node-capacity
inequality holds at the threshold set `A = {j | 1 ≤ d j}` iff it holds for all `A : Finset (Fin i)`.
-/
theorem serviceRateRegion_iff_of_add_one_eq_forall {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi1 : 1 ≤ i) (hi : i ≤ k) (hn : n + 1 = k + i)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ (∑ j : Fin k, d j ≤ (i : ℝ)) ∧
        ∀ A : Finset (Fin i),
          (k : ℝ) * (∑ j ∈ A, (d (Fin.castLE hi j) - 1) +
              ∑ j : Fin k with i ≤ j.1, d j) +
            ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤ (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ) := by
  have hk : k ≤ n := by omega
  constructor
  · intro hd
    refine ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd,
      sum_le_of_mem_serviceRateRegion_sub_one hk2 hi1 hi hn hM hd, fun A ↦ ?_⟩
    have hb := sharp_capacity_bound_mdsInterpMatrix hM hi hk hd A
    have hn_real : (n : ℝ) = (k : ℝ) + (i : ℝ) - 1 := by
      have h1 : (n : ℝ) + 1 = (k : ℝ) + (i : ℝ) := by exact_mod_cast hn
      linarith
    have hA_sub : ∑ j ∈ A, (d (Fin.castLE hi j) - 1) =
        ∑ j ∈ A, d (Fin.castLE hi j) - (A.card : ℝ) := by
      simp [Finset.sum_sub_distrib]
    rw [hA_sub]
    rw [hn_real] at hb
    linarith
  · rintro ⟨hd0, hdsum, hforall⟩
    exact (serviceRateRegion_iff_of_add_one_eq hk2 hi1 hi hn hM).mpr ⟨hd0, hdsum, hforall _⟩

end TightBoundaryPolytopes

/-! ### Concrete `G_3(5, 3)` examples over `ZMod 11` (Figures 7 and 8 right) -/

section ConcreteExamples

local instance instFactPrime11TB : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Successive-tiling feasibility for `d = ![19 / 10, 6 / 10, 5 / 10]` in `G_3(5, 3)` over any
field `F`. -/
theorem mem_serviceRateRegion_G353_figureSeven {F : Type*} [Field F]
    {M : Matrix (Fin 3) (Fin (3 + 5)) F} (hM : IsSystematicMDSMatrix M) :
    let G := mdsInterpMatrix M 3 (le_refl 3)
    let d : Fin 3 → ℝ := ![19 / 10, 6 / 10, 5 / 10]
    let A := @Finset.filter (Fin 3) (fun j ↦ 1 ≤ d (Fin.castLE (le_refl 3) j))
      (Classical.decPred _) Finset.univ
    let B := Finset.univ \ A
    A = {0} ∧ B = {1, 2} ∧
      ∑ j : Fin 3, d j = 3 ∧
      ∑ j ∈ B, (1 - d (Fin.castLE (le_refl 3) j)) = 9 / 10 ∧
      ∑ j ∈ B, (1 - d (Fin.castLE (le_refl 3) j)) < 1 ∧
      d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  classical
  dsimp only
  let d : Fin 3 → ℝ := ![19 / 10, 6 / 10, 5 / 10]
  let A := @Finset.filter (Fin 3) (fun j ↦ 1 ≤ d (Fin.castLE (le_refl 3) j))
    (Classical.decPred _) Finset.univ
  let B := Finset.univ \ A
  have hA : A = {0} := by
    ext j
    fin_cases j <;> simp [A, d] <;> norm_num
  have hB : B = {1, 2} := by
    ext j
    rw [Finset.mem_sdiff, hA]
    fin_cases j <;> simp
  have hsum : ∑ j : Fin 3, d j = 3 := by
    rw [Fin.sum_univ_three]
    norm_num [d]
  have hB_sum : ∑ j ∈ B, (1 - d (Fin.castLE (le_refl 3) j)) = 9 / 10 := by
    rw [hB, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [d]
  have hB_lt : ∑ j ∈ B, (1 - d (Fin.castLE (le_refl 3) j)) < 1 := by
    rw [hB_sum]; norm_num
  have hrem_eq : ∑ j ∈ A, (d (Fin.castLE (le_refl 3) j) - 1) +
      ∑ j : Fin 3 with 3 ≤ j.1, d j = 9 / 10 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ j.1) = ∅ := by decide
    rw [hA, hfilt, Finset.sum_singleton, Finset.sum_empty, add_zero]
    norm_num [d]
  have hmem := successiveTiling_mem_serviceRateRegion (k := 3) (n := 5) (i := 3)
    (by decide) (le_refl 3) (by decide) hM
    (fun j ↦ by fin_cases j <;> norm_num [d]) hsum (by linarith [hrem_eq])
  exact ⟨hA, hB, hsum, hB_sum, hB_lt, hmem⟩

/-- Concrete successive-tiling instance in `G_3(5, 3)` over `ZMod 11` (`11 ≥ 9`):
`d = ![19 / 10, 6 / 10, 5 / 10]` satisfies `∑ d = 3`, has remaining demand `9 / 10 < 1`, and lies
in `serviceRateRegion (G_3(5, 3)) 1`. -/
theorem figureSeven_successive_tiling :
    3 + 5 + 1 ≤ Fintype.card (ZMod 11) ∧
    ∃ M : Matrix (Fin 3) (Fin (3 + 5)) (ZMod 11), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 3 (le_refl 3)
      let d : Fin 3 → ℝ := ![19 / 10, 6 / 10, 5 / 10]
      let A := @Finset.filter (Fin 3) (fun j ↦ 1 ≤ d (Fin.castLE (le_refl 3) j))
        (Classical.decPred _) Finset.univ
      let B := Finset.univ \ A
      A = {0} ∧ B = {1, 2} ∧
        ∑ j : Fin 3, d j = 3 ∧
        ∑ j ∈ B, (1 - d (Fin.castLE (le_refl 3) j)) = 9 / 10 ∧
        ∑ j ∈ B, (1 - d (Fin.castLE (le_refl 3) j)) < 1 ∧
        d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  have hcard : 3 + 5 + 1 ≤ Fintype.card (ZMod 11) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 11) (k := 3) (n := 5)
    (by decide) (by decide)
  exact ⟨hcard, M, hM, mem_serviceRateRegion_G353_figureSeven hM⟩

/-- Explicit half-space characterization of `S_3(5, 3)` for any systematic MDS matrix `M`. -/
theorem serviceRateRegion_G353_iff {F : Type*} [Field F]
    {M : Matrix (Fin 3) (Fin (3 + 5)) F} (hM : IsSystematicMDSMatrix M) (d : Fin 3 → ℝ) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M 3 (le_refl 3)) (fun _ ↦ 1) ↔
      (∀ j : Fin 3, 0 ≤ d j) ∧
        d 0 + d 1 + d 2 ≤ 3 ∧
        3 * d 0 + d 1 + d 2 ≤ 7 ∧
        3 * d 1 + d 0 + d 2 ≤ 7 ∧
        3 * d 2 + d 0 + d 1 ≤ 7 := by
  classical
  rw [serviceRateRegion_iff_of_add_one_eq_forall (k := 3) (n := 5) (i := 3)
    (by decide) (by decide) (le_refl 3) (by decide) hM]
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ j.1) = ∅ := by decide
  have hsum_A : ∀ (A : Finset (Fin 3)) (f : Fin 3 → ℝ),
      ∑ j ∈ A, f j =
        (if (0 : Fin 3) ∈ A then f 0 else 0) +
          (if (1 : Fin 3) ∈ A then f 1 else 0) +
          (if (2 : Fin 3) ∈ A then f 2 else 0) := fun A f ↦ by
    calc ∑ j ∈ A, f j
        = ∑ j ∈ Finset.univ ∩ A, f j := by rw [Finset.univ_inter]
      _ = ∑ j : Fin 3, if j ∈ A then f j else 0 := (Finset.sum_ite_mem Finset.univ A f).symm
      _ = _ := by rw [Fin.sum_univ_three]
  have hcard_A : ∀ A : Finset (Fin 3),
      (A.card : ℝ) =
        (if (0 : Fin 3) ∈ A then 1 else 0) +
          (if (1 : Fin 3) ∈ A then 1 else 0) +
          (if (2 : Fin 3) ∈ A then 1 else 0) := fun A ↦ by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using hsum_A A (fun _ ↦ (1 : ℝ))
  constructor
  · rintro ⟨hd0, hdsum, hforall⟩
    rw [Fin.sum_univ_three] at hdsum
    refine ⟨hd0, hdsum, ?_, ?_, ?_⟩
    · have h0 := hforall {0}
      rw [hfilt, Finset.sum_empty, add_zero, hsum_A, hsum_A, hcard_A] at h0
      norm_num at h0
      linarith
    · have h1 := hforall {1}
      rw [hfilt, Finset.sum_empty, add_zero, hsum_A, hsum_A, hcard_A] at h1
      norm_num at h1
      linarith
    · have h2 := hforall {2}
      rw [hfilt, Finset.sum_empty, add_zero, hsum_A, hsum_A, hcard_A] at h2
      norm_num at h2
      linarith
  · rintro ⟨hd0, hdsum, h0, h1, h2⟩
    refine ⟨hd0, ?_, fun A ↦ ?_⟩
    · rw [Fin.sum_univ_three]; exact hdsum
    · rw [hfilt, Finset.sum_empty, add_zero, hsum_A, hsum_A, hcard_A]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Fin.castLE_refl]
      by_cases c0 : (0 : Fin 3) ∈ A <;> by_cases c1 : (1 : Fin 3) ∈ A <;>
        by_cases c2 : (2 : Fin 3) ∈ A <;> simp [c0, c1, c2] <;>
        linarith [hd0 0, hd0 1, hd0 2]

/-- Redundancy of the three `3 (d a + d b) + d c ≤ 9` inequalities under nonnegativity and
`d 0 + d 1 + d 2 ≤ 3`. -/
theorem figureEight_right_redundant_ineqs {d : Fin 3 → ℝ}
    (hd0 : ∀ j : Fin 3, 0 ≤ d j) (hsum : d 0 + d 1 + d 2 ≤ 3) :
    3 * (d 0 + d 1) + d 2 ≤ 9 ∧
      3 * (d 0 + d 2) + d 1 ≤ 9 ∧
      3 * (d 1 + d 2) + d 0 ≤ 9 := by
  have h0 := hd0 0
  have h1 := hd0 1
  have h2 := hd0 2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete polytope characterization of `S_3(5, 3)` over `ZMod 11` (`11 ≥ 9`): explicit
minimal half-space description, redundancy of the three `3 (d a + d b) + d c ≤ 9` constraints,
and membership of all 10 extreme vertices in `serviceRateRegion (G_3(5, 3)) 1`. -/
theorem figureEight_right_G353 :
    3 + 5 + 1 ≤ Fintype.card (ZMod 11) ∧
    ∃ M : Matrix (Fin 3) (Fin (3 + 5)) (ZMod 11), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 3 (le_refl 3)
      (∀ d : Fin 3 → ℝ, d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ↔
        (∀ j : Fin 3, 0 ≤ d j) ∧
          d 0 + d 1 + d 2 ≤ 3 ∧
          3 * d 0 + d 1 + d 2 ≤ 7 ∧
          3 * d 1 + d 0 + d 2 ≤ 7 ∧
          3 * d 2 + d 0 + d 1 ≤ 7) ∧
      (∀ d : Fin 3 → ℝ, (∀ j : Fin 3, 0 ≤ d j) → d 0 + d 1 + d 2 ≤ 3 →
        3 * (d 0 + d 1) + d 2 ≤ 9 ∧
          3 * (d 0 + d 2) + d 1 ≤ 9 ∧
          3 * (d 1 + d 2) + d 0 ≤ 9) ∧
      (![0, 0, 0] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![7 / 3, 0, 0] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![0, 7 / 3, 0] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![0, 0, 7 / 3] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![2, 1, 0] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![2, 0, 1] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![1, 2, 0] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![1, 0, 2] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![0, 2, 1] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![0, 1, 2] : Fin 3 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  have hcard : 3 + 5 + 1 ≤ Fintype.card (ZMod 11) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 11) (k := 3) (n := 5)
    (by decide) (by decide)
  have hiff := serviceRateRegion_G353_iff hM
  refine ⟨hcard, M, hM, hiff, fun d hd0 hsum ↦ figureEight_right_redundant_ineqs hd0 hsum,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (hiff _).mpr ⟨fun j ↦ by fin_cases j <;> norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩

end ConcreteExamples

end Papers.arxiv_2504_17244
