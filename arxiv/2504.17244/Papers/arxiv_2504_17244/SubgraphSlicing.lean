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
# Subgraph Slicing and the `n ≥ k + i` Service Rate Region Polytope

This module formalizes Sections 6.1 and 6.2 of Ly and Soljanin (*Service Rate Regions of MDS
Codes & Fractional Matchings in Quasi-uniform Hypergraphs*, `arXiv:2504.17244v2`) under standard
Lean axioms:

- A general inductive `k`-subset slicing construction (`exists_kSubset_weight_eq_capacities`) that
  saturates heterogeneous vertex capacities dominated by `u` on a `k`-element core `P`.
- Theorem 3 (`subgraphSlicing_achievable`): achievability of the
  repaired capacity bound whenever `k ≤ n - i` (`k + i ≤ n`), together with the equality-case
  perfect matching theorem (`subgraphSlicing_perfect_of_eq`) saturating every server vertex and
  achieving perfection on `TauCeti.recoveryHypergraph` (and on `auxRecoveryHypergraph` whenever
  all systematic coordinates satisfy `1 ≤ d j`).
- Remark 6 (`remarkSix_generalBound_iff`, `remarkSix_systematic_sum_iff`), Figure 6
  (`figureSix_slicing_witness`, `G_3(6, 3)` over `ZMod 11`),
  and Figure 5 (`example_six_three_srr_simplex`, `S_0(6, 3)` over `ZMod 11`).
- Theorem 4 (`serviceRateRegion_iff_of_add_le`),
  Remark 7 (`serviceRateRegion_iff_of_two_mul_le`), and the systematic constraint-count reduction
  (`serviceRateRegion_systematic_eq_nonempty_subsets`,
  `systematic_constraint_count_and_redundancy`) showing why `2^k + k - 1` constraints suffice
  for `S_k(n, k)` when `2 * k ≤ n`.

## Formalization Notes

None new in this module (using the repaired right-hand side `n + |A| * (k - 1)` from
`Errata.lean`, and clarifying at `i = k` that the `A = Finset.univ` inequality implies the
`A = ∅` inequality).
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

local instance instFactPrime11SS : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Reusable `k`-subset slicing construction -/

section SlicingEngine

private lemma exists_kSubset_weight_eq_capacities_aux {n k : ℕ} (hk : 1 ≤ k)
    (P : Finset (Fin n)) (hPk : k ≤ P.card) :
    ∀ (N : ℕ) (c : Fin n → ℝ) (u : ℝ),
      (@Finset.filter (Fin n) (fun l ↦ 0 < c l) (Classical.decPred _) Finset.univ).card = N →
      0 ≤ u →
      (∀ l ∈ P, c l = u) →
      (∀ l, 0 ≤ c l ∧ c l ≤ u) →
      ∃ w : Finset (Fin n) → ℝ,
        (∀ R, 0 ≤ w R) ∧
        (∀ R, w R ≠ 0 → R.card = k ∧
          R ⊆ @Finset.filter (Fin n) (fun l ↦ 0 < c l) (Classical.decPred _) Finset.univ) ∧
        (∀ l, ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k with l ∈ R, w R = c l) ∧
        ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k, w R = (∑ l : Fin n, c l) / k := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c u hN hu hP hc
    by_cases hu0 : u = 0
    · have hc0 : ∀ l, c l = 0 := fun l ↦ le_antisymm ((hc l).2.trans_eq hu0) (hc l).1
      exact ⟨0, fun _ ↦ le_rfl, fun _ h ↦ absurd rfl h,
        fun l ↦ by simp [hc0 l], by simp [hc0]⟩
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      let V : Finset (Fin n) :=
        @Finset.filter (Fin n) (fun l ↦ 0 < c l) (Classical.decPred _) Finset.univ
      have hPV : P ⊆ V := fun l hl ↦
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, (hP l hl).symm ▸ hu_pos⟩
      have hkV : k ≤ V.card := hPk.trans (Finset.card_le_card hPV)
      have hV_ne : V.Nonempty := Finset.card_pos.mp (by omega)
      let m : ℝ := (V.image c).min' (hV_ne.image c)
      obtain ⟨l₀, hl₀V, hl₀m⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (V.image c) (hV_ne.image c))
      have hm_pos : 0 < m := by
        dsimp only [m]
        rw [← hl₀m]
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hl₀V).2
      have hm_le : ∀ l ∈ V, m ≤ c l := fun l hl ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem c hl)
      obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have hmu : m ≤ u := (hm_le p (hPV hpP)).trans (hP p hpP).le
      let denom : ℕ := (V.card - 1).choose (k - 1)
      have hdenom_pos : 0 < denom := Nat.choose_pos (by omega)
      have hdenom_ne : (denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_pos.ne'
      let w_slice : Finset (Fin n) → ℝ :=
        fun R ↦ if R ∈ V.powersetCard k then m / (denom : ℝ) else 0
      have hw_slice_nonneg : ∀ R, 0 ≤ w_slice R := fun R ↦ by
        dsimp only [w_slice]; split_ifs <;> positivity
      have hw_slice_supp : ∀ R, w_slice R ≠ 0 → R.card = k ∧ R ⊆ V := fun R hR ↦ by
        dsimp only [w_slice] at hR
        by_cases hRV : R ∈ V.powersetCard k
        · exact (Finset.mem_powersetCard.mp hRV).symm
        · simp [hRV] at hR
      have hw_slice_load : ∀ l : Fin n,
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k with l ∈ R, w_slice R =
            if l ∈ V then m else 0 := fun l ↦ by
        simp_rw [w_slice, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        have hinter :
            ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun R ↦ l ∈ R) ∩
                V.powersetCard k =
              (V.powersetCard k).filter (fun R ↦ l ∈ R) := by
          ext R
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨⟨_, hcR⟩, hlR⟩, ⟨hRV, _⟩⟩ ↦ ⟨⟨hRV, hcR⟩, hlR⟩,
            fun ⟨⟨hRV, hcR⟩, hlR⟩ ↦ ⟨⟨⟨Finset.subset_univ _, hcR⟩, hlR⟩, ⟨hRV, hcR⟩⟩⟩
        rw [hinter]
        by_cases hlV : l ∈ V
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlV h),
            card_filter_powersetCard_mem V l hlV k hk]
          exact mul_div_cancel₀ m hdenom_ne
        · have hempty : (V.powersetCard k).filter (fun R ↦ l ∈ R) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro R hR
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
            exact hlV (hR.1.1 hR.2)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlV), hempty, Finset.card_empty,
            Nat.cast_zero, zero_mul]
      have hw_slice_sum :
          ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k, w_slice R =
            (∑ l : Fin n, if l ∈ V then m else 0) / k := by
        simp_rw [w_slice, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        have hinter :
            (Finset.univ : Finset (Fin n)).powersetCard k ∩ V.powersetCard k =
              V.powersetCard k :=
          Finset.inter_eq_right.mpr (Finset.powersetCard_mono (Finset.subset_univ V))
        rw [hinter, Finset.card_powersetCard, mul_div_assoc', ← div_mul_eq_mul_div,
          choose_div_choose_pred (by omega) hk hkV, div_mul_eq_mul_div]
        congr 1
        rw [Finset.univ_inter]
      let c' : Fin n → ℝ := fun l ↦ c l - if l ∈ V then m else 0
      let u' : ℝ := u - m
      let V' : Finset (Fin n) :=
        @Finset.filter (Fin n) (fun l ↦ 0 < c' l) (Classical.decPred _) Finset.univ
      have hu' : 0 ≤ u' := sub_nonneg.mpr hmu
      have hP' : ∀ l ∈ P, c' l = u' := fun l hl ↦ by
        simp only [c', hPV hl, ↓reduceIte, hP l hl, u']
      have hc' : ∀ l, 0 ≤ c' l ∧ c' l ≤ u' := fun l ↦ by
        by_cases hlV : l ∈ V
        · simp only [c', hlV, ↓reduceIte, u']
          exact ⟨sub_nonneg.mpr (hm_le l hlV), sub_le_sub_right (hc l).2 m⟩
        · have hcl0 : c l = 0 := by
            have hnot : ¬(0 < c l) := fun h ↦
              hlV ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, h⟩)
            linarith [(hc l).1]
          simp only [c', hlV, ↓reduceIte, sub_zero, hcl0]
          exact ⟨le_rfl, hu'⟩
      have hV'_ss : V' ⊂ V := by
        refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨l₀, hl₀V, ?_⟩
        · intro l hl
          by_contra hlV
          have hcl0 : c l = 0 := by
            have hnot : ¬(0 < c l) := fun h ↦
              hlV ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, h⟩)
            linarith [(hc l).1]
          have hpos := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hl).2
          simp [c', hlV, hcl0] at hpos
        · intro hl₀V'
          have hpos : 0 < c' l₀ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hl₀V').2
          have hcm : c l₀ = m := hl₀m
          dsimp only [c'] at hpos
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl₀V h), hcm, sub_self] at hpos
          exact lt_irrefl 0 hpos
      have hV'_lt : V'.card < N := hN ▸ Finset.card_lt_card hV'_ss
      obtain ⟨w_rec, hw_rec0, hw_rec_supp, hw_rec_load, hw_rec_sum⟩ :=
        ih V'.card hV'_lt c' u' rfl hu' hP' hc'
      refine ⟨fun R ↦ w_slice R + w_rec R,
        fun R ↦ add_nonneg (hw_slice_nonneg R) (hw_rec0 R),
        fun R hR ↦ ?_,
        fun l ↦ ?_,
        ?_⟩
      · by_cases hs : w_slice R ≠ 0
        · exact hw_slice_supp R hs
        · have hr : w_rec R ≠ 0 := by
            intro hr0; apply hR; simp [not_ne_iff.mp hs, hr0]
          obtain ⟨hcard, hsub⟩ := hw_rec_supp R hr
          exact ⟨hcard, hsub.trans hV'_ss.subset⟩
      · rw [Finset.sum_add_distrib, hw_slice_load l, hw_rec_load l]
        dsimp only [c']; ring
      · rw [Finset.sum_add_distrib, hw_slice_sum, hw_rec_sum, ← add_div,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [c']; ring

/-- **Subgraph slicing weight construction on `k`-subsets of `Fin n`.**
Given `1 ≤ k`, a core `P : Finset (Fin n)` with `k ≤ P.card`, vertex capacities `c : Fin n → ℝ`,
and a uniform ceiling `u : ℝ` with `0 ≤ u`, `c l = u` on `P`, and `0 ≤ c l ≤ u` everywhere,
there exists a nonnegative weight function `w : Finset (Fin n) → ℝ` supported on `k`-subsets of
`{l | 0 < c l}` that matches every capacity `c l` and has total weight `(∑ l, c l) / k`. -/
theorem exists_kSubset_weight_eq_capacities {n k : ℕ} (hk : 1 ≤ k) (P : Finset (Fin n))
    (hPk : k ≤ P.card) (c : Fin n → ℝ) (u : ℝ) (hu : 0 ≤ u) (hP : ∀ l ∈ P, c l = u)
    (hc : ∀ l, 0 ≤ c l ∧ c l ≤ u) :
    ∃ w : Finset (Fin n) → ℝ,
      (∀ R, 0 ≤ w R) ∧
      (∀ R, w R ≠ 0 → R.card = k ∧
        R ⊆ @Finset.filter (Fin n) (fun l ↦ 0 < c l) (Classical.decPred _) Finset.univ) ∧
      (∀ l, ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k with l ∈ R, w R = c l) ∧
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k, w R = (∑ l : Fin n, c l) / k :=
  exists_kSubset_weight_eq_capacities_aux hk P hPk _ c u rfl hu hP hc

end SlicingEngine

/-! ### Section 6.1: Subgraph Slicing (Theorem 3), Remark 6, and Figures 5–6 -/

section SubgraphSlicing

private lemma sum_mul_card_inc_eq_sum_incEdges {V E : Type*} (H : MultiHypergraph V E)
    (w : E → ℝ) :
    ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) = ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e := by
  classical
  calc ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ)
      = ∑ e ∈ H.edges, ∑ _ ∈ H.inc e, w e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ e ∈ H.edges, ∑ v ∈ H.verts, if v ∈ H.inc e then w e else 0 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (H.inc_subset_verts he)]
    _ = ∑ v ∈ H.verts, ∑ e ∈ H.edges, if v ∈ H.inc e then w e else 0 := Finset.sum_comm
    _ = ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hfilt : H.incEdges v = H.edges.filter (fun e ↦ v ∈ H.inc e) := by
          ext e; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]
        rw [hfilt, Finset.sum_filter]

private noncomputable def ssSysEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, {⟨j.1, lt_of_lt_of_le j.2 hk⟩}),
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨hj, rfl⟩)⟩

private noncomputable def ssNonSysEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (R : Finset (Fin n))
    (havoid : j.1 < i → ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∉ R) (hcard : R.card = k) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inr ⟨havoid, hcard⟩)⟩

private lemma sum_edges_w_base_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) {c : Fin n → ℝ} {w_base : Finset (Fin n) → ℝ}
    (hw_supp : ∀ R, w_base R ≠ 0 →
      R.card = k ∧ R ⊆ @Finset.filter (Fin n) (fun l ↦ 0 < c l) (Classical.decPred _) Finset.univ)
    (j : Fin k) (hcj : ∀ _hj : j.1 < i, c ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = 0)
    (Q : Finset (Fin n) → Prop) [DecidablePred Q] :
    ∑ e ∈ (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).edges.filter
        (fun e ↦ e.1.1 = j ∧ Q e.1.2), w_base e.1.2 =
      ∑ R ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter Q, w_base R := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let E₀ := H.edges.filter (fun e ↦ (e.1.1 = j ∧ Q e.1.2) ∧ w_base e.1.2 ≠ 0)
  let T₀ := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun R ↦ Q R ∧ w_base R ≠ 0)
  have hE_eq :
      ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j ∧ Q e.1.2), w_base e.1.2 =
        ∑ e ∈ E₀, w_base e.1.2 := by
    refine (Finset.sum_subset (fun e he ↦ ?_) (fun e he hnot ↦ ?_)).symm
    · simp only [E₀, Finset.mem_filter] at he ⊢
      exact ⟨he.1, he.2.1⟩
    · by_contra hw
      have hmf := Finset.mem_filter.mp he
      exact hnot (Finset.mem_filter.mpr ⟨hmf.1, hmf.2, hw⟩)
  have hT_eq :
      ∑ R ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter Q, w_base R =
        ∑ R ∈ T₀, w_base R := by
    refine (Finset.sum_subset (fun R hR ↦ ?_) (fun R hR hnot ↦ ?_)).symm
    · simp only [T₀, Finset.mem_filter] at hR ⊢
      exact ⟨hR.1, hR.2.1⟩
    · by_contra hw
      have hmf := Finset.mem_filter.mp hR
      exact hnot (Finset.mem_filter.mpr ⟨hmf.1, hmf.2, hw⟩)
  rw [hE_eq, hT_eq]
  refine Finset.sum_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e he
    rw [Finset.mem_filter] at he
    have hcard := (hw_supp e.1.2 he.2.2).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, he.2.1.2, he.2.2⟩
  · intro e₁ he₁ e₂ he₂ hR
    rw [Finset.mem_filter] at he₁ he₂
    exact Subtype.ext (Prod.ext (he₁.2.1.1.trans he₂.2.1.1.symm) hR)
  · intro R hR
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
    have hsub := (hw_supp R hR.2.2).2
    have havoid : j.1 < i → ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∉ R := fun hj hmem ↦ by
      have hcpos := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hsub hmem)
      rw [hcj hj] at hcpos
      exact lt_irrefl 0 hcpos.2
    refine ⟨ssNonSysEdge hM hi hk j R havoid hR.1.2, ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨TauCeti.mem_recoveryHypergraph_edges G _, ⟨rfl, hR.2.1⟩, hR.2.2⟩

private lemma subgraphSlicing_matching_aux {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hkn : k ≤ n - i) {d : Fin k → ℝ} (hd0 : ∀ j, 0 ≤ d j)
    (hd_bound :
      let A : Finset (Fin i) :=
        @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _) Finset.univ
      (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
        ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤
        (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) :
    let hk : k ≤ n := by omega
    let G := mdsInterpMatrix M i hi
    let H := TauCeti.recoveryHypergraph G
    let Haux := auxRecoveryHypergraph G i hi hk
    let A : Finset (Fin i) :=
      @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _) Finset.univ
    ∃ w : TauCeti.RecoveryEdge G → ℝ,
      Haux.IsFracMatching w ∧
      H.IsFracMatching w ∧
      TauCeti.serviceRateVec G w = d ∧
      ((k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) =
          (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) →
        (∀ l : Fin n, ∑ e ∈ Haux.incEdges (Sum.inl l), w e = 1) ∧
        (∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) = (H.verts.card : ℝ)) ∧
        ∑ e ∈ Haux.edges, w e * ((Haux.inc e).card : ℝ) =
          (n : ℝ) + (A.card : ℝ) + ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j)) := by
  classical
  have hk : k ≤ n := by omega
  have hin : i ≤ n := by omega
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let Haux := auxRecoveryHypergraph G i hi hk
  let A : Finset (Fin i) :=
    @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _) Finset.univ
  let B : Finset (Fin i) := Finset.univ \ A
  let c : Fin n → ℝ := fun l ↦
    if hl : l.1 < i then (if ⟨l.1, hl⟩ ∈ A then 0 else 1 - d (Fin.castLE hi ⟨l.1, hl⟩)) else 1
  let P : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)
  have hPk : k ≤ P.card := by rw [card_filter_ge_fin n i hin]; exact hkn
  have hP : ∀ l ∈ P, c l = 1 := fun l hl ↦ by
    have hge := (Finset.mem_filter.mp hl).2
    simp [c, show ¬ l.1 < i by omega]
  have hc : ∀ l, 0 ≤ c l ∧ c l ≤ 1 := fun l ↦ by
    by_cases hl : l.1 < i
    · by_cases hlA : ⟨l.1, hl⟩ ∈ A
      · simp [c, hl, hlA]
      · have hlt : d (Fin.castLE hi ⟨l.1, hl⟩) < 1 := by
          have hnot : ¬ (1 ≤ d (Fin.castLE hi ⟨l.1, hl⟩)) := fun h ↦
            hlA ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, h⟩)
          exact lt_of_not_ge hnot
        have h0 := hd0 (Fin.castLE hi ⟨l.1, hl⟩)
        simp only [c, hl, ↓reduceDIte, hlA, ↓reduceIte]
        exact ⟨sub_nonneg.mpr hlt.le, by linarith⟩
    · simp [c, hl]
  obtain ⟨w_base, hw_nonneg, hw_supp, hw_load, hw_sum⟩ :=
    exists_kSubset_weight_eq_capacities (by omega : 1 ≤ k) P hPk c 1 zero_le_one hP hc
  have hfilt_lt : Finset.univ.filter (fun l : Fin n ↦ l.1 < i) =
      Finset.univ.map ⟨Fin.castLE hin, Fin.castLE_injective hin⟩ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hl ↦ ⟨⟨l.1, hl⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  have hfilt_ge : Finset.univ.filter (fun l : Fin n ↦ ¬ l.1 < i) = P := by
    ext l; simp [P]
  have hc_sum :
      ∑ l : Fin n, c l = (n : ℝ) - (A.card : ℝ) - ∑ j ∈ B, d (Fin.castLE hi j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun l : Fin n ↦ l.1 < i) c, hfilt_lt, hfilt_ge, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hsum_lt :
        ∑ a : Fin i, c (Fin.castLE hin a) = (B.card : ℝ) - ∑ a ∈ B, d (Fin.castLE hi a) := by
      have hterm : ∀ a : Fin i,
          c (Fin.castLE hin a) = if a ∈ A then 0 else 1 - d (Fin.castLE hi a) := fun a ↦ by
        simp [c, a.2]; split_ifs <;> rfl
      simp_rw [hterm]
      rw [← Finset.sum_add_sum_compl A (fun a : Fin i ↦ if a ∈ A then (0 : ℝ) else
        1 - d (Fin.castLE hi a))]
      have h1 : ∑ a ∈ A, (if a ∈ A then (0 : ℝ) else 1 - d (Fin.castLE hi a)) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h
      have h2 : ∑ a ∈ Aᶜ, (if a ∈ A then (0 : ℝ) else 1 - d (Fin.castLE hi a)) =
          ∑ a ∈ Aᶜ, (1 - d (Fin.castLE hi a)) :=
        Finset.sum_congr rfl fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_compl.mp ha)
      rw [h1, zero_add, h2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.compl_eq_univ_sdiff]
    have hsum_ge : ∑ l ∈ P, c l = (n : ℝ) - (i : ℝ) := by
      rw [Finset.sum_congr rfl hP, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_ge_fin n i hin, Nat.cast_sub hin]
    have hB_card : (B.card : ℝ) = (i : ℝ) - (A.card : ℝ) := by
      have hAB : B.card = i - A.card := by simp [B, Finset.card_univ_sdiff]
      have hAi : A.card ≤ i := by simpa using Finset.card_le_univ A
      rw [hAB, Nat.cast_sub hAi]
    rw [hsum_lt, hsum_ge, hB_card]
    ring
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let W : ℝ := ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k, w_base R
  have hW_ge_one : 1 ≤ W := by
    have hP_sum : (k : ℝ) ≤ ∑ l : Fin n, c l := by
      calc (k : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hPk
        _ = ∑ l ∈ P, c l := by
            rw [Finset.sum_congr rfl hP, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ l : Fin n, c l :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun l _ _ ↦ (hc l).1
    dsimp only [W]; rw [hw_sum, one_le_div hkpos]; exact hP_sum
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW_ge_one
  let s : Fin k → ℝ := fun j ↦
    if hj : j.1 < i then (if ⟨j.1, hj⟩ ∈ A then 1 else d j) else 0
  let r : Fin k → ℝ := fun j ↦
    if hj : j.1 < i then (if ⟨j.1, hj⟩ ∈ A then d j - 1 else 0) else d j
  have hs0 : ∀ j, 0 ≤ s j := fun j ↦ by
    dsimp only [s]; split_ifs
    · exact zero_le_one
    · exact hd0 j
    · exact le_rfl
  have hr0 : ∀ j, 0 ≤ r j := fun j ↦ by
    dsimp only [r]; split_ifs with hj hA
    · have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hA).2
      change 1 ≤ d j at h1; linarith
    · exact le_rfl
    · exact hd0 j
  let L : ℝ := ∑ j : Fin k, r j
  have hL_eq : L = (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) -
      (A.card : ℝ) := by
    dsimp only [L]
    have hfilt_lt_k : Finset.univ.filter (fun j : Fin k ↦ j.1 < i) =
        Finset.univ.map ⟨Fin.castLE hi, Fin.castLE_injective hi⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    have hfilt_ge_k : Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < i) =
        Finset.univ.filter (fun j : Fin k ↦ i ≤ j.1) := by ext j; simp
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (fun j : Fin k ↦ j.1 < i) r, hfilt_lt_k, hfilt_ge_k, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hsum_i : ∑ a : Fin i, r (Fin.castLE hi a) =
        ∑ a ∈ A, d (Fin.castLE hi a) - (A.card : ℝ) := by
      have hterm : ∀ a : Fin i,
          r (Fin.castLE hi a) = if a ∈ A then d (Fin.castLE hi a) - 1 else 0 := fun a ↦ by
        simp [r, a.2]
      simp_rw [hterm]
      rw [← Finset.sum_add_sum_compl A (fun a : Fin i ↦
          if a ∈ A then d (Fin.castLE hi a) - 1 else 0),
        Finset.sum_congr rfl (fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h),
        Finset.sum_eq_zero (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_compl.mp ha)),
        add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_ge : ∑ j : Fin k with i ≤ j.1, r j = ∑ j : Fin k with i ≤ j.1, d j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hnot : ¬ j.1 < i := Nat.not_lt.mpr (Finset.mem_filter.mp hj).2
        simp [r, hnot]
    rw [hsum_i, hsum_ge]; ring
  have hLW : L ≤ W := by
    dsimp only [W]; rw [hw_sum, le_div_iff₀ hkpos, mul_comm, hL_eq, hc_sum]
    dsimp only [A, B] at hd_bound ⊢; linarith
  have hLW_eq :
      (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
          ∑ j ∈ B, d (Fin.castLE hi j) =
        (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) → L = W := fun heq ↦ by
    dsimp only [W]; rw [hw_sum, eq_div_iff hkpos.ne', mul_comm, hL_eq, hc_sum]
    dsimp only [A, B] at heq ⊢; linarith
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    (if e.1.2.card = 1 ∧ e.1.1.1 < i then s e.1.1 else 0) + (r e.1.1 / W) * w_base e.1.2
  have hw0 : ∀ e, 0 ≤ w e := fun e ↦
    add_nonneg (by by_cases h : e.1.2.card = 1 ∧ e.1.1.1 < i <;> simp [h, hs0 e.1.1])
      (mul_nonneg (div_nonneg (hr0 e.1.1) hW_pos.le) (hw_nonneg e.1.2))
  have hsys_split : ∀ (P_e : TauCeti.RecoveryEdge G → Prop) [DecidablePred P_e],
      ∑ e ∈ H.edges.filter P_e, w e =
        (∑ e ∈ H.edges.filter (fun e ↦ P_e e ∧ e.1.2.card = 1 ∧ e.1.1.1 < i), s e.1.1) +
        ∑ e ∈ H.edges.filter P_e, (r e.1.1 / W) * w_base e.1.2 := fun P_e _ ↦ by
    simp_rw [w, Finset.sum_add_distrib]
    congr 1
    have h1 : (∑ e ∈ H.edges.filter P_e,
        if e.1.2.card = 1 ∧ e.1.1.1 < i then s e.1.1 else 0) =
        ∑ e ∈ (H.edges.filter P_e).filter (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i),
          s e.1.1 :=
      (Finset.sum_filter (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)
        (fun e ↦ s e.1.1)).symm
    rw [h1, Finset.filter_filter]
  have hr_hcj : ∀ j : Fin k, r j ≠ 0 → ∀ hj : j.1 < i, c ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = 0 :=
    fun j hrj hj ↦ by
      by_cases hA : ⟨j.1, hj⟩ ∈ A
      · simp [c, hj, hA]
      · exfalso; apply hrj; simp [r, hj, hA]
  have hrate : TauCeti.serviceRateVec G w = d := by
    ext j
    rw [TauCeti.serviceRateVec_apply]
    have hfilt_eq : @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
        (Classical.decPred _) H.edges = H.edges.filter (fun e ↦ e.1.1 = j) := by congr!
    rw [hfilt_eq, hsys_split]
    have hsys_j :
        ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j ∧ e.1.2.card = 1 ∧ e.1.1.1 < i), s e.1.1 =
          s j := by
      by_cases hj : j.1 < i
      · let e₀ := ssSysEdge hM hi hk j hj
        have hsingleton :
            H.edges.filter (fun e ↦ e.1.1 = j ∧ e.1.2.card = 1 ∧ e.1.1.1 < i) = {e₀} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, H,
            TauCeti.mem_recoveryHypergraph_edges, true_and]
          constructor
          · rintro ⟨hej, hcard, _⟩
            obtain ⟨_, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp ⟨hcard, by omega⟩
            exact Subtype.ext (Prod.ext hej (by rw [hR, hej]; rfl))
          · rintro rfl; exact ⟨rfl, rfl, hj⟩
        rw [hsingleton, Finset.sum_singleton]; rfl
      · have hempty :
            H.edges.filter (fun e ↦ e.1.1 = j ∧ e.1.2.card = 1 ∧ e.1.1.1 < i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_filter] at he
          exact hj (he.2.1 ▸ he.2.2.2)
        rw [hempty, Finset.sum_empty]
        simp [s, hj]
    have hns_j :
        ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j), (r e.1.1 / W) * w_base e.1.2 = r j := by
      have h1 :
          ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j), (r e.1.1 / W) * w_base e.1.2 =
            (r j / W) * ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j ∧ True), w_base e.1.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr (by ext e; simp) fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2.1]
      rw [h1]
      by_cases hrj : r j = 0
      · simp [hrj]
      · dsimp only [H, G]
        rw [sum_edges_w_base_eq hM hi hk hw_supp j (hr_hcj j hrj) (fun _ ↦ True)]
        have hfilt_t :
            ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun _ ↦ True) =
              (Finset.univ : Finset (Fin n)).powersetCard k := by ext; simp
        rw [hfilt_t]
        change (r j / W) * W = r j
        exact div_mul_cancel₀ _ hW_pos.ne'
    rw [hsys_j, hns_j]
    by_cases hj : j.1 < i
    · by_cases hA : ⟨j.1, hj⟩ ∈ A <;> simp [s, r, hj, hA]
    · simp [s, r, hj]
  have hload_l : ∀ l : Fin n,
      ∑ e ∈ H.incEdges l, w e = (1 - c l) + (L / W) * c l := fun l ↦ by
    have hinc_eq : H.incEdges l = H.edges.filter (fun e ↦ l ∈ e.1.2) := by
      ext e; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]; rfl
    rw [hinc_eq, hsys_split]
    have hsys_l :
        ∑ e ∈ H.edges.filter (fun e ↦ l ∈ e.1.2 ∧ e.1.2.card = 1 ∧ e.1.1.1 < i), s e.1.1 =
          1 - c l := by
      by_cases hl : l.1 < i
      · let j₀ : Fin k := ⟨l.1, lt_of_lt_of_le hl hi⟩
        let e₀ := ssSysEdge hM hi hk j₀ hl
        have hsingleton :
            H.edges.filter (fun e ↦ l ∈ e.1.2 ∧ e.1.2.card = 1 ∧ e.1.1.1 < i) = {e₀} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, H,
            TauCeti.mem_recoveryHypergraph_edges, true_and]
          constructor
          · rintro ⟨hle, hcard, hji⟩
            obtain ⟨_, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp ⟨hcard, hji⟩
            rw [hR, Finset.mem_singleton] at hle
            have hj_eq : e.1.1 = j₀ := Fin.ext (congrArg Fin.val hle).symm
            exact Subtype.ext (Prod.ext hj_eq (by rw [hR, hj_eq]; rfl))
          · rintro rfl
            exact ⟨Finset.mem_singleton.mpr (Fin.ext rfl), rfl, hl⟩
        rw [hsingleton, Finset.sum_singleton]
        by_cases hA : ⟨l.1, hl⟩ ∈ A <;> simp [e₀, ssSysEdge, s, c, j₀, hl, hA]
      · have hempty :
            H.edges.filter (fun e ↦ l ∈ e.1.2 ∧ e.1.2.card = 1 ∧ e.1.1.1 < i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_filter] at he
          obtain ⟨_, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp he.2.2
          rw [hR, Finset.mem_singleton] at he
          have hval : l.1 = e.1.1.1 := congrArg Fin.val he.2.1
          omega
        rw [hempty, Finset.sum_empty]
        simp [c, hl]
    have hns_l :
        ∑ e ∈ H.edges.filter (fun e ↦ l ∈ e.1.2), (r e.1.1 / W) * w_base e.1.2 =
          (L / W) * c l := by
      have h1 :
          ∑ e ∈ H.edges.filter (fun e ↦ l ∈ e.1.2), (r e.1.1 / W) * w_base e.1.2 =
            ∑ j : Fin k, (r j / W) *
              ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j ∧ l ∈ e.1.2), w_base e.1.2 := by
        have hfib :
            ∑ e ∈ H.edges.filter (fun e ↦ l ∈ e.1.2), (r e.1.1 / W) * w_base e.1.2 =
              ∑ j : Fin k, ∑ e ∈ (H.edges.filter (fun e ↦ l ∈ e.1.2)).filter (fun e ↦ e.1.1 = j),
                (r e.1.1 / W) * w_base e.1.2 :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        have hf :
            (H.edges.filter (fun e ↦ l ∈ e.1.2)).filter (fun e ↦ e.1.1 = j) =
              H.edges.filter (fun e ↦ e.1.1 = j ∧ l ∈ e.1.2) := by
          ext e; simp only [Finset.mem_filter]; tauto
        rw [hf]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [(Finset.mem_filter.mp he).2.1]
      rw [h1]
      have hterm : ∀ j : Fin k,
          (r j / W) * ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j ∧ l ∈ e.1.2), w_base e.1.2 =
            (r j / W) * c l := fun j ↦ by
        by_cases hrj : r j = 0
        · simp [hrj]
        · dsimp only [H, G]
          rw [sum_edges_w_base_eq hM hi hk hw_supp j (hr_hcj j hrj) (fun R ↦ l ∈ R), hw_load l]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, ← Finset.sum_div]
    rw [hsys_l, hns_l]
  have hw_H : H.IsFracMatching w := by
    rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ hw0 e, fun l _ ↦ ?_⟩
    rw [hload_l l]
    have hdiv : L / W ≤ 1 := (div_le_one hW_pos).mpr hLW
    nlinarith [(hc l).1]
  have hw_Haux : Haux.IsFracMatching w :=
    (auxRecoveryHypergraph_isFracMatching_iff hM hk2 hi hk w).mpr hw_H
  refine ⟨w, hw_Haux, hw_H, hrate, fun heq ↦ ?_⟩
  have hLW1 : L / W = 1 := (div_eq_one_iff_eq hW_pos.ne').mpr (hLW_eq heq)
  have hload_one : ∀ l : Fin n, ∑ e ∈ H.incEdges l, w e = 1 := fun l ↦ by
    rw [hload_l l, hLW1, one_mul]; ring
  have hload_aux_inl : ∀ l : Fin n, ∑ e ∈ Haux.incEdges (Sum.inl l), w e = 1 := fun l ↦ by
    have hinc_eq : Haux.incEdges (Sum.inl l) = H.incEdges l := by
      ext e
      rw [MultiHypergraph.mem_incEdges_iff, MultiHypergraph.mem_incEdges_iff,
        auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e]
      simp [H, Haux]
    rw [hinc_eq, hload_one l]
  have hperf_H : ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) = (H.verts.card : ℝ) := by
    rw [sum_mul_card_inc_eq_sum_incEdges, TauCeti.recoveryHypergraph_verts]
    simp [hload_one]
  have hsum_inr :
      ∑ m : Fin i, ∑ e ∈ Haux.incEdges (Sum.inr m), w e =
        (A.card : ℝ) + ∑ j ∈ B, d (Fin.castLE hi j) := by
    have hterm : ∀ m : Fin i,
        ∑ e ∈ Haux.incEdges (Sum.inr m), w e = s (Fin.castLE hi m) := fun m ↦ by
      let j₀ : Fin k := Fin.castLE hi m
      let e₀ := ssSysEdge hM hi hk j₀ m.2
      have hsingleton : Haux.incEdges (Sum.inr m) = {e₀} := by
        ext e
        rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_singleton]
        constructor
        · intro hm
          obtain ⟨hc1, hm_eq, _⟩ := auxRecoveryHypergraph_inr_mem_inc_imp G hi hk hm.2
          obtain ⟨_, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp ⟨hc1, by omega⟩
          have hj_eq : e.1.1 = j₀ := Fin.ext hm_eq
          exact Subtype.ext (Prod.ext hj_eq (by rw [hR, hj_eq]; rfl))
        · rintro rfl
          refine ⟨mem_auxRecoveryHypergraph_edges G i hi hk _, ?_⟩
          rw [auxRecoveryHypergraph_inc_sys G i hi hk rfl m.2]
          exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (congrArg Sum.inr (Fin.ext rfl))))
      rw [hsingleton, Finset.sum_singleton]
      have hcard_ne : e₀.1.2.card ≠ k := by
        have : e₀.1.2.card = 1 := rfl
        omega
      have hwbase0 : w_base e₀.1.2 = 0 := by
        by_contra hne
        exact hcard_ne (hw_supp _ hne).1
      have hsys0 : e₀.1.2.card = 1 ∧ e₀.1.1.1 < i := ⟨rfl, m.2⟩
      dsimp only [w]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsys0 h), hwbase0, mul_zero, add_zero]
      rfl
    simp_rw [hterm]
    rw [← Finset.sum_add_sum_compl A (fun m : Fin i ↦ s (Fin.castLE hi m))]
    have hA_sum : ∑ m ∈ A, s (Fin.castLE hi m) = (A.card : ℝ) := by
      have hm : ∀ m ∈ A, s (Fin.castLE hi m) = 1 := fun m hm ↦ by simp [s, m.2, hm]
      rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB_sum : ∑ m ∈ Aᶜ, s (Fin.castLE hi m) = ∑ j ∈ B, d (Fin.castLE hi j) := by
      have hm : ∀ m ∈ Aᶜ, s (Fin.castLE hi m) = d (Fin.castLE hi m) := fun m hm ↦ by
        simp [s, m.2, Finset.mem_compl.mp hm]
      rw [Finset.sum_congr rfl hm, Finset.compl_eq_univ_sdiff]
    rw [hA_sum, hB_sum]
  have haux_card :
      ∑ e ∈ Haux.edges, w e * ((Haux.inc e).card : ℝ) =
        (n : ℝ) + (A.card : ℝ) + ∑ j ∈ B, d (Fin.castLE hi j) := by
    rw [sum_mul_card_inc_eq_sum_incEdges, auxRecoveryHypergraph_verts, Fintype.sum_sum_type,
      Finset.sum_congr rfl (fun l _ ↦ hload_aux_inl l), hsum_inr]
    simp [add_assoc]
  exact ⟨hload_aux_inl, hperf_H, haux_card⟩

/-- **Theorem 3 (`theo:FWMatching`, Subgraph Slicing achievability):**
Whenever `2 ≤ k`, `i ≤ k`, and `k ≤ n - i` (i.e., `k + i ≤ n`), any nonnegative demand vector `d`
satisfying the repaired capacity inequality for `A = {j : Fin i | 1 ≤ d j}` belongs to the
unit-capacity service rate region `S_i(n, k)` of `mdsInterpMatrix M i hi`. -/
theorem subgraphSlicing_achievable {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hkn : k ≤ n - i) {d : Fin k → ℝ}
    (hd0 : ∀ j, 0 ≤ d j)
    (hd_bound :
      let A : Finset (Fin i) :=
        @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _) Finset.univ
      (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
        ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤
        (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) := by
  obtain ⟨w, _, hw_H, hrate, _⟩ := subgraphSlicing_matching_aux hM hk2 hi hkn hd0 hd_bound
  exact TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_H, hrate⟩

/-- **Equality / perfect-matching refinement of Theorem 3 (`theo:FWMatching`):**
When equality holds in the subgraph-slicing capacity inequality (`k ≤ n - i`), the slicing
construction produces a fractional matching `w` in both `auxRecoveryHypergraph` and
`TauCeti.recoveryHypergraph` achieving `d` that:
1. saturates every server vertex `Sum.inl l` (`l : Fin n`) to load `1`,
2. is perfect on `TauCeti.recoveryHypergraph` (`∑ e, w e * |H.inc e| = |H.verts| = n`), and
3. has `∑ e, w e * |Haux.inc e| = n + |A| + ∑_{j ∉ A} d j` on `auxRecoveryHypergraph`
   (reaching `|Haux.verts| = n + i` whenever `∀ j : Fin i, 1 ≤ d (Fin.castLE hi j)`). -/
theorem subgraphSlicing_perfect_of_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hkn : k ≤ n - i) {d : Fin k → ℝ}
    (hd0 : ∀ j, 0 ≤ d j)
    (hd_eq :
      let A : Finset (Fin i) :=
        @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _) Finset.univ
      (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
        ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) =
        (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) :
    let hk : k ≤ n := by omega
    let G := mdsInterpMatrix M i hi
    let H := TauCeti.recoveryHypergraph G
    let Haux := auxRecoveryHypergraph G i hi hk
    let A : Finset (Fin i) :=
      @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j)) (Classical.decPred _) Finset.univ
    ∃ w : TauCeti.RecoveryEdge G → ℝ,
      Haux.IsFracMatching w ∧
      H.IsFracMatching w ∧
      TauCeti.serviceRateVec G w = d ∧
      (∀ l : Fin n, ∑ e ∈ Haux.incEdges (Sum.inl l), w e = 1) ∧
      (∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) = (H.verts.card : ℝ)) ∧
      (∑ e ∈ Haux.edges, w e * ((Haux.inc e).card : ℝ) =
        (n : ℝ) + (A.card : ℝ) + ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j)) ∧
      ((∀ j : Fin i, 1 ≤ d (Fin.castLE hi j)) →
        ∑ e ∈ Haux.edges, w e * ((Haux.inc e).card : ℝ) = (Haux.verts.card : ℝ)) := by
  obtain ⟨w, hw_Haux, hw_H, hrate, hperf⟩ :=
    subgraphSlicing_matching_aux hM hk2 hi hkn hd0 hd_eq.le
  obtain ⟨hload_inl, hperf_H, haux_card⟩ := hperf hd_eq
  refine ⟨w, hw_Haux, hw_H, hrate, hload_inl, hperf_H, haux_card, fun hge1 ↦ ?_⟩
  have hA_eq :
      @Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j))
        (Classical.decPred _) Finset.univ = Finset.univ := by
    ext j; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp [hge1 j]
  rw [haux_card, hA_eq, Finset.sdiff_self, Finset.sum_empty, add_zero, Finset.card_univ,
    Fintype.card_fin, card_auxRecoveryHypergraph_verts]
  push_cast; rfl

/-- **Remark 6 (`eq:generalBound`):** algebraic equivalence between the linear capacity equality
and the leftover-rate / residual-capacity ratio form. -/
theorem remarkSix_generalBound_iff {k n i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k)
    (A : Finset (Fin i)) (d : Fin k → ℝ) :
    ((k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
        ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) =
      (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) ↔
      ∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j - (A.card : ℝ) =
        ((n : ℝ) - (A.card : ℝ) - ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j)) / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [eq_div_iff hk0]
  constructor <;> intro h <;> linarith

/-- **Remark 6 specialization (`i = k, A = Finset.univ`):** for a systematic code (`i = k`) with
all demands at least `1`, Remark 6 recovers the sum-rate equality `∑ j, d j = k + (n - k) / k`. -/
theorem remarkSix_systematic_sum_iff {k n : ℕ} (hk : 1 ≤ k) (d : Fin k → ℝ) :
    ((k : ℝ) * (∑ j ∈ (Finset.univ : Finset (Fin k)), d (Fin.castLE (le_refl k) j) +
          ∑ j : Fin k with k ≤ j.1, d j) +
        ∑ j ∈ Finset.univ \ (Finset.univ : Finset (Fin k)), d (Fin.castLE (le_refl k) j) =
      (n : ℝ) + ((Finset.univ : Finset (Fin k)).card : ℝ) * ((k : ℝ) - 1)) ↔
      ∑ j : Fin k, d j = (k : ℝ) + ((n : ℝ) - (k : ℝ)) / (k : ℝ) := by
  have h := remarkSix_generalBound_iff (n := n) hk (le_refl k) (Finset.univ : Finset (Fin k)) d
  have hempty : Finset.univ.filter (fun j : Fin k ↦ k ≤ j.1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj; exact absurd (Finset.mem_filter.mp hj).2 (Nat.not_le.mpr j.2)
  rw [hempty, Finset.sum_empty, Finset.sdiff_self, Finset.sum_empty, add_zero,
    Finset.card_univ, Fintype.card_fin] at h ⊢
  simp only [add_zero, sub_zero, Fin.castLE_refl] at h ⊢
  rw [h, sub_eq_iff_eq_add, add_comm ((k : ℝ))]

/-- **Figure 6 (`buckets63.pdf`, `G_3(6, 3)` over `ZMod 11`):**
Over `ZMod 11` (`3 + 6 + 1 ≤ 11`), there exists a systematic MDS matrix `M` such that
`d = ![23 / 10, 8 / 10, 3 / 10]` achieves the slicing bound with equality
(`23/10 - 1 = (1 - 8/10) * (5/3) + (8/10 - 3/10) * (4/3) + (3/10) * (3/3) = 13/10`), admits a
matching in `G_3(6, 3)` saturating all `6` servers (perfect on `TauCeti.recoveryHypergraph`), and
is sharp (`![23 / 10 + ε, 8 / 10, 3 / 10] ∉ S_3(6, 3)` for every `ε > 0`). -/
theorem figureSix_slicing_witness :
    3 + 6 + 1 ≤ Fintype.card (ZMod 11) ∧
    ∃ M : Matrix (Fin 3) (Fin (3 + 6)) (ZMod 11), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 3 (le_refl 3)
      let H := TauCeti.recoveryHypergraph G
      let d : Fin 3 → ℝ := ![23 / 10, 8 / 10, 3 / 10]
      d 0 - 1 = (1 - d 1) * (5 / 3) + (d 1 - d 2) * (4 / 3) + d 2 * (3 / 3) ∧
        d 0 - 1 = 13 / 10 ∧
        d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
        (∃ w, H.IsFracMatching w ∧ TauCeti.serviceRateVec G w = d ∧
          ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) = 6) ∧
        ∀ ε : ℝ, 0 < ε →
          (![23 / 10 + ε, 8 / 10, 3 / 10] : Fin 3 → ℝ) ∉
            TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  have hcard : 3 + 6 + 1 ≤ Fintype.card (ZMod 11) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 11) (k := 3) (n := 6)
    (by decide) (by decide)
  refine ⟨hcard, M, hM, ?_⟩
  dsimp only
  let G := mdsInterpMatrix M 3 (le_refl 3)
  let H := TauCeti.recoveryHypergraph G
  let d : Fin 3 → ℝ := ![23 / 10, 8 / 10, 3 / 10]
  have hd0 : ∀ j : Fin 3, 0 ≤ d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hA_eq :
      @Finset.filter (Fin 3) (fun j ↦ 1 ≤ d (Fin.castLE (le_refl 3) j))
        (Classical.decPred _) Finset.univ = {0} := by
    ext j; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    fin_cases j <;> simp [d] <;> norm_num
  have heq :
      let A : Finset (Fin 3) :=
        @Finset.filter (Fin 3) (fun j ↦ 1 ≤ d (Fin.castLE (le_refl 3) j))
          (Classical.decPred _) Finset.univ
      (3 : ℝ) * (∑ j ∈ A, d (Fin.castLE (le_refl 3) j) + ∑ j : Fin 3 with 3 ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE (le_refl 3) j) =
        (6 : ℝ) + (A.card : ℝ) * ((3 : ℝ) - 1) := by
    dsimp only
    rw [hA_eq]
    have hdiff : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ j.1) = ∅ := by decide
    rw [hdiff, hfilt]
    simp [d, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  obtain ⟨w, _, hw_H, hrate, _, hperf, _⟩ :=
    subgraphSlicing_perfect_of_eq hM (by decide) (le_refl 3) (by decide) hd0 heq
  have hmem : d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
    TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_H, hrate⟩
  have hperf6 : ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) = 6 := by
    simpa [H, TauCeti.recoveryHypergraph_verts] using hperf
  refine ⟨by norm_num [d], by norm_num [d], hmem, ⟨w, hw_H, hrate, hperf6⟩, fun ε hε hd' ↦ ?_⟩
  have hb := sharp_capacity_bound_mdsInterpMatrix hM (le_refl 3) (by decide) hd' {0}
  have hdiff : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ j.1) = ∅ := by decide
  rw [hdiff, hfilt] at hb
  simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hb
  linarith

/-- **Figure 5 (`fig:SRR_simplex_63`, `S_0(6, 3)` over `ZMod 11`):**
Over `ZMod 11`, there exists a systematic MDS matrix `M` whose non-systematic `[6, 3]` code
`G_0(6, 3)` has service rate region `{d : Fin 3 → ℝ | (∀ j, 0 ≤ d j) ∧ d 0 + d 1 + d 2 ≤ 2}`. -/
theorem example_six_three_srr_simplex :
    3 + 6 + 1 ≤ Fintype.card (ZMod 11) ∧
    ∃ M : Matrix (Fin 3) (Fin (3 + 6)) (ZMod 11), IsSystematicMDSMatrix M ∧
      ∀ d : Fin 3 → ℝ,
        d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M 0 (Nat.zero_le 3)) (fun _ ↦ 1) ↔
          (∀ j, 0 ≤ d j) ∧ d 0 + d 1 + d 2 ≤ 2 := by
  have hcard : 3 + 6 + 1 ≤ Fintype.card (ZMod 11) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 11) (k := 3) (n := 6)
    (by decide) (by decide)
  refine ⟨hcard, M, hM, fun d ↦ ?_⟩
  rw [serviceRateRegion_zero_iff hM (by decide) (by decide), Fin.sum_univ_three]
  norm_num

end SubgraphSlicing

/-! ### Section 6.2: SRR Polytope when `n ≥ k + i` (Theorem 4 & Remark 7) -/

section PolytopeAddLe

/-- **Theorem 4 (`theo:polytope`, `equation1`):** whenever `2 ≤ k`, `i ≤ k`, and `k + i ≤ n`,
a demand vector `d : Fin k → ℝ` belongs to `S_i(n, k)` if and only if `0 ≤ d j` for all `j` and
for every subset `A : Finset (Fin i)`,
`k * (∑ j ∈ A, d j + ∑ j ≥ i, d j) + ∑ j ∈ Finset.univ \ A, d j ≤ n + |A| * (k - 1)`. -/
theorem serviceRateRegion_iff_of_add_le {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hadd : k + i ≤ n) (d : Fin k → ℝ) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ ∀ A : Finset (Fin i),
        (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤
          (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) := by
  have hk : k ≤ n := by omega
  have hkn : k ≤ n - i := by omega
  refine ⟨fun hd ↦ ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd, fun A ↦
    sharp_capacity_bound_mdsInterpMatrix hM hi hk hd A⟩, fun ⟨hd0, hbound⟩ ↦ ?_⟩
  exact subgraphSlicing_achievable hM hk2 hi hkn hd0
    (hbound (@Finset.filter (Fin i) (fun j ↦ 1 ≤ d (Fin.castLE hi j))
      (Classical.decPred _) Finset.univ))

/-- **Remark 7:** whenever `2 * k ≤ n`, `k + i ≤ n` automatically holds for every `i ≤ k`, so
the Theorem 4 polytope characterization applies across the full interpolation range `0 ≤ i ≤ k`.
-/
theorem serviceRateRegion_iff_of_two_mul_le {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (h2k : 2 * k ≤ n) (d : Fin k → ℝ) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ ∀ A : Finset (Fin i),
        (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) + ∑ j : Fin k with i ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤
          (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) :=
  serviceRateRegion_iff_of_add_le hM hk2 hi (by omega) d

private lemma systematic_empty_of_univ {k n : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n) {d : Fin k → ℝ}
    (huniv :
      (k : ℝ) * ∑ j : Fin k, d j ≤ (n : ℝ) + (k : ℝ) * ((k : ℝ) - 1)) :
    ∑ j : Fin k, d j ≤ (n : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hprod : (n : ℝ) + (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) * (n : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left (huniv.trans hprod) hk0

/-- **Systematic constraint reduction (`2^k + k - 1` constraints):**
When `i = k` and `2 * k ≤ n`, the `A = ∅` constraint (`∑ j, d j ≤ n`) is implied by the
`A = Finset.univ` constraint (`k * ∑ j, d j ≤ n + k * (k - 1)`), so `S_k(n, k)` is characterized
by the `k` nonnegativity inequalities together with the `2^k - 1` nonempty-subset inequalities. -/
theorem serviceRateRegion_systematic_eq_nonempty_subsets {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (h2k : 2 * k ≤ n) (d : Fin k → ℝ) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ ∀ A : Finset (Fin k), A.Nonempty →
        (k : ℝ) * ∑ j ∈ A, d j + ∑ j ∈ Finset.univ \ A, d j ≤
          (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) := by
  rw [serviceRateRegion_iff_of_two_mul_le hM hk2 (le_refl k) h2k d]
  have hempty_k : Finset.univ.filter (fun j : Fin k ↦ k ≤ j.1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj; exact absurd (Finset.mem_filter.mp hj).2 (Nat.not_le.mpr j.2)
  simp_rw [hempty_k, Finset.sum_empty, add_zero]
  refine ⟨fun ⟨hd0, hA⟩ ↦ ⟨hd0, fun A _ ↦ hA A⟩, fun ⟨hd0, hA⟩ ↦ ⟨hd0, fun A ↦ ?_⟩⟩
  by_cases hAne : A.Nonempty
  · exact hA A hAne
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.card_pos.mp (by simpa using (by omega : 0 < k))
    have huniv := hA Finset.univ huniv_ne
    rw [Finset.sdiff_self, Finset.sum_empty, add_zero, Finset.card_univ,
      Fintype.card_fin] at huniv
    simp only [Finset.sum_empty, Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
      zero_mul, add_zero, zero_add, Fin.castLE_refl] at huniv ⊢
    exact systematic_empty_of_univ hk2 (by omega : k ≤ n) huniv

/-- **Exact constraint count `2^k + k - 1` and strict redundancy of `A = ∅`:**
For `2 ≤ k` and `k < n`, there are `2^k - 1` nonempty subsets of `Fin k` (giving `2^k + k - 1`
total constraints), the `A = Finset.univ` inequality implies the `A = ∅` inequality, and
`Pi.single ⟨0, _⟩ (n : ℝ)` satisfies `A = ∅` while violating `A = Finset.univ`. -/
theorem systematic_constraint_count_and_redundancy {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (Finset.univ.filter (fun A : Finset (Fin k) ↦ A.Nonempty)).card = 2 ^ k - 1 ∧
      k + (Finset.univ.filter (fun A : Finset (Fin k) ↦ A.Nonempty)).card = 2 ^ k + k - 1 ∧
      (∀ d : Fin k → ℝ,
        (k : ℝ) * ∑ j : Fin k, d j ≤ (n : ℝ) + (k : ℝ) * ((k : ℝ) - 1) →
          ∑ j : Fin k, d j ≤ (n : ℝ)) ∧
      let d₀ : Fin k → ℝ := Pi.single (⟨0, by omega⟩ : Fin k) (n : ℝ)
      (∀ j, 0 ≤ d₀ j) ∧
        ∑ j : Fin k, d₀ j ≤ (n : ℝ) ∧
        ¬ ((k : ℝ) * ∑ j : Fin k, d₀ j ≤ (n : ℝ) + (k : ℝ) * ((k : ℝ) - 1)) := by
  have hfilt :
      Finset.univ.filter (fun A : Finset (Fin k) ↦ A.Nonempty) =
        (Finset.univ : Finset (Finset (Fin k))).erase ∅ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Finset.nonempty_iff_ne_empty]
    tauto
  have hcard : (Finset.univ.filter (fun A : Finset (Fin k) ↦ A.Nonempty)).card = 2 ^ k - 1 := by
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have htotal : k + (Finset.univ.filter (fun A : Finset (Fin k) ↦ A.Nonempty)).card =
      2 ^ k + k - 1 := by
    rw [hcard]; omega
  refine ⟨hcard, htotal, fun d hd ↦ systematic_empty_of_univ hk2 hkn.le hd, ?_⟩
  dsimp only
  let d₀ : Fin k → ℝ := Pi.single (⟨0, by omega⟩ : Fin k) (n : ℝ)
  have hd₀_nonneg : ∀ j, 0 ≤ d₀ j := fun j ↦ by
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; simp [d₀]
    · simp [d₀, Pi.single_eq_of_ne hj]
  have hsum_d₀ : ∑ j : Fin k, d₀ j = (n : ℝ) := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩
      (fun j _ hne ↦ by simp [d₀, Pi.single_eq_of_ne hne]) (by simp)]
    simp [d₀]
  refine ⟨hd₀_nonneg, hsum_d₀.le, fun hbad ↦ ?_⟩
  rw [hsum_d₀] at hbad
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  nlinarith

end PolytopeAddLe

end Papers.arxiv_2504_17244
