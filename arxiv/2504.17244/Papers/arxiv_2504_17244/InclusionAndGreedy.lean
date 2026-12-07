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
# Polytope Inclusion Theorem and Greedy Matching Allocation

This module formalizes Section 4 (`An Inclusion Theorem for S_i(n, k)`, Figure 3
`\label{fig:G123_RateRegion}`) and Section 5
(`Greedy Matching Allocation`,
Figure 4 `\label{fig:RG-42-SYS}`) of Ly and Soljanin (*Service Rate Regions of MDS Codes &
Fractional Matchings in Quasi-uniform Hypergraphs*, `arXiv:2504.17244v2`) under standard Lean
axioms.

## Main declarations

- `serviceRateRegion_subset_of_le`, `serviceRateRegion_ssubset_of_lt_of_lt`,
  `serviceRateRegion_ssubset_iff_of_lt`, `figureThree_polytopeInclusion_chain`: monotonicity and
  sharp strict-inclusion characterization for `S_{i₁}(n, k) ⊆ S_{i₂}(n, k)`, together with the
  `S_i(12, 3)` witness chain over `ZMod 17`.
- `sysRecoveryEdge`, `IsGreedyMatching`, `isGreedyMatching_iff`,
  `IsGreedyMatching.eq_zero_of_one_le`, `IsGreedyMatching.eq_zero_of_lt_one`,
  `IsGreedyMatching.sum_nonSys_eq`: systematic recovery edge, Greedy matching predicate, and
  pre-assignment / demand-split consequences.
- `exists_isGreedyMatching_of_mem_serviceRateRegion`, `figureFour_greedy_reduction`: existence of
  a Greedy matching for every feasible demand vector via compact variational maximization, and the
  `8 → 3` degree-of-freedom reduction on `Γ_2(4, 2)` over `ZMod 7`.

## Formalization Notes

See `Papers/arxiv_2504_17244/Errata.lean` for the `n = k` boundary in the inclusion theorem
(`S_0(k, k) = S_1(k, k)`). In Section 5, `exists_isGreedyMatching_of_mem_serviceRateRegion`
proves Greedy-matching existence by maximizing total systematic weight over the compact feasible
matching polytope, handling overlapping systematic servers cleanly in Case 2.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

local instance instFactPrime17IG : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrime7IG : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Polytope inclusion theorem and `S_i(12, 3)` witness chain -/

section PolytopeInclusion

/-- Non-strict monotonicity of `S_i(n, k)` across any `i₁ ≤ i₂ ≤ k ≤ n`. -/
theorem serviceRateRegion_subset_of_le {F : Type*} [Field F] {k n i₁ i₂ : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (h12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ k) (hk : k ≤ n) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i₁ (h12.trans hi₂)) (fun _ ↦ 1) ⊆
      TauCeti.serviceRateRegion (mdsInterpMatrix M i₂ hi₂) (fun _ ↦ 1) := by
  revert hi₂
  induction h12 with
  | refl =>
    intro _
    exact Set.Subset.rfl
  | @step m hm ih =>
    intro hi₂
    exact (ih (Nat.le_of_succ_le hi₂)).trans
      (mdsInterpMatrix_serviceRateRegion_subset_succ hM hi₂ hk)

/-- Strict polytope inclusion for interpolated MDS codes when `k < n`: for `2 ≤ k < n` and
`i₁ < i₂ ≤ k`, `S_{i₁}(n, k) ⊂ S_{i₂}(n, k)`. -/
theorem serviceRateRegion_ssubset_of_lt_of_lt {F : Type*} [Field F] {k n i₁ i₂ : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hkn : k < n) (h12 : i₁ < i₂) (hi₂ : i₂ ≤ k) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i₁ (h12.le.trans hi₂)) (fun _ ↦ 1) ⊂
      TauCeti.serviceRateRegion (mdsInterpMatrix M i₂ hi₂) (fun _ ↦ 1) := by
  have hi₁' : i₁ + 1 ≤ k := by omega
  have hss := (mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff hk2 hi₁' hkn.le hM).mpr
    (Or.inl hkn)
  exact hss.trans_subset (serviceRateRegion_subset_of_le hM h12 hi₂ hkn.le)

/-- Sharp necessary-and-sufficient condition for strict polytope inclusion: for `2 ≤ k ≤ n` and
`i₁ < i₂ ≤ k`, `S_{i₁}(n, k) ⊂ S_{i₂}(n, k)` if and only if `k < n ∨ 1 ≤ i₁ ∨ 2 ≤ i₂`. -/
theorem serviceRateRegion_ssubset_iff_of_lt {F : Type*} [Field F] {k n i₁ i₂ : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hk : k ≤ n) (h12 : i₁ < i₂) (hi₂ : i₂ ≤ k) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i₁ (h12.le.trans hi₂)) (fun _ ↦ 1) ⊂
      TauCeti.serviceRateRegion (mdsInterpMatrix M i₂ hi₂) (fun _ ↦ 1) ↔
      k < n ∨ 1 ≤ i₁ ∨ 2 ≤ i₂ := by
  constructor
  · intro hss
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnk, hi₁, hi₂_lt⟩
    have hnk_eq : n = k := le_antisymm hnk hk
    have hi₁_eq : i₁ = 0 := Nat.lt_one_iff.mp hi₁
    have hi₂_eq : i₂ = 1 := by omega
    subst n i₁ i₂
    exact hss.ne (srr_zero_eq_srr_one_of_eq (by omega) hM)
  · rintro (hkn | hi₁ | hi₂_ge)
    · exact serviceRateRegion_ssubset_of_lt_of_lt hM hk2 hkn h12 hi₂
    · have hi₁' : i₁ + 1 ≤ k := by omega
      have hss := (mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff hk2 hi₁' hk hM).mpr
        (Or.inr hi₁)
      exact hss.trans_subset (serviceRateRegion_subset_of_le hM h12 hi₂ hk)
    · by_cases hi₁ : 1 ≤ i₁
      · have hi₁' : i₁ + 1 ≤ k := by omega
        have hss := (mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff hk2 hi₁' hk hM).mpr
          (Or.inr hi₁)
        exact hss.trans_subset (serviceRateRegion_subset_of_le hM h12 hi₂ hk)
      · have hi₁0 : i₁ = 0 := by omega
        subst hi₁0
        have h01 := mdsInterpMatrix_serviceRateRegion_subset_succ hM (by omega : 0 + 1 ≤ k) hk
        have h12_ss := (mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff hk2
          (by omega : 1 + 1 ≤ k) hk hM).mpr (Or.inr (le_refl 1))
        have h2_sub := serviceRateRegion_subset_of_le hM hi₂_ge hi₂ hk
        exact h01.trans_ssubset (h12_ss.trans_subset h2_sub)

/-- Concrete strict inclusion chain `S_0(12, 3) ⊂ S_1(12, 3) ⊂ S_2(12, 3) ⊂ S_3(12, 3)`
realized over `ZMod 17` (`3 + 12 + 1 = 16 ≤ 17`). -/
theorem figureThree_polytopeInclusion_chain :
    ∃ M : Matrix (Fin 3) (Fin (3 + 12)) (ZMod 17), IsSystematicMDSMatrix M ∧
      TauCeti.serviceRateRegion (mdsInterpMatrix M 0 (by decide)) (fun _ ↦ 1) ⊂
        TauCeti.serviceRateRegion (mdsInterpMatrix M 1 (by decide)) (fun _ ↦ 1) ∧
      TauCeti.serviceRateRegion (mdsInterpMatrix M 1 (by decide)) (fun _ ↦ 1) ⊂
        TauCeti.serviceRateRegion (mdsInterpMatrix M 2 (by decide)) (fun _ ↦ 1) ∧
      TauCeti.serviceRateRegion (mdsInterpMatrix M 2 (by decide)) (fun _ ↦ 1) ⊂
        TauCeti.serviceRateRegion (mdsInterpMatrix M 3 (by decide)) (fun _ ↦ 1) := by
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_add_one_le_card (F := ZMod 17)
    (k := 3) (n := 12) (by decide) (by decide)
  exact ⟨M, hM,
    serviceRateRegion_ssubset_of_lt_of_lt hM (by decide) (by decide) (by decide) (by decide),
    serviceRateRegion_ssubset_of_lt_of_lt hM (by decide) (by decide) (by decide) (by decide),
    serviceRateRegion_ssubset_of_lt_of_lt hM (by decide) (by decide) (by decide) (by decide)⟩

end PolytopeInclusion

/-! ### Greedy matching allocation, pre-assignment consequences, and existence -/

section GreedyMatching

/-- The systematic minimal recovery edge `(j, {j})` in `TauCeti.RecoveryEdge (G_i(n, k))` for a
systematic symbol `j : Fin k` with `j.1 < i`. -/
noncomputable def sysRecoveryEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, {⟨j.1, lt_of_lt_of_le j.2 hk⟩}),
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨hj, rfl⟩)⟩

/-- Definitional unfolding of `sysRecoveryEdge`. -/
lemma sysRecoveryEdge_def {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    sysRecoveryEdge hM hi hk j hj =
      ⟨(j, {⟨j.1, lt_of_lt_of_le j.2 hk⟩}),
        (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨hj, rfl⟩)⟩ := rfl

/-- Target symbol of `sysRecoveryEdge`. -/
@[simp, grind =]
lemma sysRecoveryEdge_sym {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    (sysRecoveryEdge hM hi hk j hj).1.1 = j := rfl

/-- Recovery set of `sysRecoveryEdge`. -/
@[simp, grind =]
lemma sysRecoveryEdge_set {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    (sysRecoveryEdge hM hi hk j hj).1.2 = {⟨j.1, lt_of_lt_of_le j.2 hk⟩} := rfl

private lemma sysRecoveryEdge_inj {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} {hM : IsSystematicMDSMatrix M}
    {hi : i ≤ k} {hk : k ≤ n} {j₁ j₂ : Fin k} {hj₁ : j₁.1 < i} {hj₂ : j₂.1 < i}
    (h : sysRecoveryEdge hM hi hk j₁ hj₁ = sysRecoveryEdge hM hi hk j₂ hj₂) :
    j₁ = j₂ := by
  simpa using congrArg (fun e ↦ e.1.1) h

private lemma eq_sysRecoveryEdge_iff {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n)
    (e : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi)) :
    (e.1.2.card = 1 ∧ e.1.1.1 < i) ↔
      ∃ hj : e.1.1.1 < i, e = sysRecoveryEdge hM hi hk e.1.1 hj := by
  constructor
  · intro h
    obtain ⟨hj, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp h
    exact ⟨hj, Subtype.ext (Prod.ext rfl hR)⟩
  · rintro ⟨hj, heq⟩
    rw [heq]
    simp [hj]

/-- A fractional matching `w` in the recovery hypergraph of `G_i(n, k)` serves demand vector `d`
via **Greedy matching** if its service rate vector equals `d` and it assigns weight `min (d j) 1`
to every systematic recovery edge `(j, {j})` (`j.1 < i`). -/
def IsGreedyMatching {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (d : Fin k → ℝ)
    (w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ) : Prop :=
  (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).IsFracMatching w ∧
    TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w = d ∧
    ∀ (j : Fin k) (hj : j.1 < i), w (sysRecoveryEdge hM hi hk j hj) = min (d j) 1

/-- Definitional unfolding of `IsGreedyMatching`. -/
lemma isGreedyMatching_def {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (d : Fin k → ℝ)
    (w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ) :
    IsGreedyMatching hM hi hk d w =
      ((TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).IsFracMatching w ∧
        TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w = d ∧
        ∀ (j : Fin k) (hj : j.1 < i),
          w (sysRecoveryEdge hM hi hk j hj) = min (d j) 1) := rfl

/-- Characterization of `IsGreedyMatching`. -/
@[simp, grind =]
lemma isGreedyMatching_iff {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} {hM : IsSystematicMDSMatrix M}
    {hi : i ≤ k} {hk : k ≤ n} {d : Fin k → ℝ}
    {w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ} :
    IsGreedyMatching hM hi hk d w ↔
      (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).IsFracMatching w ∧
        TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w = d ∧
        ∀ (j : Fin k) (hj : j.1 < i),
          w (sysRecoveryEdge hM hi hk j hj) = min (d j) 1 := Iff.rfl

/-- Under Greedy matching, if `1 ≤ d j` (`j.1 < i`), systematic server `j` is saturated by the
systematic edge `(j, {j})`, forcing every other recovery edge incident to server `j` to have
weight `0`. -/
theorem IsGreedyMatching.eq_zero_of_one_le {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} {hM : IsSystematicMDSMatrix M}
    {hi : i ≤ k} {hk : k ≤ n} {d : Fin k → ℝ}
    {w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ}
    (hw : IsGreedyMatching hM hi hk d w) {j : Fin k} (hj : j.1 < i) (hdj : 1 ≤ d j)
    {e : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi)}
    (hne : e ≠ sysRecoveryEdge hM hi hk j hj)
    (hmem : ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∈ e.1.2) :
    w e = 0 := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let l₀ : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  let e₀ := sysRecoveryEdge hM hi hk j hj
  have he₀_inc : e₀ ∈ H.incEdges l₀ := MultiHypergraph.mem_incEdges_iff.mpr
    ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, by
      rw [TauCeti.recoveryHypergraph_inc, sysRecoveryEdge_set]
      simp [l₀]⟩
  have he_inc : e ∈ H.incEdges l₀ := MultiHypergraph.mem_incEdges_iff.mpr
    ⟨TauCeti.mem_recoveryHypergraph_edges G e, hmem⟩
  have hsub : {e₀, e} ⊆ H.incEdges l₀ := Finset.insert_subset_iff.mpr
    ⟨he₀_inc, Finset.singleton_subset_iff.mpr he_inc⟩
  have hsum_le : w e₀ + w e ≤ ∑ e' ∈ H.incEdges l₀, w e' := by
    rw [← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' _ _ ↦
      hw.1.nonneg (TauCeti.mem_recoveryHypergraph_edges G e')
  have hcap : ∑ e' ∈ H.incEdges l₀, w e' ≤ 1 := hw.1.sum_incEdges_le (Finset.mem_univ l₀)
  have hw_e₀ : w e₀ = 1 := by rw [hw.2.2 j hj, min_eq_right hdj]
  have hw_nn : 0 ≤ w e := hw.1.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)
  linarith

/-- Under Greedy matching, if `d j < 1` (`j.1 < i`), demand `d j` is served entirely by the
systematic edge `(j, {j})`, forcing every other recovery edge labeled by symbol `j` to have
weight `0`. -/
theorem IsGreedyMatching.eq_zero_of_lt_one {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} {hM : IsSystematicMDSMatrix M}
    {hi : i ≤ k} {hk : k ≤ n} {d : Fin k → ℝ}
    {w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ}
    (hw : IsGreedyMatching hM hi hk d w) {j : Fin k} (hj : j.1 < i) (hdj : d j < 1)
    {e : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi)}
    (hne : e ≠ sysRecoveryEdge hM hi hk j hj) (hsym : e.1.1 = j) :
    w e = 0 := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let e₀ := sysRecoveryEdge hM hi hk j hj
  let Sj := H.edges.filter (fun e' ↦ e'.1.1 = j)
  have he₀_Sj : e₀ ∈ Sj := Finset.mem_filter.mpr
    ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, rfl⟩
  have he_Sj : e ∈ Sj := Finset.mem_filter.mpr
    ⟨TauCeti.mem_recoveryHypergraph_edges G e, hsym⟩
  have hsub : {e₀, e} ⊆ Sj := Finset.insert_subset_iff.mpr
    ⟨he₀_Sj, Finset.singleton_subset_iff.mpr he_Sj⟩
  have hsum_le : w e₀ + w e ≤ ∑ e' ∈ Sj, w e' := by
    rw [← Finset.sum_pair hne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' _ _ ↦
      hw.1.nonneg (TauCeti.mem_recoveryHypergraph_edges G e')
  have hsr : ∑ e' ∈ Sj, w e' = d j := by
    have hcongr : Sj = @Finset.filter (TauCeti.RecoveryEdge G) (fun e' ↦ e'.1.1 = j)
        (Classical.decPred _) H.edges := by congr!
    rw [hcongr, ← TauCeti.serviceRateVec_apply G w j, hw.2.1]
  have hw_e₀ : w e₀ = d j := by rw [hw.2.2 j hj, min_eq_left hdj.le]
  have hw_nn : 0 ≤ w e := hw.1.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)
  linarith

/-- Total non-systematic weight allocated to symbol `j` (`j.1 < i`) under Greedy matching equals
`max (d j - 1) 0`. -/
theorem IsGreedyMatching.sum_nonSys_eq_of_lt {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} {hM : IsSystematicMDSMatrix M}
    (hk2 : 2 ≤ k) {hi : i ≤ k} {hk : k ≤ n} {d : Fin k → ℝ}
    {w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ}
    (hw : IsGreedyMatching hM hi hk d w) {j : Fin k} (hj : j.1 < i) :
    ∑ e ∈ (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).edges with
        e.1.1 = j ∧ ¬(e.1.2.card = 1 ∧ e.1.1.1 < i), w e = max (d j - 1) 0 := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let e₀ := sysRecoveryEdge hM hi hk j hj
  let Sj := H.edges.filter (fun e' ↦ e'.1.1 = j)
  have he₀_Sj : e₀ ∈ Sj := Finset.mem_filter.mpr
    ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, rfl⟩
  have hsplit := Finset.add_sum_erase Sj w he₀_Sj
  have hsr : ∑ e' ∈ Sj, w e' = d j := by
    have hcongr : Sj = @Finset.filter (TauCeti.RecoveryEdge G) (fun e' ↦ e'.1.1 = j)
        (Classical.decPred _) H.edges := by congr!
    rw [hcongr, ← TauCeti.serviceRateVec_apply G w j, hw.2.1]
  have herase : Sj.erase e₀ =
      H.edges.filter (fun e ↦ e.1.1 = j ∧ ¬(e.1.2.card = 1 ∧ e.1.1.1 < i)) := by
    ext e
    simp only [Sj, Finset.mem_erase, Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨hne, _, hej⟩
      refine ⟨TauCeti.mem_recoveryHypergraph_edges G e, hej, fun hsys ↦ ?_⟩
      obtain ⟨hj', heq⟩ := (eq_sysRecoveryEdge_iff hM hk2 hi hk e).mp hsys
      apply hne
      exact heq.trans (Subtype.ext (Prod.ext hej (by simp [e₀, hej])))
    · rintro ⟨he, hej, hnot⟩
      refine ⟨fun heq ↦ hnot ?_, he, hej⟩
      rw [heq]
      exact ⟨by simp [e₀], hj⟩
  have hmax : d j - min (d j) 1 = max (d j - 1) 0 := by
    rcases le_total (d j) 1 with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
    · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]
  rw [← herase]
  have hsum_er := hsplit.symm
  rw [hsr, hw.2.2 j hj] at hsum_er
  linarith

/-- Under Greedy matching (`2 ≤ k`), the total weight assigned to non-systematic recovery edges
equals `∑ j with j.1 < i, max (d j - 1) 0 + ∑ j with i ≤ j.1, d j`. -/
theorem IsGreedyMatching.sum_nonSys_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} {hM : IsSystematicMDSMatrix M}
    (hk2 : 2 ≤ k) {hi : i ≤ k} {hk : k ≤ n} {d : Fin k → ℝ}
    {w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ}
    (hw : IsGreedyMatching hM hi hk d w) :
    ∑ e ∈ (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).edges with
        ¬(e.1.2.card = 1 ∧ e.1.1.1 < i), w e =
      ∑ j : Fin k with j.1 < i, max (d j - 1) 0 + ∑ j : Fin k with i ≤ j.1, d j := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let E_ns := H.edges.filter (fun e ↦ ¬(e.1.2.card = 1 ∧ e.1.1.1 < i))
  have hfib : ∑ e ∈ E_ns, w e =
      ∑ j : Fin k, ∑ e ∈ E_ns with e.1.1 = j, w e :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w).symm
  have hsplit_k := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun j : Fin k ↦ j.1 < i) (fun j ↦ ∑ e ∈ E_ns with e.1.1 = j, w e)
  have hlt_eq : ∑ j : Fin k with j.1 < i, ∑ e ∈ E_ns with e.1.1 = j, w e =
      ∑ j : Fin k with j.1 < i, max (d j - 1) 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hfilt : E_ns.filter (fun e ↦ e.1.1 = j) =
        H.edges.filter (fun e ↦ e.1.1 = j ∧ ¬(e.1.2.card = 1 ∧ e.1.1.1 < i)) := by
      ext e; simp only [E_ns, Finset.mem_filter]; tauto
    rw [hfilt]
    exact hw.sum_nonSys_eq_of_lt hk2 (Finset.mem_filter.mp hj).2
  have hge_filt : Finset.univ.filter (fun j : Fin k ↦ ¬j.1 < i) =
      Finset.univ.filter (fun j : Fin k ↦ i ≤ j.1) := by ext j; simp
  have hge_eq : ∑ j : Fin k with ¬j.1 < i, ∑ e ∈ E_ns with e.1.1 = j, w e =
      ∑ j : Fin k with i ≤ j.1, d j := by
    rw [hge_filt]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hfilt : E_ns.filter (fun e ↦ e.1.1 = j) =
        @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
          (Classical.decPred _) H.edges := by
      ext e
      simp only [E_ns, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun ⟨⟨he, _⟩, hej⟩ ↦ ⟨he, hej⟩,
        fun ⟨he, hej⟩ ↦ ⟨⟨he, fun ⟨_, hlt⟩ ↦ by omega⟩, hej⟩⟩
    rw [hfilt, ← TauCeti.serviceRateVec_apply G w j, hw.2.1]
  rw [hfib, ← hsplit_k, hlt_eq, hge_eq]

/-- For `2 ≤ k`, `i ≤ k ≤ n`, any systematic MDS matrix `M`, and any demand vector `d` in the
unit-capacity service rate region of `G_i(n, k)`, there exists a Greedy matching `w` serving `d`.
-/
theorem exists_isGreedyMatching_of_mem_serviceRateRegion {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) {d : Fin k → ℝ}
    (hd : d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1)) :
    ∃ w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ,
      IsGreedyMatching hM hi hk d w := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let Wd : Set (TauCeti.RecoveryEdge G → ℝ) :=
    {w | H.IsFracMatching w ∧ TauCeti.serviceRateVec G w = d}
  have hWd_ne : Wd.Nonempty := by
    obtain ⟨w, hw, hwd⟩ := TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
    exact ⟨w, hw, hwd⟩
  have hWd_closed : IsClosed Wd := by
    have h1 : IsClosed {w : TauCeti.RecoveryEdge G → ℝ | ∀ e, 0 ≤ w e} := by
      rw [show {w : TauCeti.RecoveryEdge G → ℝ | ∀ e, 0 ≤ w e} =
          ⋂ e : TauCeti.RecoveryEdge G, {w | 0 ≤ w e} by ext w; simp]
      exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
    have h2 : IsClosed {w : TauCeti.RecoveryEdge G → ℝ |
        ∀ l : Fin n, ∑ e ∈ H.incEdges l, w e ≤ 1} := by
      rw [show {w : TauCeti.RecoveryEdge G → ℝ |
          ∀ l : Fin n, ∑ e ∈ H.incEdges l, w e ≤ 1} =
          ⋂ l : Fin n, {w | ∑ e ∈ H.incEdges l, w e ≤ 1} by ext w; simp]
      exact isClosed_iInter fun l ↦
        isClosed_le (continuous_finsetSum _ fun e _ ↦ continuous_apply e) continuous_const
    have h3 : IsClosed {w : TauCeti.RecoveryEdge G → ℝ | TauCeti.serviceRateVec G w = d} :=
      isClosed_singleton.preimage (TauCeti.continuous_serviceRateVec G)
    have hWd_eq : Wd =
        {w | ∀ e, 0 ≤ w e} ∩ {w | ∀ l : Fin n, ∑ e ∈ H.incEdges l, w e ≤ 1} ∩
          {w | TauCeti.serviceRateVec G w = d} := by
      ext w
      simp only [Wd, Set.mem_inter_iff, Set.mem_ofPred_eq, MultiHypergraph.isFracMatching_iff]
      constructor
      · rintro ⟨⟨hw0, hwc⟩, hwd⟩
        exact ⟨⟨fun e ↦ hw0 e (TauCeti.mem_recoveryHypergraph_edges G e),
          fun l ↦ hwc l (Finset.mem_univ l)⟩, hwd⟩
      · rintro ⟨⟨hw0, hwc⟩, hwd⟩
        exact ⟨⟨fun e _ ↦ hw0 e, fun l _ ↦ hwc l⟩, hwd⟩
    rw [hWd_eq]
    exact (h1.inter h2).inter h3
  have hWd_sub : Wd ⊆ Set.pi Set.univ (fun _ : TauCeti.RecoveryEdge G ↦ Set.Icc (0 : ℝ) 1) := by
    rintro w ⟨hw, _⟩ e _
    refine ⟨hw.nonneg (TauCeti.mem_recoveryHypergraph_edges G e), ?_⟩
    obtain ⟨l, hl⟩ := e.2.nonempty
    have he_inc : e ∈ H.incEdges l :=
      MultiHypergraph.mem_incEdges_iff.mpr ⟨TauCeti.mem_recoveryHypergraph_edges G e, hl⟩
    have hle := Finset.single_le_sum
      (fun e' _ ↦ hw.nonneg (TauCeti.mem_recoveryHypergraph_edges G e')) he_inc
    exact hle.trans (hw.sum_incEdges_le (Finset.mem_univ l))
  have hWd_compact : IsCompact Wd :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hWd_closed hWd_sub
  let sysEdgeAt : Fin i → TauCeti.RecoveryEdge G :=
    fun a ↦ sysRecoveryEdge hM hi hk (Fin.castLE hi a) a.2
  let Φ : (TauCeti.RecoveryEdge G → ℝ) → ℝ := fun w ↦ ∑ a : Fin i, w (sysEdgeAt a)
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun a _ ↦ continuous_apply (sysEdgeAt a)
  obtain ⟨w, hw_mem, hw_max⟩ := hWd_compact.exists_isMaxOn hWd_ne hΦ_cont.continuousOn
  have hw_match : H.IsFracMatching w := hw_mem.1
  have hw_sr : TauCeti.serviceRateVec G w = d := hw_mem.2
  refine ⟨w, hw_match, hw_sr, fun j hj ↦ ?_⟩
  let l₀ : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  let e₀ := sysRecoveryEdge hM hi hk j hj
  have he₀_le_one : w e₀ ≤ 1 := by
    have he₀_inc : e₀ ∈ H.incEdges l₀ := MultiHypergraph.mem_incEdges_iff.mpr
      ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, by
        rw [TauCeti.recoveryHypergraph_inc, sysRecoveryEdge_set]
        simp [l₀]⟩
    exact (Finset.single_le_sum
      (fun e _ ↦ hw_match.nonneg (TauCeti.mem_recoveryHypergraph_edges G e))
      he₀_inc).trans (hw_match.sum_incEdges_le (Finset.mem_univ l₀))
  have he₀_le_d : w e₀ ≤ d j := by
    let Sj := @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
      (Classical.decPred _) H.edges
    have he₀_Sj : e₀ ∈ Sj := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, rfl⟩
    have hle := Finset.single_le_sum (fun e _ ↦ hw_match.nonneg
      (TauCeti.mem_recoveryHypergraph_edges G e)) he₀_Sj
    rwa [← TauCeti.serviceRateVec_apply G w j, hw_sr] at hle
  have he₀_le_min : w e₀ ≤ min (d j) 1 := le_min he₀_le_d he₀_le_one
  by_contra hne
  have he₀_lt_min : w e₀ < min (d j) 1 := lt_of_le_of_ne he₀_le_min hne
  have he₀_lt_d : w e₀ < d j := lt_of_lt_of_le he₀_lt_min (min_le_left _ _)
  have he₀_lt_one : w e₀ < 1 := lt_of_lt_of_le he₀_lt_min (min_le_right _ _)
  let Sj := H.edges.filter (fun e ↦ e.1.1 = j)
  have he₀_Sj : e₀ ∈ Sj := Finset.mem_filter.mpr
    ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, rfl⟩
  have hsum_Sj : w e₀ + ∑ e ∈ Sj.erase e₀, w e = d j := by
    have hcongr : Sj = @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
        (Classical.decPred _) H.edges := by congr!
    rw [Finset.add_sum_erase Sj w he₀_Sj, hcongr, ← TauCeti.serviceRateVec_apply G w j, hw_sr]
  have hpos_sum₁ : 0 < ∑ e ∈ Sj.erase e₀, w e := by linarith
  have hex₁ : ∃ e₁ ∈ Sj.erase e₀, 0 < w e₁ := by
    by_contra hno
    push Not at hno
    have hle : ∑ e ∈ Sj.erase e₀, w e ≤ 0 := Finset.sum_nonpos fun e he ↦ hno e he
    linarith
  obtain ⟨e₁, he₁_mem, he₁_pos⟩ := hex₁
  have he₁_ne : e₁ ≠ e₀ := (Finset.mem_erase.mp he₁_mem).1
  have he₁_sym : e₁.1.1 = j := (Finset.mem_filter.mp (Finset.mem_erase.mp he₁_mem).2).2
  have he₁_ns : l₀ ∉ e₁.1.2 ∧ e₁.1.2.card = k := by
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e₁.2 with
      ⟨_, hR⟩ | ⟨havoid, hcard⟩
    · exfalso
      apply he₁_ne
      exact Subtype.ext (Prod.ext he₁_sym (by simpa [e₀, l₀, he₁_sym] using hR))
    · exact ⟨fun hmem ↦ havoid (he₁_sym ▸ hj) (by simpa [l₀, he₁_sym] using hmem), hcard⟩
  have hsr_eq : ∀ (f : TauCeti.RecoveryEdge G → ℝ) (j' : Fin k),
      TauCeti.serviceRateVec G f j' =
        ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j'), f e := fun f j' ↦ by
    rw [TauCeti.serviceRateVec_apply]; congr!
  have hsum_ite_sr : ∀ (a : TauCeti.RecoveryEdge G) (c : ℝ) (j' : Fin k),
      ∑ e ∈ H.edges.filter (fun e ↦ e.1.1 = j'), (if e = a then c else 0) =
        if a.1.1 = j' then c else 0 := fun a c j' ↦ by
    rw [Finset.sum_ite_eq']
    simp [H, TauCeti.mem_recoveryHypergraph_edges]
  have hsum_ite_inc : ∀ (a : TauCeti.RecoveryEdge G) (c : ℝ) (l : Fin n),
      ∑ e ∈ H.incEdges l, (if e = a then c else 0) = if l ∈ a.1.2 then c else 0 := fun a c l ↦ by
    rw [Finset.sum_ite_eq']
    simp [H, MultiHypergraph.mem_incEdges_iff, TauCeti.mem_recoveryHypergraph_edges]
  let jᵢ : Fin i := ⟨j.1, hj⟩
  have hs_j : sysEdgeAt jᵢ = e₀ := by
    ext
    · rfl
    · simp [sysEdgeAt, e₀, jᵢ]
  have hcard_sys : ∀ a : Fin i, (sysEdgeAt a).1.2.card = 1 := fun a ↦ by
    simp [sysEdgeAt]
  let load := ∑ e ∈ H.incEdges l₀, w e
  have hload_le : load ≤ 1 := hw_match.sum_incEdges_le (Finset.mem_univ l₀)
  rcases lt_or_eq_of_le hload_le with hload_lt | hload_eq
  · let δ := min (w e₁) (1 - load)
    have hδ_pos : 0 < δ := lt_min he₁_pos (sub_pos.mpr hload_lt)
    let w' : TauCeti.RecoveryEdge G → ℝ := fun e ↦
      w e + (if e = e₀ then δ else 0) - (if e = e₁ then δ else 0)
    have hw'_mem : w' ∈ Wd := by
      refine ⟨?_, ?_⟩
      · rw [MultiHypergraph.isFracMatching_iff]
        refine ⟨fun e _ ↦ ?_, fun l _ ↦ ?_⟩
        · have hw_nn := hw_match.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)
          dsimp only [w']
          by_cases he1 : e = e₁
          · rw [he1, ite_eq_right_iff.mpr fun h ↦ absurd h he₁_ne,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            linarith [min_le_left (w e₁) (1 - load)]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he1]
            split_ifs <;> linarith
        · simp only [w', Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_ite_inc]
          by_cases hl : l = l₀
          · rw [hl]
            have hl_e0 : l₀ ∈ e₀.1.2 := by simp [e₀, l₀]
            have hl_e1 : l₀ ∉ e₁.1.2 := he₁_ns.1
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hl_e0 h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hl_e1]
            change load + δ - 0 ≤ 1
            linarith [min_le_right (w e₁) (1 - load)]
          · have hl_e0 : l ∉ e₀.1.2 := by simp [e₀, l₀, hl]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl_e0]
            have hcap_l : ∑ e ∈ H.incEdges l, w e ≤ 1 :=
              hw_match.sum_incEdges_le (Finset.mem_univ l)
            split_ifs <;> linarith
      · ext j'
        rw [hsr_eq w' j']
        simp only [w', Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_ite_sr, ← hsr_eq w j',
          hw_sr]
        have he0_j : e₀.1.1 = j := rfl
        rw [he0_j, he₁_sym]
        ring
    have hΦ_lt : Φ w < Φ w' := by
      refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨jᵢ, Finset.mem_univ jᵢ, ?_⟩
      · dsimp only [w']
        have hne1 : sysEdgeAt a ≠ e₁ := fun h ↦ by
          have hc := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
          rw [hcard_sys a, he₁_ns.2] at hc
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
        split_ifs <;> linarith
      · dsimp only [w']
        rw [hs_j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h he₁_ne.symm]
        linarith
    exact absurd (hw_max hw'_mem) (not_le_of_gt hΦ_lt)
  · have he₀_inc : e₀ ∈ H.incEdges l₀ := MultiHypergraph.mem_incEdges_iff.mpr
      ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, by
        rw [TauCeti.recoveryHypergraph_inc, sysRecoveryEdge_set]
        simp [l₀]⟩
    have hload_split : w e₀ + ∑ e ∈ (H.incEdges l₀).erase e₀, w e = 1 := by
      rw [Finset.add_sum_erase (H.incEdges l₀) w he₀_inc]
      exact hload_eq
    have hpos_sum₂ : 0 < ∑ e ∈ (H.incEdges l₀).erase e₀, w e := by linarith
    have hex₂ : ∃ ε ∈ (H.incEdges l₀).erase e₀, 0 < w ε := by
      by_contra hno
      push Not at hno
      have hle : ∑ e ∈ (H.incEdges l₀).erase e₀, w e ≤ 0 := Finset.sum_nonpos fun e he ↦ hno e he
      linarith
    obtain ⟨ε, hε_mem, hε_pos⟩ := hex₂
    have hε_ne₀ : ε ≠ e₀ := (Finset.mem_erase.mp hε_mem).1
    have hε_inc : l₀ ∈ ε.1.2 :=
      (MultiHypergraph.mem_incEdges_iff.mp (Finset.mem_erase.mp hε_mem).2).2
    let m : Fin k := ε.1.1
    have hm_ne_j : m ≠ j := by
      intro hmj
      have hεj : ε.1.1 = j := hmj
      rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp ε.2 with
        ⟨_, hR⟩ | ⟨havoid, _⟩
      · apply hε_ne₀
        exact Subtype.ext (Prod.ext hεj (by simpa [e₀, l₀, hεj] using hR))
      · exact havoid (hεj.symm ▸ hj) (by simpa [l₀, hεj] using hε_inc)
    have hε_card : ε.1.2.card = k := by
      rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp ε.2 with
        ⟨_, hR⟩ | ⟨_, hcard⟩
      · exfalso
        have hl₀_eq : l₀ = ⟨ε.1.1.1, lt_of_lt_of_le ε.1.1.2 hk⟩ := by
          simpa [hR] using hε_inc
        exact hm_ne_j (Fin.ext (congrArg Fin.val hl₀_eq).symm)
      · exact hcard
    have hε_ne₁ : ε ≠ e₁ := fun h ↦ hm_ne_j (by simpa [m, he₁_sym] using congrArg (fun e ↦ e.1.1) h)
    let δ := min (w e₁) (w ε)
    have hδ_pos : 0 < δ := lt_min he₁_pos hε_pos
    by_cases hm_cov : ∃ hm : m.1 < i, ⟨m.1, lt_of_lt_of_le m.2 hk⟩ ∈ e₁.1.2
    · obtain ⟨hm_lt, hm_mem⟩ := hm_cov
      let lₘ : Fin n := ⟨m.1, lt_of_lt_of_le m.2 hk⟩
      let eₘ := sysRecoveryEdge hM hi hk m hm_lt
      have hlₘ_ne : lₘ ≠ l₀ := fun h ↦ by
        have hval : lₘ.1 = l₀.1 := congrArg Fin.val h
        exact hm_ne_j (Fin.ext hval)
      have heₘ_ne₀ : eₘ ≠ e₀ := fun h ↦ hm_ne_j (by simpa [eₘ, e₀] using congrArg (fun e ↦ e.1.1) h)
      have heₘ_ne₁ : eₘ ≠ e₁ := fun h ↦
        hm_ne_j (by simpa [eₘ, he₁_sym] using congrArg (fun e ↦ e.1.1) h)
      have heₘ_neε : eₘ ≠ ε := fun h ↦ by
        have hc := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
        have hc_m : eₘ.1.2.card = 1 := by simp [eₘ]
        rw [hc_m, hε_card] at hc
        omega
      let w' : TauCeti.RecoveryEdge G → ℝ := fun e ↦
        w e + (if e = e₀ then δ else 0) - (if e = e₁ then δ else 0) -
          (if e = ε then δ else 0) + (if e = eₘ then δ else 0)
      have hw'_mem : w' ∈ Wd := by
        refine ⟨?_, ?_⟩
        · rw [MultiHypergraph.isFracMatching_iff]
          refine ⟨fun e _ ↦ ?_, fun l _ ↦ ?_⟩
          · have hw_nn := hw_match.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)
            dsimp only [w']
            by_cases he1 : e = e₁
            · rw [he1, ite_eq_right_iff.mpr fun h ↦ absurd h he₁_ne,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₁.symm,
                ite_eq_right_iff.mpr fun h ↦ absurd h heₘ_ne₁.symm]
              linarith [min_le_left (w e₁) (w ε)]
            · by_cases heε : e = ε
              · rw [heε, ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₀,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₁,
                  ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                  ite_eq_right_iff.mpr fun h ↦ absurd h heₘ_neε.symm]
                linarith [min_le_right (w e₁) (w ε)]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he1,
                  ite_eq_right_iff.mpr fun h ↦ absurd h heε]
                split_ifs <;> linarith
          · simp only [w', Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ite_inc]
            have hcap_l : ∑ e ∈ H.incEdges l, w e ≤ 1 :=
              hw_match.sum_incEdges_le (Finset.mem_univ l)
            by_cases hl0 : l = l₀
            · rw [hl0]
              have hl_e0 : l₀ ∈ e₀.1.2 := by simp [e₀, l₀]
              have hl_em : l₀ ∉ eₘ.1.2 := by simp [eₘ, lₘ, hlₘ_ne.symm]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hl_e0 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hε_inc h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hl_em]
              split_ifs <;> linarith
            · by_cases hlm : l = lₘ
              · rw [hlm]
                rw [hlm] at hcap_l
                have hl_e0 : lₘ ∉ e₀.1.2 := by simp [e₀, l₀, hlₘ_ne]
                have hl_em : lₘ ∈ eₘ.1.2 := by simp [eₘ, lₘ]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl_e0,
                  ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hl_em h]
                split_ifs <;> linarith [hδ_pos]
              · have hl_e0 : l ∉ e₀.1.2 := by simp [e₀, l₀, hl0]
                have hl_em : l ∉ eₘ.1.2 := by simp [eₘ, lₘ, hlm]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl_e0,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hl_em]
                split_ifs <;> linarith
        · ext j'
          rw [hsr_eq w' j']
          simp only [w', Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ite_sr, ← hsr_eq w j',
            hw_sr]
          change ((((d j' + if j = j' then δ else 0) - if e₁.1.1 = j' then δ else 0) -
              if ε.1.1 = j' then δ else 0) + if ε.1.1 = j' then δ else 0) = d j'
          rw [he₁_sym]
          ring
      have hΦ_lt : Φ w < Φ w' := by
        refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨jᵢ, Finset.mem_univ jᵢ, ?_⟩
        · dsimp only [w']
          have hne1 : sysEdgeAt a ≠ e₁ := fun h ↦ by
            have hc := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
            rw [hcard_sys a, he₁_ns.2] at hc; omega
          have hneε : sysEdgeAt a ≠ ε := fun h ↦ by
            have hc := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
            rw [hcard_sys a, hε_card] at hc; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hneε]
          split_ifs <;> linarith
        · dsimp only [w']
          rw [hs_j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h he₁_ne.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₀.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h heₘ_ne₀.symm]
          linarith
      exact absurd (hw_max hw'_mem) (not_le_of_gt hΦ_lt)
    · push Not at hm_cov
      let e₂ : TauCeti.RecoveryEdge G :=
        ⟨(m, e₁.1.2), (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr
          (Or.inr ⟨hm_cov, he₁_ns.2⟩)⟩
      have he₂_ne₀ : e₂ ≠ e₀ := fun h ↦ hm_ne_j (by simpa [e₂, e₀] using congrArg (fun e ↦ e.1.1) h)
      have he₂_ne₁ : e₂ ≠ e₁ := fun h ↦
        hm_ne_j (by simpa [e₂, he₁_sym] using congrArg (fun e ↦ e.1.1) h)
      have he₂_neε : e₂ ≠ ε := fun h ↦ by
        have hinc : e₂.1.2 = ε.1.2 := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2) h
        exact he₁_ns.1 (show l₀ ∈ e₁.1.2 from hinc ▸ hε_inc)
      let w' : TauCeti.RecoveryEdge G → ℝ := fun e ↦
        w e + (if e = e₀ then δ else 0) - (if e = e₁ then δ else 0) -
          (if e = ε then δ else 0) + (if e = e₂ then δ else 0)
      have hw'_mem : w' ∈ Wd := by
        refine ⟨?_, ?_⟩
        · rw [MultiHypergraph.isFracMatching_iff]
          refine ⟨fun e _ ↦ ?_, fun l _ ↦ ?_⟩
          · have hw_nn := hw_match.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)
            dsimp only [w']
            by_cases he1 : e = e₁
            · rw [he1, ite_eq_right_iff.mpr fun h ↦ absurd h he₁_ne,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₁.symm,
                ite_eq_right_iff.mpr fun h ↦ absurd h he₂_ne₁.symm]
              linarith [min_le_left (w e₁) (w ε)]
            · by_cases heε : e = ε
              · rw [heε, ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₀,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₁,
                  ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
                  ite_eq_right_iff.mpr fun h ↦ absurd h he₂_neε.symm]
                linarith [min_le_right (w e₁) (w ε)]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he1,
                  ite_eq_right_iff.mpr fun h ↦ absurd h heε]
                split_ifs <;> linarith
          · simp only [w', Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ite_inc]
            have hcap_l : ∑ e ∈ H.incEdges l, w e ≤ 1 :=
              hw_match.sum_incEdges_le (Finset.mem_univ l)
            have he2_mem : (l ∈ e₂.1.2) ↔ (l ∈ e₁.1.2) := Iff.rfl
            rw [if_congr he2_mem rfl rfl]
            by_cases hl0 : l = l₀
            · rw [hl0]
              have hl_e0 : l₀ ∈ e₀.1.2 := by simp [e₀, l₀]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hl_e0 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hε_inc h]
              linarith
            · have hl_e0 : l ∉ e₀.1.2 := by simp [e₀, l₀, hl0]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl_e0]
              split_ifs <;> linarith
        · ext j'
          rw [hsr_eq w' j']
          simp only [w', Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ite_sr, ← hsr_eq w j',
            hw_sr]
          change ((((d j' + if j = j' then δ else 0) - if e₁.1.1 = j' then δ else 0) -
              if ε.1.1 = j' then δ else 0) + if ε.1.1 = j' then δ else 0) = d j'
          rw [he₁_sym]
          ring
      have hΦ_lt : Φ w < Φ w' := by
        refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨jᵢ, Finset.mem_univ jᵢ, ?_⟩
        · dsimp only [w']
          have hne1 : sysEdgeAt a ≠ e₁ := fun h ↦ by
            have hc := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
            rw [hcard_sys a, he₁_ns.2] at hc; omega
          have hneε : sysEdgeAt a ≠ ε := fun h ↦ by
            have hc := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
            rw [hcard_sys a, hε_card] at hc; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hneε]
          split_ifs <;> linarith
        · dsimp only [w']
          rw [hs_j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h he₁_ne.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hε_ne₀.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h he₂_ne₀.symm]
          linarith
      exact absurd (hw_max hw'_mem) (not_le_of_gt hΦ_lt)

/-- Greedy-matching degree-of-freedom reduction on `Γ_2(4, 2)` (`zmodSevenSysMDSMatrix` over
`ZMod 7`): the recovery hypergraph has `8` minimal recovery edges, and whenever `1 ≤ d 0` and
`d 1 < 1`, any Greedy matching fixes `5` edge weights (`(0, {0}) ↦ 1`, `(1, {1}) ↦ d 1`, and
`(1, {0, 2}), (1, {0, 3}), (1, {2, 3}) ↦ 0`), leaving only the `3` edges `(0, {1, 2})`,
`(0, {1, 3})`, `(0, {2, 3})` free with sum `d 0 - 1`. In particular, `![3 / 2, 3 / 4]` admits
a Greedy matching with forced weights and non-systematic sum `1 / 2`. -/
theorem figureFour_greedy_reduction :
    let hM := isSystematicMDSMatrix_zmodSevenSysMDSMatrix
    let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
    let e00 := sysRecoveryEdge hM (le_refl 2) (by decide) 0 (by decide)
    let e11 := sysRecoveryEdge hM (le_refl 2) (by decide) 1 (by decide)
    let mkNS : (j : Fin 2) → (R : Finset (Fin 4)) →
        (⟨j.1, lt_of_lt_of_le j.2 (by decide)⟩ ∉ R) → R.card = 2 →
        TauCeti.RecoveryEdge G := fun j R hnot hcard ↦
      ⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
        (Or.inr ⟨fun _ ↦ hnot, hcard⟩)⟩
    let e102 := mkNS 1 {0, 2} (by decide) (by decide)
    let e103 := mkNS 1 {0, 3} (by decide) (by decide)
    let e123 := mkNS 1 {2, 3} (by decide) (by decide)
    let e012 := mkNS 0 {1, 2} (by decide) (by decide)
    let e013 := mkNS 0 {1, 3} (by decide) (by decide)
    let e023 := mkNS 0 {2, 3} (by decide) (by decide)
    let fixed : Finset (TauCeti.RecoveryEdge G) := {e00, e11, e102, e103, e123}
    let free : Finset (TauCeti.RecoveryEdge G) := {e012, e013, e023}
    (TauCeti.recoveryHypergraph G).edges.card = 8 ∧
      fixed.card = 5 ∧ free.card = 3 ∧ Disjoint fixed free ∧
      fixed ∪ free = (TauCeti.recoveryHypergraph G).edges ∧
      (∀ (d : Fin 2 → ℝ) (w : TauCeti.RecoveryEdge G → ℝ),
        IsGreedyMatching hM (le_refl 2) (by decide) d w → 1 ≤ d 0 → d 1 < 1 →
        w e00 = 1 ∧ w e11 = d 1 ∧ w e102 = 0 ∧ w e103 = 0 ∧ w e123 = 0 ∧
        w e012 + w e013 + w e023 = d 0 - 1) ∧
      ∃ w : TauCeti.RecoveryEdge G → ℝ,
        IsGreedyMatching hM (le_refl 2) (by decide) ![3 / 2, 3 / 4] w ∧
        w e00 = 1 ∧ w e11 = 3 / 4 ∧ w e102 = 0 ∧ w e103 = 0 ∧ w e123 = 0 ∧
        w e012 + w e013 + w e023 = 1 / 2 := by
  classical
  dsimp only
  have hM := isSystematicMDSMatrix_zmodSevenSysMDSMatrix
  let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
  let e00 := sysRecoveryEdge hM (le_refl 2) (by decide) 0 (by decide)
  let e11 := sysRecoveryEdge hM (le_refl 2) (by decide) 1 (by decide)
  let mkNS : (j : Fin 2) → (R : Finset (Fin 4)) →
      (⟨j.1, lt_of_lt_of_le j.2 (by decide)⟩ ∉ R) → R.card = 2 →
      TauCeti.RecoveryEdge G := fun j R hnot hcard ↦
    ⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
      (Or.inr ⟨fun _ ↦ hnot, hcard⟩)⟩
  let e102 := mkNS 1 {0, 2} (by decide) (by decide)
  let e103 := mkNS 1 {0, 3} (by decide) (by decide)
  let e123 := mkNS 1 {2, 3} (by decide) (by decide)
  let e012 := mkNS 0 {1, 2} (by decide) (by decide)
  let e013 := mkNS 0 {1, 3} (by decide) (by decide)
  let e023 := mkNS 0 {2, 3} (by decide) (by decide)
  let fixed : Finset (TauCeti.RecoveryEdge G) := {e00, e11, e102, e103, e123}
  let free : Finset (TauCeti.RecoveryEdge G) := {e012, e013, e023}
  have he_ne : ∀ a b : TauCeti.RecoveryEdge G, a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h hab ↦ h (congrArg Subtype.val hab)
  have hfixed_card : fixed.card = 5 := by
    have h1 : e103 ∉ ({e123} : Finset _) := by
      rw [Finset.mem_singleton, Subtype.ext_iff]
      dsimp [e103, e123, mkNS]; decide
    have h2 : e102 ∉ ({e103, e123} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff]
      dsimp [e102, e103, e123, mkNS]; decide
    have h3 : e11 ∉ ({e102, e103, e123} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff]
      dsimp [e11, e102, e103, e123, mkNS, sysRecoveryEdge]; decide
    have h4 : e00 ∉ ({e11, e102, e103, e123} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff]
      dsimp [e00, e11, e102, e103, e123, mkNS, sysRecoveryEdge]; decide
    simp only [fixed]
    rw [Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h3,
      Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hfree_card : free.card = 3 := by
    have h1 : e013 ∉ ({e023} : Finset _) := by
      rw [Finset.mem_singleton, Subtype.ext_iff]
      dsimp [e013, e023, mkNS]; decide
    have h2 : e012 ∉ ({e013, e023} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff]
      dsimp [e012, e013, e023, mkNS]; decide
    simp only [free]
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hdisj : Disjoint fixed free := by
    rw [Finset.disjoint_left]
    intro e he_fix he_free
    simp only [fixed, free, Finset.mem_insert, Finset.mem_singleton] at he_fix he_free
    rcases he_fix with rfl | rfl | rfl | rfl | rfl <;>
      rcases he_free with h | h | h <;>
      exact absurd (congrArg Subtype.val h) (by
        dsimp [e00, e11, e102, e103, e123, e012, e013, e023, mkNS, sysRecoveryEdge]; decide)
  have hunion : fixed ∪ free = (TauCeti.recoveryHypergraph G).edges := by
    ext e
    refine ⟨fun _ ↦ TauCeti.mem_recoveryHypergraph_edges G e, fun _ ↦ ?_⟩
    simp only [Finset.mem_union, fixed, free, Finset.mem_insert, Finset.mem_singleton]
    have hmem : ∀ (j : Fin 2) (R : Finset (Fin 4)),
        ((j.1 < 2 ∧ R = {⟨j.1, lt_of_lt_of_le j.2 (by decide)⟩}) ∨
          ((j.1 < 2 → ⟨j.1, lt_of_lt_of_le j.2 (by decide)⟩ ∉ R) ∧ R.card = 2)) →
        e.1 = (j, R) →
        e = e00 ∨ e = e11 ∨ e = e102 ∨ e = e103 ∨ e = e123 ∨
          e = e012 ∨ e = e013 ∨ e = e023 := by
      rintro j R (⟨_, rfl⟩ | ⟨hnot, hcard⟩) heq
      · fin_cases j
        · left; exact Subtype.ext heq
        · right; left; exact Subtype.ext heq
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        fin_cases j
        · have ha0 : a ≠ 0 := fun h ↦ hnot (by decide) (by simp [h])
          have hb0 : b ≠ 0 := fun h ↦ hnot (by decide) (by simp [h])
          fin_cases a <;> fin_cases b <;>
            (try exact absurd rfl hab) <;>
            (try exact absurd rfl ha0) <;>
            (try exact absurd rfl hb0)
          · right; right; right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e012, mkNS]))
          · right; right; right; right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e013, mkNS]))
          · right; right; right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e012, mkNS, Finset.pair_comm]))
          · right; right; right; right; right; right; right
            exact Subtype.ext (heq.trans (by simp [e023, mkNS]))
          · right; right; right; right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e013, mkNS, Finset.pair_comm]))
          · right; right; right; right; right; right; right
            exact Subtype.ext (heq.trans (by simp [e023, mkNS, Finset.pair_comm]))
        · have ha1 : a ≠ 1 := fun h ↦ hnot (by decide) (by simp [h])
          have hb1 : b ≠ 1 := fun h ↦ hnot (by decide) (by simp [h])
          fin_cases a <;> fin_cases b <;>
            (try exact absurd rfl hab) <;>
            (try exact absurd rfl ha1) <;>
            (try exact absurd rfl hb1)
          · right; right; left
            exact Subtype.ext (heq.trans (by simp [e102, mkNS]))
          · right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e103, mkNS]))
          · right; right; left
            exact Subtype.ext (heq.trans (by simp [e102, mkNS, Finset.pair_comm]))
          · right; right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e123, mkNS]))
          · right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e103, mkNS, Finset.pair_comm]))
          · right; right; right; right; left
            exact Subtype.ext (heq.trans (by simp [e123, mkNS, Finset.pair_comm]))
    have hc := hmem e.1.1 e.1.2
      ((isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mp e.2) rfl
    rcases hc with h | h | h | h | h | h | h | h <;> tauto
  have hcard_total : (TauCeti.recoveryHypergraph G).edges.card = 8 := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hfixed_card, hfree_card]
  have hreduce : ∀ (d : Fin 2 → ℝ) (w : TauCeti.RecoveryEdge G → ℝ),
      IsGreedyMatching hM (le_refl 2) (by decide) d w → 1 ≤ d 0 → d 1 < 1 →
      w e00 = 1 ∧ w e11 = d 1 ∧ w e102 = 0 ∧ w e103 = 0 ∧ w e123 = 0 ∧
      w e012 + w e013 + w e023 = d 0 - 1 := by
    intro d w hw hd0 hd1
    have hw00 : w e00 = 1 := by rw [hw.2.2 0 (by decide), min_eq_right hd0]
    have hw11 : w e11 = d 1 := by rw [hw.2.2 1 (by decide), min_eq_left hd1.le]
    have hw102 : w e102 = 0 := hw.eq_zero_of_lt_one (by decide) hd1
      (he_ne e102 e11 (by dsimp [e102, e11, mkNS, sysRecoveryEdge]; decide)) rfl
    have hw103 : w e103 = 0 := hw.eq_zero_of_lt_one (by decide) hd1
      (he_ne e103 e11 (by dsimp [e103, e11, mkNS, sysRecoveryEdge]; decide)) rfl
    have hw123 : w e123 = 0 := hw.eq_zero_of_lt_one (by decide) hd1
      (he_ne e123 e11 (by dsimp [e123, e11, mkNS, sysRecoveryEdge]; decide)) rfl
    have hns0 : ∑ e ∈ (TauCeti.recoveryHypergraph G).edges with
        e.1.1 = 0 ∧ ¬(e.1.2.card = 1 ∧ e.1.1.1 < 2), w e = max (d 0 - 1) 0 :=
      hw.sum_nonSys_eq_of_lt (by decide) (by decide)
    have hfilt_eq : (TauCeti.recoveryHypergraph G).edges.filter
        (fun e ↦ e.1.1 = 0 ∧ ¬(e.1.2.card = 1 ∧ e.1.1.1 < 2)) = free := by
      ext e
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨he_mem, he0, hns⟩
        have he_u : e ∈ fixed ∪ free := hunion.symm ▸ he_mem
        rcases Finset.mem_union.mp he_u with he_fix | he_free
        · exfalso
          simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at he_fix
          rcases he_fix with rfl | rfl | rfl | rfl | rfl
          · exact hns (by simp [e00])
          · simp [e11] at he0
          · simp [e102, mkNS] at he0
          · simp [e103, mkNS] at he0
          · simp [e123, mkNS] at he0
        · exact he_free
      · intro he_free
        refine ⟨TauCeti.mem_recoveryHypergraph_edges G e, ?_⟩
        simp only [free, Finset.mem_insert, Finset.mem_singleton] at he_free
        rcases he_free with rfl | rfl | rfl <;>
          simp [e012, e013, e023, mkNS]
    rw [hfilt_eq, max_eq_left (sub_nonneg.mpr hd0)] at hns0
    have hfree_sum : ∑ e ∈ free, w e = w e012 + w e013 + w e023 := by
      have h1 : e013 ∉ ({e023} : Finset _) := by
        rw [Finset.mem_singleton, Subtype.ext_iff]
        dsimp [e013, e023, mkNS]; decide
      have h2 : e012 ∉ ({e013, e023} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff]
        dsimp [e012, e013, e023, mkNS]; decide
      simp only [free]
      rw [Finset.sum_insert h2, Finset.sum_insert h1, Finset.sum_singleton]
      ring
    rw [← hfree_sum]
    exact ⟨hw00, hw11, hw102, hw103, hw123, hns0⟩
  have hmem_ex : (![3 / 2, 3 / 4] : Fin 2 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    obtain ⟨_, _, _, _, _, _, _, _, hmem⟩ := exampleOne_fracMatchings
    exact hmem
  obtain ⟨w, hw⟩ := exists_isGreedyMatching_of_mem_serviceRateRegion hM (by decide) (le_refl 2)
    (by decide) hmem_ex
  have hw_red := hreduce ![3 / 2, 3 / 4] w hw (by norm_num) (by norm_num)
  refine ⟨hcard_total, hfixed_card, hfree_card, hdisj, hunion, hreduce, w, hw, ?_⟩
  norm_num at hw_red
  exact hw_red

end GreedyMatching

end Papers.arxiv_2504_17244
