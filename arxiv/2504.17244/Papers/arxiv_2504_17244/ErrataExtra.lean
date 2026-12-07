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

public import Papers.arxiv_2504_17244.SubgraphSlicing

/-!
# Additional Compiled-Source Discrepancies and Sharp Repairs

This module formalizes two further discrepancies in the compiled source
`SRR_of_MDS_T-IT_revision1.tex` (`arXiv:2504.17244v2`), together
with explicit counterexamples on genuine MDS recovery hypergraphs and sharp repaired statements.

1. **Section 6.2, systematic constraint-drop remark (`n ≥ k + i`, `i = k`, L1320):**
   At L1320, the text states that when `i = k`, the second constraint (`A = Finset.univ`,
   `k * ∑ d_j ≤ n + k (k - 1)`) and the last constraint (`A = ∅`, `∑ d_j ≤ n`) are linearly
   dependent and claims *"only the tighter one—the last constraint—remains effective"*. When
   `k < n` and `2 ≤ k`, the **second** constraint (`A = Finset.univ`) is strictly tighter than
   the **last** constraint (`A = ∅`):
   - *General family (`2 ≤ k`, `2 * k ≤ n`)*: the uniform vector
     `d_j = (n + (k - 1)^2) / (k + (k - 1)^2)` satisfies nonnegativity and **all** `2^k - 1`
     proper-subset constraints `A ≠ Finset.univ` (including the last constraint `A = ∅`), yet
     violates the second constraint `A = Finset.univ` and lies outside `S_k(n, k)`.
   - *Concrete `G_2(4, 2)` witness over `ZMod 7` (`q = 7 ≥ 7`)*: `![5 / 3, 5 / 3]` satisfies
     nonnegativity, `A = {0}`, `A = {1}`, and the last constraint `A = ∅`, yet violates the
     second constraint `A = {0, 1}` (`20 / 3 > 6`) and lies outside `S_2(4, 2)`. Likewise
     `![4, 0]` satisfies nonnegativity and the last constraint while lying outside `S_2(4, 2)`.
   - *Sharp repair*: `serviceRateRegion_systematic_eq_nonempty_subsets` (`SubgraphSlicing.lean`)
     drops the redundant last constraint `A = ∅` while retaining the second constraint
     `A = Finset.univ`.

2. **Appendix A, Dual polyhedron boundedness claim (`app:duality`, L1919):**
   L1919 states that *"the constraints for both the Primal and Dual problems define non-empty,
   bounded polytopes (since all weights are non-negative and bounded by the number of vertices or
   edges)"*. While the Primal fractional matching set `{w | H.IsFracMatching w}` is nonempty and
   compact (hence bounded inside `[0, 1]^E` when edges are nonempty), the Dual fractional vertex
   cover set `{y | H.IsFracVertexCover y}` is **unbounded** whenever `H.verts.Nonempty` (e.g.,
   for every MDS recovery hypergraph with `1 ≤ n`), since it contains the infinite ray
   `t ↦ (1 + t) • 1` (`t ≥ 0`).
   - *Sharp repair*: Primal compactness (`0 ≤ w e ≤ 1`) and direct LP strong duality
     (`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`) yield
     optimal primal and dual solutions without boundedness of the full dual polyhedron, and any
     dual feasible `y` clamps to `min (y v) 1` inside the compact box `[0, 1]^V` without
     increasing objective value.

## Main declarations

- `erratum4_uniform_nonuniv_valid`, `erratum4_uniform_not_mem`, `erratum4_zmod7_counterexample`:
  Erratum 4 general and `ZMod 7` `G_2(4, 2)` counterexamples.
- `erratum5_fracVertexCover_unbounded`, `erratum5_mdsRecoveryHypergraph_dual_unbounded`,
  `erratum5_zmod7_dual_unbounded`, `erratum5_primal_compact_and_dual_clamp_repair`: Erratum 5
  general/concrete dual unboundedness disproofs and primal-compactness + clamping repair.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

local instance instFactPrime7EE : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Erratum 4: Systematic `i = k` tighter-constraint reversal (Section 6.2, L1320) -/

section ErratumFour

/-- Uniform vector satisfying every proper-subset capacity constraint `A ≠ Finset.univ` for
`S_k(n, k)` (`2 ≤ k < n`) while violating the `A = Finset.univ` ("second") constraint. -/
noncomputable def erratum4Point (k n : ℕ) : Fin k → ℝ :=
  fun _ ↦ ((n : ℝ) + ((k : ℝ) - 1) ^ 2) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `erratum4Point`. -/
lemma erratum4Point_def (k n : ℕ) :
    erratum4Point k n =
      fun _ ↦ ((n : ℝ) + ((k : ℝ) - 1) ^ 2) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2) := rfl

/-- Entry evaluation of `erratum4Point`. -/
@[simp, grind =]
lemma erratum4Point_apply (k n : ℕ) (j : Fin k) :
    erratum4Point k n j =
      ((n : ℝ) + ((k : ℝ) - 1) ^ 2) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2) := rfl

/-- For `2 ≤ k < n`, `erratum4Point k n` is nonnegative and satisfies **every** Theorem 4 subset
inequality except `A = Finset.univ` (in particular, it satisfies the "last" inequality `A = ∅`).
-/
theorem erratum4_uniform_nonuniv_valid {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    (∀ j : Fin k, 0 ≤ erratum4Point k n j) ∧
      (∑ j : Fin k, erratum4Point k n j ≤ (n : ℝ)) ∧
      (∀ A : Finset (Fin k), A ≠ Finset.univ →
        (k : ℝ) * ∑ j ∈ A, erratum4Point k n j +
            ∑ j ∈ Finset.univ \ A, erratum4Point k n j ≤
          (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) ∧
      ¬ ((k : ℝ) * ∑ j : Fin k, erratum4Point k n j ≤
        (n : ℝ) + (k : ℝ) * ((k : ℝ) - 1)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkn_real : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hden_pos : (0 : ℝ) < (k : ℝ) + ((k : ℝ) - 1) ^ 2 := by positivity
  have hc0 : ∀ j : Fin k, 0 ≤ erratum4Point k n j := fun j ↦ by
    rw [erratum4Point_apply]
    exact div_nonneg (by positivity) hden_pos.le
  have hnonuniv : ∀ A : Finset (Fin k), A ≠ Finset.univ →
      (k : ℝ) * ∑ j ∈ A, erratum4Point k n j + ∑ j ∈ Finset.univ \ A, erratum4Point k n j ≤
        (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) := fun A hAne ↦ by
    have hcard_lt : A.card < k := by
      have hss : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hAne
      simpa using Finset.card_lt_card hss
    have ha_le : (A.card : ℝ) ≤ (k : ℝ) - 1 := by
      have hnat : A.card + 1 ≤ k := hcard_lt
      have hR : (A.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiff_card : (Finset.univ \ A).card = k - A.card := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    have hdiff_real : ((Finset.univ \ A).card : ℝ) = (k : ℝ) - (A.card : ℝ) := by
      rw [hdiff_card, Nat.cast_sub hcard_lt.le]
    simp only [erratum4Point_apply, Finset.sum_const, nsmul_eq_mul, hdiff_real]
    rw [show (k : ℝ) * ((A.card : ℝ) *
        (((n : ℝ) + ((k : ℝ) - 1) ^ 2) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2))) +
        ((k : ℝ) - (A.card : ℝ)) *
          (((n : ℝ) + ((k : ℝ) - 1) ^ 2) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2)) =
        (((k : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) * ((n : ℝ) + ((k : ℝ) - 1) ^ 2)) /
          ((k : ℝ) + ((k : ℝ) - 1) ^ 2) by ring]
    rw [div_le_iff₀ hden_pos]
    have hgap : (k : ℝ) - 1 - (A.card : ℝ) ≥ 0 := by linarith
    have hk1_nonneg : (k : ℝ) - 1 ≥ 0 := by linarith
    have hn_gap : (n : ℝ) - (k : ℝ) ≥ 0 := by linarith
    have hid :
        ((n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) + ((k : ℝ) - 1) ^ 2) -
          ((k : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1)) * ((n : ℝ) + ((k : ℝ) - 1) ^ 2) =
        ((k : ℝ) - 1) * ((k : ℝ) - 1 - (A.card : ℝ)) * ((n : ℝ) - (k : ℝ)) := by ring
    have hnonneg : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 1 - (A.card : ℝ)) * ((n : ℝ) - (k : ℝ)) :=
      mul_nonneg (mul_nonneg hk1_nonneg hgap) hn_gap
    linarith
  have h0_ne : (∅ : Finset (Fin k)) ≠ Finset.univ := fun h ↦ by
    have hmem : (⟨0, by omega⟩ : Fin k) ∈ (∅ : Finset (Fin k)) := h ▸ Finset.mem_univ _
    simp at hmem
  have hempty : ∑ j : Fin k, erratum4Point k n j ≤ (n : ℝ) := by
    have h0 := hnonuniv ∅ h0_ne
    simpa using h0
  refine ⟨hc0, hempty, hnonuniv, fun hbad ↦ ?_⟩
  simp only [erratum4Point_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hbad
  rw [show (k : ℝ) * ((k : ℝ) *
      (((n : ℝ) + ((k : ℝ) - 1) ^ 2) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2))) =
      ((k : ℝ) * (k : ℝ) * ((n : ℝ) + ((k : ℝ) - 1) ^ 2)) / ((k : ℝ) + ((k : ℝ) - 1) ^ 2)
      by ring, div_le_iff₀ hden_pos] at hbad
  have hid :
      ((k : ℝ) * (k : ℝ) * ((n : ℝ) + ((k : ℝ) - 1) ^ 2)) -
        ((n : ℝ) + (k : ℝ) * ((k : ℝ) - 1)) * ((k : ℝ) + ((k : ℝ) - 1) ^ 2) =
      ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) := by ring
  have hpos : 0 < ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- For any `2 ≤ k < n` and any systematic MDS matrix `M : Matrix (Fin k) (Fin (k + n)) F`,
`erratum4Point k n ∉ S_k(n, k)`, even though it satisfies nonnegativity and every Theorem 4
constraint other than `A = Finset.univ`. -/
theorem erratum4_uniform_not_mem {F : Type*} [Field F] {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M) :
    erratum4Point k n ∉ TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1) :=
  by
  intro hmem
  have hb := sharp_capacity_bound_mdsInterpMatrix hM (le_refl k) hkn.le hmem Finset.univ
  have hfilt : Finset.univ.filter (fun j : Fin k ↦ k ≤ j.1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact absurd (Finset.mem_filter.mp hj).2 (Nat.not_le.mpr j.2)
  rw [hfilt, Finset.sum_empty, add_zero, Finset.sdiff_self, Finset.sum_empty, add_zero,
    Finset.card_univ, Fintype.card_fin] at hb
  simp only [Fin.castLE_refl] at hb
  exact (erratum4_uniform_nonuniv_valid hk2 hkn).2.2.2 hb

/-- **Concrete `ZMod 7` counterexample for Erratum 4 (`G_2(4, 2)` over `ZMod 7`)**:
`![5 / 3, 5 / 3]` satisfies nonnegativity, `A = {0}`, `A = {1}`, and the "last" constraint
`A = ∅` (`d 0 + d 1 ≤ 4`), yet fails the "second" constraint `A = {0, 1}` (`2 (d 0 + d 1) ≤ 6`)
and lies outside `S_2(4, 2)`. Likewise `![4, 0]` satisfies nonnegativity and `A = ∅` yet lies
outside `S_2(4, 2)`. -/
theorem erratum4_zmod7_counterexample :
    let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
    let d : Fin 2 → ℝ := ![5 / 3, 5 / 3]
    let d₁ : Fin 2 → ℝ := ![4, 0]
    (∀ j : Fin 2, 0 ≤ d j) ∧
      2 * d 0 + d 1 ≤ 5 ∧
      2 * d 1 + d 0 ≤ 5 ∧
      d 0 + d 1 ≤ 4 ∧
      ¬ (2 * (d 0 + d 1) ≤ 6) ∧
      d ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
    (∀ j : Fin 2, 0 ≤ d₁ j) ∧
      d₁ 0 + d₁ 1 ≤ 4 ∧
      d₁ ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  dsimp only
  have hM := isSystematicMDSMatrix_zmodSevenSysMDSMatrix
  let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
  let d : Fin 2 → ℝ := ![5 / 3, 5 / 3]
  let d₁ : Fin 2 → ℝ := ![4, 0]
  have hd_eq : d = erratum4Point 2 4 := by
    ext j; fin_cases j <;> simp [d, erratum4Point] <;> norm_num
  have hd_not : d ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    rw [hd_eq]
    exact erratum4_uniform_not_mem (by decide) (by decide) hM
  have hd₁_not : d₁ ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    intro hmem
    have hb := sharp_capacity_bound_mdsInterpMatrix hM (le_refl 2) (by decide) hmem Finset.univ
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ j.1) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, add_zero, Finset.sdiff_self, Finset.sum_empty, add_zero,
      Finset.card_univ, Fintype.card_fin] at hb
    simp only [Fin.castLE_refl, Fin.sum_univ_two] at hb
    norm_num [d₁] at hb
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [d], by norm_num [d], by norm_num [d],
    by norm_num [d], by norm_num [d], hd_not, fun j ↦ by fin_cases j <;> norm_num [d₁],
    by norm_num [d₁], hd₁_not⟩

end ErratumFour

/-! ### Erratum 5: Unboundedness of Dual Fractional Vertex Cover Polyhedron (L1919) -/

section ErratumFive

/-- **General unboundedness of the fractional vertex cover polyhedron**: whenever a finite
multi-hypergraph `H` has at least one active vertex and every active edge is nonempty,
`{y : V → ℝ | H.IsFracVertexCover y}` is nonempty, contains the infinite ray `t ↦ (1 + t) • 1`
for all `t ≥ 0`, and is **not** bounded (`¬ Bornology.IsBounded`). -/
theorem erratum5_fracVertexCover_unbounded {V E : Type*}
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    {y : V → ℝ | H.IsFracVertexCover y}.Nonempty ∧
      (∀ t : ℝ, 0 ≤ t → H.IsFracVertexCover (fun _ ↦ 1 + t)) ∧
      ¬ Bornology.IsBounded {y : V → ℝ | H.IsFracVertexCover y} := by
  have hcov : ∀ t : ℝ, 0 ≤ t → H.IsFracVertexCover (fun _ ↦ 1 + t) := fun t ht ↦ by
    refine ⟨fun _ _ ↦ by linarith, fun e he ↦ ?_⟩
    obtain ⟨v, hv⟩ := hH e he
    calc (1 : ℝ) ≤ 1 + t := by linarith
      _ = ∑ v ∈ ({v} : Finset V), (1 + t) := by simp
      _ ≤ ∑ u ∈ H.inc e, (1 + t) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hv)
            (fun _ _ _ ↦ by linarith)
  have h1 : H.IsFracVertexCover (fun _ ↦ (1 : ℝ)) := by
    simpa only [add_zero] using hcov 0 le_rfl
  refine ⟨⟨fun _ ↦ 1, h1⟩, hcov, fun hbdd ↦ ?_⟩
  obtain ⟨v₀, _⟩ := hV
  have hbdd_coord : Bornology.IsBounded
      ((Function.eval v₀) '' {y : V → ℝ | H.IsFracVertexCover y}) :=
    hbdd.image_eval v₀
  rw [Metric.isBounded_iff] at hbdd_coord
  obtain ⟨C, hC⟩ := hbdd_coord
  let t : ℝ := max C 0 + 1
  have ht0 : 0 ≤ t := by positivity
  have hdist : dist (1 : ℝ) (1 + t) ≤ C :=
    hC ⟨fun _ ↦ 1, h1, rfl⟩ ⟨fun _ ↦ 1 + t, hcov t ht0, rfl⟩
  rw [Real.dist_eq, show (1 : ℝ) - (1 + t) = -t by ring, abs_neg, abs_of_nonneg ht0] at hdist
  have hC_lt : C < t := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  linarith

/-- **Unboundedness of the dual LP polyhedron on MDS recovery hypergraphs**: for every field `F`,
`1 ≤ k ≤ n`, `i ≤ k`, and generator matrix `G : Matrix (Fin k) (Fin n) F`, both
`{y | (TauCeti.recoveryHypergraph G).IsFracVertexCover y}` and
`{y | (auxRecoveryHypergraph G i hi hk).IsFracVertexCover y}` are unbounded. -/
theorem erratum5_mdsRecoveryHypergraph_dual_unbounded {F : Type*} [Field F] {k n i : ℕ}
    (hk1 : 1 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (G : Matrix (Fin k) (Fin n) F) :
    ¬ Bornology.IsBounded
        {y : Fin n → ℝ | (TauCeti.recoveryHypergraph G).IsFracVertexCover y} ∧
      ¬ Bornology.IsBounded
        {y : Fin n ⊕ Fin i → ℝ | (auxRecoveryHypergraph G i hi hk).IsFracVertexCover y} := by
  have hn_pos : 0 < n := lt_of_lt_of_le hk1 hk
  let v₀ : Fin n := ⟨0, hn_pos⟩
  have hV₁ : (TauCeti.recoveryHypergraph G).verts.Nonempty := ⟨v₀, by simp⟩
  have hV₂ : (auxRecoveryHypergraph G i hi hk).verts.Nonempty := ⟨Sum.inl v₀, by simp⟩
  exact ⟨(erratum5_fracVertexCover_unbounded hV₁
      (TauCeti.recoveryHypergraph_inc_nonempty G)).2.2,
    (erratum5_fracVertexCover_unbounded hV₂
      (auxRecoveryHypergraph_inc_nonempty G i hi hk)).2.2⟩

/-- **Concrete `ZMod 7` counterexample for Erratum 5 (`Γ_2(4, 2)` over `ZMod 7`)**:
the dual fractional vertex cover polyhedra of `TauCeti.recoveryHypergraph (G_2(4, 2))` and
`auxRecoveryHypergraph (G_2(4, 2))` both contain the ray `t ↦ (1 + t) • 1` (`t ≥ 0`) and are
unbounded. -/
theorem erratum5_zmod7_dual_unbounded :
    let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
    (∀ t : ℝ, 0 ≤ t → (TauCeti.recoveryHypergraph G).IsFracVertexCover (fun _ ↦ 1 + t)) ∧
      ¬ Bornology.IsBounded
        {y : Fin 4 → ℝ | (TauCeti.recoveryHypergraph G).IsFracVertexCover y} ∧
      (∀ t : ℝ, 0 ≤ t →
        (auxRecoveryHypergraph G 2 (le_refl 2) (by decide)).IsFracVertexCover (fun _ ↦ 1 + t)) ∧
      ¬ Bornology.IsBounded
        {y : Fin 4 ⊕ Fin 2 → ℝ |
          (auxRecoveryHypergraph G 2 (le_refl 2) (by decide)).IsFracVertexCover y} := by
  dsimp only
  let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
  have hV₁ : (TauCeti.recoveryHypergraph G).verts.Nonempty := ⟨0, by simp⟩
  have hV₂ : (auxRecoveryHypergraph G 2 (le_refl 2) (by decide)).verts.Nonempty :=
    ⟨Sum.inl 0, by simp⟩
  have h₁ := erratum5_fracVertexCover_unbounded hV₁ (TauCeti.recoveryHypergraph_inc_nonempty G)
  have h₂ := erratum5_fracVertexCover_unbounded hV₂
    (auxRecoveryHypergraph_inc_nonempty G 2 (le_refl 2) (by decide))
  exact ⟨h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2⟩

/-- **Sharp repair for Appendix A strong duality**: when `H.edges = Finset.univ` and every edge
is nonempty:
1. the Primal fractional matching set `{w | H.IsFracMatching w}` is **compact** (hence closed
   and bounded, inside `[0, 1]^E`);
2. every Dual fractional vertex cover `y` clamps pointwise to `min (y v) 1` inside the compact
   box `[0, 1]^V` while remaining a valid cover with
   `vertexCoverSize (min · 1) ≤ vertexCoverSize y`;
3. optimal primal and dual solutions still attain `H.matchingNumber = H.vertexCoverNumber`. -/
theorem erratum5_primal_compact_and_dual_clamp_repair {V E : Type*} [Fintype V] [Fintype E]
    {H : MultiHypergraph V E} (hE : H.edges = Finset.univ) (hV : H.verts = Finset.univ)
    (hH : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    IsCompact {w : E → ℝ | H.IsFracMatching w} ∧
      (∀ w, H.IsFracMatching w → ∀ e : E, 0 ≤ w e ∧ w e ≤ 1) ∧
      (∀ y : V → ℝ, H.IsFracVertexCover y →
        let y' : V → ℝ := fun v ↦ min (y v) 1
        H.IsFracVertexCover y' ∧ (∀ v : V, 0 ≤ y' v ∧ y' v ≤ 1) ∧
          H.vertexCoverSize y' ≤ H.vertexCoverSize y) ∧
      ∃ (y : V → ℝ) (w : E → ℝ),
        H.IsFracVertexCover y ∧ H.IsFracMatching w ∧
        (∀ v : V, 0 ≤ y v ∧ y v ≤ 1) ∧
        H.matchingSize w = H.matchingNumber ∧
        H.vertexCoverSize y = H.vertexCoverNumber ∧
        H.matchingNumber = H.vertexCoverNumber := by
  have hw_box : ∀ w : E → ℝ, H.IsFracMatching w → ∀ e : E, 0 ≤ w e ∧ w e ≤ 1 := by
    intro w hw e
    have he : e ∈ H.edges := by rw [hE]; exact Finset.mem_univ e
    refine ⟨hw.nonneg he, ?_⟩
    obtain ⟨v, hv⟩ := hH e he
    have hv_verts : v ∈ H.verts := H.inc_subset_verts he hv
    have he_inc : e ∈ H.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩
    exact (Finset.single_le_sum (fun e' he' ↦
      hw.nonneg (MultiHypergraph.mem_incEdges_iff.mp he').1) he_inc).trans
      (hw.sum_incEdges_le hv_verts)
  have hclosed : IsClosed {w : E → ℝ | H.IsFracMatching w} := by
    have heq : {w : E → ℝ | H.IsFracMatching w} =
        (⋂ e : E, {w : E → ℝ | 0 ≤ w e}) ∩
          (⋂ v : V, {w : E → ℝ | ∑ e ∈ H.incEdges v, w e ≤ 1}) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        MultiHypergraph.isFracMatching_iff, hE, hV, Finset.mem_univ, forall_true_left]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e))
      (isClosed_iInter fun v ↦ isClosed_le (by fun_prop) continuous_const)
  have hbox_compact : IsCompact (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hprimal_compact : IsCompact {w : E → ℝ | H.IsFracMatching w} :=
    hbox_compact.of_isClosed_subset hclosed fun w hw e _ ↦ hw_box w hw e
  have hclamp : ∀ y : V → ℝ, H.IsFracVertexCover y →
      let y' : V → ℝ := fun v ↦ min (y v) 1
      H.IsFracVertexCover y' ∧ (∀ v : V, 0 ≤ y' v ∧ y' v ≤ 1) ∧
        H.vertexCoverSize y' ≤ H.vertexCoverSize y := by
    intro y hy
    dsimp only
    let y' : V → ℝ := fun v ↦ min (y v) 1
    have hy'0 : ∀ v ∈ H.verts, 0 ≤ y' v := fun v hv ↦
      le_min (hy.nonneg hv) zero_le_one
    have hy'cov : ∀ e ∈ H.edges, 1 ≤ ∑ v ∈ H.inc e, y' v := fun e he ↦ by
      by_cases hex : ∃ v ∈ H.inc e, 1 ≤ y v
      · obtain ⟨v, hv, hv1⟩ := hex
        have hy'v : y' v = 1 := min_eq_right hv1
        calc (1 : ℝ) = y' v := hy'v.symm
          _ ≤ ∑ u ∈ H.inc e, y' u :=
              Finset.single_le_sum (fun u hu ↦ hy'0 u (H.inc_subset_verts he hu)) hv
      · push Not at hex
        have heq_sum : ∑ v ∈ H.inc e, y' v = ∑ v ∈ H.inc e, y v :=
          Finset.sum_congr rfl fun v hv ↦ min_eq_left (hex v hv).le
        rw [heq_sum]
        exact hy.one_le_sum_inc he
    refine ⟨⟨hy'0, hy'cov⟩, fun v ↦ ⟨hy'0 v (by rw [hV]; exact Finset.mem_univ v),
      min_le_right _ _⟩, ?_⟩
    rw [MultiHypergraph.vertexCoverSize_def, MultiHypergraph.vertexCoverSize_def]
    exact Finset.sum_le_sum fun v _ ↦ min_le_left _ _
  obtain ⟨y₀, w, hy₀_cov, hw_match, hmatch_num, hcov₀_num, hduality⟩ :=
    MultiHypergraph.exists_isFracVertexCover_and_isFracMatching_eq_of_nonempty_inc hH
  obtain ⟨hy'_cov, hy'_box, hsz_le⟩ := hclamp y₀ hy₀_cov
  have hcov'_num : H.vertexCoverSize (fun v ↦ min (y₀ v) 1) = H.vertexCoverNumber :=
    le_antisymm (hsz_le.trans hcov₀_num.le)
      (MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy'_cov)
  exact ⟨hprimal_compact, hw_box, hclamp, fun v ↦ min (y₀ v) 1, w, hy'_cov, hw_match, hy'_box,
    hmatch_num, hcov'_num, hduality⟩

end ErratumFive

end Papers.arxiv_2504_17244
