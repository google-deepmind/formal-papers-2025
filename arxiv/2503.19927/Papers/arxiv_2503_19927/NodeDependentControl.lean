module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Fully personalized PageRank and algebraic methods to distribute a random
   walker", arXiv:2503.19927 (v1), https://arxiv.org/abs/2503.19927v1, DOI:
   https://doi.org/10.1007/s40314-025-03336-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19927.NodeDependentLocalization

/-!
# Complete Control and Ranking Control for Node-Dependent Restart PageRank

Formalization of the complete control and ranking control results for node-dependent restart
PageRank (NPR) from Section 4.3 of Contreras-Aso, Criado,
and Romance (`arXiv:2503.19927v1`), proved under standard Lean axioms over canonical shared
carriers (`TopologicalSpace.stdSimplexInterior`, `IsPreorder`, `Std.Total`,
`Order.RepresentsTotalPreorder`):

1. **Complete control of NPR**: exact characterization
   `exists_posSimplex_ndrPageRankVec_iff` and the paper's sufficient max-damping bound
   `exists_posSimplex_ndrPageRankVec_of_sup_lt`.
2. **Ranking control of NPR**: exact characterizations `npr_preorder_rankingControl_iff` and
   `npr_strictOrder_rankingControl_iff`, together with the paper's sufficient max-damping
   condition `npr_rankingControl_of_sup_mul_colSum_lt`.

## Main declarations

- `Papers.arxiv_2503_19927.exists_posSimplex_ndrPageRankVec_iff`
- `Papers.arxiv_2503_19927.exists_posSimplex_ndrPageRankVec_of_sup_lt`
- `Papers.arxiv_2503_19927.npr_preorder_rankingControl_iff`
- `Papers.arxiv_2503_19927.npr_strictOrder_rankingControl_iff`
- `Papers.arxiv_2503_19927.npr_rankingControl_of_sup_mul_colSum_lt`

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 4.3:
  - NPR existence of personalization vector (Theorem 12, `content_PRcontrol.tex:670-686`):
    `exists_posSimplex_ndrPageRankVec_iff`, `exists_posSimplex_ndrPageRankVec_of_sup_lt`.
  - NPR ranking control (Theorem 13, `content_PRcontrol.tex:700-717`):
    `npr_preorder_rankingControl_iff`, `npr_strictOrder_rankingControl_iff`,
    `npr_rankingControl_of_sup_mul_colSum_lt`.

## Formalization Notes

- In `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 4.3,
  the max-damping inequalities in Theorem 12 (`content_PRcontrol.tex:670-686`) and Theorem 13
  (`content_PRcontrol.tex:700-717`) are **sufficient** rather than necessary: the exact necessary
  and sufficient characterizations keep `α_vec i` inside the transition sum (`∑ i, π₀ i * α_vec i
  * P i j < π₀ j` for complete control; `∑ i, α_vec i * P i j < 1` for ranking control). Both
  the exact equivalences and the sufficient max-damping bounds are formalized here; see
  `README.md#formalization-notes` and `Papers/arxiv_2503_19927/ErrataCounterexamples.lean`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace Order

public section

section RankHelper

private lemma rankScore_realizesPreorder {V : Type*} [Fintype V] {r : V → V → Prop}
    [DecidableRel r] (hr₁ : IsPreorder V r) (hr₂ : Std.Total r) :
    RepresentsTotalPreorder r
      (fun i : V ↦ ((Finset.univ.filter (fun k ↦ r k i)).card : ℝ)) := by
  refine representsTotalPreorder_iff.mpr fun i j ↦ ?_
  rw [Nat.cast_le]
  constructor
  · intro hij
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ k, hr₁.trans k i j hk.2 hij⟩
  · intro hcard
    rcases hr₂.total i j with hij | hji
    · exact hij
    · have hsub :
          Finset.univ.filter (fun k ↦ r k j) ⊆ Finset.univ.filter (fun k ↦ r k i) := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ k, hr₁.trans k j i hk.2 hji⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hi_mem : i ∈ Finset.univ.filter (fun k ↦ r k i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr₁.refl i⟩
      rw [← heq, Finset.mem_filter] at hi_mem
      exact hi_mem.2

end RankHelper

section NprControl

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isUnit_det_of_unit {A : Matrix V V ℝ} (hu : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hu

private lemma vecMul_one_sub_diagonal_mul_apply (α_vec : V → ℝ) (P : Matrix V V ℝ)
    (x : V → ℝ) (j : V) :
    (x ᵥ* (1 - Matrix.diagonal α_vec * P)) j = x j - ∑ i : V, x i * α_vec i * P i j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_vecMul_one_sub_diagonal_mul {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (α_vec : V → ℝ) (x : V → ℝ) :
    ∑ j, (x ᵥ* (1 - Matrix.diagonal α_vec * P)) j = ∑ i, x i * (1 - α_vec i) := by
  simp_rw [vecMul_one_sub_diagonal_mul_apply]
  rw [Finset.sum_sub_distrib]
  have hcomm : ∑ j, ∑ i, x i * α_vec i * P i j = ∑ i, ∑ j, x i * α_vec i * P i j :=
    Finset.sum_comm (f := fun j i ↦ x i * α_vec i * P i j)
  rw [hcomm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∑ j, x i * α_vec i * P i j = x i * α_vec i := by
    rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
  rw [hcol]
  ring

/-- **Exact characterization of complete control for node-dependent restart PageRank**
(sharpening Theorem 12, `content_PRcontrol.tex:670-686`): for row-stochastic `P`, node dampings
`α_vec i ∈ (0, 1)`, and `π₀ ∈ stdSimplexInterior V`, there exists `w ∈ stdSimplexInterior V`
with `ndrPageRankVec P α_vec w = π₀` if and only if `∑ i : V, π₀ i * α_vec i * P i j < π₀ j`
for every `j : V`. -/
theorem exists_posSimplex_ndrPageRankVec_iff {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {π₀ : V → ℝ} (hπ₀ : π₀ ∈ stdSimplexInterior V) :
    (∃ w ∈ stdSimplexInterior V, ndrPageRankVec P α_vec w = π₀) ↔
      ∀ j : V, ∑ i : V, π₀ i * α_vec i * P i j < π₀ j := by
  have hu := isUnit_one_sub_diagonal_mul hP hα0 hα1
  constructor
  · rintro ⟨w, hw, rfl⟩ j
    have hγ := ndrNormFactor_pos hP hα0 hα1 hw
    have hsub : ndrPageRankVec P α_vec w ᵥ* (1 - Matrix.diagonal α_vec * P) =
        (ndrNormFactor P α_vec w)⁻¹ • w := by
      rw [ndrPageRankVec_def, unnormNdrPageRankVec_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ (isUnit_det_of_unit hu), Matrix.vecMul_one]
    have hj := congrFun hsub j
    rw [vecMul_one_sub_diagonal_mul_apply] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have hpos : 0 < (ndrNormFactor P α_vec w)⁻¹ * w j :=
      mul_pos (inv_pos.mpr hγ) ((mem_stdSimplexInterior_iff.mp hw).1 j)
    linarith
  · intro hcond
    obtain ⟨i₀⟩ := nonempty_of_mem_stdSimplexInterior hπ₀
    have hπ₀_pos := (mem_stdSimplexInterior_iff.mp hπ₀).1
    have hπ₀_sum := (mem_stdSimplexInterior_iff.mp hπ₀).2
    let c : ℝ := ∑ i, π₀ i * (1 - α_vec i)
    have hc_pos : 0 < c :=
      Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (hπ₀_pos i).le (sub_nonneg.mpr (hα1 i).le))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hπ₀_pos i₀) (sub_pos.mpr (hα1 i₀))⟩
    let w : V → ℝ := c⁻¹ • (π₀ ᵥ* (1 - Matrix.diagonal α_vec * P))
    have hw_pos : ∀ j, 0 < w j := fun j ↦ by
      simp only [w, Pi.smul_apply, smul_eq_mul, vecMul_one_sub_diagonal_mul_apply]
      exact mul_pos (inv_pos.mpr hc_pos) (sub_pos.mpr (hcond j))
    have hw_sum : ∑ j, w j = 1 := by
      simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        sum_vecMul_one_sub_diagonal_mul hP α_vec π₀]
      exact inv_mul_cancel₀ hc_pos.ne'
    refine ⟨w, mem_stdSimplexInterior_iff.mpr ⟨hw_pos, hw_sum⟩, ?_⟩
    have hunnorm : unnormNdrPageRankVec P α_vec w = c⁻¹ • π₀ := by
      ext j
      rw [unnormNdrPageRankVec_def]
      have hinv := congrFun (Matrix.vecMul_vecMul π₀ (1 - Matrix.diagonal α_vec * P)
        (1 - Matrix.diagonal α_vec * P)⁻¹) j
      rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_unit hu), Matrix.vecMul_one] at hinv
      change ((c⁻¹ • (π₀ ᵥ* (1 - Matrix.diagonal α_vec * P))) ᵥ*
        (1 - Matrix.diagonal α_vec * P)⁻¹) j = (c⁻¹ • π₀) j
      rw [Matrix.smul_vecMul, Pi.smul_apply, Pi.smul_apply, hinv]
    have hγ_eq : ndrNormFactor P α_vec w = c⁻¹ := by
      rw [ndrNormFactor_def, hunnorm]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ₀_sum, mul_one]
    ext j
    rw [ndrPageRankVec_def, hγ_eq, hunnorm, inv_inv]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

/-- **Sufficient condition for existence of NPR personalization vector**: if `(max_i α_vec i) *
(π₀ ᵥ* P) j < π₀ j` for every `j`,
then there exists `w ∈ stdSimplexInterior V` realizing `π₀`. -/
theorem exists_posSimplex_ndrPageRankVec_of_sup_lt [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {π₀ : V → ℝ} (hπ₀ : π₀ ∈ stdSimplexInterior V)
    (hsup : ∀ j : V, (Finset.univ.sup' Finset.univ_nonempty α_vec) * (π₀ ᵥ* P) j < π₀ j) :
    ∃ w ∈ stdSimplexInterior V, ndrPageRankVec P α_vec w = π₀ := by
  refine (exists_posSimplex_ndrPageRankVec_iff hP hα0 hα1 hπ₀).mpr fun j ↦ ?_
  have hle : ∑ i : V, π₀ i * α_vec i * P i j ≤
      (Finset.univ.sup' Finset.univ_nonempty α_vec) * (π₀ ᵥ* P) j := by
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hα_le : α_vec i ≤ Finset.univ.sup' Finset.univ_nonempty α_vec :=
      Finset.le_sup' α_vec (Finset.mem_univ i)
    have hprod_nonneg : 0 ≤ π₀ i * P i j :=
      mul_nonneg ((mem_stdSimplexInterior_iff.mp hπ₀).1 i).le (hP.1 i j)
    calc π₀ i * α_vec i * P i j = α_vec i * (π₀ i * P i j) := by ring
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty α_vec) * (π₀ i * P i j) :=
          mul_le_mul_of_nonneg_right hα_le hprod_nonneg
  exact hle.trans_lt (hsup j)

/-- **Exact characterization of total-preorder ranking control for NPR**: on a nonempty finite
vertex set `V`, every total preorder (`IsPreorder V r`, `Std.Total r`) is realized
(`RepresentsTotalPreorder`) by `ndrPageRankVec P α_vec w` for some `w ∈ stdSimplexInterior V`
if and only if `∑ i : V, α_vec i * P i j < 1` for every `j : V`. -/
theorem npr_preorder_rankingControl_iff [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) :
    (∀ r : V → V → Prop, IsPreorder V r → Std.Total r →
      ∃ w ∈ stdSimplexInterior V, RepresentsTotalPreorder r (ndrPageRankVec P α_vec w)) ↔
      ∀ j : V, ∑ i : V, α_vec i * P i j < 1 := by
  classical
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let e₀ : V → ℝ := fun _ ↦ N⁻¹
  have he₀_sum : ∑ i : V, e₀ i = 1 := by
    simp only [e₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN_pos.ne'
  have he₀ : e₀ ∈ stdSimplexInterior V :=
    mem_stdSimplexInterior_iff.mpr ⟨fun _ ↦ inv_pos.mpr hN_pos, he₀_sum⟩
  constructor
  · intro hctrl j
    let rtriv : V → V → Prop := fun _ _ ↦ True
    have htriv₁ : IsPreorder V rtriv :=
      { refl := fun _ ↦ trivial
        trans := fun _ _ _ _ _ ↦ trivial }
    have htriv₂ : Std.Total rtriv :=
      { total := fun _ _ ↦ Or.inl trivial }
    obtain ⟨w, hw, hreal⟩ := hctrl rtriv htriv₁ htriv₂
    have hreal' := representsTotalPreorder_iff.mp hreal
    have hconst : ∀ a b : V, ndrPageRankVec P α_vec w a = ndrPageRankVec P α_vec w b := fun a b ↦
      le_antisymm ((hreal' a b).mp trivial) ((hreal' b a).mp trivial)
    have hπ_eq_e₀ : ndrPageRankVec P α_vec w = e₀ := by
      ext a
      have hπ_sum := (mem_stdSimplexInterior_iff.mp
        (ndrPageRankVec_mem_stdSimplexInterior hP hα0 hα1 hw)).2
      have hsum : ∑ b : V, ndrPageRankVec P α_vec w b = N * ndrPageRankVec P α_vec w a := by
        simp only [hconst _ a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
      rw [hπ_sum] at hsum
      exact eq_inv_of_mul_eq_one_right hsum.symm
    have hex := (exists_posSimplex_ndrPageRankVec_iff hP hα0 hα1 he₀).mp ⟨w, hw, hπ_eq_e₀⟩ j
    simp only [e₀] at hex
    have hex' : N⁻¹ * (∑ i : V, α_vec i * P i j) < N⁻¹ * 1 := by
      rw [Finset.mul_sum, mul_one]
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ by ring) hex
    exact lt_of_mul_lt_mul_left hex' (inv_nonneg.mpr hN_pos.le)
  · intro hcol r hr₁ hr₂
    let L : (V → ℝ) → V → ℝ := fun π j ↦ π j - ∑ i : V, π i * α_vec i * P i j
    have hLe₀ : ∀ j, 0 < L e₀ j := fun j ↦ by
      have h1 : L e₀ j = N⁻¹ * (1 - ∑ i : V, α_vec i * P i j) := by
        simp only [L, e₀, mul_sub, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      exact mul_pos (inv_pos.mpr hN_pos) (sub_pos.mpr (hcol j))
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ L e₀ j)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hLe₀ j
    let s : V → ℝ := fun i ↦ ((Finset.univ.filter (fun k ↦ r k i)).card : ℝ)
    let s_mean : ℝ := N⁻¹ * ∑ k, s k
    let d : V → ℝ := fun i ↦ s i - s_mean
    have hd_sum : ∑ i, d i = 0 := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        s_mean]
      rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, sub_self]
    let B : ℝ := 1 + 2 * ∑ i, |d i|
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    have hLd_bound : ∀ j, |L d j| ≤ B := fun j ↦ by
      have h1 : |L d j| ≤ |d j| + ∑ i, |d i * α_vec i * P i j| :=
        (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      have h2 : ∑ i, |d i * α_vec i * P i j| ≤ ∑ i, |d i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (hα0 i), abs_of_nonneg (hP.1 i j)]
        have hαp_le : α_vec i * P i j ≤ 1 := by
          nlinarith [hα1 i, hP.1 i j, Matrix.le_one_of_mem_rowStochastic hP (i := i) (j := j)]
        calc |d i| * α_vec i * P i j = |d i| * (α_vec i * P i j) := by ring
          _ ≤ |d i| * 1 := mul_le_mul_of_nonneg_left hαp_le (abs_nonneg _)
          _ = |d i| := mul_one _
      have hdj_le : |d j| ≤ ∑ i, |d i| :=
        Finset.single_le_sum (f := fun i ↦ |d i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hsum_nonneg : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      have htot : |L d j| ≤ 2 * ∑ i, |d i| :=
        (h1.trans (add_le_add hdj_le h2)).trans (by linarith)
      change |L d j| ≤ 1 + 2 * ∑ i, |d i|
      linarith
    let ε : ℝ := min ((2 * N * B)⁻¹) (δ / (2 * B))
    have hε_pos : 0 < ε :=
      lt_min (inv_pos.mpr (mul_pos (by linarith) hB_pos)) (div_pos hδ_pos (by linarith))
    have hε_B_lt : ε * B < N⁻¹ := by
      have h1 : ε ≤ (2 * N * B)⁻¹ := min_le_left _ _
      have h2 : ε * B ≤ (2 * N * B)⁻¹ * B := mul_le_mul_of_nonneg_right h1 hB_pos.le
      have h3 : (2 * N * B)⁻¹ * B = (2 * N)⁻¹ := by
        field_simp [hN_pos.ne', hB_pos.ne']
      have h4 : (2 * N)⁻¹ < N⁻¹ :=
        inv_strictAnti₀ (by linarith) (by linarith)
      linarith
    have hε_B_δ : ε * B < δ := by
      have h1 : ε ≤ δ / (2 * B) := min_le_right _ _
      have h2 : ε * (2 * B) ≤ δ := (le_div_iff₀ (by linarith : 0 < 2 * B)).mp h1
      linarith
    let π₀ : V → ℝ := fun i ↦ e₀ i + ε * d i
    have hπ₀ : π₀ ∈ stdSimplexInterior V := by
      refine mem_stdSimplexInterior_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · have hdi_le : |d i| ≤ B :=
          (Finset.single_le_sum (f := fun k ↦ |d k|)
            (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (by linarith)
        have habs : |ε * d i| < N⁻¹ := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact (mul_le_mul_of_nonneg_left hdi_le hε_pos.le).trans_lt hε_B_lt
        have hneg := (abs_lt.mp habs).1
        change 0 < N⁻¹ + ε * d i
        linarith
      · simp only [π₀, Finset.sum_add_distrib, ← Finset.mul_sum, he₀_sum, hd_sum, mul_zero,
          add_zero]
    have hπ₀_cond : ∀ j : V, ∑ i : V, π₀ i * α_vec i * P i j < π₀ j := fun j ↦ by
      have hlin : L π₀ j = L e₀ j + ε * L d j := by
        simp only [L, π₀, add_mul, Finset.sum_add_distrib]
        have hs : ∑ i, ε * d i * α_vec i * P i j = ε * ∑ i, d i * α_vec i * P i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hs]
        ring
      have hLe₀_ge : δ ≤ L e₀ j := Finset.inf'_le (fun k ↦ L e₀ k) (Finset.mem_univ j)
      have hLd_abs : -B ≤ L d j := (abs_le.mp (hLd_bound j)).1
      have hLπ₀_pos : 0 < L π₀ j := by
        have hmul : ε * (-B) ≤ ε * L d j := mul_le_mul_of_nonneg_left hLd_abs hε_pos.le
        linarith
      simp only [L] at hLπ₀_pos
      linarith
    obtain ⟨w, hw, hw_eq⟩ := (exists_posSimplex_ndrPageRankVec_iff hP hα0 hα1 hπ₀).mpr hπ₀_cond
    refine ⟨w, hw, ?_⟩
    rw [hw_eq]
    refine representsTotalPreorder_iff.mpr fun i j ↦ ?_
    rw [(representsTotalPreorder_iff.mp (rankScore_realizesPreorder hr₁ hr₂)) i j]
    simp only [π₀, e₀, d, add_le_add_iff_left, mul_le_mul_iff_of_pos_left hε_pos,
      sub_le_sub_iff_right, s]

/-- **Exact characterization of strict linear-order ranking control for NPR**: on a nonempty
finite vertex set `V`, every strict ranking `σ : V ≃ Fin (Fintype.card V)` is realized by
`ndrPageRankVec P α_vec w` for some `w ∈ stdSimplexInterior V` if and only if
`∑ i : V, α_vec i * P i j < 1` for every `j : V`. -/
theorem npr_strictOrder_rankingControl_iff [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) :
    (∀ σ : V ≃ Fin (Fintype.card V),
      ∃ w ∈ stdSimplexInterior V, RealizesStrictOrder σ (ndrPageRankVec P α_vec w)) ↔
      ∀ j : V, ∑ i : V, α_vec i * P i j < 1 := by
  constructor
  · intro hstrict j₀
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let z₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let σ : V ≃ Fin (Fintype.card V) := (Equiv.swap j₀ (e.symm z₀)).trans e
    have hσj₀ : σ j₀ = z₀ := by simp [σ]
    obtain ⟨w, hw, hreal⟩ := hstrict σ
    have hreal' := realizesStrictOrder_iff.mp hreal
    let π := ndrPageRankVec P α_vec w
    have hπ := ndrPageRankVec_mem_stdSimplexInterior hP hα0 hα1 hw
    have hπ_pos := (mem_stdSimplexInterior_iff.mp hπ).1
    have hmin : ∀ i : V, π j₀ ≤ π i := fun i ↦ by
      by_contra! hlt
      have hlt' : σ i < σ j₀ := (hreal' i j₀).mpr hlt
      rw [hσj₀] at hlt'
      exact Nat.not_lt_zero (σ i).val hlt'
    have hex := (exists_posSimplex_ndrPageRankVec_iff hP hα0 hα1 hπ).mp ⟨w, hw, rfl⟩ j₀
    have hsum_ge : π j₀ * ∑ i : V, α_vec i * P i j₀ ≤ ∑ i : V, π i * α_vec i * P i j₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnonneg : 0 ≤ α_vec i * P i j₀ := mul_nonneg (hα0 i).le (hP.1 i j₀)
      calc π j₀ * (α_vec i * P i j₀) ≤ π i * (α_vec i * P i j₀) :=
            mul_le_mul_of_nonneg_right (hmin i) hnonneg
        _ = π i * α_vec i * P i j₀ := by ring
    have hmul_lt : π j₀ * ∑ i : V, α_vec i * P i j₀ < π j₀ * 1 := by linarith
    exact lt_of_mul_lt_mul_left hmul_lt (hπ_pos j₀).le
  · intro hcol σ
    let r : V → V → Prop := fun i j ↦ σ i ≤ σ j
    have hr₁ : IsPreorder V r :=
      { refl := fun _ ↦ le_rfl
        trans := fun _ _ _ ↦ le_trans }
    have hr₂ : Std.Total r :=
      { total := fun a b ↦ le_total (σ a) (σ b) }
    obtain ⟨w, hw, hreal⟩ := (npr_preorder_rankingControl_iff hP hα0 hα1).mpr hcol r hr₁ hr₂
    exact ⟨w, hw, realizesStrictOrder_iff_representsTotalPreorder.mpr hreal⟩

/-- **Sufficient max-damping condition for NPR ranking control**: if
`(max_k α_vec k) * ∑ i : V, P i j < 1` for every `j : V`, then both total-preorder and
strict-order ranking control hold for `ndrPageRankVec P α_vec`. -/
theorem npr_rankingControl_of_sup_mul_colSum_lt [Nonempty V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    (hsup : ∀ j : V, (Finset.univ.sup' Finset.univ_nonempty α_vec) * ∑ i : V, P i j < 1) :
    (∀ r : V → V → Prop, IsPreorder V r → Std.Total r →
      ∃ w ∈ stdSimplexInterior V, RepresentsTotalPreorder r (ndrPageRankVec P α_vec w)) ∧
    (∀ σ : V ≃ Fin (Fintype.card V),
      ∃ w ∈ stdSimplexInterior V, RealizesStrictOrder σ (ndrPageRankVec P α_vec w)) := by
  have hcol : ∀ j : V, ∑ i : V, α_vec i * P i j < 1 := fun j ↦ by
    have hle : ∑ i : V, α_vec i * P i j ≤
        (Finset.univ.sup' Finset.univ_nonempty α_vec) * ∑ i : V, P i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' α_vec (Finset.mem_univ i)) (hP.1 i j)
    exact hle.trans_lt (hsup j)
  exact ⟨(npr_preorder_rankingControl_iff hP hα0 hα1).mpr hcol,
    (npr_strictOrder_rankingControl_iff hP hα0 hα1).mpr hcol⟩

end NprControl

end

end Papers.arxiv_2503_19927
