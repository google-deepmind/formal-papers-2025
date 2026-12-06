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

public import Papers.arxiv_2503_19927.ParametricPageRank

/-!
# Controllability of Matrix-Personalized PageRank

Formalization of Section 4.3.2 of Contreras-Aso, Criado, and
Romance (`arXiv:2503.19927v1`), proved under standard Lean axioms:

1. **Stationarity and standard-PageRank reduction**: for row-stochastic
   `P, M`, `α ∈ (0, 1)`, and entrywise strictly positive `M`, `mprGoogleMatrix P α M` admits a
   unique stationary distribution in `stdSimplexInterior V`; any stationary distribution
   `π ∈ stdSimplexSet V` equals `pageRankVec P α (π ᵥ* M)` (`mpr_stationary_eq_pageRankVec`),
   and conversely every `pageRankVec P α v` (`v ∈ stdSimplexInterior V`) is realized as a
   stationary distribution via `M = Matrix.vecMulVec (fun _ ↦ 1) v`
   (`mpr_stationary_of_pageRankVec`).
2. **Localization equivalence** (Corollary 1, `content_PRcontrol.tex:757-759`, following
   Theorem 14): for every node `i`, the matrix-personalization localization set
   `mprLocalization P α i` coincides with `prLocalization P α i`
   (`mprLocalization_eq_prLocalization`).
3. **Complete and ranking control equivalence** (Corollary 2, `content_PRcontrol.tex:762-764`,
   following Theorem 14): complete control (`mpr_completeControl_iff`), total-preorder ranking
   control via `IsPreorder`, `Std.Total`, and `RepresentsTotalPreorder`
   (`mpr_preorder_rankingControl_iff`), and strict-order ranking control
   (`mpr_strictOrder_rankingControl_iff`) under matrix personalization coincide with the
   corresponding standard PageRank notions.

## Main declarations

- `Papers.arxiv_2503_19927.existsUnique_stationary_mprGoogleMatrix`
- `Papers.arxiv_2503_19927.mpr_stationary_eq_pageRankVec`
- `Papers.arxiv_2503_19927.mpr_stationary_of_pageRankVec`
- `Papers.arxiv_2503_19927.mprLocalization`
- `Papers.arxiv_2503_19927.mem_mprLocalization_iff`
- `Papers.arxiv_2503_19927.mprLocalization_eq_prLocalization`
- `Papers.arxiv_2503_19927.mpr_completeControl_iff`
- `Papers.arxiv_2503_19927.mpr_preorder_rankingControl_iff`
- `Papers.arxiv_2503_19927.mpr_strictOrder_rankingControl_iff`

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 4.3.2:
  - Theorem 14 (`content_PRcontrol.tex:729-734`) and its rank-one converse remark
    (`content_PRcontrol.tex:753`):
    `existsUnique_stationary_mprGoogleMatrix`, `mpr_stationary_eq_pageRankVec`,
    `mpr_stationary_of_pageRankVec`.
  - Corollary 1 (`content_PRcontrol.tex:757-759`, localization equivalence
    `MPR(i) = PR(i)`):
    `mprLocalization`, `mem_mprLocalization_iff`, `mprLocalization_eq_prLocalization`.
  - Corollary 2 (`content_PRcontrol.tex:762-764`, complete and ranking control equivalence):
    `mpr_completeControl_iff`, `mpr_preorder_rankingControl_iff`,
    `mpr_strictOrder_rankingControl_iff`.

## Formalization Notes

- `mpr_stationary_eq_pageRankVec` holds for any row-stochastic matrix `M` and `π ∈ stdSimplexSet V`.
- `existsUnique_stationary_mprGoogleMatrix`, `mprLocalization`, `mpr_completeControl_iff`,
  `mpr_preorder_rankingControl_iff`, and `mpr_strictOrder_rankingControl_iff` require entrywise
  strict positivity `∀ r c, 0 < M r c` (parallel to `v ∈ stdSimplexInterior V` in standard
  PageRank), ensuring stationary uniqueness without assuming irreducibility of `P` and keeping
  `mprLocalization P α i` equal to the open interval `prLocalization P α i` (whereas rank-one
  boundary matrices `M = 1 ⊗ e_iᵀ` would attain the closed upper endpoint `X i i`). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace Order

public section

section MprControl

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma vecMul_mem_stdSimplexInterior {π : V → ℝ} (hπ : π ∈ stdSimplexInterior V)
    {M : Matrix V V ℝ} (hM : M ∈ Matrix.rowStochastic ℝ V) (hM_pos : ∀ r c, 0 < M r c) :
    π ᵥ* M ∈ stdSimplexInterior V := by
  obtain ⟨r₀⟩ := nonempty_of_mem_stdSimplexInterior hπ
  have hπ_pos := (mem_stdSimplexInterior_iff.mp hπ).1
  have hπ_sum := (mem_stdSimplexInterior_iff.mp hπ).2
  refine mem_stdSimplexInterior_iff.mpr ⟨fun c ↦ ?_, ?_⟩
  · simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_pos'
      (fun r _ ↦ mul_nonneg (hπ_pos r).le (hM_pos r c).le)
      ⟨r₀, Finset.mem_univ r₀, mul_pos (hπ_pos r₀) (hM_pos r₀ c)⟩
  · simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM, mul_one]
    exact hπ_sum

/-- Existence and uniqueness of a positive unit-sum stationary distribution for the
matrix-personalization Google matrix `mprGoogleMatrix P α M` (Eq. (6),
`content_PRcontrol.tex:150`) when `P` and `M` are row-stochastic, `M` is entrywise strictly
positive, and `α ∈ (0, 1)`. -/
theorem existsUnique_stationary_mprGoogleMatrix [Nonempty V] {P M : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hM : M ∈ Matrix.rowStochastic ℝ V)
    (hM_pos : ∀ r c, 0 < M r c) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃! π : V → ℝ, π ∈ stdSimplexInterior V ∧ π ᵥ* mprGoogleMatrix P α M = π := by
  let G := mprGoogleMatrix P α M
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hG_pos : ∀ r c, 0 < G r c := fun r c ↦ by
    simp only [G, mprGoogleMatrix_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hα.1.le (hP.1 r c))
      (mul_pos h1α (hM_pos r c))
  have hG_stoch : G ∈ Matrix.rowStochastic ℝ V := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun r c ↦ (hG_pos r c).le, fun r ↦ ?_⟩
    simp only [G, mprGoogleMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Matrix.sum_row_of_mem_rowStochastic hP r, Matrix.sum_row_of_mem_rowStochastic hM r]
    ring
  have hG_irr : G.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos
      (fun r c ↦ (hG_pos r c).le)]
    refine ⟨fun i j ↦ Relation.ReflTransGen.single ?_, fun i ↦ ⟨i, hG_pos i i⟩⟩
    rw [Matrix.supportDigraph_adj]
    exact hG_pos i j
  obtain ⟨π, ⟨hpos, hsum, hstat⟩, huniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hG_stoch hG_irr
  exact ⟨π, ⟨mem_stdSimplexInterior_iff.mpr ⟨hpos, hsum⟩, hstat⟩, fun π' ⟨hmem', hstat'⟩ ↦
    have hmem'' := mem_stdSimplexInterior_iff.mp hmem'
    huniq π' ⟨hmem''.1, hmem''.2, hstat'⟩⟩

/-- **Matrix personalization PageRank equivalence** (Theorem 14, `content_PRcontrol.tex:729-734`,
forward direction): any stationary distribution `π ∈ stdSimplexSet V` of `mprGoogleMatrix P α M`
(for row-stochastic `P, M` and `α ∈ (0, 1)`) equals the standard PageRank vector
`pageRankVec P α (π ᵥ* M)` with effective personalization vector `v := π ᵥ* M ∈ stdSimplexSet V`
(and `v ∈ stdSimplexInterior V` when `M` is entrywise positive). -/
theorem mpr_stationary_eq_pageRankVec {P M : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hM : M ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {π : V → ℝ} (hπ : π ∈ stdSimplexSet V)
    (hstat : π ᵥ* mprGoogleMatrix P α M = π) :
    π ᵥ* M ∈ stdSimplexSet V ∧
      π ᵥ* googleMatrix P α (π ᵥ* M) = π ∧
      π = pageRankVec P α (π ᵥ* M) := by
  have hπ_nonneg := (mem_stdSimplexSet_iff.mp hπ).1
  have hπ_sum := (mem_stdSimplexSet_iff.mp hπ).2
  have hv_simplex : π ᵥ* M ∈ stdSimplexSet V := by
    refine mem_stdSimplexSet_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_nonneg i) (hM.1 i j)
    · simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM, mul_one]
      exact hπ_sum
  have hgoogle : π ᵥ* googleMatrix P α (π ᵥ* M) = π := by
    ext j
    have hstat_j := congrFun hstat j
    simp only [Matrix.vecMul, dotProduct, googleMatrix_apply, mprGoogleMatrix_apply, mul_add,
      Finset.sum_add_distrib] at hstat_j ⊢
    calc ∑ x, π x * (α * P x j) + ∑ x, π x * ((1 - α) * ∑ y, π y * M y j)
        = ∑ x, π x * (α * P x j) + (1 - α) * ∑ y, π y * M y j := by
          congr 1
          rw [← Finset.sum_mul, hπ_sum, one_mul]
      _ = ∑ x, π x * (α * P x j) + ∑ x, π x * ((1 - α) * M x j) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = π j := hstat_j
  exact ⟨hv_simplex, hgoogle,
    pageRankVec_eq_of_vecMul_googleMatrix hP hα.1.le hα.2 hπ_sum hgoogle⟩

/-- **Matrix personalization PageRank equivalence** (Theorem 14 converse,
`content_PRcontrol.tex:753`): for any `v ∈ stdSimplexInterior V`, the rank-one matrix
`M := Matrix.vecMulVec (fun _ ↦ 1) v` is row-stochastic with strictly positive entries and
realizes `pageRankVec P α v` as a stationary vector of `mprGoogleMatrix P α M`. -/
theorem mpr_stationary_of_pageRankVec {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {v : V → ℝ} (hv : v ∈ stdSimplexInterior V) :
    let M := Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) v
    M ∈ Matrix.rowStochastic ℝ V ∧
      (∀ r c, 0 < M r c) ∧
      pageRankVec P α v ᵥ* mprGoogleMatrix P α M = pageRankVec P α v := by
  intro M
  have hv_pos := (mem_stdSimplexInterior_iff.mp hv).1
  have hv_sum := (mem_stdSimplexInterior_iff.mp hv).2
  have hM_pos : ∀ r c, 0 < M r c := fun r c ↦ by
    simp only [M, Matrix.vecMulVec_apply, one_mul]
    exact hv_pos c
  have hM_stoch : M ∈ Matrix.rowStochastic ℝ V := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun r c ↦ (hM_pos r c).le, fun r ↦ ?_⟩
    simp only [M, Matrix.vecMulVec_apply, one_mul]
    exact hv_sum
  have hmat_eq : mprGoogleMatrix P α M = googleMatrix P α v := by
    ext i j
    simp [M, mprGoogleMatrix_apply, googleMatrix_apply, Matrix.vecMulVec_apply]
  refine ⟨hM_stoch, hM_pos, ?_⟩
  rw [hmat_eq]
  exact pageRankVec_vecMul_googleMatrix hP hα.1.le hα.2 hv_sum

/-- The localization set of node `i` under matrix personalization PageRank: all achievable
`i`-th coordinates `π i` of positive stationary vectors `π ∈ stdSimplexInterior V` of
`mprGoogleMatrix P α M` as `M` varies over entrywise-positive row-stochastic matrices. -/
def mprLocalization (P : Matrix V V ℝ) (α : ℝ) (i : V) : Set ℝ :=
  {x : ℝ | ∃ M ∈ Matrix.rowStochastic ℝ V, (∀ r c, 0 < M r c) ∧
    ∃ π ∈ stdSimplexInterior V, π ᵥ* mprGoogleMatrix P α M = π ∧ π i = x}

/-- Membership characterization for `mprLocalization`. -/
@[simp] theorem mem_mprLocalization_iff {P : Matrix V V ℝ} {α : ℝ} {i : V} {x : ℝ} :
    x ∈ mprLocalization P α i ↔
      ∃ M ∈ Matrix.rowStochastic ℝ V, (∀ r c, 0 < M r c) ∧
        ∃ π ∈ stdSimplexInterior V, π ᵥ* mprGoogleMatrix P α M = π ∧ π i = x :=
  Iff.rfl

/-- **Localization equivalence for MPR** (Corollary 1, `content_PRcontrol.tex:757-759`):
for row-stochastic `P`, `α ∈ (0, 1)`, and `i : V`, the localization set of node `i` under
matrix personalization PageRank coincides with `prLocalization P α i`. -/
theorem mprLocalization_eq_prLocalization {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (i : V) :
    mprLocalization P α i = prLocalization P α i := by
  ext x
  simp only [mem_mprLocalization_iff, mem_prLocalization_iff]
  constructor
  · rintro ⟨M, hM, hM_pos, π, hπ, hstat, rfl⟩
    obtain ⟨_, _, hπ_eq⟩ := mpr_stationary_eq_pageRankVec hP hM hα
      (stdSimplexInterior_subset_stdSimplexSet V hπ) hstat
    exact ⟨π ᵥ* M, vecMul_mem_stdSimplexInterior hπ hM hM_pos, by rw [← hπ_eq]⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hM, hM_pos, hstat⟩ := mpr_stationary_of_pageRankVec hP hα hv
    exact ⟨Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) v, hM, hM_pos, pageRankVec P α v,
      pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 hv, hstat, rfl⟩

/-- **Complete control equivalence for MPR** (Corollary 2, `content_PRcontrol.tex:762-764`):
a target vector `π₀ ∈ stdSimplexInterior V` is a stationary distribution of
`mprGoogleMatrix P α M` for some positive row-stochastic matrix `M` if and only if
`π₀ = pageRankVec P α v` for some `v ∈ stdSimplexInterior V` (equivalently,
`∀ j : V, α * (π₀ ᵥ* P) j < π₀ j`). -/
theorem mpr_completeControl_iff {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {π₀ : V → ℝ} (hπ₀ : π₀ ∈ stdSimplexInterior V) :
    (∃ M ∈ Matrix.rowStochastic ℝ V, (∀ r c, 0 < M r c) ∧
      π₀ ᵥ* mprGoogleMatrix P α M = π₀) ↔
      (∃ v ∈ stdSimplexInterior V, pageRankVec P α v = π₀) := by
  constructor
  · rintro ⟨M, hM, hM_pos, hstat⟩
    obtain ⟨_, _, hπ_eq⟩ := mpr_stationary_eq_pageRankVec hP hM hα
      (stdSimplexInterior_subset_stdSimplexSet V hπ₀) hstat
    exact ⟨π₀ ᵥ* M, vecMul_mem_stdSimplexInterior hπ₀ hM hM_pos, hπ_eq.symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hM, hM_pos, hstat⟩ := mpr_stationary_of_pageRankVec hP hα hv
    exact ⟨Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) v, hM, hM_pos, hstat⟩

/-- **Total-preorder ranking control equivalence for MPR** (Corollary 2,
`content_PRcontrol.tex:762-764`): full total-preorder ranking control holds under matrix
personalization PageRank if and only if it holds under standard PageRank (and, on nonempty `V`, if
and only if `∀ j : V, α * ∑ i : V, P i j < 1`). -/
theorem mpr_preorder_rankingControl_iff {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ r : V → V → Prop, IsPreorder V r → Std.Total r →
      ∃ M ∈ Matrix.rowStochastic ℝ V, (∀ r' c', 0 < M r' c') ∧
        ∃ π ∈ stdSimplexInterior V,
          π ᵥ* mprGoogleMatrix P α M = π ∧ RepresentsTotalPreorder r π) ↔
      (∀ r : V → V → Prop, IsPreorder V r → Std.Total r →
        ∃ v ∈ stdSimplexInterior V, RepresentsTotalPreorder r (pageRankVec P α v)) := by
  constructor
  · intro hmpr r hr₁ hr₂
    obtain ⟨M, hM, hM_pos, π, hπ, hstat, hreal⟩ := hmpr r hr₁ hr₂
    obtain ⟨v, hv, hv_eq⟩ := (mpr_completeControl_iff hP hα hπ).mp ⟨M, hM, hM_pos, hstat⟩
    exact ⟨v, hv, by rwa [hv_eq]⟩
  · intro hpr r hr₁ hr₂
    obtain ⟨v, hv, hreal⟩ := hpr r hr₁ hr₂
    obtain ⟨M, hM, hM_pos, hstat⟩ :=
      (mpr_completeControl_iff hP hα
        (pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 hv)).mpr ⟨v, hv, rfl⟩
    exact ⟨M, hM, hM_pos, pageRankVec P α v,
      pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 hv, hstat, hreal⟩

/-- **Strict-order ranking control equivalence for MPR** (Corollary 2,
`content_PRcontrol.tex:762-764`): full strict linear-order ranking control holds under matrix
personalization PageRank if and only if it holds under standard PageRank. -/
theorem mpr_strictOrder_rankingControl_iff {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ σ : V ≃ Fin (Fintype.card V),
      ∃ M ∈ Matrix.rowStochastic ℝ V, (∀ r' c', 0 < M r' c') ∧
        ∃ π ∈ stdSimplexInterior V,
          π ᵥ* mprGoogleMatrix P α M = π ∧ RealizesStrictOrder σ π) ↔
      (∀ σ : V ≃ Fin (Fintype.card V),
        ∃ v ∈ stdSimplexInterior V, RealizesStrictOrder σ (pageRankVec P α v)) := by
  constructor
  · intro hmpr σ
    obtain ⟨M, hM, hM_pos, π, hπ, hstat, hreal⟩ := hmpr σ
    obtain ⟨v, hv, hv_eq⟩ := (mpr_completeControl_iff hP hα hπ).mp ⟨M, hM, hM_pos, hstat⟩
    exact ⟨v, hv, by rwa [hv_eq]⟩
  · intro hpr σ
    obtain ⟨v, hv, hreal⟩ := hpr σ
    obtain ⟨M, hM, hM_pos, hstat⟩ :=
      (mpr_completeControl_iff hP hα
        (pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 hv)).mpr ⟨v, hv, rfl⟩
    exact ⟨M, hM, hM_pos, pageRankVec P α v,
      pageRankVec_mem_stdSimplexInterior hP hα.1.le hα.2 hv, hstat, hreal⟩

end MprControl

end

end Papers.arxiv_2503_19927
