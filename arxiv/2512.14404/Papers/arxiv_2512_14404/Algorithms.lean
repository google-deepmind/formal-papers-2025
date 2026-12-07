module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14404.ScoresAndGramSchmidt

/-!
# Ideal-Case Data Patterns, `ℓ⁰`-Minimization, and STLS Deletion

Formalizes the ideal-case ESR data pattern and mutual-incoherence lower bound (Sections 3.2.2
and 4.2), a concrete 3-column suboptimality witness for GBSR (Section 3.2.2), `ℓ⁰` objective
monotonicity for STLS (Section 2.2) and GBSR (Proposition 1), and Proposition 2 on first-step STLS
deletion from `arXiv:2512.14404v1`.

## Main declarations

* `dictScore_eq_zero_of_subset_compl`, `esrMinScore_eq_zero_of_le_card_compl`,
  `dictScore_eq_zero_iff_mem_colSubspace`, `isEsrRemovalSet_ideal_iff`,
  `esrMinScore_ideal_eq_zero`, `dictScore_pos_of_card_gt_compl`,
  `esrMinScore_pos_of_card_gt_compl`, `norm_projDiff_ideal_erase_one`,
  `norm_projDiff_ideal_erase_one_ge_of_incoherence`: ideal-case ESR zero-score and positive-score
  threshold behavior and mutual-incoherence residual bound.
* `exists_gbsr_strictly_suboptimal`: explicit 3-column witness where GBSR fails to attain
  `esrMinScore D y 2`.
* `norm_colVec_le_opNorm`, `l0Obj_stlsSeq_succ_le`, `l0_one_step_decrease_of_small_score`,
  `l0Obj_gbsr_step_le`, `l0Obj_gbsr_antitone`: `ℓ⁰`-penalized objective decrease for STLS and
  GBSR (Proposition 1).
* `fullColumnRank_of_colResidual_pos`, `stls_first_drop_of_dictScore_le`,
  `stls_first_drop_of_dictScore_lt`: Proposition 2.

## Source correspondence

* Section 2.2 (line 328): `l0Obj_stlsSeq_succ_le`.
* Section 3.2.2 (lines 558–566) & Section 4.2 (lines 639–668):
  `exists_gbsr_strictly_suboptimal`, `dictScore_eq_zero_of_subset_compl`,
  `esrMinScore_eq_zero_of_le_card_compl`, `isEsrRemovalSet_ideal_iff`,
  `dictScore_pos_of_card_gt_compl`, `esrMinScore_pos_of_card_gt_compl`,
  `norm_projDiff_ideal_erase_one`, `norm_projDiff_ideal_erase_one_ge_of_incoherence`.
* Section 4.1 (Proposition 1, lines 619–635):
  `l0_one_step_decrease_of_small_score`, `l0Obj_gbsr_step_le`, `l0Obj_gbsr_antitone`.
* Section 4.3 (Proposition 2, Eq. (4.2), lines 679–685; proof lines 1257–1268):
  `fullColumnRank_of_colResidual_pos`, `stls_first_drop_of_dictScore_le`,
  `stls_first_drop_of_dictScore_lt`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section IdealDataPatternHelpers

private theorem sum_smul_colVec_mem_colSubspace {m n : Type*} [Finite m] (D : Matrix m n ℝ)
    (S : Finset n) (c : n → ℝ) :
    (∑ i ∈ S, c i • colVec D i) ∈ Matrix.colSubspace (subDict D S) := by
  rw [colSubspace_subDict_eq_span]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private theorem ne_zero_of_sum_smul_colVec {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    (hD : FullColumnRank D) {S : Finset n} {c : n → ℝ} (hc : ∀ i ∈ S, c i ≠ 0)
    (hne : S.Nonempty) :
    ∑ i ∈ S, c i • colVec D i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  intro hzero
  have hsum : ∑ i : n, (if i ∈ S then c i else 0) • colVec D i = 0 := by
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hzero]
  rw [fullColumnRank_iff_linearIndependent, Fintype.linearIndependent_iff] at hD
  have hci₀ := hD (fun i ↦ if i ∈ S then c i else 0) hsum i₀
  simp only [hi₀, ↓reduceIte] at hci₀
  exact hc i₀ hi₀ hci₀

end IdealDataPatternHelpers

section IdealDataPattern

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Every ESR minimizer of cardinality `i` achieves `esrMinScore D y i`. -/
theorem IsEsrRemovalSet.dictScore_eq_esrMinScore {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {i : ℕ} {A : Finset n} (hA : IsEsrRemovalSet D y i A) :
    dictScore D A y = esrMinScore D y i := by
  rcases (isEsrRemovalSet_def D y i A).mp hA with ⟨hcard, hmin⟩
  have hi : i ≤ Fintype.card n := hcard ▸ Finset.card_le_univ A
  simp only [esrMinScore_def, hi, ↓reduceDIte]
  symm
  refine IsLeast.csInf_eq ⟨⟨A, hcard, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact hmin T hT

/-- `esrMinScore D y T.card` lower-bounds `dictScore D T y` for every subset `T`. -/
theorem esrMinScore_le_dictScore (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (T : Finset n) :
    esrMinScore D y T.card ≤ dictScore D T y := by
  simp only [esrMinScore_def, Finset.card_le_univ T, ↓reduceDIte]
  refine csInf_le ⟨0, ?_⟩ ⟨T, rfl, rfl⟩
  rintro _ ⟨U, _, rfl⟩
  exact dictScore_nonneg D U y

/-- Characterization of `IsEsrRemovalSet D y i A` via attaining `esrMinScore D y i`. -/
theorem isEsrRemovalSet_iff_dictScore_eq_esrMinScore (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (i : ℕ) (A : Finset n) :
    IsEsrRemovalSet D y i A ↔ A.card = i ∧ dictScore D A y = esrMinScore D y i := by
  constructor
  · intro hA
    exact ⟨((isEsrRemovalSet_def D y i A).mp hA).1, hA.dictScore_eq_esrMinScore⟩
  · rintro ⟨hcard, hscore⟩
    refine (isEsrRemovalSet_def D y i A).mpr ⟨hcard, fun T hT ↦ ?_⟩
    rw [hscore, ← hT]
    exact esrMinScore_le_dictScore D y T

/-- If `y ∈ col(D_{S_sub})` and `T ⊆ [n] \ S_sub`, then `dictScore D T y = 0`. -/
theorem dictScore_eq_zero_of_subset_compl {D : Matrix m n ℝ} {S_sub T : Finset n}
    {y : EuclideanSpace ℝ m} (hy : y ∈ Matrix.colSubspace (subDict D S_sub))
    (hT : T ⊆ Finset.univ \ S_sub) :
    dictScore D T y = 0 := by
  have hSsub : S_sub ⊆ Finset.univ \ T := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiT ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (hT hiT)).2 hi
  have hyT : y ∈ Matrix.colSubspace (subDict D (Finset.univ \ T)) :=
    colSubspace_subDict_mono hSsub hy
  have hyD : y ∈ Matrix.colSubspace D := colSubspace_subDict_le D S_sub hy
  rw [dictScore_def, sub_apply, fullProj_def, dictProj_def,
    Submodule.starProjection_eq_self_iff.mpr hyD, Submodule.starProjection_eq_self_iff.mpr hyT,
    sub_self, norm_zero, zero_div]

/-- In the ideal case `y ∈ col(D_{S_sub})`, `esrMinScore D y i = 0` for all
`i ≤ (Finset.univ \ S_sub).card`. -/
theorem esrMinScore_eq_zero_of_le_card_compl {D : Matrix m n ℝ} {S_sub : Finset n}
    {y : EuclideanSpace ℝ m} (hy : y ∈ Matrix.colSubspace (subDict D S_sub)) {i : ℕ}
    (hi : i ≤ (Finset.univ \ S_sub).card) :
    esrMinScore D y i = 0 := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hi
  have hscore0 : dictScore D T y = 0 := dictScore_eq_zero_of_subset_compl hy hTsub
  have hiN : i ≤ Fintype.card n :=
    hi.trans (by simpa using Finset.card_le_univ (Finset.univ \ S_sub))
  refine le_antisymm ?_ ?_
  · calc esrMinScore D y i = esrMinScore D y T.card := by rw [hTcard]
      _ ≤ dictScore D T y := esrMinScore_le_dictScore D y T
      _ = 0 := hscore0
  · simp only [esrMinScore_def, hiN, ↓reduceDIte]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨U, _, rfl⟩
    exact dictScore_nonneg D U y

/-- When `y ≠ 0`, `dictScore D T y = 0` iff `fullProj D y ∈ col(D_{[n] \ T})`. -/
theorem dictScore_eq_zero_iff_mem_colSubspace (D : Matrix m n ℝ) (T : Finset n)
    {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    dictScore D T y = 0 ↔ fullProj D y ∈ Matrix.colSubspace (subDict D (Finset.univ \ T)) := by
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcomp : dictProj D (Finset.univ \ T) (fullProj D y) = dictProj D (Finset.univ \ T) y := by
    have hc := Submodule.starProjection_comp_starProjection_of_le
      (colSubspace_subDict_le D (Finset.univ \ T))
    simpa [dictProj_def, fullProj_def] using
      congr_arg (fun L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m ↦ L y) hc
  rw [dictScore_def, div_eq_zero_iff, or_iff_left hypos.ne', norm_eq_zero,
    sub_apply, sub_eq_zero, eq_comm, ← hcomp, dictProj_def,
    Submodule.starProjection_eq_self_iff]

private theorem dictScore_eq_zero_iff_subset_compl_of_ideal {D : Matrix m n ℝ}
    (hD : FullColumnRank D) {S_sub : Finset n} {c : n → ℝ} {y : EuclideanSpace ℝ m}
    (hy : y = ∑ i ∈ S_sub, c i • colVec D i) (hc : ∀ i ∈ S_sub, c i ≠ 0)
    (hne : S_sub.Nonempty) (T : Finset n) :
    dictScore D T y = 0 ↔ T ⊆ Finset.univ \ S_sub := by
  have hy_mem : y ∈ Matrix.colSubspace (subDict D S_sub) := by
    rw [hy]
    exact sum_smul_colVec_mem_colSubspace D S_sub c
  refine ⟨fun h0 ↦ ?_, fun hT ↦ dictScore_eq_zero_of_subset_compl hy_mem hT⟩
  have hyne : y ≠ 0 := by
    rw [hy]
    exact ne_zero_of_sum_smul_colVec hD hc hne
  have hyFull : fullProj D y = y := by
    rw [fullProj_def, Submodule.starProjection_eq_self_iff]
    exact colSubspace_subDict_le D S_sub hy_mem
  rw [dictScore_eq_zero_iff_mem_colSubspace D T hyne, hyFull, Matrix.mem_colSubspace_iff] at h0
  rcases h0 with ⟨u, hu⟩
  let b : n → ℝ := fun i ↦ if h : i ∈ Finset.univ \ T then u ⟨i, h⟩ else 0
  have hb_sum : y = ∑ i : n, b i • colVec D i := by
    rw [hu]
    ext r
    have hvec : (∑ j : n, b j • colVec D j).ofLp r = ∑ j : n, D r j * b j := by
      have hmap := map_sum (WithLp.linearEquiv 2 ℝ (m → ℝ)) (fun j ↦ b j • colVec D j) Finset.univ
      calc (∑ j : n, b j • colVec D j).ofLp r
          = (∑ j : n, (WithLp.linearEquiv 2 ℝ (m → ℝ)) (b j • colVec D j)) r := congr_fun hmap r
        _ = ∑ j : n, D r j * b j := by
          simp [WithLp.linearEquiv, smul_eq_mul, colVec_apply, mul_comm]
    rw [PiLp.toLp_apply, hvec, Matrix.mulVec, dotProduct]
    have hsub_sum : ∑ j : n, D r j * b j = ∑ j ∈ Finset.univ \ T, D r j * b j := by
      refine (Finset.sum_subset (Finset.subset_univ (Finset.univ \ T)) ?_).symm
      intro j _ hj
      have hb0 : b j = 0 := by simp only [b, hj, ↓reduceDIte]
      rw [hb0, mul_zero]
    rw [hsub_sum, ← Finset.sum_attach (Finset.univ \ T) (fun j ↦ D r j * b j),
      ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [subDict_apply]
    have hbj : b j.1 = u j := by
      simp only [b, j.2, ↓reduceDIte]
    rw [hbj]
  have hc_sum : y = ∑ i : n, (if i ∈ S_sub then c i else 0) • colVec D i := by
    rw [hy]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hdiff : ∑ i : n, ((if i ∈ S_sub then c i else 0) - b i) • colVec D i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hc_sum, ← hb_sum, sub_self]
  rw [fullColumnRank_iff_linearIndependent, Fintype.linearIndependent_iff] at hD
  have hcoeff := hD (fun i ↦ (if i ∈ S_sub then c i else 0) - b i) hdiff
  intro i hiT
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS ↦ ?_⟩
  have heq := sub_eq_zero.mp (hcoeff i)
  simp only [hiS, ↓reduceIte] at heq
  have hbnz : b i ≠ 0 := heq ▸ hc i hiS
  have hi_sdiff : i ∈ Finset.univ \ T := by
    by_cases hmem : i ∈ Finset.univ \ T
    · exact hmem
    · exfalso
      have hb0 : b i = 0 := by simp only [b, hmem, ↓reduceDIte]
      exact hbnz hb0
  exact (Finset.mem_sdiff.mp hi_sdiff).2 hiT

/-- In the ideal case `y = ∑ i ∈ S_sub, c i • colVec D i`, the minimal ESR score at level
`|n| - |S_sub|` vanishes. -/
theorem esrMinScore_ideal_eq_zero {D : Matrix m n ℝ} {S_sub : Finset n} {c : n → ℝ}
    {y : EuclideanSpace ℝ m} (hy : y = ∑ i ∈ S_sub, c i • colVec D i) :
    esrMinScore D y (Fintype.card n - S_sub.card) = 0 := by
  have hy_mem : y ∈ Matrix.colSubspace (subDict D S_sub) := by
    rw [hy]
    exact sum_smul_colVec_mem_colSubspace D S_sub c
  have hcard : Fintype.card n - S_sub.card ≤ (Finset.univ \ S_sub).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_sub), Finset.card_univ]
  exact esrMinScore_eq_zero_of_le_card_compl hy_mem hcard

/-- In the ideal case (`FullColumnRank D`, `y = ∑ i ∈ S_sub, c i • d_i`, `c_i ≠ 0` on `S_sub`,
`S_sub.Nonempty`), the unique ESR removal set at level `|n| - |S_sub|` is `[n] \ S_sub`. -/
theorem isEsrRemovalSet_ideal_iff {D : Matrix m n ℝ} (hD : FullColumnRank D)
    {S_sub : Finset n} {c : n → ℝ} {y : EuclideanSpace ℝ m}
    (hy : y = ∑ i ∈ S_sub, c i • colVec D i) (hc : ∀ i ∈ S_sub, c i ≠ 0)
    (hne : S_sub.Nonempty) (A : Finset n) :
    IsEsrRemovalSet D y (Fintype.card n - S_sub.card) A ↔ A = Finset.univ \ S_sub := by
  have hcard_compl : (Finset.univ \ S_sub).card = Fintype.card n - S_sub.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_sub), Finset.card_univ]
  rw [isEsrRemovalSet_iff_dictScore_eq_esrMinScore, esrMinScore_ideal_eq_zero hy,
    dictScore_eq_zero_iff_subset_compl_of_ideal hD hy hc hne A, ← hcard_compl]
  constructor
  · rintro ⟨hcard, hsub⟩
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · rintro rfl
    exact ⟨rfl, Finset.Subset.rfl⟩

/-- Pigeonhole lemma: any removal set `A` with `|[n] \ S_sub| < |A|` meets `S_sub`. -/
theorem inter_nonempty_of_card_gt_compl {S_sub A : Finset n}
    (hcard : (Finset.univ \ S_sub).card < A.card) :
    (A ∩ S_sub).Nonempty := by
  by_contra hnot
  have hsub : A ⊆ Finset.univ \ S_sub := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haS ↦ ?_⟩
    exact hnot ⟨a, Finset.mem_inter.mpr ⟨ha, haS⟩⟩
  exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)

/-- Any removal set `A` larger than `[n] \ S_sub` has strictly positive score in the ideal case.
-/
theorem dictScore_pos_of_card_gt_compl {D : Matrix m n ℝ} (hD : FullColumnRank D)
    {S_sub : Finset n} {c : n → ℝ} {y : EuclideanSpace ℝ m}
    (hy : y = ∑ i ∈ S_sub, c i • colVec D i) (hc : ∀ i ∈ S_sub, c i ≠ 0)
    {A : Finset n} (hcard : (Finset.univ \ S_sub).card < A.card) :
    0 < dictScore D A y := by
  obtain ⟨i₀, hi₀⟩ := inter_nonempty_of_card_gt_compl hcard
  have hne : S_sub.Nonempty := ⟨i₀, (Finset.mem_inter.mp hi₀).2⟩
  refine lt_of_le_of_ne (dictScore_nonneg D A y) fun h0 ↦ ?_
  have hsub := (dictScore_eq_zero_iff_subset_compl_of_ideal hD hy hc hne A).mp h0.symm
  exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)

/-- For every `i` with `|[n] \ S_sub| < i ≤ |n|`, `0 < esrMinScore D y i` in the ideal case. -/
theorem esrMinScore_pos_of_card_gt_compl {D : Matrix m n ℝ} (hD : FullColumnRank D)
    {S_sub : Finset n} {c : n → ℝ} {y : EuclideanSpace ℝ m}
    (hy : y = ∑ i ∈ S_sub, c i • colVec D i) (hc : ∀ i ∈ S_sub, c i ≠ 0)
    {i : ℕ} (hlt : (Finset.univ \ S_sub).card < i) (hle : i ≤ Fintype.card n) :
    0 < esrMinScore D y i := by
  obtain ⟨A, hA⟩ := exists_isEsrRemovalSet D y hle
  rw [← hA.dictScore_eq_esrMinScore]
  exact dictScore_pos_of_card_gt_compl hD hy hc (((isEsrRemovalSet_def D y i A).mp hA).1 ▸ hlt)

/-- Ideal-case positive ESR jump at `i = |n| - |S_sub| + 1` when `S_sub.Nonempty`. -/
theorem esrMinScore_ideal_succ_pos {D : Matrix m n ℝ} (hD : FullColumnRank D)
    {S_sub : Finset n} {c : n → ℝ} {y : EuclideanSpace ℝ m}
    (hy : y = ∑ i ∈ S_sub, c i • colVec D i) (hc : ∀ i ∈ S_sub, c i ≠ 0)
    (hne : S_sub.Nonempty) :
    0 < esrMinScore D y (Fintype.card n - S_sub.card + 1) := by
  have hkpos : 0 < S_sub.card := hne.card_pos
  have hkle : S_sub.card ≤ Fintype.card n := Finset.card_le_univ S_sub
  have hcard_compl : (Finset.univ \ S_sub).card = Fintype.card n - S_sub.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_sub), Finset.card_univ]
  exact esrMinScore_pos_of_card_gt_compl hD hy hc (by omega) (by omega)

/-- Exact residual norm after dropping one active dictionary item `i₀ ∈ S_sub` in the ideal case.
-/
theorem norm_projDiff_ideal_erase_one {D : Matrix m n ℝ} {S_sub : Finset n} {c : n → ℝ}
    {y : EuclideanSpace ℝ m} (hy : y = ∑ i ∈ S_sub, c i • colVec D i)
    {i₀ : n} (hi₀ : i₀ ∈ S_sub) :
    ‖(fullProj D - dictProj D (S_sub \ {i₀})) y‖ =
      |c i₀| * ‖colVec D i₀ - dictProj D (S_sub \ {i₀}) (colVec D i₀)‖ := by
  have hy_mem : y ∈ Matrix.colSubspace (subDict D S_sub) := by
    rw [hy]
    exact sum_smul_colVec_mem_colSubspace D S_sub c
  have hyFull : fullProj D y = y := by
    rw [fullProj_def, Submodule.starProjection_eq_self_iff]
    exact colSubspace_subDict_le D S_sub hy_mem
  have hsplit : y = c i₀ • colVec D i₀ + ∑ i ∈ S_sub \ {i₀}, c i • colVec D i := by
    rw [hy, ← Finset.add_sum_erase S_sub (fun i ↦ c i • colVec D i) hi₀,
      Finset.sdiff_singleton_eq_erase]
  have hmem_erase :
      (∑ i ∈ S_sub \ {i₀}, c i • colVec D i) ∈ Matrix.colSubspace (subDict D (S_sub \ {i₀})) :=
    sum_smul_colVec_mem_colSubspace D (S_sub \ {i₀}) c
  have hfix : dictProj D (S_sub \ {i₀}) (∑ i ∈ S_sub \ {i₀}, c i • colVec D i) =
      ∑ i ∈ S_sub \ {i₀}, c i • colVec D i := by
    rw [dictProj_def, Submodule.starProjection_eq_self_iff]
    exact hmem_erase
  have hvec : (fullProj D - dictProj D (S_sub \ {i₀})) y =
      c i₀ • (colVec D i₀ - dictProj D (S_sub \ {i₀}) (colVec D i₀)) := by
    rw [sub_apply, hyFull]
    conv_lhs => rw [hsplit, map_add, map_smul, hfix]
    rw [smul_sub]
    abel
  rw [hvec, norm_smul, Real.norm_eq_abs]

/-- Mutual-incoherence lower bound on the residual norm after dropping `i₀ ∈ S_sub` in the ideal
case (`sec:data-pattern`, lines 664–667). -/
theorem norm_projDiff_ideal_erase_one_ge_of_incoherence {D : Matrix m n ℝ} {S_sub : Finset n}
    {c : n → ℝ} {y : EuclideanSpace ℝ m} (hy : y = ∑ i ∈ S_sub, c i • colVec D i)
    {i₀ : n} (hi₀ : i₀ ∈ S_sub) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ‖dictProj D (S_sub \ {i₀}) (colVec D i₀)‖ ≤ μ) :
    |c i₀| * Real.sqrt (‖colVec D i₀‖ ^ 2 - μ ^ 2) ≤
      ‖(fullProj D - dictProj D (S_sub \ {i₀})) y‖ := by
  rw [norm_projDiff_ideal_erase_one hy hi₀]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let d := colVec D i₀
  let P := dictProj D (S_sub \ {i₀}) d
  have horth : ⟪d - P, P⟫_ℝ = 0 := by
    dsimp [P]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D (S_sub \ {i₀}))).starProjection_inner_eq_zero d _
      (Submodule.starProjection_apply_mem _ d)
  have hpyth : ‖d‖ ^ 2 = ‖d - P‖ ^ 2 + ‖P‖ ^ 2 := by
    have hsum : d = (d - P) + P := (sub_add_cancel d P).symm
    conv_lhs => rw [hsum]
    rw [norm_add_sq_real, horth]
    ring
  have hPsq : ‖P‖ ^ 2 ≤ μ ^ 2 := by
    nlinarith [norm_nonneg P, hμ0, hμ]
  rw [Real.sqrt_le_left (norm_nonneg _)]
  change ‖d‖ ^ 2 - μ ^ 2 ≤ ‖d - P‖ ^ 2
  linarith

end IdealDataPattern

section GbsrSuboptimalityWitness

private def suboptDict : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![0, 1, -1], ![0, 1, 0]]

private def suboptTarget : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2, 0, 1]

private def suboptIdx : ℕ → Fin 3 :=
  fun r ↦ if r = 0 then 0 else 2

private def suboptSet : ℕ → Finset (Fin 3) :=
  fun r ↦ if r = 0 then {1, 2} else {1}

private theorem suboptDict_fullColumnRank : FullColumnRank suboptDict := by
  rw [fullColumnRank_iff]
  intro c₁ c₂ hmul
  have h0 := congr_fun hmul 0
  have h1 := congr_fun hmul 1
  have h2 := congr_fun hmul 2
  simp only [suboptDict, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

private theorem suboptTarget_fullProj : fullProj suboptDict suboptTarget = suboptTarget := by
  rw [fullProj_def, Submodule.starProjection_eq_self_iff, Matrix.mem_colSubspace_iff]
  refine ⟨![0, 1, 1], ?_⟩
  ext i
  fin_cases i <;>
    simp [suboptDict, suboptTarget, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
    norm_num

private theorem suboptTarget_norm_sq : ‖suboptTarget‖ ^ 2 = 5 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num [suboptTarget]

private theorem suboptTarget_proj_singleton (j : Fin 3) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v = c • colVec suboptDict j)
    (horth : ⟪suboptTarget - v, colVec suboptDict j⟫_ℝ = 0) :
    dictProj suboptDict {j} suboptTarget = v := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span, hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp, rfl⟩)
  · intro w hw
    rw [colSubspace_subDict_eq_span] at hw
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi
    subst hi
    exact horth

private theorem suboptTarget_proj_zero :
    dictProj suboptDict {0} suboptTarget = WithLp.toLp 2 ![2, 0, 0] := by
  refine suboptTarget_proj_singleton 0 2 _
    (by ext i; fin_cases i <;> simp [suboptDict]) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [suboptTarget, suboptDict, dotProduct, Fin.sum_univ_three]

private theorem suboptTarget_proj_one :
    dictProj suboptDict {1} suboptTarget = WithLp.toLp 2 ![1, 1, 1] := by
  refine suboptTarget_proj_singleton 1 1 _
    (by ext i; fin_cases i <;> simp [suboptDict]) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [suboptTarget, suboptDict, dotProduct, Fin.sum_univ_three]
  norm_num

private theorem suboptTarget_proj_two :
    dictProj suboptDict {2} suboptTarget = WithLp.toLp 2 ![1, -1, 0] := by
  refine suboptTarget_proj_singleton 2 1 _
    (by ext i; fin_cases i <;> simp [suboptDict]) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [suboptTarget, suboptDict, dotProduct, Fin.sum_univ_three]
  norm_num

private theorem suboptTarget_itemScore_zero : itemScore suboptDict 0 suboptTarget = 0 := by
  rw [itemScore_def, dictScore_def, sub_apply, suboptTarget_fullProj]
  have hmem : suboptTarget ∈ Matrix.colSubspace (subDict suboptDict (Finset.univ \ {0})) := by
    rw [colSubspace_subDict_eq_span]
    have hadd : suboptTarget = colVec suboptDict 1 + colVec suboptDict 2 := by
      ext i
      fin_cases i <;> simp [suboptTarget, suboptDict]; norm_num
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨1, by decide, rfl⟩)
      (Submodule.subset_span ⟨2, by decide, rfl⟩)
  rw [dictProj_def, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self, norm_zero, zero_div]

private theorem subopt_isGbsrRun :
    IsGbsrRun suboptDict suboptTarget 2 suboptIdx suboptSet where
  hk := by decide
  base_min := fun ℓ ↦ by
    change itemScore suboptDict 0 suboptTarget ≤ itemScore suboptDict ℓ suboptTarget
    rw [suboptTarget_itemScore_zero, itemScore_def]
    exact dictScore_nonneg suboptDict {ℓ} suboptTarget
  base_set := by decide
  step_mem := fun r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0
    decide
  step_min := fun r hr ℓ hℓ ↦ by
    have hr0 : r = 0 := by omega
    subst hr0
    dsimp [suboptSet, suboptIdx] at hℓ ⊢
    have hcompl2 : Finset.univ \ ((Finset.univ \ ({1, 2} : Finset (Fin 3))) ∪ {2}) = {1} := by
      decide
    fin_cases ℓ
    · simp at hℓ
    · dsimp
      have hcompl1 : Finset.univ \ ((Finset.univ \ ({1, 2} : Finset (Fin 3))) ∪ {1}) = {2} := by
        decide
      rw [dictScore_def, dictScore_def, hcompl2, hcompl1]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      rw [sub_apply, sub_apply, suboptTarget_fullProj,
        suboptTarget_proj_one, suboptTarget_proj_two]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      norm_num [suboptTarget]
    · exact le_rfl
  step_set := fun r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0
    decide

/-- Concrete 3-column full-column-rank witness showing that 2-step GBSR may fail to achieve the
minimal 2-item ESR score (`sec:3.2.3`, lines 558–560): `esrMinScore D y 2 < gbsrScoreSeq D y J 1`.
-/
theorem exists_gbsr_strictly_suboptimal :
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 3))
      (j : ℕ → Fin 3) (J : ℕ → Finset (Fin 3)),
      FullColumnRank D ∧ y ≠ 0 ∧ IsGbsrRun D y 2 j J ∧
        esrMinScore D y 2 < gbsrScoreSeq D y J 1 := by
  have hy_ne : suboptTarget ≠ 0 := by
    intro hy0
    have h := suboptTarget_norm_sq
    rw [hy0, norm_zero, zero_pow two_ne_zero] at h
    norm_num at h
  refine ⟨suboptDict, suboptTarget, suboptIdx, suboptSet, suboptDict_fullColumnRank, hy_ne,
    subopt_isGbsrRun, ?_⟩
  have hcomp_esr : Finset.univ \ ({1, 2} : Finset (Fin 3)) = {0} := by decide
  have hcomp_gbsr : Finset.univ \ (Finset.univ \ suboptSet 1) = {1} := by decide
  have hesr : esrMinScore suboptDict suboptTarget 2 ≤
      dictScore suboptDict {1, 2} suboptTarget := by
    calc esrMinScore suboptDict suboptTarget 2
        = esrMinScore suboptDict suboptTarget ({1, 2} : Finset (Fin 3)).card :=
          congrArg (esrMinScore suboptDict suboptTarget) (by decide)
      _ ≤ dictScore suboptDict {1, 2} suboptTarget :=
          esrMinScore_le_dictScore suboptDict suboptTarget {1, 2}
  refine lt_of_le_of_lt hesr ?_
  rw [gbsrScoreSeq_def, dictScore_def, dictScore_def, hcomp_esr, hcomp_gbsr]
  have hy_pos : 0 < ‖suboptTarget‖ := norm_pos_iff.mpr hy_ne
  refine div_lt_div_of_pos_right ?_ hy_pos
  rw [sub_apply, sub_apply, suboptTarget_fullProj,
    suboptTarget_proj_zero, suboptTarget_proj_one]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  norm_num [suboptTarget]

end GbsrSuboptimalityWitness

section L0Minimization

private theorem norm_sq_sub_dictProj_mono_step {m n : Type*} [Fintype m]
    {D : Matrix m n ℝ} {S₁ S₂ : Finset n} (hS : S₁ ⊆ S₂) (y : EuclideanSpace ℝ m) :
    ‖dictProj D S₁ y - y‖ ^ 2 =
      ‖dictProj D S₂ y - y‖ ^ 2 + ‖(dictProj D S₂ - dictProj D S₁) y‖ ^ 2 := by
  have hsplit : dictProj D S₁ y - y =
      (dictProj D S₂ y - y) - (dictProj D S₂ - dictProj D S₁) y := by
    rw [sub_apply]
    abel
  have hmem : (dictProj D S₂ - dictProj D S₁) y ∈ Matrix.colSubspace (subDict D S₂) := by
    rw [sub_apply, dictProj_def, dictProj_def]
    exact (Matrix.colSubspace (subDict D S₂)).sub_mem
      (Submodule.starProjection_apply_mem _ y)
      (colSubspace_subDict_mono hS (Submodule.starProjection_apply_mem _ y))
  have horth : ⟪dictProj D S₂ y - y, (dictProj D S₂ - dictProj D S₁) y⟫_ℝ = 0 := by
    rw [← neg_sub y (dictProj D S₂ y), inner_neg_left]
    have h0 : ⟪y - dictProj D S₂ y, (dictProj D S₂ - dictProj D S₁) y⟫_ℝ = 0 := by
      rw [dictProj_def] at hmem ⊢
      exact (Matrix.colSubspace (subDict D S₂)).starProjection_inner_eq_zero y _ hmem
    rw [h0, neg_zero]
  rw [hsplit, norm_sub_sq_real, horth]
  ring

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Every dictionary column norm is bounded by the Euclidean operator norm of `D`. -/
theorem norm_colVec_le_opNorm (D : Matrix m n ℝ) (j : n) :
    ‖colVec D j‖ ≤ ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [colVec_eq_toEuclideanLin_single]
  have hle := D.toEuclideanLin.toContinuousLinearMap.le_opNorm (EuclideanSpace.single j (1 : ℝ))
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  simpa [hsingle] using hle

private theorem isConstrainedLsSol_pinv (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    IsConstrainedLsSol D y Finset.univ (Matrix.pinv D *ᵥ y.ofLp) := by
  rw [isConstrainedLsSol_iff_dictProj]
  refine ⟨Finset.subset_univ _, ?_⟩
  have hstar := Matrix.starProjection_colSubspace_eq D y.ofLp
  have hy : WithLp.toLp 2 y.ofLp = y := rfl
  rw [hy, Matrix.orthColProjMatrix_mulVec_eq, Matrix.pinvLsCoeffs_def] at hstar
  rw [dictProj_univ, fullProj_def, hstar, toEuclideanLin_toLp]

/-- STLS decreases the `ℓ⁰`-penalized objective `l0Obj D y lam` at every step when `‖D‖_op ≤ 1`
and `0 < lam` (`sec:2.2`, line 328). -/
theorem l0Obj_stlsSeq_succ_le {D : Matrix m n ℝ} (hD : FullColumnRank D)
    (hnorm : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1) (y : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    l0Obj D y lam (stlsSeq D y lam (i + 1)) ≤ l0Obj D y lam (stlsSeq D y lam i) := by
  let ξ := stlsSeq D y lam i
  let S := stlsNextSupport lam ξ
  let ξ' := stlsSeq D y lam (i + 1)
  obtain ⟨T, hξ_eq⟩ : ∃ T : Finset n, ξ = constrainedPinvCoeffs D T y := by
    cases i with
    | zero =>
      refine ⟨Finset.univ, ?_⟩
      change stlsSeq D y lam 0 = constrainedPinvCoeffs D Finset.univ y
      rw [stlsSeq_zero]
      exact (isConstrainedLsSol_pinv D y).eq_constrainedPinvCoeffs
        (hD.subDict_fullColumnRank Finset.univ)
    | succ k =>
      refine ⟨stlsNextSupport lam (stlsSeq D y lam k), ?_⟩
      change stlsSeq D y lam (k + 1) =
        constrainedPinvCoeffs D (stlsNextSupport lam (stlsSeq D y lam k)) y
      rw [stlsSeq_succ, stlsNextCoeff_def]
  have hξ_sol : IsConstrainedLsSol D y T ξ := by
    rw [hξ_eq]
    exact isConstrainedLsSol_constrainedPinvCoeffs D T y
  have hξ'_eq : ξ' = constrainedPinvCoeffs D S y := by
    dsimp [ξ', S, ξ]
    rw [stlsSeq_succ, stlsNextCoeff_def]
  have hξ'_sol : IsConstrainedLsSol D y S ξ' := by
    rw [hξ'_eq]
    exact isConstrainedLsSol_constrainedPinvCoeffs D S y
  have hST : S ⊆ vecSupport ξ := by
    intro j hj
    rw [mem_stlsNextSupport] at hj
    rw [mem_vecSupport]
    intro h0
    simp [h0] at hj
    linarith
  have hsupp_sub : vecSupport ξ ⊆ T := (isConstrainedLsSol_iff_dictProj D y T ξ).mp hξ_sol |>.1
  have hS_sub_T : S ⊆ T := hST.trans hsupp_sub
  let u : n → ℝ := fun j ↦ if j ∈ S then ξ j else 0
  have hu_supp : vecSupport u ⊆ S := by
    intro j hj
    rw [mem_vecSupport] at hj
    by_contra hnot
    simp [u, hnot] at hj
  have hξ'_le : ‖D.toEuclideanLin (WithLp.toLp 2 ξ') - y‖ ^ 2 ≤
      ‖D.toEuclideanLin (WithLp.toLp 2 u) - y‖ ^ 2 := by
    have hle := ((isConstrainedLsSol_def D y S ξ').mp hξ'_sol).2 u hu_supp
    rw [norm_sub_rev (D.toEuclideanLin (WithLp.toLp 2 ξ')) y,
      norm_sub_rev (D.toEuclideanLin (WithLp.toLp 2 u)) y]
    exact sq_le_sq' (by linarith [norm_nonneg (y - D.toEuclideanLin (WithLp.toLp 2 ξ'))]) hle
  have hpyth_u : ‖D.toEuclideanLin (WithLp.toLp 2 u) - y‖ ^ 2 =
      ‖D.toEuclideanLin (WithLp.toLp 2 ξ) - y‖ ^ 2 +
        ‖D.toEuclideanLin (WithLp.toLp 2 (u - ξ))‖ ^ 2 := by
    have hsplit : D.toEuclideanLin (WithLp.toLp 2 u) - y =
        (D.toEuclideanLin (WithLp.toLp 2 ξ) - y) +
          D.toEuclideanLin (WithLp.toLp 2 (u - ξ)) := by
      have hsub : WithLp.toLp 2 u - WithLp.toLp 2 ξ = WithLp.toLp 2 (u - ξ) := rfl
      rw [← hsub, map_sub]
      abel
    have horth : ⟪D.toEuclideanLin (WithLp.toLp 2 ξ) - y,
        D.toEuclideanLin (WithLp.toLp 2 (u - ξ))⟫_ℝ = 0 := by
      have hξproj := ((isConstrainedLsSol_iff_dictProj D y T ξ).mp hξ_sol).2
      have hmem : D.toEuclideanLin (WithLp.toLp 2 (u - ξ)) ∈
          Matrix.colSubspace (subDict D T) := by
        have hdiff_supp : vecSupport (u - ξ) ⊆ T := by
          intro j hj
          rw [mem_vecSupport, Pi.sub_apply] at hj
          by_cases hjS : j ∈ S
          · exact hS_sub_T hjS
          · have hu0 : u j = 0 := by simp only [u, hjS, ↓reduceIte]
            have hξnz : ξ j ≠ 0 := by
              intro hξ0
              simp [hu0, hξ0] at hj
            exact hsupp_sub (mem_vecSupport.mpr hξnz)
        rw [toEuclideanLin_subDict_eq (u - ξ) hdiff_supp, toEuclideanLin_toLp,
          Matrix.mem_colSubspace_iff]
        exact ⟨_, rfl⟩
      rw [hξproj, dictProj_def, ← neg_sub y _, inner_neg_left,
        (Matrix.colSubspace (subDict D T)).starProjection_inner_eq_zero y _ hmem, neg_zero]
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hdrop_norm : ‖D.toEuclideanLin (WithLp.toLp 2 (u - ξ))‖ ^ 2 ≤
      lam ^ 2 * ((vecSupport ξ \ S).card : ℝ) := by
    have hop : ‖D.toEuclideanLin (WithLp.toLp 2 (u - ξ))‖ ≤
        ‖WithLp.toLp 2 (u - ξ)‖ := by
      calc ‖D.toEuclideanLin (WithLp.toLp 2 (u - ξ))‖
          = ‖D.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (u - ξ))‖ := rfl
        _ ≤ ‖D.toEuclideanLin.toContinuousLinearMap‖ * ‖WithLp.toLp 2 (u - ξ)‖ :=
            D.toEuclideanLin.toContinuousLinearMap.le_opNorm _
        _ ≤ 1 * ‖WithLp.toLp 2 (u - ξ)‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖WithLp.toLp 2 (u - ξ)‖ := one_mul _
    have hsq : ‖D.toEuclideanLin (WithLp.toLp 2 (u - ξ))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (u - ξ)‖ ^ 2 := by
      nlinarith [norm_nonneg (D.toEuclideanLin (WithLp.toLp 2 (u - ξ))),
        norm_nonneg (WithLp.toLp 2 (u - ξ))]
    refine hsq.trans ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : n, ‖(u - ξ) j‖ ^ 2 = ∑ j ∈ vecSupport ξ \ S, ‖ξ j‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (vecSupport ξ \ S))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
        simp [u, hjnot]
      · intro j _ hjnot
        by_cases hjS : j ∈ S
        · simp [u, hjS]
        · have hj0 : ξ j = 0 := by
            by_contra hnz
            exact hjnot (Finset.mem_sdiff.mpr ⟨mem_vecSupport.mpr hnz, hjS⟩)
          simp [u, hjS, hj0]
    rw [hsum]
    calc ∑ j ∈ vecSupport ξ \ S, ‖ξ j‖ ^ 2
        ≤ ∑ _j ∈ vecSupport ξ \ S, lam ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
          rw [mem_stlsNextSupport, not_le] at hjnot
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [abs_nonneg (ξ j), sq_abs (ξ j), hlam]
      _ = lam ^ 2 * ((vecSupport ξ \ S).card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (vecSupport ξ \ S).card + l0Norm ξ' ≤ l0Norm ξ := by
    have h1 : l0Norm ξ' ≤ S.card :=
      l0Norm_le_card_of_support_subset ((isConstrainedLsSol_def D y S ξ').mp hξ'_sol).1
    have h2 : (vecSupport ξ \ S).card + S.card = l0Norm ξ := by
      rw [l0Norm_def]
      exact Finset.card_sdiff_add_card_eq_card hST
    omega
  have hcard_real : lam ^ 2 * ((vecSupport ξ \ S).card : ℝ) + lam ^ 2 * (l0Norm ξ' : ℝ) ≤
      lam ^ 2 * (l0Norm ξ : ℝ) := by
    have hle : ((vecSupport ξ \ S).card : ℝ) + (l0Norm ξ' : ℝ) ≤ (l0Norm ξ : ℝ) := by
      exact_mod_cast hcard
    nlinarith [sq_nonneg lam]
  rw [l0Obj_def, l0Obj_def]
  change ‖D.toEuclideanLin (WithLp.toLp 2 ξ') - y‖ ^ 2 + lam ^ 2 * (l0Norm ξ' : ℝ) ≤
    ‖D.toEuclideanLin (WithLp.toLp 2 ξ) - y‖ ^ 2 + lam ^ 2 * (l0Norm ξ : ℝ)
  linarith

/-- STLS decreases `l0Obj D y lam (stlsSeq D y lam ·)` monotonically across all iterations. -/
theorem l0Obj_stlsSeq_antitone {D : Matrix m n ℝ} (hD : FullColumnRank D)
    (hnorm : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1) (y : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) :
    Antitone (fun i ↦ l0Obj D y lam (stlsSeq D y lam i)) :=
  antitone_nat_of_succ_le (l0Obj_stlsSeq_succ_le hD hnorm y hlam)

/-- One-step greedy `ℓ⁰`-penalized residual decrease (`sec:l0-minimization`, lines 620–626). -/
theorem l0_one_step_decrease_of_small_score {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    {S : Finset n} {i : n} {ξ ξ' : n → ℝ} {ε α : ℝ}
    (hscore : ‖(dictProj D S - dictProj D (S \ {i})) y‖ < ε)
    (hξ : IsConstrainedLsSol D y S ξ) (hξ' : IsConstrainedLsSol D y (S \ {i}) ξ')
    (hε : ε < ((l0Norm ξ : ℝ) - (l0Norm ξ' : ℝ)) * α) :
    ‖D.toEuclideanLin (WithLp.toLp 2 ξ') - y‖ + α * (l0Norm ξ' : ℝ) <
      ‖D.toEuclideanLin (WithLp.toLp 2 ξ) - y‖ + α * (l0Norm ξ : ℝ) := by
  have h1 := ((isConstrainedLsSol_iff_dictProj D y S ξ).mp hξ).2
  have h2 := ((isConstrainedLsSol_iff_dictProj D y (S \ {i}) ξ').mp hξ').2
  have htri : ‖D.toEuclideanLin (WithLp.toLp 2 ξ') - y‖ ≤
      ‖D.toEuclideanLin (WithLp.toLp 2 ξ) - y‖ +
        ‖(dictProj D S - dictProj D (S \ {i})) y‖ := by
    rw [h1, h2]
    calc ‖dictProj D (S \ {i}) y - y‖
        = ‖(dictProj D S y - y) - (dictProj D S - dictProj D (S \ {i})) y‖ := by
          congr 1; simp
      _ ≤ ‖dictProj D S y - y‖ + ‖(dictProj D S - dictProj D (S \ {i})) y‖ :=
          norm_sub_le _ _
  linarith

/-- One-step greedy `ℓ⁰` decrease expressed directly via `itemScore` when removing `i` from the
full dictionary (`y ≠ 0`, `sec:l0-minimization`, line 620). -/
theorem l0_one_step_decrease_of_itemScore {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ≠ 0) {i : n} {ξ ξ' : n → ℝ} {ε α : ℝ}
    (hscore : itemScore D i y < ε / ‖y‖)
    (hξ : IsConstrainedLsSol D y Finset.univ ξ)
    (hξ' : IsConstrainedLsSol D y (Finset.univ \ {i}) ξ')
    (hε : ε < ((l0Norm ξ : ℝ) - (l0Norm ξ' : ℝ)) * α) :
    ‖D.toEuclideanLin (WithLp.toLp 2 ξ') - y‖ + α * (l0Norm ξ' : ℝ) <
      ‖D.toEuclideanLin (WithLp.toLp 2 ξ) - y‖ + α * (l0Norm ξ : ℝ) := by
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hdiff : ‖(dictProj D Finset.univ - dictProj D (Finset.univ \ {i})) y‖ < ε := by
    rw [dictProj_univ]
    rw [itemScore_def, dictScore_def] at hscore
    exact (div_lt_div_iff_of_pos_right hypos).mp hscore
  exact l0_one_step_decrease_of_small_score hdiff hξ hξ' hε

private def gbsrPrevSet (S : ℕ → Finset n) : ℕ → Finset n
  | 0 => Finset.univ
  | r + 1 => S r

private lemma gbsr_step_mem_and_eq {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {s : ℕ → n} {S : ℕ → Finset n} (hgbsr : IsGbsrRun D y (k + 1) s S)
    {r : ℕ} (hr : r ≤ k) :
    s r ∈ gbsrPrevSet S r ∧ S r = gbsrPrevSet S r \ {s r} := by
  cases r with
  | zero => exact ⟨Finset.mem_univ (s 0), hgbsr.base_set⟩
  | succ t =>
    have ht : t + 1 < k + 1 := by omega
    exact ⟨hgbsr.step_mem t ht, hgbsr.step_set t ht⟩

private lemma gbsr_step_min {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {s : ℕ → n} {S : ℕ → Finset n} (hgbsr : IsGbsrRun D y (k + 1) s S)
    {r : ℕ} (hr : r ≤ k) {ℓ : n} (hℓ : ℓ ∈ gbsrPrevSet S r) :
    dictScore D ((Finset.univ \ gbsrPrevSet S r) ∪ {s r}) y ≤
      dictScore D ((Finset.univ \ gbsrPrevSet S r) ∪ {ℓ}) y := by
  cases r with
  | zero =>
    have hcomp : Finset.univ \ gbsrPrevSet S 0 = ∅ := by simp [gbsrPrevSet]
    rw [hcomp, Finset.empty_union, Finset.empty_union]
    simpa [itemScore_def] using hgbsr.base_min ℓ
  | succ t =>
    exact hgbsr.step_min t (by omega) ℓ hℓ

private lemma sdiff_compl_union_singleton (A : Finset n) {ℓ : n} (_hℓ : ℓ ∈ A) :
    Finset.univ \ ((Finset.univ \ A) ∪ {ℓ}) = A \ {ℓ} := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, not_or, not_not]

/-- **Proposition 1 (lines 628–635)**: along a `(k + 1)`-step GBSR run
with `FullColumnRank D` and `‖D‖_op ≤ 1`, taking `α = max_{i ≤ k} |x_i(s_i)|`, every step
`i ≤ k` decreases `l0Obj D y α (x ·)`. -/
theorem l0Obj_gbsr_step_le {D : Matrix m n ℝ} (hD : FullColumnRank D)
    (hnorm : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1) {y : EuclideanSpace ℝ m}
    {k : ℕ} {s : ℕ → n} {S : ℕ → Finset n} (hgbsr : IsGbsrRun D y (k + 1) s S)
    {x : ℕ → (n → ℝ)} (hx0 : x 0 = Matrix.pinv D *ᵥ y.ofLp)
    (hx_step : ∀ i ≤ k, IsConstrainedLsSol D y (S i) (x (i + 1))) :
    let α : ℝ :=
      (Finset.range (k + 1)).sup' (Finset.nonempty_range_iff.mpr k.succ_ne_zero)
        (fun i ↦ |x i (s i)|)
    ∀ i ≤ k, l0Obj D y α (x (i + 1)) ≤ l0Obj D y α (x i) := by
  intro α r hr
  have hx_sol : ∀ i ≤ k + 1, IsConstrainedLsSol D y (gbsrPrevSet S i) (x i) := by
    intro i hi
    cases i with
    | zero =>
      rw [hx0]
      exact isConstrainedLsSol_pinv D y
    | succ t =>
      exact hx_step t (by omega)
  have hx_eq : ∀ i ≤ k + 1, x i = constrainedPinvCoeffs D (gbsrPrevSet S i) y := fun i hi ↦
    (hx_sol i hi).eq_constrainedPinvCoeffs (hD.subDict_fullColumnRank _)
  by_cases hy : y = 0
  · have hx_zero : ∀ i ≤ k + 1, x i = 0 := fun i hi ↦ by
      rw [hx_eq i hi]
      ext j
      by_cases hj : j ∈ gbsrPrevSet S i <;> simp [hj, hy]
    rw [hx_zero r (by omega), hx_zero (r + 1) (by omega)]
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    obtain ⟨hsr_mem, hSr_eq⟩ := gbsr_step_mem_and_eq hgbsr hr
    by_cases hxr0 : x r (s r) = 0
    · have hproj_eq : dictProj D (S r) y = dictProj D (gbsrPrevSet S r) y := by
        have hdiff := dictProj_sub_erase_eq (D := D) hsr_mem y
        rw [← hx_eq r (by omega), hxr0, zero_smul, sub_apply, sub_eq_zero,
          ← hSr_eq] at hdiff
        exact hdiff.symm
      have hxr_supp_sub : vecSupport (x r) ⊆ S r := by
        have hsub := ((isConstrainedLsSol_def D y (gbsrPrevSet S r) (x r)).mp
          (hx_sol r (by omega))).1
        intro j hj
        have hjne : j ≠ s r := by
          intro heq
          subst heq
          exact (mem_vecSupport.mp hj) hxr0
        rw [hSr_eq]
        exact Finset.mem_sdiff.mpr ⟨hsub hj, Finset.notMem_singleton.mpr hjne⟩
      have hxr_sol_next : IsConstrainedLsSol D y (S r) (x r) := by
        rw [isConstrainedLsSol_iff_dictProj]
        refine ⟨hxr_supp_sub, ?_⟩
        rw [((isConstrainedLsSol_iff_dictProj D y (gbsrPrevSet S r) (x r)).mp
          (hx_sol r (by omega))).2, hproj_eq]
      have hx_next_eq : x (r + 1) = x r := by
        rw [(hx_step r hr).eq_constrainedPinvCoeffs (hD.subDict_fullColumnRank (S r)),
          hxr_sol_next.eq_constrainedPinvCoeffs (hD.subDict_fullColumnRank (S r))]
      rw [hx_next_eq]
    · have hstep_le : ∀ ℓ ∈ gbsrPrevSet S r,
          ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {s r})) y‖ ≤
            ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {ℓ})) y‖ := by
        intro ℓ hℓ
        have hmin := gbsr_step_min hgbsr hr hℓ
        have hmin_sq :
            dictScore D ((Finset.univ \ gbsrPrevSet S r) ∪ {s r}) y ^ 2 ≤
              dictScore D ((Finset.univ \ gbsrPrevSet S r) ∪ {ℓ}) y ^ 2 := by
          nlinarith [dictScore_nonneg D ((Finset.univ \ gbsrPrevSet S r) ∪ {s r}) y,
            dictScore_nonneg D ((Finset.univ \ gbsrPrevSet S r) ∪ {ℓ}) y, hmin]
        rw [dictScore_sq_add_step, dictScore_sq_add_step] at hmin_sq
        have hcompl_id : Finset.univ \ (Finset.univ \ gbsrPrevSet S r) = gbsrPrevSet S r := by
          ext z; simp
        rw [hcompl_id, sdiff_compl_union_singleton (gbsrPrevSet S r) hsr_mem,
          sdiff_compl_union_singleton (gbsrPrevSet S r) hℓ] at hmin_sq
        have hnum_sq :
            ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {s r})) y‖ ^ 2 ≤
              ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {ℓ})) y‖ ^ 2 := by
          have hysq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hypos
          have hdiv :
              ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {s r})) y‖ ^ 2 /
                ‖y‖ ^ 2 ≤
              ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {ℓ})) y‖ ^ 2 /
                ‖y‖ ^ 2 := by
            linarith
          exact (div_le_div_iff_of_pos_right hysq).mp hdiv
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnum_sq
      have hsr_pos :
          0 < ‖(dictProj D (gbsrPrevSet S r) - dictProj D (gbsrPrevSet S r \ {s r})) y‖ := by
        rw [dictProj_sub_erase_eq (D := D) hsr_mem y, ← hx_eq r (by omega), norm_smul,
          Real.norm_eq_abs]
        exact mul_pos (abs_pos.mpr hxr0)
          (norm_sub_dictProj_erase_pos (hD.subDict_fullColumnRank _) hsr_mem)
      have hxr_all_nz : ∀ ℓ ∈ gbsrPrevSet S r, x r ℓ ≠ 0 := by
        intro ℓ hℓ hℓ0
        have hle := hstep_le ℓ hℓ
        rw [dictProj_sub_erase_eq (D := D) hℓ y, ← hx_eq r (by omega), hℓ0, zero_smul,
          norm_zero] at hle
        linarith
      have hl0_r : l0Norm (x r) = (gbsrPrevSet S r).card :=
        l0Norm_eq_card_of_support_eq
          ((isConstrainedLsSol_def D y (gbsrPrevSet S r) (x r)).mp (hx_sol r (by omega))).1
          hxr_all_nz
      have hl0_next : l0Norm (x (r + 1)) + 1 ≤ l0Norm (x r) := by
        have hle_Sr : l0Norm (x (r + 1)) ≤ (S r).card :=
          l0Norm_le_card_of_support_subset
            ((isConstrainedLsSol_def D y (S r) (x (r + 1))).mp (hx_step r hr)).1
        have hcard_Sr : (S r).card + 1 = (gbsrPrevSet S r).card := by
          rw [hSr_eq, Finset.sdiff_singleton_eq_erase,
            Finset.card_erase_add_one hsr_mem]
        omega
      have hres_eq :
          ‖D.toEuclideanLin (WithLp.toLp 2 (x (r + 1))) - y‖ ^ 2 =
            ‖D.toEuclideanLin (WithLp.toLp 2 (x r)) - y‖ ^ 2 +
              ‖(dictProj D (gbsrPrevSet S r) - dictProj D (S r)) y‖ ^ 2 := by
        have h1 := ((isConstrainedLsSol_iff_dictProj D y (gbsrPrevSet S r) (x r)).mp
          (hx_sol r (by omega))).2
        have h2 := ((isConstrainedLsSol_iff_dictProj D y (S r) (x (r + 1))).mp
          (hx_step r hr)).2
        rw [h1, h2]
        have hsub : S r ⊆ gbsrPrevSet S r := by
          rw [hSr_eq]
          exact Finset.sdiff_subset
        exact norm_sq_sub_dictProj_mono_step hsub y
      have hstep_bound :
          ‖(dictProj D (gbsrPrevSet S r) - dictProj D (S r)) y‖ ≤ |x r (s r)| := by
        rw [hSr_eq, dictProj_sub_erase_eq (D := D) hsr_mem y, ← hx_eq r (by omega), norm_smul,
          Real.norm_eq_abs]
        have hres_le_col :
            ‖colVec D (s r) - dictProj D (gbsrPrevSet S r \ {s r}) (colVec D (s r))‖ ≤
              ‖colVec D (s r)‖ := by
          let d := colVec D (s r)
          let P := dictProj D (gbsrPrevSet S r \ {s r}) d
          have horth : ⟪d - P, P⟫_ℝ = 0 := by
            dsimp [P]
            rw [dictProj_def]
            exact (Matrix.colSubspace
              (subDict D (gbsrPrevSet S r \ {s r}))).starProjection_inner_eq_zero d _
              (Submodule.starProjection_apply_mem _ d)
          have hpyth : ‖d‖ ^ 2 = ‖d - P‖ ^ 2 + ‖P‖ ^ 2 := by
            conv_lhs => rw [← sub_add_cancel d P]
            rw [norm_add_sq_real, horth]
            ring
          nlinarith [norm_nonneg (d - P), norm_nonneg d, sq_nonneg ‖P‖]
        have hcol_le1 : ‖colVec D (s r)‖ ≤ 1 :=
          (norm_colVec_le_opNorm D (s r)).trans hnorm
        calc |x r (s r)| *
              ‖colVec D (s r) - dictProj D (gbsrPrevSet S r \ {s r}) (colVec D (s r))‖
            ≤ |x r (s r)| * ‖colVec D (s r)‖ :=
              mul_le_mul_of_nonneg_left hres_le_col (abs_nonneg _)
          _ ≤ |x r (s r)| * 1 := mul_le_mul_of_nonneg_left hcol_le1 (abs_nonneg _)
          _ = |x r (s r)| := mul_one _
      have hxr_le_α : |x r (s r)| ≤ α :=
        Finset.le_sup' (fun i ↦ |x i (s i)|) (Finset.mem_range.mpr (by omega))
      have hstep_sq :
          ‖(dictProj D (gbsrPrevSet S r) - dictProj D (S r)) y‖ ^ 2 ≤ α ^ 2 := by
        have hle_α : ‖(dictProj D (gbsrPrevSet S r) - dictProj D (S r)) y‖ ≤ α :=
          hstep_bound.trans hxr_le_α
        nlinarith [norm_nonneg ((dictProj D (gbsrPrevSet S r) - dictProj D (S r)) y)]
      have hl0_real : α ^ 2 * (l0Norm (x (r + 1)) : ℝ) + α ^ 2 ≤
          α ^ 2 * (l0Norm (x r) : ℝ) := by
        have hle : (l0Norm (x (r + 1)) : ℝ) + 1 ≤ (l0Norm (x r) : ℝ) := by
          exact_mod_cast hl0_next
        nlinarith [sq_nonneg α]
      rw [l0Obj_def, l0Obj_def]
      linarith

/-- **Proposition 1 (antitone form)**: `i ↦ l0Obj D y α (x i)` is
antitone on `{i | i ≤ k + 1}`. -/
theorem l0Obj_gbsr_antitone {D : Matrix m n ℝ} (hD : FullColumnRank D)
    (hnorm : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ 1) {y : EuclideanSpace ℝ m}
    {k : ℕ} {s : ℕ → n} {S : ℕ → Finset n} (hgbsr : IsGbsrRun D y (k + 1) s S)
    {x : ℕ → (n → ℝ)} (hx0 : x 0 = Matrix.pinv D *ᵥ y.ofLp)
    (hx_step : ∀ i ≤ k, IsConstrainedLsSol D y (S i) (x (i + 1))) :
    let α : ℝ :=
      (Finset.range (k + 1)).sup' (Finset.nonempty_range_iff.mpr k.succ_ne_zero)
        (fun i ↦ |x i (s i)|)
    AntitoneOn (fun i ↦ l0Obj D y α (x i)) {i | i ≤ k + 1} := by
  intro α a ha b hb hab
  have hstep := l0Obj_gbsr_step_le hD hnorm hgbsr hx0 hx_step
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ t ih =>
    have hat : a + t ∈ {i | i ≤ k + 1} := by
      change a + t ≤ k + 1
      change a + (t + 1) ≤ k + 1 at hb
      omega
    have h1 : l0Obj D y α (x (a + t + 1)) ≤ l0Obj D y α (x (a + t)) :=
      hstep (a + t) (by change a + (t + 1) ≤ k + 1 at hb; omega)
    exact h1.trans (ih hat)

end L0Minimization

section PropositionTwo

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- If every column has strictly positive orthogonal residual norm (`> ω ≥ 0`) against the other
columns, then `D` has full column rank. -/
theorem fullColumnRank_of_colResidual_pos {D : Matrix m n ℝ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ∀ i : n, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖) :
    FullColumnRank D := by
  rw [fullColumnRank_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  have hsum : ∑ j : n, c j • colVec D j =
      c i • colVec D i + ∑ j ∈ Finset.univ \ {i}, c j • colVec D j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j • colVec D j) (Finset.mem_univ i),
      Finset.sdiff_singleton_eq_erase]
  rw [hsum] at hc
  have hcol : colVec D i = ∑ j ∈ Finset.univ \ {i}, (-(c i)⁻¹ * c j) • colVec D j := by
    have hsm : c i • colVec D i = - ∑ j ∈ Finset.univ \ {i}, c j • colVec D j :=
      eq_neg_of_add_eq_zero_left hc
    calc colVec D i = (c i)⁻¹ • (c i • colVec D i) := by
          rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
      _ = (c i)⁻¹ • (- ∑ j ∈ Finset.univ \ {i}, c j • colVec D j) := by rw [hsm]
      _ = ∑ j ∈ Finset.univ \ {i}, (-(c i)⁻¹ * c j) • colVec D j := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, neg_mul, neg_smul]
  have hmem : colVec D i ∈ Matrix.colSubspace (subDict D (Finset.univ \ {i})) := by
    rw [hcol, colSubspace_subDict_eq_span]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hfix : dictProj D (Finset.univ \ {i}) (colVec D i) = colVec D i := by
    rw [dictProj_def, Submodule.starProjection_eq_self_iff]
    exact hmem
  have hlt := hω i
  rw [hfix, sub_self, norm_zero] at hlt
  linarith

/-- **Proposition 2 (Eq. (4.2), lines 679–685; proof lines 1257–1268)**:
if `∀ i, ω < ‖d_i - P_{D_{[n]\{i}}} d_i‖` (`0 < ω`), `0 < lam`, and
`‖y‖ * dictScore D S y ≤ lam * ω`, then every `i ∈ S` is dropped in the first STLS step. -/
theorem stls_first_drop_of_dictScore_le {D : Matrix m n ℝ} {ω lam : ℝ} (hω0 : 0 < ω)
    (hω : ∀ i : n, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖)
    (hlam : 0 < lam) {S : Finset n} {y : EuclideanSpace ℝ m}
    (hscore : ‖y‖ * dictScore D S y ≤ lam * ω) {i : n} (hi : i ∈ S) :
    i ∉ stlsNextSupport lam (stlsSeq D y lam 0) := by
  have hD : FullColumnRank D := fullColumnRank_of_colResidual_pos hω0.le hω
  rw [stls_first_drop_iff hD lam i y]
  have hitem : itemScore D i y ≤ dictScore D S y := itemScore_le_dictScore_of_mem hi y
  have hnum : ‖(fullProj D - dictProj D (Finset.univ \ {i})) y‖ ≤ lam * ω := by
    by_cases hy : y = 0
    · simp only [hy, map_zero, norm_zero]
      nlinarith
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmul : ‖y‖ * itemScore D i y ≤ ‖y‖ * dictScore D S y :=
        mul_le_mul_of_nonneg_left hitem (norm_nonneg y)
      have hid : ‖y‖ * itemScore D i y =
          ‖(fullProj D - dictProj D (Finset.univ \ {i})) y‖ := by
        rw [itemScore_def, dictScore_def, mul_div_cancel₀ _ hypos.ne']
      linarith
  have hstrict : lam * ω < lam * ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖ :=
    mul_lt_mul_of_pos_left (hω i) hlam
  exact lt_of_le_of_lt hnum hstrict

/-- Strict-inequality corollary of Proposition 2 matching line 1259 when `y ≠ 0`:
`dictScore D S y < lam * ω / ‖y‖` implies every `i ∈ S` is dropped in the first STLS step. -/
theorem stls_first_drop_of_dictScore_lt {D : Matrix m n ℝ} {ω lam : ℝ} (hω0 : 0 < ω)
    (hω : ∀ i : n, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖)
    (hlam : 0 < lam) {S : Finset n} {y : EuclideanSpace ℝ m} (hy : y ≠ 0)
    (hscore : dictScore D S y < lam * ω / ‖y‖) {i : n} (hi : i ∈ S) :
    i ∉ stlsNextSupport lam (stlsSeq D y lam 0) := by
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hle : ‖y‖ * dictScore D S y ≤ lam * ω := by
    have hlt := (lt_div_iff₀' hypos).mp hscore
    exact hlt.le
  exact stls_first_drop_of_dictScore_le hω0 hω hlam hle hi

end PropositionTwo

end Papers.arxiv_2512_14404
