module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susie Lu, John Urschel, "On the Maximum
   Spread of Non-Negative Matrices", arXiv:2508.05760 (v2), https://arxiv.org/abs/2508.05760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.SpectralGraph.SplitSpread
public import Papers.arxiv_2508_05760.NonrealEigenvalueBounds
public import Papers.arxiv_2508_05760.SmallMatricesAndPerturbation

/-!
# Digraph Spectral Spread API, Perron Distance Bounds, and Non-Symmetric Suboptimality

This module formalizes the directed graph spectral spread definitions, the Perron-to-non-real
eigenvalue distance bounds (`\eqref{ineq:diam}` and the sharp `n = 4` bound), and the strict
suboptimality of non-symmetric nonnegative matrices from Susie Lu and John Urschel, *On the Maximum
Spread of Non-Negative Matrices*, `arXiv:2508.05760v2` (`main.tex`,
lines 161–173 and 312–560), under standard Lean axioms. All declarations live in
`namespace Papers.arxiv_2508_05760`.

## Main declarations and source correspondence

- **Digraph spectral spread API** (`main.tex`, lines 161–173):
  `Papers.arxiv_2508_05760.digraphSpread`, `Papers.arxiv_2508_05760.digraphSpread_def`,
  `Papers.arxiv_2508_05760.digraphSpread_nonneg`, `Papers.arxiv_2508_05760.digraphSpread_bot`,
  `Papers.arxiv_2508_05760.digraphSpread_of_subsingleton`,
  `Papers.arxiv_2508_05760.digraphSpread_reverse`,
  `Papers.arxiv_2508_05760.iso_digraphSpread_eq`,
  `Papers.arxiv_2508_05760.isSymm_adjMatrix_iff_isSymmetric`,
  `Papers.arxiv_2508_05760.adjMatrix_toDigraph`,
  `Papers.arxiv_2508_05760.digraphSpread_toDigraph`.
- **Perron-to-non-real eigenvalue distance bounds** (`\label{thm:main}`,
  lines 320–360 and 529–560):
  `Papers.arxiv_2508_05760.norm_perronRoot_sub_lt_of_im_ne_zero` (`< 1.147 n`),
  `Papers.arxiv_2508_05760.norm_perronRoot_sub_lt_sqrt_twenty_one_fin_four` (`< √21` for `n = 4`).
- **Strict non-symmetric suboptimality** (`\label{thm:main}`, lines 312–400):
  `Papers.arxiv_2508_05760.exists_symmUnitNonnegSet_gt_of_not_isSymm`,
  `Papers.arxiv_2508_05760.exists_zeroDiagSymmUnitNonnegSet_gt_of_not_isSymm` (`76 ≤ n`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05760

open Matrix
open scoped ENNReal Matrix.Norms.Elementwise

/-! ### 1. Digraph Spectral Spread API -/

section DigraphSpread

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **spectral spread** of a finite directed graph `D`, defined as the Euclidean diameter in `ℂ`
of the complex spectrum of its `(0, 1)`-adjacency matrix `D.adjMatrix ℝ`. -/
def digraphSpread (D : Digraph V) : ℝ :=
  (D.adjMatrix ℝ).realSpectralSpread

/-- Definitional expansion of `digraphSpread`. -/
theorem digraphSpread_def (D : Digraph V) :
    digraphSpread D = (D.adjMatrix ℝ).realSpectralSpread := by
  rfl

/-- The spectral spread of every finite directed graph is nonnegative. -/
theorem digraphSpread_nonneg (D : Digraph V) : 0 ≤ digraphSpread D :=
  (D.adjMatrix ℝ).realSpectralSpread_nonneg

/-- The empty digraph `⊥` has spectral spread `0`. -/
@[simp]
theorem digraphSpread_bot : digraphSpread (⊥ : Digraph V) = 0 := by
  rw [digraphSpread_def, Digraph.adjMatrix_bot, Matrix.realSpectralSpread_zero]

/-- Every digraph on an at-most-one-vertex type has spectral spread `0`. -/
@[simp]
theorem digraphSpread_of_subsingleton [Subsingleton V] (D : Digraph V) :
    digraphSpread D = 0 :=
  (D.adjMatrix ℝ).realSpectralSpread_of_subsingleton

/-- Reversing all arcs of a finite digraph preserves its spectral spread. -/
@[simp]
theorem digraphSpread_reverse (D : Digraph V) :
    digraphSpread D.reverse = digraphSpread D := by
  rw [digraphSpread_def, ← Digraph.adjMatrix_transpose, Matrix.realSpectralSpread_transpose,
    ← digraphSpread_def]

/-- Isomorphic finite directed graphs have equal spectral spreads. -/
theorem iso_digraphSpread_eq {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) :
    digraphSpread D = digraphSpread E := by
  have hre : Matrix.reindex φ.toEquiv φ.toEquiv (D.adjMatrix ℝ) = E.adjMatrix ℝ := by
    ext u v
    let u' : V := φ.toEquiv.symm u
    let v' : V := φ.toEquiv.symm v
    have hu : φ u' = u := φ.apply_symm_apply u
    have hv : φ v' = v := φ.apply_symm_apply v
    change D.adjMatrix ℝ u' v' = E.adjMatrix ℝ u v
    by_cases he : E.Adj u v
    · have hd : D.Adj u' v' := φ.map_rel_iff.mp (by rwa [hu, hv])
      rw [Digraph.adjMatrix_apply_of_adj hd, Digraph.adjMatrix_apply_of_adj he]
    · have hd : ¬ D.Adj u' v' := fun hc ↦ he (by rw [← hu, ← hv]; exact φ.map_rel_iff.mpr hc)
      rw [Digraph.adjMatrix_apply_of_not_adj hd, Digraph.adjMatrix_apply_of_not_adj he]
  rw [digraphSpread_def, digraphSpread_def, ← hre, Matrix.realSpectralSpread_reindex]

end DigraphSpread

/-- The real adjacency matrix `D.adjMatrix ℝ` is symmetric if and only if `D` is symmetric. -/
theorem isSymm_adjMatrix_iff_isSymmetric {V : Type*} {D : Digraph V} :
    (D.adjMatrix ℝ).IsSymm ↔ D.IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    have heq : (D.adjMatrix ℝ) u v = (D.adjMatrix ℝ) v u := h.apply v u
    rw [Digraph.adjMatrix_apply_of_adj huv, Digraph.adjMatrix_apply_of_not_adj hnot] at heq
    exact one_ne_zero heq
  · ext u v
    rw [Matrix.transpose_apply]
    by_cases huv : D.Adj u v
    · rw [Digraph.adjMatrix_apply_of_adj (h huv), Digraph.adjMatrix_apply_of_adj huv]
    · rw [Digraph.adjMatrix_apply_of_not_adj (fun hc ↦ huv (h hc)),
        Digraph.adjMatrix_apply_of_not_adj huv]

/-- The real digraph adjacency matrix of `G.toDigraph` agrees with `G.adjMatrix ℝ`. -/
theorem adjMatrix_toDigraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext u v
  by_cases h : G.Adj u v
  · rw [Digraph.adjMatrix_apply_of_adj ((G.toDigraph_adj u v).mpr h),
      SimpleGraph.adjMatrix_apply, ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [Digraph.adjMatrix_apply_of_not_adj (mt (G.toDigraph_adj u v).mp h),
      SimpleGraph.adjMatrix_apply, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Viewing an undirected simple graph `G` as a bidirected digraph `G.toDigraph` preserves its
spectral spread: `digraphSpread G.toDigraph = G.graphSpread`. -/
theorem digraphSpread_toDigraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    digraphSpread G.toDigraph = G.graphSpread := by
  rw [digraphSpread_def, SimpleGraph.graphSpread_def, adjMatrix_toDigraph]

/-! ### 2. Perron-to-Nonreal Eigenvalue Distance Bounds -/

section PerronNonrealDistanceBounds

private lemma normalized_radicand_nonneg {s r γ : ℝ} (hs : 0 < s)
    (hrad : 0 ≤ (s ^ 2 + 3 * s * r - 4 * r ^ 2 - γ) / 8) :
    0 ≤ 1 + 3 * (r / s) - 4 * (r / s) ^ 2 - γ / s ^ 2 := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hmul : s ^ 2 * (1 + 3 * (r / s) - 4 * (r / s) ^ 2 - γ / s ^ 2) =
      s ^ 2 + 3 * s * r - 4 * r ^ 2 - γ := by field_simp
  have hnum : 0 ≤ s ^ 2 + 3 * s * r - 4 * r ^ 2 - γ := by linarith
  exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hnum) (sq_pos_of_pos hs)

/-- **Uniform Perron-to-non-real eigenvalue distance bound**: for every entrywise nonnegative
matrix `A : Matrix V V ℝ` with `‖A‖ ≤ 1` and every non-real complex eigenvalue
`μ ∈ spectrum ℂ (A.map Complex.ofReal)` (`μ.im ≠ 0`),
`‖(A.perronRoot : ℂ) - μ‖ < (1147 / 1000) * Fintype.card V`. -/
theorem norm_perronRoot_sub_lt_of_im_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    ‖(A.perronRoot : ℂ) - μ‖ < (1147 / 1000 : ℝ) * (Fintype.card V : ℝ) := by
  have hne : Nonempty V := by
    by_contra hE; rw [not_nonempty_iff] at hE
    exact Set.notMem_empty μ (spectrum.of_subsingleton (R := ℂ) (a := A.map Complex.ofReal) ▸ hμ)
  set s : ℝ := (Fintype.card V : ℝ)
  have hs : 0 < s := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hrad, hsq_le⟩ := norm_perronRoot_sub_sq_le_of_im_ne_zero hnn hnorm hμ him
  rw [← mul_sq_directedSpreadEnvelope_div hs] at hsq_le
  set x : ℝ := A.perronRoot / s; set η : ℝ := spreadSlackGamma A / s ^ 2
  have hx : 0 ≤ x := div_nonneg (perronRoot_nonneg A) hs.le
  have hη : 0 ≤ η := div_nonneg (spreadSlackGamma_nonneg hnn hnorm) (sq_nonneg s)
  have hrad_η : 0 ≤ 1 + 3 * x - 4 * x ^ 2 - η := normalized_radicand_nonneg hs hrad
  have henv_le := directedSpreadEnvelope_antitone_right hx hη hrad_η
  have henv_lt := directedSpreadEnvelope_zero_lt hx (by linarith)
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  calc
    ‖(A.perronRoot : ℂ) - μ‖ ^ 2 ≤ s ^ 2 * directedSpreadEnvelope x η := hsq_le
    _ ≤ s ^ 2 * directedSpreadEnvelope x 0 := mul_le_mul_of_nonneg_left henv_le (sq_nonneg s)
    _ < s ^ 2 * (1147 / 1000 : ℝ) ^ 2 := mul_lt_mul_of_pos_left henv_lt (sq_pos_of_pos hs)
    _ = ((1147 / 1000 : ℝ) * s) ^ 2 := by ring

/-- **Sharp `4 × 4` Perron-to-non-real eigenvalue distance bound**: for every entrywise nonnegative
matrix `A : Matrix (Fin 4) (Fin 4) ℝ` with `‖A‖ ≤ 1` and every non-real complex eigenvalue
`μ ∈ spectrum ℂ (A.map Complex.ofReal)` (`μ.im ≠ 0`),
`‖(A.perronRoot : ℂ) - μ‖ < Real.sqrt 21`. -/
theorem norm_perronRoot_sub_lt_sqrt_twenty_one_fin_four
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hnn : ∀ i j : Fin 4, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    ‖(A.perronRoot : ℂ) - μ‖ < Real.sqrt 21 := by
  by_contra! hge
  have h21_le : (21 : ℝ) ≤ ‖(A.perronRoot : ℂ) - μ‖ ^ 2 :=
    (Real.sq_sqrt (by norm_num)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg 21) hge 2)
  obtain ⟨hrad, hsq_le⟩ := norm_perronRoot_sub_sq_le_of_im_ne_zero hnn hnorm hμ him
  rw [Fintype.card_fin, Nat.cast_ofNat] at hrad hsq_le
  have hs4 : (0 : ℝ) < 4 := by norm_num
  rw [← mul_sq_directedSpreadEnvelope_div hs4] at hsq_le
  set x : ℝ := A.perronRoot / 4; set η : ℝ := spreadSlackGamma A / 4 ^ 2
  have hx : 0 ≤ x := div_nonneg (perronRoot_nonneg A) hs4.le
  have hη_nn : 0 ≤ η := div_nonneg (spreadSlackGamma_nonneg hnn hnorm) (by norm_num)
  have hrad_η : 0 ≤ 1 + 3 * x - 4 * x ^ 2 - η := normalized_radicand_nonneg hs4 hrad
  have henv_ge : 21 / 16 ≤ directedSpreadEnvelope x η := by linarith
  have hη_lt : η < 1 / 200 := by
    by_contra! h1200
    linarith [directedSpreadEnvelope_antitone_right hx h1200 hrad_η,
      directedSpreadEnvelope_one_div_two_hundred_lt hx (by linarith)]
  have hγ_lt : spreadSlackGamma A < 2 / 25 := by dsimp [η] at hη_lt; linarith
  have henv0_ge := henv_ge.trans (directedSpreadEnvelope_antitone_right hx hη_nn hrad_η)
  obtain ⟨hlo, hhi⟩ :=
    mem_Icc_of_twenty_one_div_sixteen_le_directedSpreadEnvelope_zero hx (by linarith) henv0_ge
  dsimp [x] at hlo hhi
  rw [spreadSlackGamma_def, Fintype.card_fin, Nat.cast_ofNat] at hγ_lt
  exact not_gamma_lt_two_div_twenty_five_of_perronRoot_mem_fin_four hnn hnorm
    ⟨by linarith, by linarith⟩ hγ_lt

end PerronNonrealDistanceBounds

/-! ### 3. Strict Non-Symmetric Suboptimality -/

section NonsymmetricSuboptimality

private lemma two_mul_three_div_sqrt_three : 2 * (3 : ℝ) / Real.sqrt 3 = 2 * Real.sqrt 3 := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']; linarith

private lemma two_mul_six_div_sqrt_three : 2 * (6 : ℝ) / Real.sqrt 3 = 4 * Real.sqrt 3 := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']; linarith

private lemma norm_reindex_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) : ‖Matrix.reindex e e M‖ = ‖M‖ :=
  le_antisymm
    ((Matrix.norm_le_iff (norm_nonneg M)).mpr fun i j ↦
      Matrix.norm_apply_le_norm M (i := e.symm i) (j := e.symm j))
    ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ by
      simpa using Matrix.norm_apply_le_norm (Matrix.reindex e e M) (i := e i) (j := e j))

private lemma mem_spectrum_map_ofReal_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) {μ : ℂ} :
    μ ∈ spectrum ℂ ((Matrix.reindex e e M).map Complex.ofReal) ↔
      μ ∈ spectrum ℂ (M.map Complex.ofReal) := by
  have hmap : (Matrix.reindex e e M).map Complex.ofReal =
      Matrix.reindex e e (M.map Complex.ofReal) := by ext i j; rfl
  have hspec : spectrum ℂ (Matrix.reindex e e (M.map Complex.ofReal)) =
      spectrum ℂ (M.map Complex.ofReal) :=
    AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e) (M.map Complex.ofReal)
  rw [hmap, hspec]

private lemma perronRoot_reindex_eq {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] (e : α ≃ β) (M : Matrix α α ℝ) :
    (Matrix.reindex e e M).perronRoot = M.perronRoot := by
  classical
  have _ : Nonempty β := ⟨e (Classical.arbitrary α)⟩
  have hspec : spectrum ℂ ((Matrix.reindex e e M).map Complex.ofReal) =
      spectrum ℂ (M.map Complex.ofReal) := by ext z; exact mem_spectrum_map_ofReal_reindex e M
  have hrad : spectralRadius ℂ ((Matrix.reindex e e M).map Complex.ofReal) =
      spectralRadius ℂ (M.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hrad
  have hto := congrArg ENNReal.toReal hrad
  rwa [ENNReal.toReal_ofReal (perronRoot_nonneg _),
    ENNReal.toReal_ofReal (perronRoot_nonneg _)] at hto

private lemma spread_le_of_fin_symmUnitNonnegSet {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = k) {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W ∈ symmUnitNonnegSet (Fin k)) {B : Matrix V V ℝ}
    (hB : IsMaxOn realSpectralSpread (symmUnitNonnegSet V) B) :
    W.realSpectralSpread ≤ B.realSpectralSpread := by
  rw [mem_symmUnitNonnegSet_iff] at hW
  let e : Fin k ≃ V := (finCongr hcard.symm).trans (Fintype.equivFin V).symm
  have hmem : Matrix.reindex e e W ∈ symmUnitNonnegSet V :=
    ⟨by ext i j; simp [hW.1.apply], fun i j ↦ hW.2.1 (e.symm i) (e.symm j),
      by rw [norm_reindex_eq, hW.2.2]⟩
  have hle : (Matrix.reindex e e W).realSpectralSpread ≤ B.realSpectralSpread := hB hmem
  rwa [realSpectralSpread_reindex] at hle

private lemma card_lt_of_isMaxOn_symmUnitNonnegSet {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) {B : Matrix V V ℝ}
    (hB : IsMaxOn realSpectralSpread (symmUnitNonnegSet V) B) :
    (Fintype.card V : ℝ) < B.realSpectralSpread := by
  rcases le_or_gt 4 (Fintype.card V) with h4 | hlt4
  · exact (natCast_lt_symm_lower_of_four_le h4).trans
      (constructive_lower_bound_lt_of_isMaxOn_symmUnitNonnegSet hcard hB)
  · interval_cases hm : Fintype.card V
    · have hle := spread_le_of_fin_symmUnitNonnegSet hm
        ⟨isSymm_smallSpreadMat2, smallSpreadMat2_nonneg, norm_smallSpreadMat2⟩ hB
      rw [realSpectralSpread_smallSpreadMat2] at hle
      have h2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [Nat.cast_ofNat]; exact h2.trans_le hle
    · have hle := spread_le_of_fin_symmUnitNonnegSet hm
        ⟨isSymm_smallSpreadMat3, smallSpreadMat3_nonneg, norm_smallSpreadMat3⟩ hB
      rw [realSpectralSpread_smallSpreadMat3] at hle
      have h3 : (3 : ℝ) < 2 * Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
      rw [Nat.cast_ofNat]; exact h3.trans_le hle

private lemma perronRoot_dist_lt_of_isMaxOn_symmUnitNonnegSet {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : 2 ≤ Fintype.card V) {A B : Matrix V V ℝ}
    (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1)
    (hB : IsMaxOn realSpectralSpread (symmUnitNonnegSet V) B)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (him : μ.im ≠ 0) :
    ‖(A.perronRoot : ℂ) - μ‖ < B.realSpectralSpread := by
  rcases le_or_gt 7 (Fintype.card V) with h7 | hlt7
  · exact (norm_perronRoot_sub_lt_of_im_ne_zero hnn hnorm hμ him).trans <|
      (spread_coeff_lt_symm_lower_of_seven_le h7).trans
        (constructive_lower_bound_lt_of_isMaxOn_symmUnitNonnegSet hcard hB)
  · interval_cases hm : Fintype.card V
    · exact absurd (im_eq_zero_of_mem_spectrum_of_card_eq_two hm hnn hμ) him
    · have hle := spread_le_of_fin_symmUnitNonnegSet hm
        ⟨isSymm_smallSpreadMat3, smallSpreadMat3_nonneg, norm_smallSpreadMat3⟩ hB
      rw [realSpectralSpread_smallSpreadMat3, ← two_mul_three_div_sqrt_three] at hle
      have hd := norm_perronRoot_sub_lt_of_im_ne_zero hnn hnorm hμ him
      rw [hm] at hd; push_cast at hd
      have hlt := spread_coeff_lt_two_div_sqrt_three (n := 3) (by norm_num)
      push_cast at hlt
      exact hd.trans (hlt.trans_le hle)
    · have hle := spread_le_of_fin_symmUnitNonnegSet hm
        ⟨isSymm_smallSpreadMat4, smallSpreadMat4_nonneg, norm_smallSpreadMat4⟩ hB
      rw [realSpectralSpread_smallSpreadMat4] at hle
      have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let e : V ≃ Fin 4 := (Fintype.equivFin V).trans (finCongr hm)
      let A4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex e e A
      have hd4 := norm_perronRoot_sub_lt_sqrt_twenty_one_fin_four (A := A4)
        (fun i j ↦ hnn (e.symm i) (e.symm j)) ((norm_reindex_eq e A).trans_le hnorm)
        ((mem_spectrum_map_ofReal_reindex e A).mpr hμ) him
      rw [perronRoot_reindex_eq e A] at hd4
      exact hd4.trans_le hle
    · have hle := spread_le_of_fin_symmUnitNonnegSet hm
        ⟨isSymm_smallSpreadMat5, smallSpreadMat5_nonneg, norm_smallSpreadMat5⟩ hB
      rw [realSpectralSpread_smallSpreadMat5] at hle
      have hd := norm_perronRoot_sub_lt_of_im_ne_zero hnn hnorm hμ him
      rw [hm] at hd; push_cast at hd
      exact hd.trans (spread_coeff_five_lt_sqrt_thirty_three.trans_le hle)
    · have hle := spread_le_of_fin_symmUnitNonnegSet hm
        ⟨isSymm_loopedSplitMatrix 6 4, loopedSplitMatrix_nonneg 6 4,
          norm_loopedSplitMatrix (by norm_num) (by norm_num)⟩ hB
      have hsp6 := realSpectralSpread_loopedSplitMatrix_three_mul (k := 2) (by norm_num)
      have hsp6' : (loopedSplitMatrix 6 4).realSpectralSpread = 2 * (6 : ℝ) / Real.sqrt 3 := by
        simpa only [show 3 * 2 = 6 by rfl, show 2 * 2 = 4 by rfl,
          show (3 * (2 : ℕ) : ℝ) = 6 by norm_num] using hsp6
      rw [hsp6'] at hle
      have hd := norm_perronRoot_sub_lt_of_im_ne_zero hnn hnorm hμ him
      rw [hm] at hd; push_cast at hd
      have hlt := spread_coeff_lt_two_div_sqrt_three (n := 6) (by norm_num)
      push_cast at hlt
      exact hd.trans (hlt.trans_le hle)

private lemma realSpectralSpread_symmPart_lt_of_not_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set (Matrix V V ℝ)} {A B : Matrix V V ℝ}
    (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) (hnsym : ¬ A.IsSymm)
    (hB_pos : 0 < B.realSpectralSpread) (hB_max : IsMaxOn realSpectralSpread S B)
    (hS_mem : symmPart A ≠ 0 → ‖symmPart A‖⁻¹ • symmPart A ∈ S)
    (hS_rig : ∀ {M : Matrix V V ℝ}, M ∈ S → IsMaxOn realSpectralSpread S M →
      ∀ i j : V, M i j = 0 ∨ M i j = 1) :
    (symmPart A).realSpectralSpread < B.realSpectralSpread := by
  have hA_le_one : ∀ i j : V, A i j ≤ 1 := fun i j ↦ (le_abs_self (A i j)).trans <| by
    simpa only [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm A (i := i) (j := j)).trans hnorm
  obtain ⟨p, q, hpq⟩ : ∃ p q : V, A p q ≠ A q p := by
    by_contra hall; push Not at hall; exact hnsym (IsSymm.ext fun i j ↦ hall j i)
  have hSpq_gt : 0 < symmPart A p q := by
    rw [symmPart_apply]
    by_contra! hle0
    exact hpq ((le_antisymm (by linarith [hnn q p]) (hnn p q)).trans
      (le_antisymm (by linarith [hnn p q]) (hnn q p)).symm)
  have hSpq_lt : symmPart A p q < 1 := by
    rw [symmPart_apply]
    by_contra! hge2
    exact hpq ((le_antisymm (hA_le_one p q) (by linarith [hA_le_one q p])).trans
      (le_antisymm (hA_le_one q p) (by linarith [hA_le_one p q])).symm)
  have hS_ne_zero : symmPart A ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.zero_apply] at hSpq_gt; exact lt_irrefl 0 hSpq_gt
  have hS_norm_pos : 0 < ‖symmPart A‖ := norm_pos_iff.mpr hS_ne_zero
  have hS_norm_le_one : ‖symmPart A‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
    rw [Real.norm_eq_abs, symmPart_apply, abs_of_nonneg (by linarith [hnn i j, hnn j i])]
    linarith [hA_le_one i j, hA_le_one j i]
  let U : Matrix V V ℝ := ‖symmPart A‖⁻¹ • symmPart A
  have hU_mem : U ∈ S := hS_mem hS_ne_zero
  have hU_le : U.realSpectralSpread ≤ B.realSpectralSpread := hB_max hU_mem
  have hscale : (symmPart A).realSpectralSpread = ‖symmPart A‖ * U.realSpectralSpread := by
    conv_lhs => rw [show symmPart A = ‖symmPart A‖ • U by
      rw [smul_smul, mul_inv_cancel₀ hS_norm_pos.ne', one_smul]]
    rw [realSpectralSpread_smul, abs_of_pos hS_norm_pos]
  rcases lt_or_eq_of_le hS_norm_le_one with hlt1 | heq1
  · calc
      (symmPart A).realSpectralSpread = ‖symmPart A‖ * U.realSpectralSpread := hscale
      _ ≤ ‖symmPart A‖ * B.realSpectralSpread := mul_le_mul_of_nonneg_left hU_le hS_norm_pos.le
      _ < 1 * B.realSpectralSpread := mul_lt_mul_of_pos_right hlt1 hB_pos
      _ = B.realSpectralSpread := one_mul _
  · have hU_eq : U = symmPart A := by simp [U, heq1]
    rw [hU_eq] at hU_mem hU_le
    refine lt_of_le_of_ne hU_le fun heq_sp ↦ ?_
    have hS_max : IsMaxOn realSpectralSpread S (symmPart A) := fun M hM ↦ by
      have hMB : M.realSpectralSpread ≤ B.realSpectralSpread := hB_max hM
      exact hMB.trans_eq heq_sp.symm
    rcases hS_rig hU_mem hS_max p q with h0 | h1 <;> linarith

private lemma norm_sub_lt_of_im_ne_zero_of_im_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {C : ℝ}
    (hcard_lt : (Fintype.card V : ℝ) < C)
    (hperron_lt : ∀ {z : ℂ}, z ∈ spectrum ℂ (A.map Complex.ofReal) → z.im ≠ 0 →
      ‖(A.perronRoot : ℂ) - z‖ < C)
    {μ ν : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ_im : μ.im ≠ 0)
    (hν : ν ∈ spectrum ℂ (A.map Complex.ofReal)) (hν_im : ν.im = 0) :
    ‖μ - ν‖ < C := by
  have hμ_mod : ‖μ‖ ≤ (Fintype.card V : ℝ) / 2 :=
    norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero hnn hnorm hμ hμ_im
  have hν_eq : ν = (ν.re : ℂ) := Complex.ext rfl hν_im
  have hν_norm : ‖ν‖ = |ν.re| := by conv_lhs => rw [hν_eq]; rw [Complex.norm_real, Real.norm_eq_abs]
  have hν_lo := neg_card_div_two_le_re_of_mem_spectrum_of_norm_le_one hnn hnorm hν
  rcases le_or_gt ν.re ((Fintype.card V : ℝ) / 2) with hν_le | hν_gt
  · have hν_mod : ‖ν‖ ≤ (Fintype.card V : ℝ) / 2 := by
      rw [hν_norm]; exact abs_le.mpr ⟨by linarith, hν_le⟩
    calc
      ‖μ - ν‖ ≤ ‖μ‖ + ‖ν‖ := norm_sub_le μ ν
      _ ≤ (Fintype.card V : ℝ) / 2 + (Fintype.card V : ℝ) / 2 := add_le_add hμ_mod hν_mod
      _ = (Fintype.card V : ℝ) := add_halves _
      _ < C := hcard_lt
  · have hν_le_ρ : ν.re ≤ A.perronRoot :=
      (le_abs_self ν.re).trans (hν_norm ▸ norm_le_perronRoot_of_mem_spectrum hν)
    have hμ_re_le : μ.re ≤ (Fintype.card V : ℝ) / 2 :=
      (le_abs_self μ.re).trans ((Complex.abs_re_le_norm μ).trans hμ_mod)
    have hsq_le : ‖μ - ν‖ ^ 2 ≤ ‖(A.perronRoot : ℂ) - μ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hν_im,
        sub_zero, zero_sub]
      nlinarith
    exact ((abs_le_of_sq_le_sq' hsq_le (norm_nonneg _)).2).trans_lt (hperron_lt hμ hμ_im)

private lemma realSpectralSpread_lt_of_three_cases {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) {C : ℝ}
    (hsym_lt : (symmPart A).realSpectralSpread < C)
    (hcard_lt : (Fintype.card V : ℝ) < C)
    (hperron_lt : ∀ {z : ℂ}, z ∈ spectrum ℂ (A.map Complex.ofReal) → z.im ≠ 0 →
      ‖(A.perronRoot : ℂ) - z‖ < C) :
    A.realSpectralSpread < C := by
  obtain ⟨lam, hlam, lam', hlam', hsp⟩ := exists_mem_spectrum_norm_sub_eq_realSpectralSpread A
  rw [← hsp]
  by_cases h1 : lam.im = 0
  · by_cases h2 : lam'.im = 0
    · have hsub : lam - lam' = ((lam.re - lam'.re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [h1, h2])
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_re_sub_re_le_realSpectralSpread_symmPart hlam hlam').trans_lt hsym_lt
    · rw [norm_sub_rev]
      exact norm_sub_lt_of_im_ne_zero_of_im_eq_zero hnn hnorm hcard_lt hperron_lt hlam' h2 hlam h1
  · by_cases h2 : lam'.im = 0
    · exact norm_sub_lt_of_im_ne_zero_of_im_eq_zero hnn hnorm hcard_lt hperron_lt hlam h1 hlam' h2
    · have hm1 := norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero hnn hnorm hlam h1
      have hm2 := norm_le_card_div_two_of_mem_spectrum_of_im_ne_zero hnn hnorm hlam' h2
      calc
        ‖lam - lam'‖ ≤ ‖lam‖ + ‖lam'‖ := norm_sub_le lam lam'
        _ ≤ (Fintype.card V : ℝ) / 2 + (Fintype.card V : ℝ) / 2 := add_le_add hm1 hm2
        _ = (Fintype.card V : ℝ) := add_halves _
        _ < C := hcard_lt

private lemma norm_inv_smul_eq_one {V : Type*} [Fintype V] {M : Matrix V V ℝ} (hM : M ≠ 0) :
    ‖‖M‖⁻¹ • M‖ = 1 := by
  have hpos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- **Strict suboptimality of non-symmetric nonnegative matrices**: for every finite index type `V`
and every non-symmetric entrywise nonnegative matrix `A : Matrix V V ℝ` with `‖A‖ ≤ 1`, there
exists a symmetric unit-norm nonnegative matrix `B ∈ symmUnitNonnegSet V` such that
`A.realSpectralSpread < B.realSpectralSpread`. -/
theorem exists_symmUnitNonnegSet_gt_of_not_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1)
    (hnsym : ¬ A.IsSymm) :
    ∃ B ∈ symmUnitNonnegSet V, A.realSpectralSpread < B.realSpectralSpread := by
  have hcard : 2 ≤ Fintype.card V := by
    by_contra! hlt
    have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hnsym (IsSymm.ext fun i j ↦ by rw [Subsingleton.elim i j])
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨B, hB_mem, hB_max⟩ := exists_isMaxOn_symmUnitNonnegSet V
  have hB_pos : 0 < B.realSpectralSpread :=
    (Nat.cast_pos.mpr (by omega : 0 < Fintype.card V)).trans
      (card_lt_of_isMaxOn_symmUnitNonnegSet hcard hB_max)
  have hsym_lt := realSpectralSpread_symmPart_lt_of_not_isSymm hnn hnorm hnsym hB_pos hB_max
    (fun hS0 ↦ ⟨(isSymm_symmPart A).smul _, fun i j ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (by rw [symmPart_apply]; linarith [hnn i j, hnn j i]), norm_inv_smul_eq_one hS0⟩)
    (fun hM hm ↦ eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet hM hm)
  exact ⟨B, hB_mem, realSpectralSpread_lt_of_three_cases hnn hnorm hsym_lt
    (card_lt_of_isMaxOn_symmUnitNonnegSet hcard hB_max)
    (fun hz hzim ↦ perronRoot_dist_lt_of_isMaxOn_symmUnitNonnegSet hcard hnn hnorm hB_max hz hzim)⟩

/-- **Strict suboptimality of non-symmetric zero-diagonal nonnegative matrices for `76 ≤ card V`**:
whenever `76 ≤ Fintype.card V` and `A : Matrix V V ℝ` is a non-symmetric zero-diagonal entrywise
nonnegative matrix with `‖A‖ ≤ 1`, there exists `B ∈ zeroDiagSymmUnitNonnegSet V` such that
`A.realSpectralSpread < B.realSpectralSpread`. -/
theorem exists_zeroDiagSymmUnitNonnegSet_gt_of_not_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 76 ≤ Fintype.card V) {A : Matrix V V ℝ} (hdiag : ∀ i : V, A i i = 0)
    (hnn : ∀ i j : V, 0 ≤ A i j) (hnorm : ‖A‖ ≤ 1) (hnsym : ¬ A.IsSymm) :
    ∃ B ∈ zeroDiagSymmUnitNonnegSet V, A.realSpectralSpread < B.realSpectralSpread := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨B, hB_mem, hB_max⟩ := exists_isMaxOn_zeroDiagSymmUnitNonnegSet V
  let m := Fintype.card V; let e : Fin m ≃ V := (Fintype.equivFin V).symm
  let G0 := SimpleGraph.splitCliqueIndepJoin m
  have hG0_mem : Matrix.reindex e e (G0.adjMatrix ℝ) ∈ zeroDiagSymmUnitNonnegSet V := by
    rw [mem_zeroDiagSymmUnitNonnegSet_iff]
    refine ⟨by ext i j; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm],
      fun i ↦ by simp [G0], fun i j ↦ ?_,
      by rw [norm_reindex_eq, SimpleGraph.norm_adjMatrix_splitCliqueIndepJoin (by omega)]⟩
    simp only [reindex_apply, submatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hG0_le : (Matrix.reindex e e (G0.adjMatrix ℝ)).realSpectralSpread ≤ B.realSpectralSpread :=
    hB_max hG0_mem
  have hsplit_lt : (2 * (m : ℝ) - 1) / Real.sqrt 3 < B.realSpectralSpread := by
    calc
      (2 * (m : ℝ) - 1) / Real.sqrt 3 < G0.graphSpread :=
        SimpleGraph.div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin (by omega)
      _ = (Matrix.reindex e e (G0.adjMatrix ℝ)).realSpectralSpread := by
        rw [SimpleGraph.graphSpread_def, realSpectralSpread_reindex]
      _ ≤ B.realSpectralSpread := hG0_le
  have hcard_lt : (m : ℝ) < B.realSpectralSpread :=
    (natCast_lt_zeroDiag_lower_of_four_le (by omega)).trans hsplit_lt
  have hB_pos : 0 < B.realSpectralSpread :=
    (Nat.cast_pos.mpr (by omega : 0 < m)).trans hcard_lt
  have hsym_lt := realSpectralSpread_symmPart_lt_of_not_isSymm hnn hnorm hnsym hB_pos hB_max
    (fun hS0 ↦ ⟨(isSymm_symmPart A).smul _, fun i ↦ by simp [symmPart_apply, hdiag i],
      fun i j ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (by rw [symmPart_apply]; linarith [hnn i j, hnn j i]),
      norm_inv_smul_eq_one hS0⟩)
    (fun hM hm ↦ eq_zero_or_eq_one_of_isMaxOn_zeroDiagSymmUnitNonnegSet hM hm)
  exact ⟨B, hB_mem, realSpectralSpread_lt_of_three_cases hnn hnorm hsym_lt hcard_lt
    fun hz hzim ↦ (norm_perronRoot_sub_lt_of_im_ne_zero hnn hnorm hz hzim).trans <|
      (spread_coeff_lt_zeroDiag_lower_of_seventy_six_le hcard).trans hsplit_lt⟩

end NonsymmetricSuboptimality

end Papers.arxiv_2508_05760
