module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Om Prakash, "Hulls of Free
   Linear Codes over a Non-Unital Ring", arXiv:2512.12335 (v2),
   https://arxiv.org/abs/2512.12335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12335.BuildUp

/-!
# Section 3 Examples 1–4: Build-Up Constructions (`arXiv:2512.12335v2`)

Formalizes the four concrete Section 3 examples (`L592–L638`, `L765–L810`, `L949–L982`,
`L1071–L1103`) of Anup Kushwaha and Om Prakash, *Hulls of Free Linear Codes over a Non-Unital
Ring* (`arXiv:2512.12335v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Example 1 (`L592–L638`, Construction I)**: `[6, 4]` code with hull rank `2` lifted to a free
  `[8, 5]` code with hull rank `3`.
* **Example 2 (`L765–L810`, Construction II)**: `[9, 4]` code with hull rank `4` lifted to a free
  `[11, 5]` code with hull rank `5`.
* **Example 3 (`L949–L982`, Construction III)**: `[10, 6]` code with hull rank `1` lifted to a
  free `[12, 7]` code with exact hull rank `3`.
* **Example 4 (`L1071–L1103`, Construction IV)**: `[10, 5]` code with hull rank `5` lifted to a
  free `[12, 6]` code with hull rank `5`. Note the minor `L1085` typo where the paper writes
  `v_1 = v_3 = v_4 = v_5 = v_6 = 1, v_2 = 0` even though `k = 5` (there are only five rows,
  giving `v = (1, 0, 1, 1, 1)`, matching the five lower rows of `G'` at `L1091–L1095`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding InformationTheory.Coding.FineRingECode
open FineRingE (kappa)
open scoped Matrix

/-! ### Verification Helpers -/

section ExampleHelpers

private lemma linearIndependent_row_of_left_id {k n : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hid : ∀ i j : Fin k,
      G i ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩ = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) G.row := by
  rw [Fintype.linearIndependent_iff]
  intro d hd j
  have hj := congrFun hd ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, hid, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
  exact hj

private lemma linearIndependent_row_of_codeRank_eq {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hrk : (generatedBy (FineRingE.kappaMatrix G)).codeRank = k) :
    LinearIndependent (ZMod 2) G.row := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin k) =
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range G.row))
  rw [← Matrix.rank_eq_finrank_span_row, ← codeRank_generatedBy_kappaMatrix, hrk,
    Fintype.card_fin]

private lemma hullRank_generatedBy_kappaMatrix {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} (hli : LinearIndependent (ZMod 2) G.row) :
    hullRank (generatedBy (FineRingE.kappaMatrix G)) = k - (G * Gᵀ).rank := by
  have hfree := isFree_generatedBy_kappaMatrix G
  have hres : (generatedBy (FineRingE.kappaMatrix G)).residueCode.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, residueCode_generatedBy_kappaMatrix]
  have hfin :
      Module.finrank (ZMod 2) (generatedBy (FineRingE.kappaMatrix G)).residueCode = k := by
    rw [← codeRank_def, codeRank_generatedBy_kappaMatrix, hli.rank_matrix, Fintype.card_fin]
  rw [thm3_hullRank_eq_hullDim hfree,
    hullDim_eq_finrank_sub_rank_mul_transpose hres (by rw [Fintype.card_fin, hfin]), hfin]

private lemma rank_eq_of_factor_and_submatrix_inv {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (L : Matrix (Fin m) (Fin r) (ZMod 2))
    (rowIdx : Fin r → Fin m) (colIdx : Fin r → Fin n)
    (hLR : M = L * M.submatrix rowIdx id)
    (P : Matrix (Fin r) (Fin r) (ZMod 2))
    (hP : P * M.submatrix rowIdx colIdx = 1) :
    M.rank = r := by
  have hle : M.rank ≤ r := by
    rw [hLR]
    exact (Matrix.rank_mul_le_right L _).trans
      ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin r))
  have hge : r ≤ M.rank := by
    have h1 : r = (P * M.submatrix rowIdx colIdx).rank := by
      rw [hP, Matrix.rank_one, Fintype.card_fin]
    rw [h1]
    exact (Matrix.rank_mul_le_right P _).trans (Matrix.rank_submatrix_le M rowIdx colIdx)
  exact le_antisymm hle hge

end ExampleHelpers

/-! ### Example 1 (`Construction I`, `[6, 4]` to `[8, 5]`) -/

section Example1

/-- Generator matrix `N` over `FineRingE` of the base `[6, 4]` code in Example 1. -/
def example1N : Matrix (Fin 4) (Fin 6) FineRingE :=
  Matrix.of
    ![![kappa, 0, 0, 0, kappa, 0],
      ![0, kappa, 0, 0, kappa, kappa],
      ![0, 0, kappa, 0, 0, kappa],
      ![0, 0, 0, kappa, kappa, kappa]]

/-- Definitional unfolding of `example1N`. -/
theorem example1N_def : example1N =
    Matrix.of
      ![![kappa, 0, 0, 0, kappa, 0],
        ![0, kappa, 0, 0, kappa, kappa],
        ![0, 0, kappa, 0, 0, kappa],
        ![0, 0, 0, kappa, kappa, kappa]] := by
  rfl

/-- Binary residue generator matrix `G` of the base `[6, 4]` code in Example 1. -/
def example1G : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 0, 0, 1, 0],
      ![0, 1, 0, 0, 1, 1],
      ![0, 0, 1, 0, 0, 1],
      ![0, 0, 0, 1, 1, 1]]

/-- Definitional unfolding of `example1G`. -/
theorem example1G_def : example1G =
    Matrix.of
      ![![1, 0, 0, 0, 1, 0],
        ![0, 1, 0, 0, 1, 1],
        ![0, 0, 1, 0, 0, 1],
        ![0, 0, 0, 1, 1, 1]] := by
  rfl

/-- Extension vector `u` in Example 1. -/
def example1u : Fin 6 → ZMod 2 :=
  ![1, 0, 0, 1, 0, 1]

/-- Definitional unfolding of `example1u`. -/
theorem example1u_def : example1u = ![1, 0, 0, 1, 0, 1] := by
  rfl

/-- Explicit generator matrix `G'` of the lifted `[8, 5]` code `D` in Example 1. -/
def example1G' : Matrix (Fin 5) (Fin 8) FineRingE :=
  Matrix.of
    ![![kappa, 0, kappa, 0, 0, kappa, 0, kappa],
      ![kappa, kappa, kappa, 0, 0, 0, kappa, 0],
      ![kappa, kappa, 0, kappa, 0, 0, kappa, kappa],
      ![kappa, kappa, 0, 0, kappa, 0, 0, kappa],
      ![0, 0, 0, 0, 0, kappa, kappa, kappa]]

/-- Definitional unfolding of `example1G'`. -/
theorem example1G'_def : example1G' =
    Matrix.of
      ![![kappa, 0, kappa, 0, 0, kappa, 0, kappa],
        ![kappa, kappa, kappa, 0, 0, 0, kappa, 0],
        ![kappa, kappa, 0, kappa, 0, 0, kappa, kappa],
        ![kappa, kappa, 0, 0, kappa, 0, 0, kappa],
        ![0, 0, 0, 0, 0, kappa, kappa, kappa]] := by
  rfl

/-- In Example 1, the explicit `FineRingE` generator matrix `N` equals `kappaMatrix G`. -/
theorem example1N_eq_kappaMatrix : example1N = FineRingE.kappaMatrix example1G := by
  decide

/-- In Example 1, `example1G'` matches the paper's block display bordering `example1N`. -/
theorem example1G'_eq_block : example1G' =
    buildUpMatrix kappa 0 ![kappa, 0, 0, kappa, 0, kappa]
      ![kappa, kappa, kappa, 0] ![kappa, kappa, kappa, 0] example1N := by
  rw [buildUpMatrix_def]
  simp only [prependTwo_def]
  decide

/-- In Example 1, `constructionIGen example1G example1u` equals the explicit matrix
`example1G'`. -/
theorem example1G'_eq_constructionI :
    constructionIGen example1G example1u = example1G' := by
  rw [constructionIGen_def, buildUpMatrix_def]
  simp only [prependTwo_def]
  decide

/-- Verification of Example 1 (Construction I): `C` is a free `[6, 4]` code with hull rank `2`,
`u` satisfies `u ⬝ᵥ u = 1` and `u ⬝ᵥ G i = (1, 1, 1, 0)_i`, and `D` is a free `[8, 5]` code
with hull rank `3`. -/
theorem example1_constructionI :
    let C := generatedBy (FineRingE.kappaMatrix example1G)
    let D := generatedBy (constructionIGen example1G example1u)
    generatedBy example1N = C ∧ generatedBy example1G' = D ∧
      C.IsFree ∧ C.codeRank = 4 ∧ C.residueCode.IsGeneratorMatrix example1G ∧ hullRank C = 2 ∧
      example1u ⬝ᵥ example1u = 1 ∧ (fun i ↦ example1u ⬝ᵥ example1G i) = ![1, 1, 1, 0] ∧
      D.IsFree ∧ D.codeRank = 5 ∧ hullRank D = 3 := by
  intro C D
  have hli : LinearIndependent (ZMod 2) example1G.row :=
    linearIndependent_row_of_left_id (by decide) example1G (by decide)
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix example1G
  have hCrank : C.codeRank = 4 := by
    dsimp only [C]
    rw [codeRank_generatedBy_kappaMatrix, hli.rank_matrix, Fintype.card_fin]
  have hCres : C.residueCode.IsGeneratorMatrix example1G := by
    dsimp only [C]
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, residueCode_generatedBy_kappaMatrix]
  have hrk : (example1G * example1Gᵀ).rank = 2 := by
    let L : Matrix (Fin 4) (Fin 2) (ZMod 2) :=
      Matrix.of ![![1, 0], ![0, 1], ![1, 0], ![1, 1]]
    let P : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of ![![1, 1], ![1, 0]]
    exact rank_eq_of_factor_and_submatrix_inv (example1G * example1Gᵀ) L
      ![0, 1] ![0, 1] (by decide) P (by decide)
  have hChull : hullRank C = 2 := by
    dsimp only [C]
    rw [hullRank_generatedBy_kappaMatrix hli, hrk]
  have hu : example1u ⬝ᵥ example1u = 1 := by decide
  have hv : (fun i ↦ example1u ⬝ᵥ example1G i) = ![1, 1, 1, 0] := by decide
  obtain ⟨hDfree, hDrank, hDhull⟩ :=
    constructionI_isFree_rank_hullRank hCfree hCrank hCres hu
  rw [hChull] at hDhull
  exact ⟨congrArg generatedBy example1N_eq_kappaMatrix,
    congrArg generatedBy example1G'_eq_constructionI.symm,
    hCfree, hCrank, hCres, hChull, hu, hv, hDfree, hDrank, hDhull⟩

end Example1

/-! ### Example 2 (`Construction II`, `[9, 4]` to `[11, 5]`) -/

section Example2

/-- Generator matrix `N` over `FineRingE` of the base `[9, 4]` code in Example 2. -/
def example2N : Matrix (Fin 4) (Fin 9) FineRingE :=
  Matrix.of
    ![![kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0],
      ![0, kappa, 0, 0, 0, kappa, 0, kappa, kappa],
      ![0, 0, kappa, 0, kappa, kappa, 0, 0, kappa],
      ![0, 0, 0, kappa, kappa, 0, 0, kappa, kappa]]

/-- Definitional unfolding of `example2N`. -/
theorem example2N_def : example2N =
    Matrix.of
      ![![kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0],
        ![0, kappa, 0, 0, 0, kappa, 0, kappa, kappa],
        ![0, 0, kappa, 0, kappa, kappa, 0, 0, kappa],
        ![0, 0, 0, kappa, kappa, 0, 0, kappa, kappa]] := by
  rfl

/-- Binary residue generator matrix `G` of the base `[9, 4]` code in Example 2. -/
def example2G : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 0, 0, 1, 1, 0, 1, 0],
      ![0, 1, 0, 0, 0, 1, 0, 1, 1],
      ![0, 0, 1, 0, 1, 1, 0, 0, 1],
      ![0, 0, 0, 1, 1, 0, 0, 1, 1]]

/-- Definitional unfolding of `example2G`. -/
theorem example2G_def : example2G =
    Matrix.of
      ![![1, 0, 0, 0, 1, 1, 0, 1, 0],
        ![0, 1, 0, 0, 0, 1, 0, 1, 1],
        ![0, 0, 1, 0, 1, 1, 0, 0, 1],
        ![0, 0, 0, 1, 1, 0, 0, 1, 1]] := by
  rfl

/-- Extension vector `u` in Example 2. -/
def example2u : Fin 9 → ZMod 2 :=
  ![1, 0, 0, 0, 1, 1, 0, 1, 0]

/-- Definitional unfolding of `example2u`. -/
theorem example2u_def : example2u = ![1, 0, 0, 0, 1, 1, 0, 1, 0] := by
  rfl

/-- Explicit generator matrix `G'` of the lifted `[11, 5]` code `D` in Example 2. -/
def example2G' : Matrix (Fin 5) (Fin 11) FineRingE :=
  Matrix.of
    ![![kappa, kappa, kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0],
      ![0, 0, kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0],
      ![0, 0, 0, kappa, 0, 0, 0, kappa, 0, kappa, kappa],
      ![0, 0, 0, 0, kappa, 0, kappa, kappa, 0, 0, kappa],
      ![0, 0, 0, 0, 0, kappa, kappa, 0, 0, kappa, kappa]]

/-- Definitional unfolding of `example2G'`. -/
theorem example2G'_def : example2G' =
    Matrix.of
      ![![kappa, kappa, kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0],
        ![0, 0, kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0],
        ![0, 0, 0, kappa, 0, 0, 0, kappa, 0, kappa, kappa],
        ![0, 0, 0, 0, kappa, 0, kappa, kappa, 0, 0, kappa],
        ![0, 0, 0, 0, 0, kappa, kappa, 0, 0, kappa, kappa]] := by
  rfl

/-- In Example 2, the explicit `FineRingE` generator matrix `N` equals `kappaMatrix G`. -/
theorem example2N_eq_kappaMatrix : example2N = FineRingE.kappaMatrix example2G := by
  decide

/-- In Example 2, `example2G'` matches the paper's block display bordering `example2N`. -/
theorem example2G'_eq_block : example2G' =
    buildUpMatrix kappa kappa ![kappa, 0, 0, 0, kappa, kappa, 0, kappa, 0] 0 0 example2N := by
  rw [buildUpMatrix_def]
  simp only [prependTwo_def]
  decide

/-- In Example 2, `constructionIIGen example2G example2u` equals `example2G'`. -/
theorem example2G'_eq_constructionII :
    constructionIIGen example2G example2u = example2G' := by
  rw [constructionIIGen_def, buildUpMatrix_def]
  simp only [prependTwo_def]
  decide

/-- Verification of Example 2 (Construction II): `C` is a free `[9, 4]` code with hull rank `4`,
`u` satisfies `u ⬝ᵥ u = 0` and `∀ i, u ⬝ᵥ G i = 0`, and `D` is a free `[11, 5]` code with hull
rank `5`. -/
theorem example2_constructionII :
    let C := generatedBy (FineRingE.kappaMatrix example2G)
    let D := generatedBy (constructionIIGen example2G example2u)
    generatedBy example2N = C ∧ generatedBy example2G' = D ∧
      C.IsFree ∧ C.codeRank = 4 ∧ C.residueCode.IsGeneratorMatrix example2G ∧ hullRank C = 4 ∧
      example2u ⬝ᵥ example2u = 0 ∧ (∀ i, example2u ⬝ᵥ example2G i = 0) ∧
      D.IsFree ∧ D.codeRank = 5 ∧ hullRank D = 5 := by
  intro C D
  have hli : LinearIndependent (ZMod 2) example2G.row :=
    linearIndependent_row_of_left_id (by decide) example2G (by decide)
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix example2G
  have hCrank : C.codeRank = 4 := by
    dsimp only [C]
    rw [codeRank_generatedBy_kappaMatrix, hli.rank_matrix, Fintype.card_fin]
  have hCres : C.residueCode.IsGeneratorMatrix example2G := by
    dsimp only [C]
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, residueCode_generatedBy_kappaMatrix]
  have hChull : hullRank C = 4 := by
    dsimp only [C]
    rw [hullRank_generatedBy_kappaMatrix hli,
      show example2G * example2Gᵀ = 0 by decide, Matrix.rank_zero]
  have hu : example2u ⬝ᵥ example2u = 0 := by decide
  have hur : ∀ i, example2u ⬝ᵥ example2G i = 0 := by decide
  obtain ⟨hDfree, hDrank, hDhull⟩ :=
    constructionII_isFree_rank_hullRank hCfree hCrank hCres hu hur
  rw [hChull] at hDhull
  exact ⟨congrArg generatedBy example2N_eq_kappaMatrix,
    congrArg generatedBy example2G'_eq_constructionII.symm,
    hCfree, hCrank, hCres, hChull, hu, hur, hDfree, hDrank, hDhull⟩

end Example2

/-! ### Example 3 (`Construction III`, `[10, 6]` to `[12, 7]`) -/

section Example3

/-- Binary residue generator matrix `G` of the base `[10, 6]` code in Example 3. -/
def example3G : Matrix (Fin 6) (Fin 10) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
      ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
      ![0, 0, 1, 0, 0, 0, 1, 1, 0, 1],
      ![0, 0, 0, 1, 0, 0, 1, 1, 1, 1],
      ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 1, 1]]

/-- Definitional unfolding of `example3G`. -/
theorem example3G_def : example3G =
    Matrix.of
      ![![1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
        ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1],
        ![0, 0, 1, 0, 0, 0, 1, 1, 0, 1],
        ![0, 0, 0, 1, 0, 0, 1, 1, 1, 1],
        ![0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 0, 1, 1]] := by
  rfl

/-- Extension vector `u` in Example 3. -/
def example3u : Fin 10 → ZMod 2 :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `example3u`. -/
theorem example3u_def : example3u = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rfl

/-- Block-form generator matrix `G'` of the lifted `[12, 7]` code `D` in Example 3. -/
def example3G' : Matrix (Fin 7) (Fin 12) FineRingE :=
  buildUpMatrix kappa kappa
    ![kappa, kappa, kappa, kappa, kappa, kappa, kappa, kappa, kappa, kappa]
    ![kappa, kappa, 0, kappa, kappa, kappa] 0 (FineRingE.kappaMatrix example3G)

/-- Definitional unfolding of `example3G'`. -/
theorem example3G'_def : example3G' =
    buildUpMatrix kappa kappa
      ![kappa, kappa, kappa, kappa, kappa, kappa, kappa, kappa, kappa, kappa]
      ![kappa, kappa, 0, kappa, kappa, kappa] 0 (FineRingE.kappaMatrix example3G) := by
  rfl

/-- In Example 3, `constructionIIIGen example3G example3u` equals the block matrix
`example3G'`. -/
theorem example3G'_eq_constructionIII :
    constructionIIIGen example3G example3u = example3G' := by
  rw [constructionIIIGen_def, example3G'_def]
  simp only [buildUpMatrix_def, prependTwo_def]
  decide

/-- Verification of Example 3 (Construction III): `C` is a free `[10, 6]` code with hull rank `1`,
`u` satisfies `u ⬝ᵥ u = 0` and `u ⬝ᵥ G i = (1, 1, 0, 1, 1, 1)_i`, and `D` is a free `[12, 7]`
code with exact hull rank `3`. -/
theorem example3_constructionIII :
    let C := generatedBy (FineRingE.kappaMatrix example3G)
    let D := generatedBy (constructionIIIGen example3G example3u)
    generatedBy example3G' = D ∧
      C.IsFree ∧ C.codeRank = 6 ∧ C.residueCode.IsGeneratorMatrix example3G ∧ hullRank C = 1 ∧
      example3u ⬝ᵥ example3u = 0 ∧ (fun i ↦ example3u ⬝ᵥ example3G i) = ![1, 1, 0, 1, 1, 1] ∧
      D.IsFree ∧ D.codeRank = 7 ∧ hullRank D = 3 := by
  intro C D
  have hli : LinearIndependent (ZMod 2) example3G.row :=
    linearIndependent_row_of_left_id (by decide) example3G (by decide)
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix example3G
  have hCrank : C.codeRank = 6 := by
    dsimp only [C]
    rw [codeRank_generatedBy_kappaMatrix, hli.rank_matrix, Fintype.card_fin]
  have hCres : C.residueCode.IsGeneratorMatrix example3G := by
    dsimp only [C]
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, residueCode_generatedBy_kappaMatrix]
  have hrkC : (example3G * example3Gᵀ).rank = 5 := by
    let L : Matrix (Fin 6) (Fin 5) (ZMod 2) :=
      Matrix.of
        ![![1, 0, 0, 0, 0],
          ![1, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, 0, 1]]
    let P : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
      Matrix.of
        ![![0, 1, 1, 0, 1],
          ![1, 1, 1, 1, 0],
          ![1, 1, 0, 1, 0],
          ![0, 1, 1, 1, 1],
          ![1, 0, 0, 1, 0]]
    exact rank_eq_of_factor_and_submatrix_inv (example3G * example3Gᵀ) L
      ![0, 2, 3, 4, 5] ![0, 2, 3, 4, 5] (by decide) P (by decide)
  have hChull : hullRank C = 1 := by
    dsimp only [C]
    rw [hullRank_generatedBy_kappaMatrix hli, hrkC]
  have hu : example3u ⬝ᵥ example3u = 0 := by decide
  have hv : (fun i ↦ example3u ⬝ᵥ example3G i) = ![1, 1, 0, 1, 1, 1] := by decide
  obtain ⟨hDfree, hDrank, _⟩ :=
    constructionIII_isFree_rank_hullRank hCfree hCrank hCres hu ⟨0, by decide⟩
  let G₁ : Matrix (Fin 7) (Fin 12) (ZMod 2) :=
    buildUpMatrix 1 1 example3u (fun i ↦ example3u ⬝ᵥ example3G i) 0 example3G
  have hliG₁ : LinearIndependent (ZMod 2) G₁.row :=
    linearIndependent_row_of_codeRank_eq G₁
      (by simpa [D, G₁, constructionIIIGen_def] using hDrank)
  have hG₁_eq : G₁ = Matrix.of (Fin.cons (Fin.cons 1 (Fin.cons 1 example3u))
      fun i ↦ Fin.cons (example3u ⬝ᵥ example3G i) (Fin.cons 0 (example3G i))) := by
    dsimp only [G₁]
    rw [buildUpMatrix_def]
    simp only [prependTwo_def, Pi.zero_apply]
  have hrkD : (G₁ * G₁ᵀ).rank = 4 := by
    rw [hG₁_eq]
    let L' : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
      Matrix.of
        ![![0, 0, 0, 0],
          ![1, 0, 0, 0],
          ![1, 0, 0, 0],
          ![0, 1, 0, 0],
          ![0, 0, 1, 0],
          ![0, 1, 0, 0],
          ![0, 0, 0, 1]]
    let P' : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of
        ![![0, 1, 1, 1],
          ![1, 0, 0, 1],
          ![1, 0, 0, 0],
          ![1, 1, 0, 0]]
    exact rank_eq_of_factor_and_submatrix_inv _ L'
      ![1, 3, 4, 6] ![1, 3, 4, 6] (by decide) P' (by decide)
  have hDhull : hullRank D = 3 := by
    dsimp only [D]
    rw [constructionIIIGen_def]
    change hullRank (generatedBy (FineRingE.kappaMatrix G₁)) = 3
    rw [hullRank_generatedBy_kappaMatrix hliG₁, hrkD]
  exact ⟨congrArg generatedBy example3G'_eq_constructionIII.symm,
    hCfree, hCrank, hCres, hChull, hu, hv, hDfree, hDrank, hDhull⟩

end Example3

/-! ### Example 4 (`Construction IV`, `[10, 5]` to `[12, 6]`) -/

section Example4

/-- Binary residue generator matrix `G` of the base `[10, 5]` code in Example 4. -/
def example4G : Matrix (Fin 5) (Fin 10) (ZMod 2) :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0]]

/-- Definitional unfolding of `example4G`. -/
theorem example4G_def : example4G =
    Matrix.of
      ![![1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
        ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0]] := by
  rfl

/-- Extension vector `u` in Example 4. -/
def example4u : Fin 10 → ZMod 2 :=
  ![1, 0, 1, 1, 0, 1, 0, 0, 0, 0]

/-- Definitional unfolding of `example4u`. -/
theorem example4u_def : example4u = ![1, 0, 1, 1, 0, 1, 0, 0, 0, 0] := by
  rfl

/-- Block-form generator matrix `G'` of the lifted `[12, 6]` code `D` in Example 4. -/
def example4G' : Matrix (Fin 6) (Fin 12) FineRingE :=
  buildUpMatrix kappa 0 ![kappa, 0, kappa, kappa, 0, kappa, 0, 0, 0, 0]
    ![kappa, 0, kappa, kappa, kappa] ![kappa, 0, kappa, kappa, kappa]
    (FineRingE.kappaMatrix example4G)

/-- Definitional unfolding of `example4G'`. -/
theorem example4G'_def : example4G' =
    buildUpMatrix kappa 0 ![kappa, 0, kappa, kappa, 0, kappa, 0, 0, 0, 0]
      ![kappa, 0, kappa, kappa, kappa] ![kappa, 0, kappa, kappa, kappa]
      (FineRingE.kappaMatrix example4G) := by
  rfl

/-- In Example 4, `constructionIVGen example4G example4u` equals the block matrix `example4G'`. -/
theorem example4G'_eq_constructionIV :
    constructionIVGen example4G example4u = example4G' := by
  rw [constructionIVGen_def, example4G'_def]
  simp only [buildUpMatrix_def, prependTwo_def]
  decide

/-- Verification of Example 4 (Construction IV): `C` is a free `[10, 5]` code with hull rank `5`,
`u` satisfies `u ⬝ᵥ u = 0` and `u ⬝ᵥ G i = (1, 0, 1, 1, 1)_i`, and `D` is a free `[12, 6]` code
with hull rank `5`. -/
theorem example4_constructionIV :
    let C := generatedBy (FineRingE.kappaMatrix example4G)
    let D := generatedBy (constructionIVGen example4G example4u)
    generatedBy example4G' = D ∧
      C.IsFree ∧ C.codeRank = 5 ∧ C.residueCode.IsGeneratorMatrix example4G ∧ hullRank C = 5 ∧
      example4u ⬝ᵥ example4u = 0 ∧ (fun i ↦ example4u ⬝ᵥ example4G i) = ![1, 0, 1, 1, 1] ∧
      D.IsFree ∧ D.codeRank = 6 ∧ hullRank D = 5 := by
  intro C D
  have hli : LinearIndependent (ZMod 2) example4G.row :=
    linearIndependent_row_of_left_id (by decide) example4G (by decide)
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix example4G
  have hCrank : C.codeRank = 5 := by
    dsimp only [C]
    rw [codeRank_generatedBy_kappaMatrix, hli.rank_matrix, Fintype.card_fin]
  have hCres : C.residueCode.IsGeneratorMatrix example4G := by
    dsimp only [C]
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, residueCode_generatedBy_kappaMatrix]
  have hChull : hullRank C = 5 := by
    dsimp only [C]
    rw [hullRank_generatedBy_kappaMatrix hli,
      show example4G * example4Gᵀ = 0 by decide, Matrix.rank_zero]
  have hu : example4u ⬝ᵥ example4u = 0 := by decide
  have hv : (fun i ↦ example4u ⬝ᵥ example4G i) = ![1, 0, 1, 1, 1] := by decide
  obtain ⟨hDfree, hDrank, hDhull⟩ :=
    constructionIV_isFree_rank_hullRank hCfree hCrank hCres hu
  rw [hChull] at hDhull
  exact ⟨congrArg generatedBy example4G'_eq_constructionIV.symm,
    hCfree, hCrank, hCres, hChull, hu, hv, hDfree, hDrank, hDhull⟩

end Example4

end Papers.arxiv_2512_12335
