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

public import Papers.arxiv_2512_12335.Hulls

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 3: Build-Up Constructions (`arXiv:2512.12335v2`)

Formalizes Section 3 (`L469–L585`, `L647–L758`, `L814–L944`, `L984–L1067`) of Anup Kushwaha and
Om Prakash, *Hulls of Free Linear Codes over a Non-Unital Ring* (`arXiv:2512.12335v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2512.12335».hullDim_eq_finrank_sub_rank_mul_transpose`: hull-dimension formula
  `C.hullDim = Module.finrank F C - (G * Gᵀ).rank` (`\label{Thm4}`, `L473–L474`).
* `Papers.«arxiv-2512.12335».prependTwo`, `buildUpMatrix`: border-matrix constructors and API.
* `Papers.«arxiv-2512.12335».constructionIGen`, `constructionIParity`,
  `constructionI_isFree_rank_hullRank`, `constructionI_isParityCheckMatrix`: Construction I
  (`L480–L584`).
* `Papers.«arxiv-2512.12335».constructionIIGen`, `constructionIIParity`,
  `constructionII_isFree_rank_hullRank`, `constructionII_isParityCheckMatrix`: Construction II
  (`L649–L757`).
* `Papers.«arxiv-2512.12335».constructionIIIGen`, `constructionIIIParity`,
  `constructionIII_isFree_rank_hullRank`, `constructionIII_isParityCheckMatrix`,
  `constructionIII_literal_counterexample`: repaired Construction III (`L817–L943`) and
  counterexample to the literal `κ v_1` typography (`L832–L835`, `L868–L871`).
* `Papers.«arxiv-2512.12335».constructionIVGen`, `constructionIVParity`,
  `constructionIV_isFree_rank_hullRank`, `constructionIV_isParityCheckMatrix`: Construction IV
  (`L986–L1066`).

## Source correspondence

* `Hulls_of_free_linear_codes_over_a_non-unital_ring.tex`,
  Section 3 (`L469–L585`, `L647–L758`, `L814–L944`, `L984–L1067`).
-/

public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding InformationTheory.Coding.FineRingECode
open scoped Matrix

/-! ### Hull Dimension Formula -/

private lemma linearIndependent_row_of_isGeneratorMatrix_card {F ι ρ : Type*} [Field F]
    [Fintype ρ] {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hcard : Fintype.card ρ = Module.finrank F C) :
    LinearIndependent F G.row := by
  have hspan : Submodule.span F (Set.range G.row) = C := by
    rw [← Matrix.generatedBy_eq_span_rows, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  rw [linearIndependent_iff_card_eq_finrank_span]
  exact hcard.trans (congrArg (fun S : Submodule F (ι → F) ↦ Module.finrank F S) hspan).symm

/-- If `C` is a linear code over a field `F` with generator matrix `G` whose row count equals
`Module.finrank F C`, then `C.hullDim = Module.finrank F C - (G * Gᵀ).rank`. -/
theorem hullDim_eq_finrank_sub_rank_mul_transpose {F ι ρ : Type*} [Field F]
    [Fintype ι] [Fintype ρ] {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hcard : Fintype.card ρ = Module.finrank F C) :
    C.hullDim = Module.finrank F C - (G * Gᵀ).rank := by
  have hrank := TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix hG
    (linearIndependent_row_of_isGeneratorMatrix_card hG hcard)
  have hle : C.hullDim ≤ Module.finrank F C := C.hullDim_le_finrank; omega

/-! ### Matrix Augmentation Helpers -/

section BuildUpHelpers

variable {α : Type*} {m n : ℕ}

/-- Prepend two coordinates `a, b` to a length-`n` vector `x : Fin n → α`. -/
def prependTwo (a b : α) (x : Fin n → α) : Fin (n + 2) → α := Fin.cons a (Fin.cons b x)

theorem prependTwo_def (a b : α) (x : Fin n → α) :
    prependTwo a b x = Fin.cons a (Fin.cons b x) := by rfl

@[simp] theorem prependTwo_zero (a b : α) (x : Fin n → α) : prependTwo a b x 0 = a := by rfl
@[simp] theorem prependTwo_one (a b : α) (x : Fin n → α) : prependTwo a b x 1 = b := by rfl
@[simp] theorem prependTwo_succ_succ (a b : α) (x : Fin n → α) (j : Fin n) :
    prependTwo a b x j.succ.succ = x j := by rfl

/-- Euclidean dot product splits across `prependTwo`. -/
@[simp] theorem prependTwo_dotProduct [Mul α] [AddCommMonoid α] (a₁ b₁ a₂ b₂ : α)
    (x₁ x₂ : Fin n → α) :
    prependTwo a₁ b₁ x₁ ⬝ᵥ prependTwo a₂ b₂ x₂ = a₁ * a₂ + b₁ * b₂ + x₁ ⬝ᵥ x₂ := by
  rw [prependTwo_def, prependTwo_def]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

/-- `FineRingE.kappaVec` commutes with `prependTwo`. -/
@[simp] theorem kappaVec_prependTwo (a b : ZMod 2) (u : Fin n → ZMod 2) :
    FineRingE.kappaVec (prependTwo a b u) =
      prependTwo (a • FineRingE.kappa) (b • FineRingE.kappa) (FineRingE.kappaVec u) := by
  funext i; exact Fin.cases (by simp) (Fin.cases (by simp) fun _ ↦ by simp) i

/-- `FineRingE.piVec` commutes with `prependTwo`. -/
@[simp] theorem piVec_prependTwo (a b : FineRingE) (x : Fin n → FineRingE) :
    FineRingE.piVec (prependTwo a b x) = prependTwo a.res b.res (FineRingE.piVec x) := by
  funext i; exact Fin.cases (by simp) (Fin.cases (by simp) fun _ ↦ by simp) i

/-- Augment an `m × n` matrix `M` by prepending top row `(a, b ∣ u)` and left columns `c₀, c₁`. -/
def buildUpMatrix (a b : α) (u : Fin n → α) (c₀ c₁ : Fin m → α) (M : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin (m + 1)) (Fin (n + 2)) α :=
  Matrix.of (Fin.cons (prependTwo a b u) fun i ↦ prependTwo (c₀ i) (c₁ i) (M i))

theorem buildUpMatrix_def (a b : α) (u : Fin n → α) (c₀ c₁ : Fin m → α)
    (M : Matrix (Fin m) (Fin n) α) : buildUpMatrix a b u c₀ c₁ M =
      Matrix.of (Fin.cons (prependTwo a b u) fun i ↦ prependTwo (c₀ i) (c₁ i) (M i)) := by rfl

@[simp] theorem buildUpMatrix_row_zero (a b : α) (u : Fin n → α) (c₀ c₁ : Fin m → α)
    (M : Matrix (Fin m) (Fin n) α) : buildUpMatrix a b u c₀ c₁ M 0 = prependTwo a b u := by rfl

@[simp] theorem buildUpMatrix_row_succ (a b : α) (u : Fin n → α) (c₀ c₁ : Fin m → α)
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) :
    buildUpMatrix a b u c₀ c₁ M i.succ = prependTwo (c₀ i) (c₁ i) (M i) := by rfl

/-- `FineRingE.kappaMatrix` commutes with `buildUpMatrix`. -/
@[simp] theorem kappaMatrix_buildUpMatrix (a b : ZMod 2) (u : Fin n → ZMod 2)
    (c₀ c₁ : Fin m → ZMod 2) (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    FineRingE.kappaMatrix (buildUpMatrix a b u c₀ c₁ M) =
      buildUpMatrix (a • FineRingE.kappa) (b • FineRingE.kappa) (FineRingE.kappaVec u)
        (fun i ↦ c₀ i • FineRingE.kappa) (fun i ↦ c₁ i • FineRingE.kappa)
        (FineRingE.kappaMatrix M) := by
  funext r c
  refine Fin.cases ?_ (fun _ ↦ ?_) r <;>
    exact Fin.cases (by simp) (Fin.cases (by simp) fun _ ↦ by simp) c

private def borderMatrix {F : Type*} [Zero F] (d : F) (N : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0) fun i ↦ Fin.cons 0 (N i))

private lemma rank_borderMatrix {F : Type*} [Field F] (d : F) (N : Matrix (Fin m) (Fin m) F) :
    (borderMatrix d N).rank = (Matrix.of fun _ _ : Fin 1 ↦ d).rank + N.rank := by
  let e : Fin (m + 1) ≃ Fin 1 ⊕ Fin m :=
    ⟨Fin.cases (Sum.inl 0) Sum.inr, Sum.elim (fun _ ↦ 0) Fin.succ,
      Fin.cases rfl (fun _ ↦ rfl), fun | Sum.inl i => by fin_cases i; rfl | Sum.inr _ => rfl⟩
  have hsub : borderMatrix d N =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ d) 0 0 N).submatrix e e := by
    ext r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
      simp [borderMatrix, e]
  rw [hsub, Matrix.rank_submatrix, Matrix.rank_fromBlocks_zero]

private lemma linearIndependent_row_buildUpMatrix {F : Type*} [Field F] {a b : F}
    {u : Fin n → F} {c₀ c₁ : Fin m → F} {M : Matrix (Fin m) (Fin n) F}
    (hM : LinearIndependent F M.row) (α₀ α₁ : F)
    (h0 : α₀ * a + α₁ * b ≠ 0) (h1 : ∀ i, α₀ * c₀ i + α₁ * c₁ i = 0) :
    LinearIndependent F (buildUpMatrix a b u c₀ c₁ M).row := by
  rw [Fintype.linearIndependent_iff]; intro d hd
  have hcomb : α₀ * (∑ r, d r • (buildUpMatrix a b u c₀ c₁ M).row r) 0 +
      α₁ * (∑ r, d r • (buildUpMatrix a b u c₀ c₁ M).row r) 1 = 0 := by rw [hd]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Matrix.row_apply,
    buildUpMatrix_row_zero, buildUpMatrix_row_succ, prependTwo_zero, prependTwo_one, mul_add,
    Finset.mul_sum] at hcomb
  have hsum0 : ∑ x : Fin m, (α₀ * (d x.succ * c₀ x) + α₁ * (d x.succ * c₁ x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [mul_left_comm α₀, mul_left_comm α₁, ← mul_add, h1 x, mul_zero]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, hsum0, add_zero, mul_left_comm α₀,
    mul_left_comm α₁, ← mul_add] at hcomb
  have hd0 : d 0 = 0 := (mul_eq_zero.mp hcomb).resolve_right h0
  refine Fin.cases hd0 (Fintype.linearIndependent_iff.mp hM _ ?_)
  ext j; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, hd0]
    using congrFun hd j.succ.succ

private lemma buildUpMatrix_mul_transpose {F : Type*} [CommRing F] (a b : F) (u : Fin n → F)
    (c₀ c₁ : Fin m → F) (M : Matrix (Fin m) (Fin n) F)
    (horth : ∀ j, a * c₀ j + b * c₁ j + u ⬝ᵥ M j = 0) :
    buildUpMatrix a b u c₀ c₁ M * (buildUpMatrix a b u c₀ c₁ M)ᵀ =
      borderMatrix (a * a + b * b + u ⬝ᵥ u)
        (Matrix.vecMulVec c₀ c₀ + Matrix.vecMulVec c₁ c₁ + M * Mᵀ) := by
  ext r s; change buildUpMatrix a b u c₀ c₁ M r ⬝ᵥ buildUpMatrix a b u c₀ c₁ M s = _
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp [borderMatrix]
  · simpa [borderMatrix] using horth j
  · have h := horth i; rw [dotProduct_comm] at h; simpa [borderMatrix, mul_comm] using h
  · simp only [buildUpMatrix_row_succ, prependTwo_dotProduct, borderMatrix, Matrix.of_apply,
      Fin.cons_succ, Matrix.add_apply, Matrix.vecMulVec_apply]; rfl

private lemma rank_add_hullRank_of_isGeneratorMatrix {k : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (hk : C.codeRank = k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : C.residueCode.IsGeneratorMatrix G) : (G * Gᵀ).rank + hullRank C = k := by
  have hfin : Module.finrank (ZMod 2) C.residueCode = k := by rw [← codeRank_def, hk]
  have hrank := TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix hG
    (linearIndependent_row_of_isGeneratorMatrix_card hG (by rw [Fintype.card_fin, hfin]))
  have hle := hfin ▸ C.residueCode.hullDim_le_finrank; rw [thm3_hullRank_eq_hullDim hC]; omega

end BuildUpHelpers

/-! ### Construction Matrix Definitions -/

section ConstructionDefinitions

variable {k m n : ℕ}

/-- Generator matrix for Construction I applied to `G` and `u`. -/
def constructionIGen (G : Matrix (Fin k) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (k + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 0 u (fun i ↦ u ⬝ᵥ G i) (fun i ↦ u ⬝ᵥ G i) G)

/-- Parity-check matrix for Construction I applied to `H` and `u`. -/
def constructionIParity (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (m + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 0 u (fun j ↦ u ⬝ᵥ H j) (fun j ↦ u ⬝ᵥ H j) H)

/-- Generator matrix for Construction II applied to `G` and `u`. -/
def constructionIIGen (G : Matrix (Fin k) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (k + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 1 u 0 0 G)

/-- Parity-check matrix for Construction II applied to `H` and `u`. -/
def constructionIIParity (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (m + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 1 u 0 (fun j ↦ u ⬝ᵥ H j) H)

/-- Repaired generator matrix for Construction III applied to `G` and `u`. -/
def constructionIIIGen (G : Matrix (Fin k) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (k + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 1 u (fun i ↦ u ⬝ᵥ G i) 0 G)

/-- Parity-check matrix for Construction III applied to `H` and `u`. -/
def constructionIIIParity (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (m + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 1 u 0 (fun j ↦ u ⬝ᵥ H j) H)

/-- Generator matrix for Construction IV applied to `G` and `u`. -/
def constructionIVGen (G : Matrix (Fin k) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (k + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 1 0 u (fun i ↦ u ⬝ᵥ G i) (fun i ↦ u ⬝ᵥ G i) G)

/-- Parity-check matrix for Construction IV applied to `H` and `u`. -/
def constructionIVParity (H : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    Matrix (Fin (m + 1)) (Fin (n + 2)) FineRingE :=
  FineRingE.kappaMatrix (buildUpMatrix 0 1 u (fun j ↦ u ⬝ᵥ H j) (fun j ↦ u ⬝ᵥ H j) H)

section CoordinateAPI

open FineRingE (kappa)

variable (G : Matrix (Fin k) (Fin n) (ZMod 2)) (H : Matrix (Fin m) (Fin n) (ZMod 2))
variable (u : Fin n → ZMod 2)

theorem constructionIGen_def : constructionIGen G u =
    FineRingE.kappaMatrix (buildUpMatrix 1 0 u (fun i ↦ u ⬝ᵥ G i) (fun i ↦ u ⬝ᵥ G i) G) := by rfl
theorem constructionIParity_def : constructionIParity H u =
    FineRingE.kappaMatrix (buildUpMatrix 1 0 u (fun j ↦ u ⬝ᵥ H j) (fun j ↦ u ⬝ᵥ H j) H) := by rfl
theorem constructionIIGen_def :
    constructionIIGen G u = FineRingE.kappaMatrix (buildUpMatrix 1 1 u 0 0 G) := by rfl
theorem constructionIIParity_def : constructionIIParity H u =
    FineRingE.kappaMatrix (buildUpMatrix 1 1 u 0 (fun j ↦ u ⬝ᵥ H j) H) := by rfl
theorem constructionIIIGen_def : constructionIIIGen G u =
    FineRingE.kappaMatrix (buildUpMatrix 1 1 u (fun i ↦ u ⬝ᵥ G i) 0 G) := by rfl
theorem constructionIIIParity_def : constructionIIIParity H u =
    FineRingE.kappaMatrix (buildUpMatrix 1 1 u 0 (fun j ↦ u ⬝ᵥ H j) H) := by rfl
theorem constructionIVGen_def : constructionIVGen G u =
    FineRingE.kappaMatrix (buildUpMatrix 1 0 u (fun i ↦ u ⬝ᵥ G i) (fun i ↦ u ⬝ᵥ G i) G) := by rfl
theorem constructionIVParity_def : constructionIVParity H u =
    FineRingE.kappaMatrix (buildUpMatrix 0 1 u (fun j ↦ u ⬝ᵥ H j) (fun j ↦ u ⬝ᵥ H j) H) := by rfl

@[simp] theorem constructionIGen_zero_zero :
    constructionIGen G u 0 0 = kappa := by simp [constructionIGen_def]
@[simp] theorem constructionIGen_zero_one :
    constructionIGen G u 0 1 = 0 := by simp [constructionIGen_def]
@[simp] theorem constructionIGen_zero_succ_succ (j : Fin n) :
    constructionIGen G u 0 j.succ.succ = u j • kappa := by simp [constructionIGen_def]
@[simp] theorem constructionIGen_succ_zero (i : Fin k) :
    constructionIGen G u i.succ 0 = (u ⬝ᵥ G i) • kappa := by simp [constructionIGen_def]
@[simp] theorem constructionIGen_succ_one (i : Fin k) :
    constructionIGen G u i.succ 1 = (u ⬝ᵥ G i) • kappa := by simp [constructionIGen_def]
@[simp] theorem constructionIGen_succ_succ_succ (i : Fin k) (j : Fin n) :
    constructionIGen G u i.succ j.succ.succ = G i j • kappa := by simp [constructionIGen_def]

@[simp] theorem constructionIParity_zero_zero :
    constructionIParity H u 0 0 = kappa := by simp [constructionIParity_def]
@[simp] theorem constructionIParity_zero_one :
    constructionIParity H u 0 1 = 0 := by simp [constructionIParity_def]
@[simp] theorem constructionIParity_zero_succ_succ (j : Fin n) :
    constructionIParity H u 0 j.succ.succ = u j • kappa := by simp [constructionIParity_def]
@[simp] theorem constructionIParity_succ_zero (i : Fin m) :
    constructionIParity H u i.succ 0 = (u ⬝ᵥ H i) • kappa := by simp [constructionIParity_def]
@[simp] theorem constructionIParity_succ_one (i : Fin m) :
    constructionIParity H u i.succ 1 = (u ⬝ᵥ H i) • kappa := by simp [constructionIParity_def]
@[simp] theorem constructionIParity_succ_succ_succ (i : Fin m) (j : Fin n) :
    constructionIParity H u i.succ j.succ.succ = H i j • kappa := by
  simp [constructionIParity_def]

@[simp] theorem constructionIIGen_zero_zero :
    constructionIIGen G u 0 0 = kappa := by simp [constructionIIGen_def]
@[simp] theorem constructionIIGen_zero_one :
    constructionIIGen G u 0 1 = kappa := by simp [constructionIIGen_def]
@[simp] theorem constructionIIGen_zero_succ_succ (j : Fin n) :
    constructionIIGen G u 0 j.succ.succ = u j • kappa := by simp [constructionIIGen_def]
@[simp] theorem constructionIIGen_succ_zero (i : Fin k) :
    constructionIIGen G u i.succ 0 = 0 := by simp [constructionIIGen_def]
@[simp] theorem constructionIIGen_succ_one (i : Fin k) :
    constructionIIGen G u i.succ 1 = 0 := by simp [constructionIIGen_def]
@[simp] theorem constructionIIGen_succ_succ_succ (i : Fin k) (j : Fin n) :
    constructionIIGen G u i.succ j.succ.succ = G i j • kappa := by simp [constructionIIGen_def]

@[simp] theorem constructionIIParity_zero_zero :
    constructionIIParity H u 0 0 = kappa := by simp [constructionIIParity_def]
@[simp] theorem constructionIIParity_zero_one :
    constructionIIParity H u 0 1 = kappa := by simp [constructionIIParity_def]
@[simp] theorem constructionIIParity_zero_succ_succ (j : Fin n) :
    constructionIIParity H u 0 j.succ.succ = u j • kappa := by simp [constructionIIParity_def]
@[simp] theorem constructionIIParity_succ_zero (i : Fin m) :
    constructionIIParity H u i.succ 0 = 0 := by simp [constructionIIParity_def]
@[simp] theorem constructionIIParity_succ_one (i : Fin m) :
    constructionIIParity H u i.succ 1 = (u ⬝ᵥ H i) • kappa := by simp [constructionIIParity_def]
@[simp] theorem constructionIIParity_succ_succ_succ (i : Fin m) (j : Fin n) :
    constructionIIParity H u i.succ j.succ.succ = H i j • kappa := by
  simp [constructionIIParity_def]

@[simp] theorem constructionIIIGen_zero_zero :
    constructionIIIGen G u 0 0 = kappa := by simp [constructionIIIGen_def]
@[simp] theorem constructionIIIGen_zero_one :
    constructionIIIGen G u 0 1 = kappa := by simp [constructionIIIGen_def]
@[simp] theorem constructionIIIGen_zero_succ_succ (j : Fin n) :
    constructionIIIGen G u 0 j.succ.succ = u j • kappa := by simp [constructionIIIGen_def]
@[simp] theorem constructionIIIGen_succ_zero (i : Fin k) :
    constructionIIIGen G u i.succ 0 = (u ⬝ᵥ G i) • kappa := by simp [constructionIIIGen_def]
@[simp] theorem constructionIIIGen_succ_one (i : Fin k) :
    constructionIIIGen G u i.succ 1 = 0 := by simp [constructionIIIGen_def]
@[simp] theorem constructionIIIGen_succ_succ_succ (i : Fin k) (j : Fin n) :
    constructionIIIGen G u i.succ j.succ.succ = G i j • kappa := by simp [constructionIIIGen_def]

@[simp] theorem constructionIIIParity_zero_zero :
    constructionIIIParity H u 0 0 = kappa := by simp [constructionIIIParity_def]
@[simp] theorem constructionIIIParity_zero_one :
    constructionIIIParity H u 0 1 = kappa := by simp [constructionIIIParity_def]
@[simp] theorem constructionIIIParity_zero_succ_succ (j : Fin n) :
    constructionIIIParity H u 0 j.succ.succ = u j • kappa := by simp [constructionIIIParity_def]
@[simp] theorem constructionIIIParity_succ_zero (i : Fin m) :
    constructionIIIParity H u i.succ 0 = 0 := by simp [constructionIIIParity_def]
@[simp] theorem constructionIIIParity_succ_one (i : Fin m) :
    constructionIIIParity H u i.succ 1 = (u ⬝ᵥ H i) • kappa := by
  simp [constructionIIIParity_def]
@[simp] theorem constructionIIIParity_succ_succ_succ (i : Fin m) (j : Fin n) :
    constructionIIIParity H u i.succ j.succ.succ = H i j • kappa := by
  simp [constructionIIIParity_def]

@[simp] theorem constructionIVGen_zero_zero :
    constructionIVGen G u 0 0 = kappa := by simp [constructionIVGen_def]
@[simp] theorem constructionIVGen_zero_one :
    constructionIVGen G u 0 1 = 0 := by simp [constructionIVGen_def]
@[simp] theorem constructionIVGen_zero_succ_succ (j : Fin n) :
    constructionIVGen G u 0 j.succ.succ = u j • kappa := by simp [constructionIVGen_def]
@[simp] theorem constructionIVGen_succ_zero (i : Fin k) :
    constructionIVGen G u i.succ 0 = (u ⬝ᵥ G i) • kappa := by simp [constructionIVGen_def]
@[simp] theorem constructionIVGen_succ_one (i : Fin k) :
    constructionIVGen G u i.succ 1 = (u ⬝ᵥ G i) • kappa := by simp [constructionIVGen_def]
@[simp] theorem constructionIVGen_succ_succ_succ (i : Fin k) (j : Fin n) :
    constructionIVGen G u i.succ j.succ.succ = G i j • kappa := by simp [constructionIVGen_def]

@[simp] theorem constructionIVParity_zero_zero :
    constructionIVParity H u 0 0 = 0 := by simp [constructionIVParity_def]
@[simp] theorem constructionIVParity_zero_one :
    constructionIVParity H u 0 1 = kappa := by simp [constructionIVParity_def]
@[simp] theorem constructionIVParity_zero_succ_succ (j : Fin n) :
    constructionIVParity H u 0 j.succ.succ = u j • kappa := by simp [constructionIVParity_def]
@[simp] theorem constructionIVParity_succ_zero (i : Fin m) :
    constructionIVParity H u i.succ 0 = (u ⬝ᵥ H i) • kappa := by simp [constructionIVParity_def]
@[simp] theorem constructionIVParity_succ_one (i : Fin m) :
    constructionIVParity H u i.succ 1 = (u ⬝ᵥ H i) • kappa := by simp [constructionIVParity_def]
@[simp] theorem constructionIVParity_succ_succ_succ (i : Fin m) (j : Fin n) :
    constructionIVParity H u i.succ j.succ.succ = H i j • kappa := by
  simp [constructionIVParity_def]

end CoordinateAPI

end ConstructionDefinitions

/-! ### Constructions I–IV and Literal Construction III Counterexample -/

section Constructions

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by revert a b; decide
private lemma zmod2_mat_add_self {ρ ι : Type*} (A : Matrix ρ ι (ZMod 2)) : A + A = 0 := by
  ext i j; exact zmod2_add_self (A i j)
private lemma fun_zero_eq {ι α : Type*} [Zero α] : (fun _ : ι ↦ (0 : α)) = 0 := rfl

private lemma exists_vecMul_eq_of_isParityCheckMatrix {k m n : ℕ}
    {C : FineRingECode (Fin n)} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hG : C.residueCode.IsGeneratorMatrix G)
    (hH : C.residueCode.IsParityCheckMatrix H) {y : Fin n → ZMod 2}
    (hy : ∀ i : Fin k, G i ⬝ᵥ y = 0) : ∃ c : Fin m → ZMod 2, c ᵥ* H = y := by
  have hy_dual : y ∈ G.generatedBy.euclideanDual := by
    rw [Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
    rintro _ ⟨i, rfl⟩; simpa [dotProduct_comm, Matrix.row_apply'] using hy i
  rw [(TauCeti.LinearCode.isGeneratorMatrix_def C.residueCode G).mp hG,
    ← (TauCeti.LinearCode.isParityCheckMatrix_def C.residueCode H).mp hH,
    Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
    at hy_dual
  exact Matrix.mem_generatedBy_iff.mp hy_dual

private lemma free_buildUp_hullRank_eq {n k : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (hk : C.codeRank = k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : C.residueCode.IsGeneratorMatrix G) (a b : ZMod 2) (u : Fin n → ZMod 2)
    (c₀ c₁ : Fin k → ZMod 2) (α₀ α₁ : ZMod 2) (h0 : α₀ * a + α₁ * b ≠ 0)
    (h1 : ∀ i, α₀ * c₀ i + α₁ * c₁ i = 0)
    (horth : ∀ j, a * c₀ j + b * c₁ j + u ⬝ᵥ G j = 0) (d : ZMod 2)
    (hd : a * a + b * b + u ⬝ᵥ u = d) :
    let G₁ := buildUpMatrix a b u c₀ c₁ G
    let D := generatedBy (FineRingE.kappaMatrix G₁)
    D.IsFree ∧ D.codeRank = k + 1 ∧
      hullRank D + (Matrix.of fun _ _ : Fin 1 ↦ d).rank +
        (Matrix.vecMulVec c₀ c₀ + Matrix.vecMulVec c₁ c₁ + G * Gᵀ).rank =
        hullRank C + (G * Gᵀ).rank + 1 := by
  intro G₁ D
  have hli : LinearIndependent (ZMod 2) G₁.row := linearIndependent_row_buildUpMatrix
    (linearIndependent_row_of_isGeneratorMatrix_card hG
      (by rw [Fintype.card_fin, ← codeRank_def, hk])) α₀ α₁ h0 h1
  have hfree := isFree_generatedBy_kappaMatrix G₁
  have hDrk : D.codeRank = k + 1 := by
    dsimp only [D]; rw [codeRank_generatedBy_kappaMatrix, hli.rank_matrix, Fintype.card_fin]
  have hDsum : (G₁ * G₁ᵀ).rank + hullRank D = k + 1 := by
    dsimp only [D]; rw [thm3_hullRank_eq_hullDim hfree, residueCode_generatedBy_kappaMatrix,
      Matrix.rank_mul_transpose_add_hullDim_generatedBy hli, Fintype.card_fin]
  have hCsum := rank_add_hullRank_of_isGeneratorMatrix hC hk hG
  have hrk := congrArg Matrix.rank (buildUpMatrix_mul_transpose a b u c₀ c₁ G horth)
  rw [hd, rank_borderMatrix] at hrk; dsimp only [G₁, D] at hfree hDrk hDsum ⊢
  exact ⟨hfree, hDrk, by omega⟩

private lemma isParityCheckMatrix_buildUp {k m n : ℕ} {C : FineRingECode (Fin n)}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hG : C.residueCode.IsGeneratorMatrix G)
    (hH : C.residueCode.IsParityCheckMatrix H) (b a' b' l₀ l₁ k₀ k₁ d : ZMod 2)
    (hu : u ⬝ᵥ u = d) (h00 : a' + b' * b + d = 0) (h01 : a' * l₀ + b' * l₁ + 1 = 0)
    (h10 : k₀ + k₁ * b + 1 = 0) (h11 : k₀ * l₀ + k₁ * l₁ = 0)
    (hp : ∀ p q : ZMod 2, (l₀ * p + l₁ * q) * a' + k₀ * (p + b * q + (l₀ * p + l₁ * q) * d) = p)
    (hq : ∀ p q : ZMod 2, (l₀ * p + l₁ * q) * b' + k₁ * (p + b * q + (l₀ * p + l₁ * q) * d) = q) :
    let G₁ := buildUpMatrix 1 b u (fun i ↦ l₀ * (u ⬝ᵥ G i)) (fun i ↦ l₁ * (u ⬝ᵥ G i)) G
    let H₁ := buildUpMatrix a' b' u (fun j ↦ k₀ * (u ⬝ᵥ H j)) (fun j ↦ k₁ * (u ⬝ᵥ H j)) H
    (generatedBy (FineRingE.kappaMatrix G₁)).IsParityCheckMatrix (FineRingE.kappaMatrix H₁) := by
  intro G₁ H₁
  have hperp : ∀ j r, H₁ j ⬝ᵥ G₁ r = 0 := by
    have hGH : ∀ j i, H j ⬝ᵥ G i = 0 := fun j i ↦ by
      have hle : G.generatedBy ≤ H.checkedBy := by
        rw [(TauCeti.LinearCode.isGeneratorMatrix_def C.residueCode G).mp hG,
          (TauCeti.LinearCode.isParityCheckMatrix_def C.residueCode H).mp hH]
      simpa [Matrix.mul_apply, dotProduct] using
        congrFun (congrFun (Matrix.generatedBy_le_checkedBy_iff.mp hle) j) i
    intro j r; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun s ↦ ?_) j
    · simp only [H₁, G₁, buildUpMatrix_row_zero, prependTwo_dotProduct, mul_one, hu]; exact h00
    · simp only [H₁, G₁, buildUpMatrix_row_zero, buildUpMatrix_row_succ, prependTwo_dotProduct,
        mul_one, dotProduct_comm (H s) u]
      rw [← zero_mul (u ⬝ᵥ H s), ← h10]; ring
    · simp only [H₁, G₁, buildUpMatrix_row_zero, buildUpMatrix_row_succ, prependTwo_dotProduct]
      rw [← zero_mul (u ⬝ᵥ G i), ← h01]; ring
    · simp only [H₁, G₁, buildUpMatrix_row_succ, prependTwo_dotProduct, hGH s i, add_zero]
      rw [← zero_mul ((u ⬝ᵥ H s) * (u ⬝ᵥ G i)), ← h11]; ring
  rw [(isFree_generatedBy_kappaMatrix G₁).isParityCheckMatrix_kappaMatrix_iff H₁,
    residueCode_generatedBy_kappaMatrix, TauCeti.LinearCode.isParityCheckMatrix_def,
    Matrix.checkedBy_eq_euclideanDual_generatedBy]
  conv_rhs => rw [← Submodule.euclideanDual_euclideanDual G₁.generatedBy]
  congr 1; apply le_antisymm
  · rw [Matrix.generatedBy_le_iff]; intro j; rw [Submodule.mem_euclideanDual']; intro y hy
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    change H₁ j ⬝ᵥ a ᵥ* G₁ = 0; rw [dotProduct_comm, Matrix.vecMul_eq_sum, sum_dotProduct]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (G₁ r) (H₁ j), hperp j r, mul_zero]
  · intro z hz
    have hz_eq : z = prependTwo (z 0) (z 1) (fun t : Fin n ↦ z t.succ.succ) := by
      ext t; exact Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) t
    rw [hz_eq] at hz ⊢; set p := z 0; set q := z 1; set x := fun t : Fin n ↦ z t.succ.succ
    rw [Submodule.mem_euclideanDual'] at hz
    have h0 := hz _ (Matrix.row_mem_generatedBy G₁ 0)
    have hux : u ⬝ᵥ x = p + b * q := zmod2_add_eq_zero_iff.mp (by
      simpa [G₁, Matrix.row_apply', prependTwo_dotProduct, dotProduct_comm, mul_comm,
        add_comm, add_assoc] using h0)
    set α := l₀ * p + l₁ * q
    have hy : ∀ i : Fin k, G i ⬝ᵥ (x + α • u) = 0 := fun i ↦ by
      have hi := hz _ (Matrix.row_mem_generatedBy G₁ i.succ)
      simp only [G₁, Matrix.row_apply', buildUpMatrix_row_succ, prependTwo_dotProduct] at hi
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (G i) u,
        dotProduct_comm (G i) x, ← hi]; dsimp only [α]; ring
    obtain ⟨c, hc⟩ := exists_vecMul_eq_of_isParityCheckMatrix hG hH hy
    refine Matrix.mem_generatedBy_iff.mpr ⟨Fin.cons α c, ?_⟩
    have hc_dot : u ⬝ᵥ (c ᵥ* H) = p + b * q + α * d := by
      rw [hc, dotProduct_add, dotProduct_smul, smul_eq_mul, hux, hu, mul_comm α d]
    have hcd (s : ZMod 2) : c ⬝ᵥ (fun j ↦ s * (u ⬝ᵥ H j)) = s * (p + b * q + α * d) := by
      change c ⬝ᵥ (s • fun j ↦ u ⬝ᵥ H j) = _
      rw [dotProduct_smul, smul_eq_mul, ← hc_dot, Matrix.vecMul_eq_sum, dotProduct_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    ext t; refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) t <;>
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, H₁,
        buildUpMatrix_row_zero, buildUpMatrix_row_succ, prependTwo_zero, prependTwo_one,
        prependTwo_succ_succ]
    · change α * a' + c ⬝ᵥ (fun j ↦ k₀ * (u ⬝ᵥ H j)) = p; rw [hcd k₀]; exact hp p q
    · change α * b' + c ⬝ᵥ (fun j ↦ k₁ * (u ⬝ᵥ H j)) = q; rw [hcd k₁]; exact hq p q
    · have hrow : ∑ i : Fin m, c i * H i j = (c ᵥ* H) j := by simp [Matrix.vecMul_eq_sum]
      rw [hrow, hc]; simp [add_left_comm, zmod2_add_self]

/-- Given a free code `C` of rank `k`, a residue generator matrix `G`, and `u` with
`u ⬝ᵥ u = 1`, `generatedBy (constructionIGen G u)` is free of rank `k + 1` and hull rank
`hullRank C + 1`. -/
theorem constructionI_isFree_rank_hullRank {n k : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (hk : C.codeRank = k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : C.residueCode.IsGeneratorMatrix G) {u : Fin n → ZMod 2} (hu : u ⬝ᵥ u = 1) :
    let D := generatedBy (constructionIGen G u)
    D.IsFree ∧ D.codeRank = k + 1 ∧ hullRank D = hullRank C + 1 := by
  have h := free_buildUp_hullRank_eq hC hk hG 1 0 u (fun i ↦ u ⬝ᵥ G i) (fun i ↦ u ⬝ᵥ G i)
    1 1 (by decide) (fun i ↦ by simpa using zmod2_add_self (u ⬝ᵥ G i))
    (fun j ↦ by simp [zmod2_add_self]) 0 (by rw [hu]; decide)
  rw [show (Matrix.of fun _ _ : Fin 1 ↦ (0 : ZMod 2)) = 0 from rfl, Matrix.rank_zero,
    zmod2_mat_add_self, zero_add] at h; rw [constructionIGen_def]; exact ⟨h.1, h.2.1, by omega⟩

/-- Given residue generator matrix `G` and parity-check matrix `H` of `C`, and `u` with
`u ⬝ᵥ u = 1`, `constructionIParity H u` is a parity-check matrix of
`generatedBy (constructionIGen G u)`. -/
theorem constructionI_isParityCheckMatrix {n k m : ℕ} {C : FineRingECode (Fin n)}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hG : C.residueCode.IsGeneratorMatrix G)
    (hH : C.residueCode.IsParityCheckMatrix H) (hu : u ⬝ᵥ u = 1) :
    (generatedBy (constructionIGen G u)).IsParityCheckMatrix (constructionIParity H u) := by
  rw [constructionIGen_def, constructionIParity_def]
  simpa only [one_mul] using isParityCheckMatrix_buildUp hG hH 0 1 0 1 1 1 1 1 hu
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Given a free code `C` of rank `k`, a residue generator matrix `G`, and `u` with
`u ⬝ᵥ u = 0` and `∀ i, u ⬝ᵥ G i = 0`, `generatedBy (constructionIIGen G u)` is free of rank
`k + 1` and hull rank `hullRank C + 1`. -/
theorem constructionII_isFree_rank_hullRank {n k : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (hk : C.codeRank = k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : C.residueCode.IsGeneratorMatrix G) {u : Fin n → ZMod 2} (hu : u ⬝ᵥ u = 0)
    (hur : ∀ i, u ⬝ᵥ G i = 0) :
    let D := generatedBy (constructionIIGen G u)
    D.IsFree ∧ D.codeRank = k + 1 ∧ hullRank D = hullRank C + 1 := by
  have h := free_buildUp_hullRank_eq hC hk hG 1 1 u 0 0 0 1 (by decide) (fun _ ↦ by simp)
    (fun j ↦ by simp [hur j]) 0 (by rw [hu]; decide)
  rw [show (Matrix.of fun _ _ : Fin 1 ↦ (0 : ZMod 2)) = 0 from rfl, Matrix.rank_zero,
    show Matrix.vecMulVec (0 : Fin k → ZMod 2) 0 + Matrix.vecMulVec 0 0 + G * Gᵀ =
      G * Gᵀ by ext; simp] at h; rw [constructionIIGen_def]; exact ⟨h.1, h.2.1, by omega⟩

/-- Given residue generator matrix `G` and parity-check matrix `H` of `C`, and `u` with
`u ⬝ᵥ u = 0` and `∀ i, u ⬝ᵥ G i = 0`, `constructionIIParity H u` is a parity-check matrix of
`generatedBy (constructionIIGen G u)`. -/
theorem constructionII_isParityCheckMatrix {n k m : ℕ} {C : FineRingECode (Fin n)}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hG : C.residueCode.IsGeneratorMatrix G)
    (hH : C.residueCode.IsParityCheckMatrix H) (hu : u ⬝ᵥ u = 0) (hur : ∀ i, u ⬝ᵥ G i = 0) :
    (generatedBy (constructionIIGen G u)).IsParityCheckMatrix (constructionIIParity H u) := by
  rw [constructionIIGen_def, constructionIIParity_def,
    show buildUpMatrix 1 1 u 0 0 G = buildUpMatrix 1 1 u (fun i ↦ u ⬝ᵥ G i) 0 G from
      congrArg (fun c ↦ buildUpMatrix 1 1 u c 0 G) (funext hur).symm]
  simpa only [one_mul, zero_mul, fun_zero_eq] using isParityCheckMatrix_buildUp hG hH
    1 1 1 1 0 0 1 0 hu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Given a free code `C` of rank `k`, a residue generator matrix `G`, and `u` with
`u ⬝ᵥ u = 0` and `∃ i, u ⬝ᵥ G i ≠ 0`, `generatedBy (constructionIIIGen G u)` is free of rank
`k + 1` and hull rank in `{hullRank C, hullRank C + 1, hullRank C + 2}`. -/
theorem constructionIII_isFree_rank_hullRank {n k : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (hk : C.codeRank = k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : C.residueCode.IsGeneratorMatrix G) {u : Fin n → ZMod 2} (hu : u ⬝ᵥ u = 0)
    (hv : ∃ i, u ⬝ᵥ G i ≠ 0) :
    let D := generatedBy (constructionIIIGen G u)
    D.IsFree ∧ D.codeRank = k + 1 ∧
      (hullRank D = hullRank C ∨ hullRank D = hullRank C + 1 ∨ hullRank D = hullRank C + 2) := by
  let v : Fin k → ZMod 2 := fun i ↦ u ⬝ᵥ G i
  have h := free_buildUp_hullRank_eq hC hk hG 1 1 u v 0 0 1 (by decide) (fun _ ↦ by simp)
    (fun j ↦ by simp [v, zmod2_add_self]) 0 (by rw [hu]; decide)
  rw [show (Matrix.of fun _ _ : Fin 1 ↦ (0 : ZMod 2)) = 0 from rfl, Matrix.rank_zero,
    show Matrix.vecMulVec v v + Matrix.vecMulVec (0 : Fin k → ZMod 2) 0 + G * Gᵀ =
      G * Gᵀ + Matrix.vecMulVec v v by ext; simp [add_comm]] at h
  have hrank_vv : (Matrix.vecMulVec v v).rank = 1 := by
    obtain ⟨i₀, hi₀⟩ := hv
    let e : Fin 1 ↪ Fin k := ⟨fun _ ↦ i₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hge : 1 ≤ (Matrix.vecMulVec v v).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨e, e, by
        simp only [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.vecMulVec_apply, e]
        exact mul_ne_zero hi₀ hi₀⟩
    exact le_antisymm (Matrix.rank_vecMulVec_le v v) hge
  have hub := (Matrix.rank_add_le (G * Gᵀ) (Matrix.vecMulVec v v)).trans_eq (by rw [hrank_vv])
  have hback : G * Gᵀ = (G * Gᵀ + Matrix.vecMulVec v v) + Matrix.vecMulVec v v := by
    rw [add_assoc, zmod2_mat_add_self, add_zero]
  have hlb : (G * Gᵀ).rank ≤ (G * Gᵀ + Matrix.vecMulVec v v).rank + 1 :=
    (congrArg Matrix.rank hback).trans_le ((Matrix.rank_add_le _ _).trans_eq (by rw [hrank_vv]))
  dsimp only [v] at h hub hlb; rw [constructionIIIGen_def]; exact ⟨h.1, h.2.1, by omega⟩

/-- Given residue generator matrix `G` and parity-check matrix `H` of `C`, and `u` with
`u ⬝ᵥ u = 0`, `constructionIIIParity H u` is a parity-check matrix of
`generatedBy (constructionIIIGen G u)`. -/
theorem constructionIII_isParityCheckMatrix {n k m : ℕ} {C : FineRingECode (Fin n)}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hG : C.residueCode.IsGeneratorMatrix G)
    (hH : C.residueCode.IsParityCheckMatrix H) (hu : u ⬝ᵥ u = 0) :
    (generatedBy (constructionIIIGen G u)).IsParityCheckMatrix (constructionIIIParity H u) := by
  rw [constructionIIIGen_def, constructionIIIParity_def]
  simpa only [one_mul, zero_mul, fun_zero_eq] using isParityCheckMatrix_buildUp hG hH
    1 1 1 1 0 0 1 0 hu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Counterexample on length `5` and rank `2` showing that repeating `κ (u ⬝ᵥ G 0)` in all
lower rows yields `hullRank D = 1 ∉ {hullRank C, hullRank C + 1, hullRank C + 2}` and fails
`D.IsParityCheckMatrix (constructionIIIParity H u)`. -/
theorem constructionIII_literal_counterexample :
    let G : Matrix (Fin 2) (Fin 5) (ZMod 2) :=
      Matrix.of !![1, 0, 1, 0, 0; 0, 1, 0, 1, 0]
    let H : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
      Matrix.of !![1, 0, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 0, 0, 1]
    let u : Fin 5 → ZMod 2 := ![0, 1, 0, 0, 1]
    let C : FineRingECode (Fin 5) := generatedBy (FineRingE.kappaMatrix G)
    let G'_lit := FineRingE.kappaMatrix (buildUpMatrix 1 1 u (fun _ ↦ u ⬝ᵥ G 0) 0 G)
    let D := generatedBy G'_lit
    C.IsFree ∧ C.codeRank = 2 ∧ C.residueCode.IsGeneratorMatrix G ∧
      C.residueCode.IsParityCheckMatrix H ∧ u ⬝ᵥ u = 0 ∧ (∃ i, u ⬝ᵥ G i ≠ 0) ∧
      hullRank C = 2 ∧ hullRank D = 1 ∧
      hullRank D ≠ hullRank C ∧ hullRank D ≠ hullRank C + 1 ∧ hullRank D ≠ hullRank C + 2 ∧
      ¬ D.IsParityCheckMatrix (constructionIIIParity H u) := by
  intro G H u C G'_lit D
  let G₁ : Matrix (Fin 3) (Fin 7) (ZMod 2) := buildUpMatrix 1 1 u (fun _ ↦ u ⬝ᵥ G 0) 0 G
  have hliG : LinearIndependent (ZMod 2) G.row :=
    Fintype.linearIndependent_iff.mpr (by
      simpa [G] using (by decide : ∀ d : Fin 2 → ZMod 2,
        ∑ i, d i • (Matrix.of !![(1 : ZMod 2), 0, 1, 0, 0; 0, 1, 0, 1, 0]).row i = 0 →
          ∀ i, d i = 0))
  have hHli : LinearIndependent (ZMod 2) H.row :=
    Fintype.linearIndependent_iff.mpr (by
      simpa [H] using (by decide : ∀ d : Fin 3 → ZMod 2,
        ∑ i, d i •
          (Matrix.of !![(1 : ZMod 2), 0, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 0, 0, 1]).row i = 0 →
          ∀ i, d i = 0))
  have hCfree : C.IsFree := isFree_generatedBy_kappaMatrix G
  have hCrank : C.codeRank = 2 := by
    rw [codeRank_generatedBy_kappaMatrix, hliG.rank_matrix, Fintype.card_fin]
  have hCresG : C.residueCode.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, residueCode_generatedBy_kappaMatrix]
  have hCresH : C.residueCode.IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def, residueCode_generatedBy_kappaMatrix]
    refine (Submodule.eq_of_le_of_finrank_eq (Matrix.generatedBy_le_checkedBy_iff.mpr
      (by decide)) ?_).symm
    rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy, hliG.rank_matrix, hHli.rank_matrix]
    decide
  have hChull : hullRank C = 2 := by
    have hsum := rank_add_hullRank_of_isGeneratorMatrix hCfree hCrank hCresG
    rwa [show G * Gᵀ = 0 by decide, Matrix.rank_zero, zero_add] at hsum
  have hliG₁ : LinearIndependent (ZMod 2) G₁.row :=
    linearIndependent_row_buildUpMatrix hliG 0 1 (by decide) fun _ ↦ by simp
  have hDfree : D.IsFree := isFree_generatedBy_kappaMatrix G₁
  have hrk : (G₁ * G₁ᵀ).rank = 2 := by
    have hle : (G₁ * G₁ᵀ).rank ≤ 2 := (Matrix.rank_le_card_of_support_subset _ {0, 2}
      fun r hr ↦ by
        fin_cases r <;> first | (simp; done) |
          exact absurd (by ext c; fin_cases c <;> decide : (G₁ * G₁ᵀ).row 1 = 0) hr).trans
      (by decide)
    let e : Fin 2 ↪ Fin 3 := ⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hge : 2 ≤ (G₁ * G₁ᵀ).rank := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨e, e, by rw [Matrix.det_fin_two]; decide⟩
    omega
  have hDhull : hullRank D = 1 := by
    have hDsum : (G₁ * G₁ᵀ).rank + hullRank D = 3 := by
      rw [thm3_hullRank_eq_hullDim hDfree, residueCode_generatedBy_kappaMatrix,
        Matrix.rank_mul_transpose_add_hullDim_generatedBy hliG₁, Fintype.card_fin]
    omega
  have hnotpcm : ¬ D.IsParityCheckMatrix (constructionIIIParity H u) := by
    intro hpcm
    rw [constructionIIIParity_def, hDfree.isParityCheckMatrix_kappaMatrix_iff,
      residueCode_generatedBy_kappaMatrix, TauCeti.LinearCode.isParityCheckMatrix_def,
      Matrix.checkedBy_eq_euclideanDual_generatedBy] at hpcm
    have hdot := (Submodule.mem_euclideanDual'.mp ((ge_of_eq hpcm)
      (Matrix.row_mem_generatedBy G₁ 2))) _ (Matrix.row_mem_generatedBy _ 0)
    have hne : (G₁ 2) ⬝ᵥ (buildUpMatrix 1 1 u 0 (fun j ↦ u ⬝ᵥ H j) H) 0 ≠ 0 := by decide
    exact hne hdot
  exact ⟨hCfree, hCrank, hCresG, hCresH, by decide, ⟨1, by decide⟩, hChull, hDhull, by omega,
    by omega, by omega, hnotpcm⟩

/-- Given a free code `C` of rank `k`, a residue generator matrix `G`, and `u` with
`u ⬝ᵥ u = 0`, `generatedBy (constructionIVGen G u)` is free of rank `k + 1` and hull rank
`hullRank C`. -/
theorem constructionIV_isFree_rank_hullRank {n k : ℕ} {C : FineRingECode (Fin n)}
    (hC : C.IsFree) (hk : C.codeRank = k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : C.residueCode.IsGeneratorMatrix G) {u : Fin n → ZMod 2} (hu : u ⬝ᵥ u = 0) :
    let D := generatedBy (constructionIVGen G u)
    D.IsFree ∧ D.codeRank = k + 1 ∧ hullRank D = hullRank C := by
  have h := free_buildUp_hullRank_eq hC hk hG 1 0 u (fun i ↦ u ⬝ᵥ G i) (fun i ↦ u ⬝ᵥ G i)
    1 1 (by decide) (fun i ↦ by simpa using zmod2_add_self (u ⬝ᵥ G i))
    (fun j ↦ by simp [zmod2_add_self]) 1 (by rw [hu]; decide)
  rw [show (Matrix.of fun _ _ : Fin 1 ↦ (1 : ZMod 2)) = 1 by decide,
    Matrix.rank_one, Fintype.card_fin, zmod2_mat_add_self, zero_add] at h
  rw [constructionIVGen_def]; exact ⟨h.1, h.2.1, by omega⟩

/-- Given residue generator matrix `G` and parity-check matrix `H` of `C`, and `u` with
`u ⬝ᵥ u = 0`, `constructionIVParity H u` is a parity-check matrix of
`generatedBy (constructionIVGen G u)`. -/
theorem constructionIV_isParityCheckMatrix {n k m : ℕ} {C : FineRingECode (Fin n)}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hG : C.residueCode.IsGeneratorMatrix G)
    (hH : C.residueCode.IsParityCheckMatrix H) (hu : u ⬝ᵥ u = 0) :
    (generatedBy (constructionIVGen G u)).IsParityCheckMatrix (constructionIVParity H u) := by
  rw [constructionIVGen_def, constructionIVParity_def]
  simpa only [one_mul] using isParityCheckMatrix_buildUp hG hH 0 0 1 1 1 1 1 0 hu
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Constructions

end Papers.arxiv_2512_12335
