module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04710.EFIE
public import Papers.arxiv_2506_04710.ArrayGeometry
public import Papers.arxiv_2506_04710.BlockToeplitzStructure
public import Papers.arxiv_2506_04710.AsymBowtieGeometry
public import Papers.arxiv_2506_04710.AsymBowtieEFIEBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Toeplitz Margin Submatrix Errata (`eq:submatrixB12` and `eq:submatrixB34`)

This module formalizes under standard Lean axioms explicit counterexamples on genuine 3D RWG
array carriers and repaired mathematical statements for two indexing discrepancies in Section II.C
of Åkerstedt, Hultin, and Jonsson (`arXiv:2506.04710v1`, `main.tex`):

1. **Generator column range of $B_j^{[0]}(i)$ (`eq:submatrixB12`, Eq. (14), line 914)**:
   The printed formula $B_j^{[0]}(i) = [Z_{p, q} \ \cdots \ Z_{p, q + N_x}]$ spans $N_x + 1$
   submatrices instead of $N_x$. For $N_x = N_y = 2$, $i = 1$, $j = -1$,
   `literalB12UpperCol 2 (-1) = 5 > 4` exits $\{1, \dots, N_x N_y\}$ into `comp2` and yields a
   `2 × 2` block $Z_{5, 5}$ on `nonUniformEdgeArray` whose column dimension mismatches the true
   `2 × 1` last block $Z_{5, 4}$ (`errata_submatrixB12_counterexample`).
   `repaired_submatrixB12_statement` proves that $B_j^{[0]}(i)$ spans
   $[Z_{p, q} \ \cdots \ Z_{p, q + N_x - 1}]$.
2. **Main diagonal subscript of $B_j^{[1]}(i)$ (`eq:submatrixB34`, Eq. (15), lines 937 & 939)**:
   The printed matrix displays the main diagonal of $B_j^{[1]}(i)$ ($i \in \{3, 4\}$) as
   $B_1^{[0]}(i, j)$ rather than $B_0^{[0]}(i, j)$. On `asymArrayMesh` for $N_x = N_y = 2$,
   `j = 0`, `k = 1 / 10000`, `η = 1`, literal subscript `1` evaluates to $Z_{10, 1}$ whereas the
   true `(0, 0)` diagonal submatrix is $B_0^{[0]}(3, 0) = Z_{9, 1}$, and EFIE surface integration
   establishes $Z_{10, 1} \neq Z_{9, 1}$ (`errata_submatrixB34_counterexample`).
   `repaired_submatrixB34_statement` proves every `(u, u)` diagonal submatrix equals
   `submatrixB34Zero k η Nx Ny i j 0` ($B_0^{[0]}(i, j)$).

## Main declarations

* `Papers.«arxiv-2506.04710».literalB12UpperCol`,
  `Papers.«arxiv-2506.04710».literalB12BlockCount`,
  `Papers.«arxiv-2506.04710».nonUniformEdgeArray`,
  `Papers.«arxiv-2506.04710».errata_submatrixB12_counterexample`,
  `Papers.«arxiv-2506.04710».repaired_submatrixB12_statement`.
* `Papers.«arxiv-2506.04710».errata_submatrixB34_counterexample`,
  `Papers.«arxiv-2506.04710».repaired_submatrixB34_statement`.

## Source correspondence

* `main.tex` (`arXiv:2506.04710v1`, Section II.C):
  * Line 914 (`eq:submatrixB12`, Eq. (14)): Discrepancy 1 (upper column index
    $q + N_x$ repaired to $q + N_x - 1$).
  * Lines 937 & 939 (`eq:submatrixB34`, Eq. (15)): Discrepancy 2 (main diagonal
    $B_1^{[0]}(i, j)$ repaired to $B_0^{[0]}(i, j)$).
-/

open scoped Matrix

public section

namespace Papers.arxiv_2506_04710

/-! ### Discrepancy 1: Column Range of Generator $B_j^{[0]}(i)$ (`eq:submatrixB12`, Eq. (14)) -/

/-- Literal upper column index `q + N_x` printed in Section II.C (`eq:submatrixB12`, Eq. (14)) for
$B_j^{[0]}(i) = [Z_{p, q} \ \cdots \ Z_{p, q + N_x}]$. -/
@[expose] def literalB12UpperCol (Nx : ℕ) (j : ℤ) : ℕ :=
  ((Int.natAbs j - j).toNat / 2) * Nx + 1 + Nx

/-- Unfolding lemma for `literalB12UpperCol`. -/
theorem literalB12UpperCol_def (Nx : ℕ) (j : ℤ) :
    literalB12UpperCol Nx j = ((Int.natAbs j - j).toNat / 2) * Nx + 1 + Nx :=
  rfl

/-- Literal number of column submatrices `N_x + 1` in `[Z_{p, q} ... Z_{p, q + N_x}]`. -/
@[expose] def literalB12BlockCount (Nx : ℕ) : ℕ :=
  Nx + 1

/-- Unfolding lemma for `literalB12BlockCount`. -/
theorem literalB12BlockCount_def (Nx : ℕ) :
    literalB12BlockCount Nx = Nx + 1 :=
  rfl

/-- Non-uniform nine-component array mesh having `2` RWG edges on left margin `comp2` and `1`
RWG edge on all remaining components. -/
@[expose] noncomputable def nonUniformEdgeArray : NineComponentArrayMesh where
  dx := bowtieLatticeSpacing
  dy := bowtieLatticeSpacing
  dx_pos := bowtieLatticeSpacing_pos
  dy_pos := bowtieLatticeSpacing_pos
  numEdges := fun c ↦ if c = comp2 then 2 else 1
  compEdges := fun _ _ ↦ unitBowtieRWG

/-- Unfolding lemma for `nonUniformEdgeArray`. -/
theorem nonUniformEdgeArray_def :
    nonUniformEdgeArray =
      { dx := bowtieLatticeSpacing, dy := bowtieLatticeSpacing,
        dx_pos := bowtieLatticeSpacing_pos, dy_pos := bowtieLatticeSpacing_pos,
        numEdges := fun c ↦ if c = comp2 then 2 else 1, compEdges := fun _ _ ↦ unitBowtieRWG } :=
  rfl

/-- `nonUniformEdgeArray` has `2` RWG edges on component `comp2`. -/
@[simp]
theorem nonUniformEdgeArray_numEdges_comp2 : nonUniformEdgeArray.numEdges comp2 = 2 :=
  rfl

/-- `nonUniformEdgeArray` has `1` RWG edge on component `comp5`. -/
@[simp]
theorem nonUniformEdgeArray_numEdges_comp5 : nonUniformEdgeArray.numEdges comp5 = 1 :=
  rfl

private lemma partOfIndex1_elem_eq {Nx Ny : ℕ} (r : Fin Ny) (c : Fin Nx) :
    partOfIndex1 Nx Ny (r.val * Nx + c.val + 1) = ArrayPartBlock.elem r c := by
  have h : partIndex1 (ArrayPartBlock.elem r c) = r.val * Nx + c.val + 1 := rfl
  rw [← h]
  exact partOfIndex1_partIndex1 _

private lemma partOfIndex1_b12Part_eq {Nx Ny : ℕ} (i : Fin 2) (r : Fin Ny) :
    partOfIndex1 Nx Ny (Nx * Ny + i.val * Ny + r.val + 1) = b12Part Nx Ny i r := by
  have h : partIndex1 (b12Part Nx Ny i r) = Nx * Ny + i.val * Ny + r.val + 1 := by
    fin_cases i <;> (rw [b12Part_def, partIndex1_def]; simp)
  rw [← h]
  exact partOfIndex1_partIndex1 _

private lemma partOfIndex1_b34Part_eq {Nx Ny : ℕ} (i : Fin 2) (c : Fin Nx) :
    partOfIndex1 Nx Ny (Nx * Ny + 2 * Ny + i.val * Nx + c.val + 1) = b34Part Nx Ny i c := by
  have h : partIndex1 (b34Part Nx Ny i c) = Nx * Ny + 2 * Ny + i.val * Nx + c.val + 1 := by
    fin_cases i <;> (rw [b34Part_def, partIndex1_def]; simp)
  rw [← h]
  exact partOfIndex1_partIndex1 _

/-- **Counterexample to Literal `eq:submatrixB12` (Eq. (14)) Upper Column Index**:
for `Nx = 2, Ny = 2, i = 1, j = -1`, `literalB12UpperCol 2 (-1) = 5 > 4` exits `{1, ..., 4}`
into `comp2` and yields `2 × 2` block $Z_{5, 5}$ on `nonUniformEdgeArray`, mismatching the
true `2 × 1` last block $Z_{5, 4}$. -/
theorem errata_submatrixB12_counterexample (k η : ℝ) :
    literalB12BlockCount 2 = 3 ∧ literalB12BlockCount 2 ≠ 2 ∧
      2 * literalB12BlockCount 2 > 2 * 2 ∧ literalB12UpperCol 2 (-1) = 5 ∧ 5 > 2 * 2 ∧
      partComp ((partIndexEquiv 2 2).symm ⟨4, by decide⟩) = comp2 ∧ comp2 ≠ comp5 ∧
      partComp ((partIndexEquiv 2 2).symm ⟨3, by decide⟩) = comp5 ∧
      nonUniformEdgeArray.numEdges (partComp (partOfIndex1 2 2 5)) = 2 ∧
      nonUniformEdgeArray.numEdges (partComp (partOfIndex1 2 2 4)) = 1 ∧
      nonUniformEdgeArray.numEdges (partComp (partOfIndex1 2 2 5)) ≠
        nonUniformEdgeArray.numEdges (partComp (partOfIndex1 2 2 4)) ∧
      (nonUniformEdgeArray.partSubmatrix1 k η 2 2 5 4 : Matrix (Fin 2) (Fin 1) ℂ) =
        nonUniformEdgeArray.partSubmatrix1 k η 2 2 5 4 ∧
      (nonUniformEdgeArray.partSubmatrix1 k η 2 2 5 5 : Matrix (Fin 2) (Fin 2) ℂ) =
        nonUniformEdgeArray.partSubmatrix1 k η 2 2 5 5 := by
  refine ⟨rfl, by decide, by decide, rfl, by decide, ?_, by decide, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;>
    decide

/-- **Repaired `eq:submatrixB12` (Eq. (14)) Block-Row Generator Identity**:
for any `arr`, `k η`, `Nx Ny`, `i`, `I J`, and `v`, every `(I, (J, v))` submatrix of `blockB1`/`B2`
equals `submatrixB12Zero`, and its `v`-th block is $Z_{p, q + v}$ with `1 ≤ q + v ≤ Nx * Ny`. -/
theorem repaired_submatrixB12_statement (arr : NineComponentArrayMesh) (k η : ℝ)
    (Nx Ny : ℕ) (i : Fin 2) (I J : Fin Ny) (v : Fin Nx) :
    (∀ (a : Fin (arr.numEdges comp2)) (b : Fin (arr.numEdges comp5)),
      arr.blockB1 k η Nx Ny (I, a) (J, (v, b)) =
        arr.submatrixB12Zero k η Nx Ny 0 ((I : ℤ) - J) a (v, b)) ∧
    (∀ (a : Fin (arr.numEdges comp8)) (b : Fin (arr.numEdges comp5)),
      arr.blockB2 k η Nx Ny (I, a) (J, (v, b)) =
        arr.submatrixB12Zero k η Nx Ny 1 ((I : ℤ) - J) a (v, b)) ∧
    (let j : ℤ := (I : ℤ) - J
     let p : ℕ := Nx * Ny + i.val * Ny + (j.natAbs + j).toNat / 2 + 1
     let q : ℕ := ((j.natAbs - j).toNat / 2) * Nx + 1
     1 ≤ q + v.val ∧ q + v.val ≤ Nx * Ny ∧
       partComp (partOfIndex1 Nx Ny (q + v.val)) = comp5 ∧
       ∀ (a : Fin (arr.numEdges (b12Comp i))) (b : Fin (arr.numEdges comp5)),
         arr.submatrixB12Zero k η Nx Ny i j a (v, b) =
           arr.partSubmatrix1 k η Nx Ny p (q + v.val)
             ((finCongr (congrArg arr.numEdges (by
               have hj : j.natAbs < Ny := by have := I.isLt; have := J.isLt; omega
               have hp : p = Nx * Ny + i.val * Ny +
                   (⟨(j.natAbs + j).toNat / 2, (int_pos_neg_lt hj).1⟩ : Fin Ny).val + 1 := rfl
               rw [hp, partOfIndex1_b12Part_eq, partComp_b12Part]))).symm a)
             ((finCongr (congrArg arr.numEdges (by
               have hj : j.natAbs < Ny := by have := I.isLt; have := J.isLt; omega
               have hq : q + v.val =
                   (⟨(j.natAbs - j).toNat / 2, (int_pos_neg_lt hj).2⟩ : Fin Ny).val * Nx +
                     v.val + 1 := by dsimp [q]; ring
               rw [hq, partOfIndex1_elem_eq, partComp_elem]))).symm b)) := by
  refine ⟨fun a b ↦ blockB1_eq_submatrixB12_0 arr k η I J a v b,
    fun a b ↦ blockB2_eq_submatrixB12_0 arr k η I J a v b, ?_⟩
  dsimp only
  have hI := I.isLt
  have hJ := J.isLt
  have hv := v.isLt
  have hj : ((I : ℤ) - (J : ℤ)).natAbs < Ny := by omega
  let rPos : Fin Ny := ⟨(((I : ℤ) - (J : ℤ)).natAbs + ((I : ℤ) - (J : ℤ))).toNat / 2,
    (int_pos_neg_lt hj).1⟩
  let rNeg : Fin Ny := ⟨(((I : ℤ) - (J : ℤ)).natAbs - ((I : ℤ) - (J : ℤ))).toNat / 2,
    (int_pos_neg_lt hj).2⟩
  have hneg : rNeg.val + 1 ≤ Ny := by omega
  have hmul : (rNeg.val + 1) * Nx ≤ Ny * Nx := Nat.mul_le_mul_right Nx hneg
  rw [Nat.succ_mul, Nat.mul_comm Ny Nx] at hmul
  have hq_eq :
      ((((I : ℤ) - (J : ℤ)).natAbs - ((I : ℤ) - (J : ℤ))).toNat / 2) * Nx + 1 + v.val =
        rNeg.val * Nx + v.val + 1 := by dsimp [rNeg]; ring
  have hq_le :
      ((((I : ℤ) - (J : ℤ)).natAbs - ((I : ℤ) - (J : ℤ))).toNat / 2) * Nx + 1 + v.val ≤
        Nx * Ny := by rw [hq_eq]; omega
  refine ⟨by omega, hq_le, ?_, fun a b ↦ ?_⟩
  · rw [hq_eq, partOfIndex1_elem_eq, partComp_elem]
  · rw [arr.submatrixB12_0_eq_partSubmatrix k η i hj a v b,
      NineComponentArrayMesh.partSubmatrix1_def]
    have hp_eq :
        Nx * Ny + i.val * Ny +
            (((I : ℤ) - (J : ℤ)).natAbs + ((I : ℤ) - (J : ℤ))).toNat / 2 + 1 =
          Nx * Ny + i.val * Ny + rPos.val + 1 := rfl
    apply partSubmatrix_apply_eq_of_gridDiff_eq
    · rw [hp_eq, partOfIndex1_b12Part_eq, partComp_b12Part]
    · rw [hq_eq, partOfIndex1_elem_eq]
    · rw [hp_eq, hq_eq, partOfIndex1_b12Part_eq, partOfIndex1_elem_eq]
    · rw [hp_eq, hq_eq, partOfIndex1_b12Part_eq, partOfIndex1_elem_eq]
    · simp
    · simp

/-! ### Discrepancy 2: Main Diagonal Subscript of $B_j^{[1]}(i)$ (`eq:submatrixB34`, Eq. (15)) -/

private lemma translateRWG_add'' (d₁ d₂ : Point3) (e : RWGElement) :
    translateRWG d₁ (translateRWG d₂ e) = translateRWG (d₁ + d₂) e := by
  ext i <;> simp [add_assoc]

private lemma dist_eq_of_sq {x y : Point3} {d : ℝ} (hd : 0 ≤ d) (h : ‖x -ᵥ y‖ ^ 2 = d ^ 2) :
    dist x y = d := by
  rw [dist_eq_norm_vsub]
  nlinarith [norm_nonneg (x -ᵥ y)]

private lemma asymSubmatrix_eq_partSubmatrix1 {m : Fin 2} {p : ℕ}
    (hp : partOfIndex1 2 2 p = ArrayPartBlock.top m) :
    (asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 m : Matrix (Fin 1) (Fin 1) ℂ) =
      asymArrayMesh.partSubmatrix1 (1 / 10000) 1 2 2 p 1 := by
  have hp1 : partOfIndex1 2 2 1 = ArrayPartBlock.elem 0 0 := by exact partOfIndex1_elem_eq 0 0
  fin_cases m <;>
  · ext a b
    fin_cases a
    fin_cases b
    rw [asymArrayMesh.submatrixB34_0_eq_partSubmatrix (1 / 10000) 1 0 (by decide) (by decide),
      NineComponentArrayMesh.partSubmatrix1_def]
    apply partSubmatrix_apply_eq_of_gridDiff_eq
    · rw [partComp_b34Part, hp]; rfl
    · rfl
    · rw [hp, hp1]; rfl
    · rw [hp, hp1]; rfl
    · rfl
    · rfl

private noncomputable def asymB34Entry00 (m : Fin 2) : ℂ :=
  asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 m
    ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩
    ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩

private lemma asymB34Entry00_eq_efie (m : Fin 2) :
    asymB34Entry00 m =
      efieImpedance (1 / 10000) 1
        (asymArrayMesh.partRWG (ArrayPartBlock.top (Nx := 2) (Ny := 2) m)
          ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩)
        (asymArrayMesh.partRWG (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0)
          ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩) := by
  rw [asymB34Entry00, asymArrayMesh.submatrixB34_0_eq_partSubmatrix (1 / 10000) 1 0
    (by decide) m.isLt]
  simp only [Matrix.reindex_apply, finCongr_symm, Equiv.refl_symm]
  have hm0 : (⟨(((m : ℤ)).natAbs + (m : ℤ)).toNat / 2, (int_pos_neg_lt m.isLt).1⟩ : Fin 2) = m := by
    fin_cases m <;> rfl
  have hn0 : (⟨(((m : ℤ)).natAbs - (m : ℤ)).toNat / 2, (int_pos_neg_lt m.isLt).2⟩ : Fin 2) = 0 := by
    fin_cases m <;> rfl
  rw [hm0, hn0]
  rfl

/-- **Counterexample to Literal `eq:submatrixB34` (Eq. (15)) Main Diagonal Subscript**:
for `Nx = 2, Ny = 2`, `k = 1 / 10000`, `η = 1`, `i = 0`, `j = 0`:
literal `m = 1` gives $Z_{10, 1}$ (`‖Z_{10, 1} 0 0‖ < 1 / 100000`) whereas the true `(0, 0)`
diagonal submatrix of `blockB3Panel` is `m = 0` = $Z_{9, 1}$ (`(Z_{9, 1} 0 0).im < -1 / 10000`),
so $Z_{10, 1} \neq Z_{9, 1}$. -/
theorem errata_submatrixB34_counterexample :
    partOfIndex1 2 2 10 = ArrayPartBlock.top 1 ∧
      partOfIndex1 2 2 9 = ArrayPartBlock.top 0 ∧ partOfIndex1 2 2 1 = ArrayPartBlock.elem 0 0 ∧
      (asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 1 : Matrix (Fin 1) (Fin 1) ℂ) =
        asymArrayMesh.partSubmatrix1 (1 / 10000) 1 2 2 10 1 ∧
      (Matrix.of fun a b ↦ asymArrayMesh.blockB3Panel (1 / 10000) 1 2 2 0 (0, a) (0, b)) =
        asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 0 ∧
      (asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 0 : Matrix (Fin 1) (Fin 1) ℂ) =
        asymArrayMesh.partSubmatrix1 (1 / 10000) 1 2 2 9 1 ∧
      dist (partOffset asymArrayMesh.dx asymArrayMesh.dy (ArrayPartBlock.top (Nx := 2) (Ny := 2) 1))
        (partOffset asymArrayMesh.dx asymArrayMesh.dy
          (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0)) > 10000 ∧
      dist (partOffset asymArrayMesh.dx asymArrayMesh.dy (ArrayPartBlock.top (Nx := 2) (Ny := 2) 0))
        (partOffset asymArrayMesh.dx asymArrayMesh.dy
          (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0)) = 1 ∧
      (asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 0
        ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩
        ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩).im < -1 / 10000 ∧
      ‖asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 1
        ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩
        ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩‖ < 1 / 100000 ∧
      asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 1 ≠
        asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 0 := by
  have hp10 : partOfIndex1 2 2 10 = ArrayPartBlock.top 1 := by exact partOfIndex1_b34Part_eq 0 1
  have hp9 : partOfIndex1 2 2 9 = ArrayPartBlock.top 0 := by exact partOfIndex1_b34Part_eq 0 0
  have hp1 : partOfIndex1 2 2 1 = ArrayPartBlock.elem 0 0 := by exact partOfIndex1_elem_eq 0 0
  have hdiag :
      (Matrix.of fun a b ↦ asymArrayMesh.blockB3Panel (1 / 10000) 1 2 2 0 (0, a) (0, b)) =
        asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 0 := by
    ext a b
    exact blockB3Panel_eq_submatrixB34_0 asymArrayMesh (1 / 10000) 1 0 0 0 a b
  have hdist10 :
      dist (partOffset asymArrayMesh.dx asymArrayMesh.dy (ArrayPartBlock.top (Nx := 2) (Ny := 2) 1))
        (partOffset asymArrayMesh.dx asymArrayMesh.dy
          (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0)) > 10000 := by
    rw [dist_eq_norm]
    have hsq : (10000 : ℝ) ^ 2 <
        ‖partOffset asymArrayMesh.dx asymArrayMesh.dy (ArrayPartBlock.top (Nx := 2) (Ny := 2) 1) -
          partOffset asymArrayMesh.dx asymArrayMesh.dy
            (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [asymArrayMesh_dx, asymArrayMesh_dy]
      norm_num
    nlinarith [norm_nonneg (partOffset asymArrayMesh.dx asymArrayMesh.dy
      (ArrayPartBlock.top (Nx := 2) (Ny := 2) 1) -
      partOffset asymArrayMesh.dx asymArrayMesh.dy (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0))]
  have hdist9 :
      dist (partOffset asymArrayMesh.dx asymArrayMesh.dy (ArrayPartBlock.top (Nx := 2) (Ny := 2) 0))
        (partOffset asymArrayMesh.dx asymArrayMesh.dy
          (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0)) = 1 := dist_eq_of_sq (by norm_num) (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [asymArrayMesh_dx, asymArrayMesh_dy]
      norm_num)
  have hdm0 : partOffset asymArrayMesh.dx asymArrayMesh.dy
      (ArrayPartBlock.top (Nx := 2) (Ny := 2) 0) = !₂[10000, 3 / 2, 0] := by
    ext k
    fin_cases k <;> simp [asymArrayMesh_dx, asymArrayMesh_dy]; norm_num
  have hdm1 : partOffset asymArrayMesh.dx asymArrayMesh.dy
      (ArrayPartBlock.top (Nx := 2) (Ny := 2) 1) = !₂[20000, 3 / 2, 0] := by
    ext k
    fin_cases k <;> simp [asymArrayMesh_dx, asymArrayMesh_dy] <;> norm_num
  have hdn0 : partOffset asymArrayMesh.dx asymArrayMesh.dy
      (ArrayPartBlock.elem (Nx := 2) (Ny := 2) 0 0) = !₂[10000, 1 / 2, 0] := by
    ext k
    fin_cases k <;> simp [asymArrayMesh_dx, asymArrayMesh_dy]
  have him9 : (asymB34Entry00 0).im < -1 / 10000 := by
    rw [asymB34Entry00_eq_efie 0, asymArrayMesh_partRWG_eq, asymArrayMesh_partRWG_eq, hdm0, hdn0]
    exact asymBowtie_z9_1_im_lt
  have hnorm10 : ‖asymB34Entry00 1‖ < 1 / 100000 := by
    rw [asymB34Entry00_eq_efie 1, asymArrayMesh_partRWG_eq, asymArrayMesh_partRWG_eq, hdm1, hdn0,
      show (!₂[20000, 3 / 2, 0] : Point3) = !₂[10000, 1 / 2, 0] + !₂[10000, 1, 0] by
        ext k; fin_cases k <;> norm_num,
      ← translateRWG_add'', efieImpedance_translate]
    exact asymBowtie_z10_1_norm_lt
  have hne : asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 1 ≠
      asymArrayMesh.submatrixB34Zero (1 / 10000) 1 2 2 0 0 0 := by
    intro h
    have him : (asymB34Entry00 1).im = (asymB34Entry00 0).im :=
      congrArg (fun M ↦ (M ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩
        ⟨0, by rw [asymArrayMesh_numEdges_eq]; decide⟩).im) h
    linarith [(abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm10.le)).1]
  exact ⟨hp10, hp9, hp1, asymSubmatrix_eq_partSubmatrix1 hp10, hdiag,
    asymSubmatrix_eq_partSubmatrix1 hp9, hdist10, hdist9, him9, hnorm10, hne⟩

/-- **Repaired `eq:submatrixB34` (Eq. (15)) Main Diagonal Statement**:
for all `arr`, `k η`, `Nx Ny`, `i`, `j`, and `u`, the `(u, u)` main diagonal submatrix of
`blockB3Panel` (`i = 0`) and `blockB4Panel` (`i = 1`) equals `submatrixB34Zero k η Nx Ny i j 0`
($B_0^{[0]}(3 + i, j) = Z_{p, q}$). -/
theorem repaired_submatrixB34_statement (arr : NineComponentArrayMesh) (k η : ℝ)
    (Nx Ny : ℕ) (i : Fin 2) (j : Fin Ny) (u : Fin Nx) :
    (Matrix.of fun (a : Fin (arr.numEdges comp6)) (b : Fin (arr.numEdges comp5)) ↦
        arr.blockB3Panel k η Nx Ny j (u, a) (u, b)) =
      arr.submatrixB34Zero k η Nx Ny 0 j 0 ∧
    (Matrix.of fun (a : Fin (arr.numEdges comp4)) (b : Fin (arr.numEdges comp5)) ↦
        arr.blockB4Panel k η Nx Ny j (u, a) (u, b)) =
      arr.submatrixB34Zero k η Nx Ny 1 j 0 ∧
    (let p : ℕ := Nx * Ny + 2 * Ny + i.val * Nx + 1
     let q : ℕ := j.val * Nx + 1
     let z0 : Fin Nx := ⟨0, lt_of_le_of_lt (Nat.zero_le _) u.isLt⟩
     ∀ (a : Fin (arr.numEdges (b34Comp i))) (b : Fin (arr.numEdges comp5)),
       arr.submatrixB34Zero k η Nx Ny i j 0 a b =
         arr.partSubmatrix1 k η Nx Ny p q
           ((finCongr (congrArg arr.numEdges (by
             have hp : p = Nx * Ny + 2 * Ny + i.val * Nx + z0.val + 1 := rfl
             rw [hp, partOfIndex1_b34Part_eq, partComp_b34Part]))).symm a)
           ((finCongr (congrArg arr.numEdges (by
             have hq : q = j.val * Nx + z0.val + 1 := rfl
             rw [hq, partOfIndex1_elem_eq, partComp_elem]))).symm b)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    simpa using blockB3Panel_eq_submatrixB34_0 arr k η j u u a b
  · ext a b
    simpa using blockB4Panel_eq_submatrixB34_0 arr k η j u u a b
  · dsimp only
    intro a b
    have hj := j.isLt
    have hu := u.isLt
    have hNx : 0 < Nx := lt_of_le_of_lt (Nat.zero_le _) hu
    have hm : ((0 : ℤ)).natAbs < Nx := by simpa using hNx
    rw [arr.submatrixB34_0_eq_partSubmatrix k η i hj hm, NineComponentArrayMesh.partSubmatrix1_def]
    simp only [Matrix.reindex_apply, finCongr_symm, Equiv.refl_symm]
    have hp_eq : Nx * Ny + 2 * Ny + i.val * Nx + 1 =
        Nx * Ny + 2 * Ny + i.val * Nx + (⟨0, hNx⟩ : Fin Nx).val + 1 := by ring
    have hq_eq : j.val * Nx + 1 = j.val * Nx + (⟨0, hNx⟩ : Fin Nx).val + 1 := by ring
    apply partSubmatrix_apply_eq_of_gridDiff_eq
    · rw [hp_eq, partOfIndex1_b34Part_eq, partComp_b34Part, partComp_b34Part]
    · rw [hq_eq, partOfIndex1_elem_eq, partComp_elem]; simp
    · rw [hp_eq, hq_eq, partOfIndex1_b34Part_eq, partOfIndex1_elem_eq]; simp
    · rw [hp_eq, hq_eq, partOfIndex1_b34Part_eq, partOfIndex1_elem_eq]
      fin_cases i <;> simp
    · simp
    · rfl

end Papers.arxiv_2506_04710

end
