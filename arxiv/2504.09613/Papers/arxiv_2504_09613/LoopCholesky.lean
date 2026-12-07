module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.Defs
public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Combinatorics.Graph.LoopLaplacian
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Loop Laplacian, Schur Complement `V`, Cholesky Momentum Transform, and Erratum 2

Formalizes Steps 4–7 (`Sec 2.3`, `feynsamp.tex:180-195`) and the quadratic/Cholesky loop-momentum
transformation (`Sec 2.6`, `feynsamp.tex:273-337`), together with Erratum 2 (`feynsamp.tex:332`),
under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».schwingerLaplacian`, `Papers.«arxiv-2504.09613».loopShiftVec`,
  `Papers.«arxiv-2504.09613».schurPolyV`,
  `Papers.«arxiv-2504.09613».schurPolyV_eq_secondSymanzikPoly_div`,
  `Papers.«arxiv-2504.09613».sum_weighted_propagator_eq_quad`,
  `Papers.«arxiv-2504.09613».sum_weighted_propagator_eq`.
- `Papers.«arxiv-2504.09613».choleskyFactor`,
  `Papers.«arxiv-2504.09613».choleskyFactor_mul_transpose`,
  `Papers.«arxiv-2504.09613».loopMomentumFromGaussian`,
  `Papers.«arxiv-2504.09613».sum_weighted_propagator_loopMomentumFromGaussian`,
  `Papers.«arxiv-2504.09613».loopMomentumLin`,
  `Papers.«arxiv-2504.09613».abs_det_fderiv_loopMomentumFromGaussian`.
- `Papers.«arxiv-2504.09613».literalSourceCholeskyResidual`,
  `Papers.«arxiv-2504.09613».exists_literalSourceCholeskyResidual_ne_one`.

## Source correspondence

- Section 2.3 (`feynsamp.tex:180-195`, Steps 4–7) and Section 2.6 (`feynsamp.tex:273-337`,
  Eqs. (24)–(30)): loop Laplacian `L`, shift vector `u`, Schur complement `V = F / U`, Cholesky
  decomposition `L = Q Q^T`, Gaussian loop-momentum substitution `k(q)`, and Jacobian determinant.

## Implementation notes

- Erratum 2 (`feynsamp.tex:332`, `arXiv:2504.09613v2`): line 332 writes `L = Q^T Q` while Step 5
  (`feynsamp.tex:185`) writes `L = Q Q^T` and Eq. (30) (`feynsamp.tex:329`) uses `(Q^T)^{-1} q`.
  Only `L = Q Q^T` yields `Q^{-1} L (Q^T)^{-1} = I`; `exists_literalSourceCholeskyResidual_ne_one`
  refutes `L = Q^T Q` on a lower-triangular `2 × 2` positive-diagonal matrix.
-/

public section

namespace Papers.arxiv_2504_09613

open Set Matrix
open scoped Graph InnerProductSpace

/-! ### Loop Laplacian, Shift Vector, Schur `V`, Cholesky, and Erratum 2 -/

section LoopLaplacianAndCholesky

private lemma sum_smul_matrix_mul_eq {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (A B : Matrix ι ι ℝ) (hAB : A * B = 1) (v : ι → V) (i : ι) :
    ∑ j : ι, A i j • ∑ k : ι, B j k • v k = v i := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, fun k ↦ show ∑ j : ι, A i j * B j k = (1 : Matrix ι ι ℝ) i k
    from by rw [← hAB, Matrix.mul_apply], Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The `ι × ι` loop Laplacian matrix `Mᵀ * diagonal x * M` (`feynsamp.tex:181, 277`). -/
noncomputable def schwingerLaplacian {ι E : Type*} [Fintype E]
    (M : Matrix E ι ℝ) (x : E → ℝ) : Matrix ι ι ℝ :=
  let _ := Classical.decEq E; Mᵀ * Matrix.diagonal x * M

/-- Unfolding characterization of `schwingerLaplacian` when `[DecidableEq E]` is available. -/
theorem schwingerLaplacian_def {ι E : Type*} [Fintype E] [DecidableEq E]
    (M : Matrix E ι ℝ) (x : E → ℝ) : schwingerLaplacian M x = Mᵀ * Matrix.diagonal x * M := by
  rw [schwingerLaplacian]; exact congrArg (Mᵀ * · * M) (by ext i j; simp [Matrix.diagonal_apply])

/-- Entrywise formula for `schwingerLaplacian`. -/
@[simp] theorem schwingerLaplacian_apply {ι E : Type*} [Fintype E]
    (M : Matrix E ι ℝ) (x : E → ℝ) (i j : ι) :
    schwingerLaplacian M x i j = ∑ e : E, M e i * x e * M e j := by
  let _ := Classical.decEq E
  rw [schwingerLaplacian_def, Matrix.mul_apply]; simp [Matrix.mul_diagonal]

/-- `schwingerLaplacian` is always symmetric. -/
theorem schwingerLaplacian_isSymm {ι E : Type*} [Fintype E]
    (M : Matrix E ι ℝ) (x : E → ℝ) : (schwingerLaplacian M x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, schwingerLaplacian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `E = E(G)`, `schwingerLaplacian` coincides with `Graph.loopLaplacian`. -/
theorem schwingerLaplacian_eq_loopLaplacian {α β ι : Type*} {G : Graph α β} [Fintype E(G)]
    [DecidableEq β] (M : Matrix E(G) ι ℝ) (x : E(G) → ℝ) :
    schwingerLaplacian M x = G.loopLaplacian M x := by
  ext i j; simp [schwingerLaplacian_apply, Graph.loopLaplacian_apply]

/-- The loop shift vectors `u_ℓ = ∑ e, (x_e * M_{e,ℓ}) • p_e` (`feynsamp.tex:184, 289`). -/
noncomputable def loopShiftVec {ι E : Type*} [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (x : E → ℝ) (ℓ : ι) :
    EuclideanSpace ℝ (Fin D) := ∑ e : E, (x e * M e ℓ) • p e

/-- Unfolding characterization of `loopShiftVec`. -/
theorem loopShiftVec_def {ι E : Type*} [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (x : E → ℝ) :
    loopShiftVec M p x = fun ℓ ↦ ∑ e : E, (x e * M e ℓ) • p e :=
  funext fun _ ↦ by rw [loopShiftVec]

/-- Pointwise evaluation of `loopShiftVec`. -/
@[simp] theorem loopShiftVec_apply {ι E : Type*} [Fintype E] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (x : E → ℝ) (ℓ : ι) :
    loopShiftVec M p x ℓ = ∑ e : E, (x e * M e ℓ) • p e := by rw [loopShiftVec_def]

/-- The Schur-complement polynomial `V(x) = ∑ e, x_e (‖p_e‖² + m_e²) - uᵀ L⁻¹ u`
(`feynsamp.tex:188, 301`). -/
noncomputable def schurPolyV {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ e : E, x e * (‖p e‖ ^ 2 + m e ^ 2) - ∑ ℓ : ι, ∑ ℓ' : ι,
    ⟪loopShiftVec M p x ℓ, loopShiftVec M p x ℓ'⟫_ℝ * (schwingerLaplacian M x)⁻¹ ℓ ℓ'

/-- Unfolding characterization of `schurPolyV`. -/
theorem schurPolyV_def {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) (x : E → ℝ) :
    schurPolyV M p m x = ∑ e : E, x e * (‖p e‖ ^ 2 + m e ^ 2) - ∑ ℓ : ι, ∑ ℓ' : ι,
      ⟪loopShiftVec M p x ℓ, loopShiftVec M p x ℓ'⟫_ℝ * (schwingerLaplacian M x)⁻¹ ℓ ℓ' := by
  rw [schurPolyV]

/-- Symanzik relation `U(x) * V(x) = F(x)` (`feynsamp.tex:305`). -/
theorem schurPolyV_eq_secondSymanzikPoly_div {α β ι : Type*} {G : Graph α β}
    [Fintype V(G)] [Fintype E(G)] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1)
    (m : E(G) → ℝ) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    G.firstSymanzikPoly x * schurPolyV M p m (fun e : E(G) ↦ x e.1) =
      G.secondSymanzikPoly D P (fun e ↦ @dite ℝ (e ∈ E(G)) (Classical.propDecidable _)
        (fun h ↦ (m ⟨e, h⟩) ^ 2) (fun _ ↦ 0)) x := by
  classical
  have h := Graph.firstSymanzikPoly_mul_schur_eq_secondSymanzikPoly hG hM hP hp
    (fun e ↦ if h : e ∈ E(G) then (m ⟨e, h⟩) ^ 2 else 0) hx
  convert h using 3; rw [schurPolyV_def, schwingerLaplacian_eq_loopLaplacian]
  congr 1; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs with he <;> [rfl; exact absurd e.2 he]

/-- Quadratic expansion (`eq:exp_quad`, `feynsamp.tex:295`). -/
theorem sum_weighted_propagator_eq_quad {ι E : Type*} [Fintype E] [Fintype ι] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (k : ι → EuclideanSpace ℝ (Fin D)) :
    ∑ e : E, x e * propagator M p m e k =
      (∑ ℓ : ι, ∑ ℓ' : ι, schwingerLaplacian M x ℓ ℓ' * ⟪k ℓ, k ℓ'⟫_ℝ) +
        2 * (∑ ℓ : ι, ⟪loopShiftVec M p x ℓ, k ℓ⟫_ℝ) + ∑ e : E, x e * (‖p e‖ ^ 2 + m e ^ 2) := by
  have hprop : ∀ e : E, propagator M p m e k =
      (∑ ℓ : ι, ∑ ℓ' : ι, (M e ℓ * M e ℓ') * ⟪k ℓ, k ℓ'⟫_ℝ) +
        2 * (∑ ℓ : ι, M e ℓ * ⟪p e, k ℓ⟫_ℝ) + (‖p e‖ ^ 2 + m e ^ 2) := fun e ↦ by
    rw [propagator_apply, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      real_inner_comm (k _) (p e), real_inner_self_eq_norm_sq]; ring
  simp_rw [hprop, mul_add, Finset.sum_add_distrib]; congr 2
  · simp_rw [schwingerLaplacian_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.mul_sum]; simp_rw [loopShiftVec_apply, sum_inner, real_inner_smul_left,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Completing the square (`feynsamp.tex:307`) when `L = schwingerLaplacian M x` is invertible. -/
theorem sum_weighted_propagator_eq {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (hL : IsUnit (schwingerLaplacian M x)) (k : ι → EuclideanSpace ℝ (Fin D)) :
    ∑ e : E, x e * propagator M p m e k =
      (∑ ℓ : ι, ∑ ℓ' : ι, schwingerLaplacian M x ℓ ℓ' *
        ⟪k ℓ + ∑ a : ι, (schwingerLaplacian M x)⁻¹ ℓ a • loopShiftVec M p x a,
          k ℓ' + ∑ b : ι, (schwingerLaplacian M x)⁻¹ ℓ' b • loopShiftVec M p x b⟫_ℝ) +
        schurPolyV M p m x := by
  let L := schwingerLaplacian M x; let u := loopShiftVec M p x
  let s : ι → EuclideanSpace ℝ (Fin D) := fun ℓ ↦ ∑ a : ι, L⁻¹ ℓ a • u a
  have hLs : ∀ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' • s ℓ' = u ℓ := fun ℓ ↦ sum_smul_matrix_mul_eq L L⁻¹
    (Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL)) u ℓ
  have hL_symm : L.IsSymm := schwingerLaplacian_isSymm M x
  have hLinv_symm : (L⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hL_symm]
  have hc2 : ∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪s ℓ, k ℓ'⟫_ℝ = ∑ ℓ : ι, ⟪u ℓ, k ℓ⟫_ℝ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    simp_rw [hL_symm.apply ℓ' _, ← real_inner_smul_left, ← sum_inner]; congr 1
    simpa only [Finset.sum_congr rfl fun ℓ _ ↦ hL_symm.apply ℓ' ℓ] using hLs ℓ'
  have hexp : ∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪k ℓ + s ℓ, k ℓ' + s ℓ'⟫_ℝ =
      (∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪k ℓ, k ℓ'⟫_ℝ) + 2 * (∑ ℓ : ι, ⟪u ℓ, k ℓ⟫_ℝ) +
        ∑ ℓ : ι, ∑ ℓ' : ι, ⟪u ℓ, u ℓ'⟫_ℝ * L⁻¹ ℓ ℓ' := by
    simp_rw [inner_add_left, inner_add_right, mul_add, Finset.sum_add_distrib]
    rw [show ∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪k ℓ, s ℓ'⟫_ℝ = ∑ ℓ : ι, ⟪u ℓ, k ℓ⟫_ℝ from by
        simp_rw [← real_inner_smul_right, ← inner_sum, hLs, real_inner_comm], hc2,
      show ∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪s ℓ, s ℓ'⟫_ℝ =
          ∑ ℓ : ι, ∑ ℓ' : ι, ⟪u ℓ, u ℓ'⟫_ℝ * L⁻¹ ℓ ℓ' from by
        simp_rw [← real_inner_smul_right, ← inner_sum, hLs, s, sum_inner, real_inner_smul_left]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl
          fun ℓ' _ ↦ by rw [hLinv_symm.apply ℓ ℓ', real_inner_comm, mul_comm]]
    ring
  rw [sum_weighted_propagator_eq_quad, hexp, schurPolyV_def]
  change (∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪k ℓ, k ℓ'⟫_ℝ) + 2 * (∑ ℓ : ι, ⟪u ℓ, k ℓ⟫_ℝ) +
    ∑ e : E, x e * (‖p e‖ ^ 2 + m e ^ 2) = _; dsimp only [L, u]; ring

/-- Outer Cholesky factor `Q` of `L = Q * Qᵀ` (`feynsamp.tex:185`). -/
noncomputable def choleskyFactor {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : Matrix ι ι ℝ :=
  hL.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose

/-- `choleskyFactor hL` is lower triangular. -/
theorem choleskyFactor_isLowerTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : (choleskyFactor hL).IsLowerTriangular :=
  hL.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.1

/-- `choleskyFactor hL` satisfies `Q * Qᵀ = L`. -/
theorem choleskyFactor_mul_transpose {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : choleskyFactor hL * (choleskyFactor hL)ᵀ = L :=
  hL.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.2.2.symm

/-- `(choleskyFactor hL).det ^ 2 = L.det`. -/
theorem choleskyFactor_det_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : (choleskyFactor hL).det ^ 2 = L.det := by
  conv_lhs => rw [sq]; rhs; rw [← Matrix.det_transpose (choleskyFactor hL)]
  rw [← Matrix.det_mul, choleskyFactor_mul_transpose hL]

/-- Every diagonal entry of `choleskyFactor hL` is strictly positive. -/
theorem choleskyFactor_diag_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) (ℓ : ι) : 0 < choleskyFactor hL ℓ ℓ := by
  refine lt_of_le_of_ne
    (hL.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.2.1 ℓ) fun h0 ↦ ?_
  have h0' : ∏ i : ι, choleskyFactor hL i i = 0 := Finset.prod_eq_zero (Finset.mem_univ ℓ) h0.symm
  rw [← Matrix.det_of_isLowerTriangular _ (choleskyFactor_isLowerTriangular hL)] at h0'
  have hdet := choleskyFactor_det_sq hL; rw [h0', sq, zero_mul] at hdet; linarith [hL.det_pos]

/-- `choleskyFactor hL` has strictly positive determinant. -/
theorem choleskyFactor_det_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : 0 < (choleskyFactor hL).det := by
  rw [Matrix.det_of_isLowerTriangular _ (choleskyFactor_isLowerTriangular hL)]
  exact Finset.prod_pos fun ℓ _ ↦ choleskyFactor_diag_pos hL ℓ

/-- `choleskyFactor hL` is invertible (`IsUnit`). -/
theorem isUnit_choleskyFactor {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : IsUnit (choleskyFactor hL) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (choleskyFactor_det_pos hL).ne'.isUnit

/-- Loop-momentum transformation from Gaussian coordinates `q` (`eq:loop_momenta`,
`feynsamp.tex:194, 329`). -/
noncomputable def loopMomentumFromGaussian {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (Q : Matrix ι ι ℝ) (lambda : ℝ) (q : ι → EuclideanSpace ℝ (Fin D)) (ℓ : ι) :
    EuclideanSpace ℝ (Fin D) :=
  Real.sqrt (schurPolyV M p m x / (2 * lambda)) • (∑ ℓ' : ι, (Qᵀ)⁻¹ ℓ ℓ' • q ℓ') -
    ∑ ℓ' : ι, (schwingerLaplacian M x)⁻¹ ℓ ℓ' • loopShiftVec M p x ℓ'

/-- Unfolding characterization of `loopMomentumFromGaussian`. -/
theorem loopMomentumFromGaussian_def {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (Q : Matrix ι ι ℝ) (lambda : ℝ) (q : ι → EuclideanSpace ℝ (Fin D)) :
    loopMomentumFromGaussian M p m x Q lambda q = fun ℓ ↦
      Real.sqrt (schurPolyV M p m x / (2 * lambda)) • (∑ ℓ' : ι, (Qᵀ)⁻¹ ℓ ℓ' • q ℓ') -
        ∑ ℓ' : ι, (schwingerLaplacian M x)⁻¹ ℓ ℓ' • loopShiftVec M p x ℓ' :=
  funext fun _ ↦ by rw [loopMomentumFromGaussian]

/-- Pointwise evaluation of `loopMomentumFromGaussian`. -/
@[simp] theorem loopMomentumFromGaussian_apply {ι E : Type*} [Fintype E] [Fintype ι]
    [DecidableEq ι] {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (Q : Matrix ι ι ℝ) (lambda : ℝ) (q : ι → EuclideanSpace ℝ (Fin D)) (ℓ : ι) :
    loopMomentumFromGaussian M p m x Q lambda q ℓ =
      Real.sqrt (schurPolyV M p m x / (2 * lambda)) • (∑ ℓ' : ι, (Qᵀ)⁻¹ ℓ ℓ' • q ℓ') -
        ∑ ℓ' : ι, (schwingerLaplacian M x)⁻¹ ℓ ℓ' • loopShiftVec M p x ℓ' := by
  rw [loopMomentumFromGaussian_def]

/-- Exponent reduction under `loopMomentumFromGaussian` (`feynsamp.tex:314, 329-330`). -/
theorem sum_weighted_propagator_loopMomentumFromGaussian {ι E : Type*} [Fintype E] [Fintype ι]
    [DecidableEq ι] {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    {Q : Matrix ι ι ℝ} (hL : (schwingerLaplacian M x).PosDef)
    (hQ : schwingerLaplacian M x = Q * Qᵀ) {lambda : ℝ} (hlam : 0 < lambda)
    (hV : 0 < schurPolyV M p m x) (q : ι → EuclideanSpace ℝ (Fin D)) :
    -(lambda / schurPolyV M p m x) *
        ∑ e : E, x e * propagator M p m e (loopMomentumFromGaussian M p m x Q lambda q) =
      -(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2 - lambda := by
  let L := schwingerLaplacian M x; let V := schurPolyV M p m x
  have hQ_det_sq : Q.det ^ 2 = L.det := by
    conv_lhs => rw [sq]; rhs; rw [← Matrix.det_transpose Q]
    rw [← Matrix.det_mul, ← hQ]
  have hQt_det : IsUnit Qᵀ.det := by
    rw [Matrix.det_transpose]; refine IsUnit.mk0 _ fun h0 ↦ ?_
    rw [h0, zero_pow two_ne_zero] at hQ_det_sq; linarith [hL.det_pos]
  let w : ι → EuclideanSpace ℝ (Fin D) := fun ℓ ↦ ∑ ℓ' : ι, (Qᵀ)⁻¹ ℓ ℓ' • q ℓ'
  have hquad_w : ∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪w ℓ, w ℓ'⟫_ℝ = ∑ a : ι, ‖q a‖ ^ 2 := by
    calc ∑ ℓ : ι, ∑ ℓ' : ι, L ℓ ℓ' * ⟪w ℓ, w ℓ'⟫_ℝ
        = ∑ ℓ : ι, ∑ a : ι, ∑ ℓ' : ι, Q ℓ a * Q ℓ' a * ⟪w ℓ, w ℓ'⟫_ℝ :=
          Finset.sum_congr rfl fun ℓ _ ↦ by
            rw [Finset.sum_congr rfl fun ℓ' _ ↦ by
              rw [show L ℓ ℓ' = ∑ a : ι, Q ℓ a * Q ℓ' a
                from by rw [show L = Q * Qᵀ from hQ, Matrix.mul_apply]; rfl, Finset.sum_mul],
              Finset.sum_comm]
      _ = ∑ a : ι, ∑ ℓ : ι, ∑ ℓ' : ι, Q ℓ a * Q ℓ' a * ⟪w ℓ, w ℓ'⟫_ℝ := Finset.sum_comm
      _ = ∑ a : ι, ‖q a‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
          rw [← sum_smul_matrix_mul_eq Qᵀ (Qᵀ)⁻¹ (Matrix.mul_nonsing_inv Qᵀ hQt_det) q a,
            ← real_inner_self_eq_norm_sq, sum_inner]
          simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply]
          dsimp only [w]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sum_weighted_propagator_eq M p m x
    ((Matrix.isUnit_iff_isUnit_det _).mpr hL.det_pos.ne'.isUnit)]
  have hsum_inner : (∑ ℓ : ι, ∑ ℓ' : ι, schwingerLaplacian M x ℓ ℓ' *
      ⟪loopMomentumFromGaussian M p m x Q lambda q ℓ +
          ∑ a : ι, (schwingerLaplacian M x)⁻¹ ℓ a • loopShiftVec M p x a,
        loopMomentumFromGaussian M p m x Q lambda q ℓ' +
          ∑ b : ι, (schwingerLaplacian M x)⁻¹ ℓ' b • loopShiftVec M p x b⟫_ℝ) =
      (V / (2 * lambda)) * ∑ a : ι, ‖q a‖ ^ 2 := by
    rw [← hquad_w, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    change L ℓ ℓ' * _ = (V / (2 * lambda)) * (L ℓ ℓ' * _)
    rw [show loopMomentumFromGaussian M p m x Q lambda q ℓ +
        ∑ a : ι, (schwingerLaplacian M x)⁻¹ ℓ a • loopShiftVec M p x a =
        Real.sqrt (V / (2 * lambda)) • w ℓ from by
          rw [loopMomentumFromGaussian_apply, sub_add_cancel],
      show loopMomentumFromGaussian M p m x Q lambda q ℓ' +
        ∑ b : ι, (schwingerLaplacian M x)⁻¹ ℓ' b • loopShiftVec M p x b =
        Real.sqrt (V / (2 * lambda)) • w ℓ' from by
          rw [loopMomentumFromGaussian_apply, sub_add_cancel],
      real_inner_smul_left, real_inner_smul_right,
      show ∀ a b c : ℝ, a * (b * (b * c)) = (b * b) * (a * c) from fun _ _ _ ↦ by ring,
      Real.mul_self_sqrt (div_nonneg hV.le (by positivity))]
  rw [hsum_inner]
  change -(lambda / V) * ((V / (2 * lambda)) * ∑ a : ι, ‖q a‖ ^ 2 + V) =
    -(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2 - lambda
  have hV' : V ≠ 0 := hV.ne'; field_simp [hlam.ne', hV']; ring

/-- Continuous linear part of `loopMomentumFromGaussian` in the Gaussian variable `q`. -/
noncomputable def loopMomentumLin {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (Q : Matrix ι ι ℝ) (lambda : ℝ) :
    (ι → EuclideanSpace ℝ (Fin D)) →L[ℝ] (ι → EuclideanSpace ℝ (Fin D)) :=
  Real.sqrt (schurPolyV M p m x / (2 * lambda)) •
    ContinuousLinearMap.pi fun ℓ ↦ ∑ ℓ' : ι, ((Qᵀ)⁻¹ ℓ ℓ') • ContinuousLinearMap.proj ℓ'

/-- Pointwise evaluation of `loopMomentumLin`. -/
@[simp] theorem loopMomentumLin_apply {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (Q : Matrix ι ι ℝ) (lambda : ℝ) (q : ι → EuclideanSpace ℝ (Fin D)) (ℓ : ι) :
    loopMomentumLin M p m x Q lambda q ℓ =
      Real.sqrt (schurPolyV M p m x / (2 * lambda)) • ∑ ℓ' : ι, (Qᵀ)⁻¹ ℓ ℓ' • q ℓ' := by
  simp [loopMomentumLin]

/-- Fréchet derivative of `q ↦ loopMomentumFromGaussian ... q` equals `loopMomentumLin`. -/
theorem hasFDerivAt_loopMomentumFromGaussian {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    (Q : Matrix ι ι ℝ) (lambda : ℝ) (q : ι → EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (loopMomentumFromGaussian M p m x Q lambda)
      (loopMomentumLin M p m x Q lambda) q := by
  let c : ι → EuclideanSpace ℝ (Fin D) :=
    fun ℓ ↦ ∑ ℓ' : ι, (schwingerLaplacian M x)⁻¹ ℓ ℓ' • loopShiftVec M p x ℓ'
  rw [show loopMomentumFromGaussian M p m x Q lambda =
      fun q' ↦ loopMomentumLin M p m x Q lambda q' - c from
    funext fun q' ↦ funext fun ℓ ↦ by simp [loopMomentumFromGaussian_apply, c]]
  exact (loopMomentumLin M p m x Q lambda).hasFDerivAt.sub_const c

/-- Determinant of `q ↦ (ℓ ↦ ∑ ℓ', A ℓ ℓ' • q ℓ')` on `ι → EuclideanSpace ℝ (Fin D)` is
`A.det ^ D`. -/
theorem det_piEuclidean_matrixMul {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ)
    (A : Matrix ι ι ℝ) :
    LinearMap.det ((ContinuousLinearMap.pi fun ℓ : ι ↦
        ∑ ℓ' : ι, A ℓ ℓ' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦
          EuclideanSpace ℝ (Fin D)) ℓ' :
      (ι → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin D)))) = A.det ^ D := by
  let b₀ := (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
  let b := (Pi.basis (fun _ : ι ↦ b₀)).reindex (Equiv.sigmaEquivProd ι (Fin D))
  let T : (ι → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin D)) :=
    (ContinuousLinearMap.pi fun ℓ : ι ↦ ∑ ℓ' : ι, A ℓ ℓ' • ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin D)) ℓ' :
      (ι → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin D)))
  rw [← LinearMap.det_toMatrix b T,
    show LinearMap.toMatrix b b T = Matrix.blockDiagonal (fun _ : Fin D ↦ A) from by
      ext ⟨ℓ, d⟩ ⟨ℓ', d'⟩; rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply]
      have hb_apply : ∀ a k x, b (a, k) x = if x = a then b₀ k else 0 := fun a k x ↦ by
        simp only [b, Module.Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply]
        by_cases hxa : x = a
        · subst hxa; rw [Pi.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [Pi.single_eq_of_ne hxa, ite_eq_right_iff.mpr fun h ↦ absurd h hxa]
      rw [show ∀ v, b.repr v (ℓ, d) = (v ℓ).ofLp d from fun v ↦ by
          simp [b, b₀, Pi.basis_repr, OrthonormalBasis.coe_toBasis_repr_apply],
        show (T (b (ℓ', d')) ℓ).ofLp d = (∑ m : ι, A ℓ m • b (ℓ', d') m).ofLp d from by simp [T],
        WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hb_apply]
      rw [Finset.sum_eq_single ℓ' (fun m _ hm ↦ by simp [hm])
        (fun hm ↦ absurd (Finset.mem_univ ℓ') hm)]
      simp [b₀, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single],
    Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Jacobian determinant of `q ↦ loopMomentumFromGaussian ... q` (`feynsamp.tex:334-337`). -/
theorem abs_det_fderiv_loopMomentumFromGaussian {ι E : Type*} [Fintype E] [Fintype ι]
    [DecidableEq ι] {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    {Q : Matrix ι ι ℝ} (hL : (schwingerLaplacian M x).PosDef)
    (hQ : schwingerLaplacian M x = Q * Qᵀ) {lambda : ℝ} (hlam : 0 < lambda)
    (hV : 0 ≤ schurPolyV M p m x) (q : ι → EuclideanSpace ℝ (Fin D)) :
    |(fderiv ℝ (loopMomentumFromGaussian M p m x Q lambda) q).det| =
      (schurPolyV M p m x / (2 * lambda)) ^ ((D * Fintype.card ι : ℝ) / 2) *
        (schwingerLaplacian M x).det ^ (-((D : ℝ) / 2)) := by
  let L := schwingerLaplacian M x; let V := schurPolyV M p m x
  rw [(hasFDerivAt_loopMomentumFromGaussian M p m x Q lambda q).fderiv]
  let T : (ι → EuclideanSpace ℝ (Fin D)) →L[ℝ] (ι → EuclideanSpace ℝ (Fin D)) :=
    ContinuousLinearMap.pi fun ℓ ↦ ∑ ℓ' : ι, ((Qᵀ)⁻¹ ℓ ℓ') • ContinuousLinearMap.proj ℓ'
  have hfinrank : Module.finrank ℝ (ι → EuclideanSpace ℝ (Fin D)) = D * Fintype.card ι := by
    rw [Module.finrank_eq_card_basis ((Pi.basis (fun _ : ι ↦
        (EuclideanSpace.basisFun (Fin D) ℝ).toBasis)).reindex (Equiv.sigmaEquivProd ι (Fin D))),
      Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hdet_L : L.det = Q.det ^ 2 := by
    rw [show L = Q * Qᵀ from hQ, Matrix.det_mul, Matrix.det_transpose, sq]
  change |LinearMap.det ((Real.sqrt (V / (2 * lambda)) • T :
      (ι → EuclideanSpace ℝ (Fin D)) →L[ℝ] (ι → EuclideanSpace ℝ (Fin D))) :
      (ι → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin D)))| =
    (V / (2 * lambda)) ^ ((D * Fintype.card ι : ℝ) / 2) * L.det ^ (-((D : ℝ) / 2))
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hfinrank,
    show LinearMap.det (T : (ι → EuclideanSpace ℝ (Fin D)) →ₗ[ℝ]
        (ι → EuclideanSpace ℝ (Fin D))) = ((Q.det)⁻¹) ^ D from by
      rw [det_piEuclidean_matrixMul D (Qᵀ)⁻¹, Matrix.det_nonsing_inv, Matrix.det_transpose,
        Ring.inverse_eq_inv],
    abs_mul, abs_pow, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), abs_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hV (by positivity)), one_div, inv_mul_eq_div,
    Nat.cast_mul, show |Q.det| = L.det ^ ((1 : ℝ) / 2) from by
      rw [← Real.sqrt_sq_eq_abs, ← hdet_L, Real.sqrt_eq_rpow],
    ← Real.rpow_neg hL.det_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hL.det_pos.le]
  congr 2; ring

/-- Literal Cholesky residual `Q⁻¹ * (Qᵀ * Q) * (Qᵀ)⁻¹` (`feynsamp.tex:332` with Eq. (30)). -/
noncomputable def literalSourceCholeskyResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := Q⁻¹ * (Qᵀ * Q) * (Qᵀ)⁻¹

/-- Unfolding characterization of `literalSourceCholeskyResidual`. -/
theorem literalSourceCholeskyResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : literalSourceCholeskyResidual Q = Q⁻¹ * (Qᵀ * Q) * (Qᵀ)⁻¹ := by
  rw [literalSourceCholeskyResidual]

/-- Under `L = Q * Qᵀ` (`feynsamp.tex:185`), `Q⁻¹ * (Q * Qᵀ) * (Qᵀ)⁻¹ = 1` for invertible `Q`. -/
theorem inv_mul_mul_transpose_mul_transpose_inv_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : IsUnit Q) : Q⁻¹ * (Q * Qᵀ) * (Qᵀ)⁻¹ = 1 := by
  have hQ_det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQt_det : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
  calc Q⁻¹ * (Q * Qᵀ) * (Qᵀ)⁻¹ = (Q⁻¹ * Q) * (Qᵀ * (Qᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul Q hQ_det, Matrix.mul_nonsing_inv Qᵀ hQt_det]
    _ = 1 := one_mul 1

/-- **Erratum 2 (`feynsamp.tex:332`, `arXiv:2504.09613v2`)**:
for `Q = ![![1, 0], ![1, 1]]`, `literalSourceCholeskyResidual Q 0 0 = 2` and hence `≠ 1`. -/
theorem exists_literalSourceCholeskyResidual_ne_one :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    Q.IsLowerTriangular ∧ (∀ i, 0 < Q i i) ∧ Q.det = 1 ∧
      literalSourceCholeskyResidual Q 0 0 = 2 ∧ literalSourceCholeskyResidual Q ≠ 1 := by
  intro Q
  have hQinv : Q⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two])
  have hQtinv : (Qᵀ)⁻¹ = Matrix.of ![![1, -1], ![0, 1]] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two])
  have h00 : literalSourceCholeskyResidual Q 0 0 = 2 := by
    rw [literalSourceCholeskyResidual_def, hQinv, hQtinv]
    simp only [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨fun i j (hij : i < j) ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [Q],
    fun i ↦ by fin_cases i <;> simp [Q], by rw [Matrix.det_fin_two]; norm_num [Q], h00,
    fun h1 ↦ by have h00' := congr_fun (congr_fun h1 0) 0; rw [h00, Matrix.one_apply_eq] at h00'
                norm_num at h00'⟩

end LoopLaplacianAndCholesky

end Papers.arxiv_2504_09613
