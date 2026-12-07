module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Sone, Akram Touil, Kenji Maeda, Paola
   Cappellaro, Sebastian Deffner, "No-go theorem for environment-assisted invariance in
   non-unitary dynamics", arXiv:2503.10400 (v3), https://arxiv.org/abs/2503.10400, DOI:
   https://doi.org/10.1088/1367-2630/ade46f. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10400.Defs

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Section 5: Four-Dimensional DFS Envariance Example

Formalization of Section 5 (`\label{sec:example}`) of `arXiv:2503.10400v3`, exhibiting a
four-dimensional two-qubit example of non-unitary envariance operations (`\Phi_{\mathcal{S}} =
\Phi_{\mathcal{E}}`) acting as the Pauli-`X` gate on `span {|0,0⟩, |1,1⟩}` and as amplitude
damping on `span {|0,1⟩, |1,0⟩}` (using standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2503.10400».computationalBasisEquiv`, `Papers.«arxiv-2503.10400».dfsBasisEquiv`,
  `Papers.«arxiv-2503.10400».dfsExampleVec`, `Papers.«arxiv-2503.10400».dfsSubspaceBasis`,
  `Papers.«arxiv-2503.10400».isUnitVec_dfsExampleVec`,
  `Papers.«arxiv-2503.10400».isSchmidtDecomp_dfsExampleVec`,
  `Papers.«arxiv-2503.10400».schmidtRank_dfsExampleVec`.
- `Papers.«arxiv-2503.10400».dfsKraus1`, `Papers.«arxiv-2503.10400».dfsKraus2`,
  `Papers.«arxiv-2503.10400».dfsKraus1_computationalMatrix`,
  `Papers.«arxiv-2503.10400».dfsKraus2_computationalMatrix`,
  `Papers.«arxiv-2503.10400».subspacePauliX`, `Papers.«arxiv-2503.10400».ampDamp1`,
  `Papers.«arxiv-2503.10400».ampDamp2`, `Papers.«arxiv-2503.10400».ampDamp_complete`,
  `Papers.«arxiv-2503.10400».dfsKraus_directSum_eq`,
  `Papers.«arxiv-2503.10400».dfsKraus_complete`, `Papers.«arxiv-2503.10400».dfsChannel`.
- `Papers.«arxiv-2503.10400».isDirectSumDFSKraus_dfsExample`,
  `Papers.«arxiv-2503.10400».isLiteralDFSOperation_dfsExample`,
  `Papers.«arxiv-2503.10400».actsUnitarilyOnSubspace_dfsExample`,
  `Papers.«arxiv-2503.10400».isEnvariancePair_dfsExample`,
  `Papers.«arxiv-2503.10400».not_unitary_dfsChannel`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Section 5 (`\label{sec:example}`, lines 594–707), including `\label{app:eq:recover}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Basis Reordering and the Two-Qubit Example State -/

section BasisAndState

/-- Standard computational basis ordering `(0,0) ↦ 0, (0,1) ↦ 1, (1,0) ↦ 2, (1,1) ↦ 3` on
`Fin 2 × Fin 2 ≃ Fin 4`. -/
def computationalBasisEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  left_inv p := by rcases p with ⟨a, b⟩; ext <;> simp <;> omega
  right_inv i := by ext; simp; omega

/-- Definitional evaluation of `computationalBasisEquiv`. -/
theorem computationalBasisEquiv_def (p : Fin 2 × Fin 2) :
    computationalBasisEquiv p = ⟨2 * p.1.val + p.2.val, by omega⟩ := by rfl

/-- Evaluation of `computationalBasisEquiv` on `(a, b)`. -/
@[simp, grind =]
theorem computationalBasisEquiv_apply (a b : Fin 2) :
    computationalBasisEquiv (a, b) = ⟨2 * a.val + b.val, by omega⟩ := by rfl

/-- Inverse evaluation of `computationalBasisEquiv`. -/
@[simp, grind =]
theorem computationalBasisEquiv_symm_apply (i : Fin 4) :
    computationalBasisEquiv.symm i = (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩) := by rfl

/-- Reordered DFS basis equivalence `|0̄⟩ ≡ |0,0⟩`, `|1̄⟩ ≡ |1,1⟩`, `|2̄⟩ ≡ |0,1⟩`, `|3̄⟩ ≡ |1,0⟩`
(Eqs. `(645)`–`(650)`). -/
def dfsBasisEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (0, 0) => 0
    | (1, 1) => 1
    | (0, 1) => 2
    | (1, 0) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (1, 1)
    | 2 => (0, 1)
    | 3 => (1, 0)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `dfsBasisEquiv`. -/
@[simp, grind =]
theorem dfsBasisEquiv_apply (a b : Fin 2) :
    dfsBasisEquiv (a, b) =
      if a = 0 ∧ b = 0 then 0
      else if a = 1 ∧ b = 1 then 1
      else if a = 0 ∧ b = 1 then 2
      else 3 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Inverse evaluation of `dfsBasisEquiv`. -/
@[simp, grind =]
theorem dfsBasisEquiv_symm_apply (i : Fin 4) :
    dfsBasisEquiv.symm i =
      if i = 0 then (0, 0)
      else if i = 1 then (1, 1)
      else if i = 2 then (0, 1)
      else (1, 0) := by
  fin_cases i <;> rfl

/-- Single-qubit computational ket `|0⟩ = (1, 0)ᵀ` (line `601`). -/
def ketZero : Fin 2 → ℂ := ![1, 0]

/-- Single-qubit computational ket `|1⟩ = (0, 1)ᵀ` (line `601`). -/
def ketOne : Fin 2 → ℂ := ![0, 1]

/-- Entrywise evaluation of `ketZero`. -/
@[simp, grind =]
theorem ketZero_apply (i : Fin 2) : ketZero i = if i = 0 then 1 else 0 := by
  fin_cases i <;> rfl

/-- Entrywise evaluation of `ketOne`. -/
@[simp, grind =]
theorem ketOne_apply (i : Fin 2) : ketOne i = if i = 1 then 1 else 0 := by
  fin_cases i <;> rfl

/-- Example entangled bipartite state vector
`|ψ⟩ = (1 / √2) (|0,0⟩_S ⊗ |0,0⟩_E + |1,1⟩_S ⊗ |1,1⟩_E)` (Eq. `(599)`). -/
def dfsExampleVec : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ
  | ((0, 0), (0, 0)) => 1 / (Real.sqrt 2 : ℂ)
  | ((1, 1), (1, 1)) => 1 / (Real.sqrt 2 : ℂ)
  | _ => 0

/-- Definitional unfolding of `dfsExampleVec`. -/
theorem dfsExampleVec_def :
    dfsExampleVec = fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
      if p = ((0, 0), (0, 0)) ∨ p = ((1, 1), (1, 1)) then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  ext p; rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

/-- Entrywise evaluation of `dfsExampleVec`. -/
@[simp, grind =]
theorem dfsExampleVec_apply (s e : Fin 2 × Fin 2) :
    dfsExampleVec (s, e) =
      if (s = (0, 0) ∧ e = (0, 0)) ∨ (s = (1, 1) ∧ e = (1, 1))
      then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  rcases s with ⟨a, b⟩; rcases e with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

/-- Expansion of `dfsExampleVec` in terms of single-qubit computational kets `ketZero` and
`ketOne`. -/
theorem dfsExampleVec_eq_ket_sum (s e : Fin 2 × Fin 2) :
    dfsExampleVec (s, e) =
      (1 / (Real.sqrt 2 : ℂ)) *
        ((ketZero s.1 * ketZero s.2) * (ketZero e.1 * ketZero e.2) +
         (ketOne s.1 * ketOne s.2) * (ketOne e.1 * ketOne e.2)) := by
  rcases s with ⟨a, b⟩; rcases e with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Orthonormal basis matrix `V₂` spanning the two-dimensional subspace `span {|0,0⟩, |1,1⟩}`
(line `602`). -/
def dfsSubspaceBasis : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ if (i = (0, 0) ∧ k = 0) ∨ (i = (1, 1) ∧ k = 1) then 1 else 0

/-- Definitional unfolding of `dfsSubspaceBasis`. -/
theorem dfsSubspaceBasis_def :
    dfsSubspaceBasis =
      Matrix.of fun i k ↦ if (i = (0, 0) ∧ k = 0) ∨ (i = (1, 1) ∧ k = 1) then 1 else 0 := by rfl

/-- Entrywise evaluation of `dfsSubspaceBasis`. -/
@[simp, grind =]
theorem dfsSubspaceBasis_apply (i : Fin 2 × Fin 2) (k : Fin 2) :
    dfsSubspaceBasis i k = if (i = (0, 0) ∧ k = 0) ∨ (i = (1, 1) ∧ k = 1) then 1 else 0 := by rfl

/-- `dfsSubspaceBasis` has orthonormal columns (`V₂ᴴ * V₂ = 1`). -/
theorem isOrthonormalCols_dfsSubspaceBasis : IsOrthonormalCols dfsSubspaceBasis := by
  rw [isOrthonormalCols_iff]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply]

private lemma inv_sqrt_two_norm_sq : ‖(1 : ℂ) / (Real.sqrt 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num), one_div]

private lemma inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsq]

/-- The example state `dfsExampleVec` is normalized (`IsUnitVec dfsExampleVec`). -/
theorem isUnitVec_dfsExampleVec : IsUnitVec dfsExampleVec := by
  rw [isUnitVec_iff, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, dfsExampleVec_apply]
  norm_num [inv_sqrt_two_norm_sq]

/-- `CStarMatrix.pureState dfsExampleVec` is a genuine bipartite density matrix. -/
theorem isDensityMatrix_pureState_dfsExampleVec :
    CStarMatrix.IsDensityMatrix (CStarMatrix.pureState dfsExampleVec) :=
  isUnitVec_dfsExampleVec.isDensityMatrix_pureState

/-- Representation of `dfsExampleVec` in the reordered DFS basis `|0̄⟩, |1̄⟩` (Eq. `(653)`). -/
theorem dfsExampleVec_reordered (i j : Fin 4) :
    dfsExampleVec (dfsBasisEquiv.symm i, dfsBasisEquiv.symm j) =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit rank-2 Schmidt decomposition of `dfsExampleVec` with `V_S = V_E = dfsSubspaceBasis`
and Schmidt coefficients `![1 / √2, 1 / √2]`. -/
theorem isSchmidtDecomp_dfsExampleVec :
    IsSchmidtDecomp dfsExampleVec ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]
      dfsSubspaceBasis dfsSubspaceBasis := by
  refine isSchmidtDecomp_iff.mpr
    ⟨isOrthonormalCols_dfsSubspaceBasis, isOrthonormalCols_dfsSubspaceBasis, ?_, ?_⟩
  · intro k
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    fin_cases k <;> simp [hsq]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Matrix.mul_apply]

/-- The Schmidt rank of `dfsExampleVec` is `2`. -/
theorem schmidtRank_dfsExampleVec : schmidtRank dfsExampleVec = 2 := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := bipartiteMatrix dfsExampleVec
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hmulVec (w : Fin 2 × Fin 2 → ℂ) :
      (A *ᵥ w) (0, 0) = (1 / (Real.sqrt 2 : ℂ)) * w (0, 0) ∧
      (A *ᵥ w) (1, 1) = (1 / (Real.sqrt 2 : ℂ)) * w (1, 1) ∧
      (A *ᵥ w) (0, 1) = 0 ∧ (A *ᵥ w) (1, 0) = 0 := by
    simp [A, Matrix.mulVec, dotProduct]
  let e : LinearMap.range A.mulVecLin ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun y ↦ ![y.1 (0, 0), y.1 (1, 1)]
      map_add' := fun y₁ y₂ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c y ↦ by ext k; fin_cases k <;> simp
      invFun := fun u ↦
        ⟨fun i ↦ if i = (0, 0) then u 0 else if i = (1, 1) then u 1 else 0,
         ⟨fun i ↦ if i = (0, 0) then (Real.sqrt 2 : ℂ) * u 0
                  else if i = (1, 1) then (Real.sqrt 2 : ℂ) * u 1 else 0, by
          ext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;>
            simp [A, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hsq]⟩⟩
      left_inv := fun y ↦ by
        rcases y with ⟨v, w, hw⟩; ext ⟨a, b⟩
        have h01 : v (0, 1) = 0 := by rw [← hw]; exact (hmulVec w).2.2.1
        have h10 : v (1, 0) = 0 := by rw [← hw]; exact (hmulVec w).2.2.2
        fin_cases a <;> fin_cases b <;> simp [h01, h10]
      right_inv := fun u ↦ by ext k; fin_cases k <;> simp }
  rw [schmidtRank_def]
  exact (LinearEquiv.finrank_eq e).trans (Module.finrank_fin_fun ℂ)

end BasisAndState

/-! ### Section 2: Kraus Operators, Subspace Blocks, and DFS Channel -/

section KrausAndBlocks

/-- First Kraus operator `Γ₁ = √p |0,0⟩⟨1,1| + √p |1,1⟩⟨0,0| + √p |0,1⟩⟨1,0|` (Eq. `(612)`). -/
def dfsKraus1 (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨ (i = (0, 1) ∧ j = (1, 0))
    then (Real.sqrt p : ℂ) else 0

/-- Definitional unfolding of `dfsKraus1`. -/
theorem dfsKraus1_def (p : ℝ) :
    dfsKraus1 p = Matrix.of fun i j ↦
      if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨ (i = (0, 1) ∧ j = (1, 0))
      then (Real.sqrt p : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `dfsKraus1`. -/
@[simp, grind =]
theorem dfsKraus1_apply (p : ℝ) (i j : Fin 2 × Fin 2) :
    dfsKraus1 p i j =
      if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨ (i = (0, 1) ∧ j = (1, 0))
      then (Real.sqrt p : ℂ) else 0 := by rfl

/-- Second Kraus operator
`Γ₂ = √(1-p) |0,0⟩⟨1,1| + √(1-p) |1,1⟩⟨0,0| + |0,1⟩⟨0,1| + √(1-p) |1,0⟩⟨1,0|`
(Eqs. `(625)`–`(627)`). -/
def dfsKraus2 (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = (0, 1) ∧ j = (0, 1) then 1
    else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨ (i = (1, 0) ∧ j = (1, 0))
    then (Real.sqrt (1 - p) : ℂ) else 0

/-- Definitional unfolding of `dfsKraus2`. -/
theorem dfsKraus2_def (p : ℝ) :
    dfsKraus2 p = Matrix.of fun i j ↦
      if i = (0, 1) ∧ j = (0, 1) then 1
      else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨ (i = (1, 0) ∧ j = (1, 0))
      then (Real.sqrt (1 - p) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `dfsKraus2`. -/
@[simp, grind =]
theorem dfsKraus2_apply (p : ℝ) (i j : Fin 2 × Fin 2) :
    dfsKraus2 p i j =
      if i = (0, 1) ∧ j = (0, 1) then 1
      else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) ∨ (i = (1, 0) ∧ j = (1, 0))
      then (Real.sqrt (1 - p) : ℂ) else 0 := by rfl

/-- Outer-product expression for `dfsKraus1` (Eq. `(612)`). -/
theorem dfsKraus1_eq_ketbra (p : ℝ) :
    dfsKraus1 p =
      (Real.sqrt p : ℂ) • ketbra (Pi.single (0, 0) 1) (Pi.single (1, 1) 1) +
      (Real.sqrt p : ℂ) • ketbra (Pi.single (1, 1) 1) (Pi.single (0, 0) 1) +
      (Real.sqrt p : ℂ) • ketbra (Pi.single (0, 1) 1) (Pi.single (1, 0) 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Outer-product expression for `dfsKraus2` (Eqs. `(625)`–`(627)`). -/
theorem dfsKraus2_eq_ketbra (p : ℝ) :
    dfsKraus2 p =
      (Real.sqrt (1 - p) : ℂ) • ketbra (Pi.single (0, 0) 1) (Pi.single (1, 1) 1) +
      (Real.sqrt (1 - p) : ℂ) • ketbra (Pi.single (1, 1) 1) (Pi.single (0, 0) 1) +
      ketbra (Pi.single (0, 1) 1) (Pi.single (0, 1) 1) +
      (Real.sqrt (1 - p) : ℂ) • ketbra (Pi.single (1, 0) 1) (Pi.single (1, 0) 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

/-- Explicit `4 × 4` matrix of `dfsKraus1` in the computational basis (Eqs. `(614)`–`(619)`). -/
theorem dfsKraus1_computationalMatrix (p : ℝ) :
    (dfsKraus1 p).submatrix computationalBasisEquiv.symm computationalBasisEquiv.symm =
      ![![0, 0, 0, (Real.sqrt p : ℂ)],
        ![0, 0, (Real.sqrt p : ℂ), 0],
        ![0, 0, 0, 0],
        ![(Real.sqrt p : ℂ), 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix of `dfsKraus2` in the computational basis (Eqs. `(629)`–`(633)`). -/
theorem dfsKraus2_computationalMatrix (p : ℝ) :
    (dfsKraus2 p).submatrix computationalBasisEquiv.symm computationalBasisEquiv.symm =
      ![![0, 0, 0, (Real.sqrt (1 - p) : ℂ)],
        ![0, 1, 0, 0],
        ![0, 0, (Real.sqrt (1 - p) : ℂ), 0],
        ![(Real.sqrt (1 - p) : ℂ), 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Pauli-`X` operator on the 2-dimensional subspace `span {|0̄⟩, |1̄⟩}` (Eq. `(664)`). -/
def subspacePauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, 1], ![1, 0]]

/-- Definitional unfolding of `subspacePauliX`. -/
theorem subspacePauliX_def : subspacePauliX = ![![0, 1], ![1, 0]] := by rfl

/-- Entrywise evaluation of `subspacePauliX`. -/
@[simp, grind =]
theorem subspacePauliX_apply (i j : Fin 2) :
    subspacePauliX i j = if i ≠ j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [subspacePauliX_def]

/-- `subspacePauliX` equals `|0̄⟩⟨1̄| + |1̄⟩⟨0̄|` (Eq. `(664)`). -/
theorem subspacePauliX_eq_ketbra :
    subspacePauliX =
      ketbra (Pi.single 0 1) (Pi.single 1 1) + ketbra (Pi.single 1 1) (Pi.single 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `subspacePauliX` is Hermitian (`Xᴴ = X`). -/
@[simp]
theorem subspacePauliX_conjTranspose : subspacePauliXᴴ = subspacePauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `subspacePauliX` is involutive (`X * X = 1`). -/
@[simp]
theorem subspacePauliX_mul_self : subspacePauliX * subspacePauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `subspacePauliX` belongs to the `2 × 2` unitary group. -/
theorem subspacePauliX_mem_unitaryGroup : subspacePauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, subspacePauliX_conjTranspose,
    subspacePauliX_mul_self]

/-- First amplitude-damping Kraus operator `γ₁` on `span {|2̄⟩, |3̄⟩}` (Eq. `(669)`). -/
def ampDamp1 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, (Real.sqrt p : ℂ)], ![0, 0]]

/-- Definitional unfolding of `ampDamp1`. -/
theorem ampDamp1_def (p : ℝ) : ampDamp1 p = ![![0, (Real.sqrt p : ℂ)], ![0, 0]] := by rfl

/-- Entrywise evaluation of `ampDamp1`. -/
@[simp, grind =]
theorem ampDamp1_apply (p : ℝ) (i j : Fin 2) :
    ampDamp1 p i j = if i = 0 ∧ j = 1 then (Real.sqrt p : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ampDamp1_def]

/-- Second amplitude-damping Kraus operator `γ₂` on `span {|2̄⟩, |3̄⟩}` (Eq. `(670)`). -/
def ampDamp2 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 0], ![0, (Real.sqrt (1 - p) : ℂ)]]

/-- Definitional unfolding of `ampDamp2`. -/
theorem ampDamp2_def (p : ℝ) :
    ampDamp2 p = ![![1, 0], ![0, (Real.sqrt (1 - p) : ℂ)]] := by rfl

/-- Entrywise evaluation of `ampDamp2`. -/
@[simp, grind =]
theorem ampDamp2_apply (p : ℝ) (i j : Fin 2) :
    ampDamp2 p i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then (Real.sqrt (1 - p) : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ampDamp2_def]

private lemma sqrt_mul_sqrt {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private lemma star_sqrt_mul_sqrt {r : ℝ} (hr : 0 ≤ r) :
    star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, sqrt_mul_sqrt hr]

/-- Amplitude-damping Kraus completeness relation `γ₁ᴴ γ₁ + γ₂ᴴ γ₂ = 1` for `0 ≤ p ≤ 1`. -/
theorem ampDamp_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ampDamp1 p)ᴴ * ampDamp1 p + (ampDamp2 p)ᴴ * ampDamp2 p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, sqrt_mul_sqrt hp0, sqrt_mul_sqrt (sub_nonneg.mpr hp1)]

private lemma finSumFinEquiv_symm_0 :
    finSumFinEquiv.symm (0 : Fin 4) = (Sum.inl 0 : Fin 2 ⊕ Fin 2) := by decide

private lemma finSumFinEquiv_symm_1 :
    finSumFinEquiv.symm (1 : Fin 4) = (Sum.inl 1 : Fin 2 ⊕ Fin 2) := by decide

private lemma finSumFinEquiv_symm_2 :
    finSumFinEquiv.symm (2 : Fin 4) = (Sum.inr 0 : Fin 2 ⊕ Fin 2) := by decide

private lemma finSumFinEquiv_symm_3 :
    finSumFinEquiv.symm (3 : Fin 4) = (Sum.inr 1 : Fin 2 ⊕ Fin 2) := by decide

/-- Direct-sum block form of `Γ₁` in the reordered DFS basis: `Γ₁ = (√p X) ⊕ γ₁`
(Eq. `(676)`). -/
theorem dfsKraus1_directSum_eq (p : ℝ) :
    (dfsKraus1 p).submatrix dfsBasisEquiv.symm dfsBasisEquiv.symm =
      (Matrix.fromBlocks ((Real.sqrt p : ℂ) • subspacePauliX) 0 0 (ampDamp1 p)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, finSumFinEquiv_symm_0, finSumFinEquiv_symm_1,
      finSumFinEquiv_symm_2, finSumFinEquiv_symm_3]

/-- Direct-sum block form of `Γ₂` in the reordered DFS basis: `Γ₂ = (√(1-p) X) ⊕ γ₂`
(Eq. `(677)`). -/
theorem dfsKraus2_directSum_eq (p : ℝ) :
    (dfsKraus2 p).submatrix dfsBasisEquiv.symm dfsBasisEquiv.symm =
      (Matrix.fromBlocks ((Real.sqrt (1 - p) : ℂ) • subspacePauliX) 0 0 (ampDamp2 p)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, finSumFinEquiv_symm_0, finSumFinEquiv_symm_1,
      finSumFinEquiv_symm_2, finSumFinEquiv_symm_3]

/-- Combined direct-sum block form of `(Γ₁, Γ₂)` in the reordered DFS basis
(Eqs. `(674)`–`(678)`). -/
theorem dfsKraus_directSum_eq (p : ℝ) :
    (dfsKraus1 p).submatrix dfsBasisEquiv.symm dfsBasisEquiv.symm =
      (Matrix.fromBlocks ((Real.sqrt p : ℂ) • subspacePauliX) 0 0 (ampDamp1 p)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm ∧
    (dfsKraus2 p).submatrix dfsBasisEquiv.symm dfsBasisEquiv.symm =
      (Matrix.fromBlocks ((Real.sqrt (1 - p) : ℂ) • subspacePauliX) 0 0 (ampDamp2 p)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
  ⟨dfsKraus1_directSum_eq p, dfsKraus2_directSum_eq p⟩

/-- Kraus completeness relation `Γ₁ᴴ Γ₁ + Γ₂ᴴ Γ₂ = 1` for `0 ≤ p ≤ 1`. -/
theorem dfsKraus_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (dfsKraus1 p)ᴴ * dfsKraus1 p + (dfsKraus2 p)ᴴ * dfsKraus2 p = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, sqrt_mul_sqrt hp0, sqrt_mul_sqrt (sub_nonneg.mpr hp1)]

/-- The two-element Kraus family `![dfsKraus1 p, dfsKraus2 p]` indexed by `Fin 2`. -/
def dfsKrausFamily (p : ℝ) : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![dfsKraus1 p, dfsKraus2 p]

/-- Definitional unfolding of `dfsKrausFamily`. -/
theorem dfsKrausFamily_def (p : ℝ) : dfsKrausFamily p = ![dfsKraus1 p, dfsKraus2 p] := by rfl

/-- Evaluation of `dfsKrausFamily` at index `0` and `1`. -/
@[simp, grind =]
theorem dfsKrausFamily_apply (p : ℝ) (μ : Fin 2) :
    dfsKrausFamily p μ = if μ = 0 then dfsKraus1 p else dfsKraus2 p := by
  fin_cases μ <;> rfl

/-- Completeness of `dfsKrausFamily p` (`∑ μ, Γ_μᴴ Γ_μ = 1`) for `0 ≤ p ≤ 1`. -/
theorem dfsKrausFamily_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ μ : Fin 2, (dfsKrausFamily p μ)ᴴ * dfsKrausFamily p μ = 1 := by
  rw [Fin.sum_univ_two]
  simpa [dfsKrausFamily_apply] using dfsKraus_complete hp0 hp1

/-- The example quantum channel `Φ(X) = Γ₁ X Γ₁ᴴ + Γ₂ X Γ₂ᴴ` for `p ∈ (0, 1)` (Eq. `(607)`). -/
def dfsChannel (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    QuantumChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  schrodingerKrausQuantumChannel (dfsKrausFamily p) (dfsKrausFamily_complete hp0.le hp1.le)

/-- Definitional unfolding of `dfsChannel`. -/
theorem dfsChannel_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    dfsChannel p hp0 hp1 =
      schrodingerKrausQuantumChannel (dfsKrausFamily p) (dfsKrausFamily_complete hp0.le hp1.le) :=
  by rfl

/-- Evaluation of `dfsChannel p hp0 hp1` on a matrix `X` (Eq. `(607)`). -/
@[simp, grind =]
theorem dfsChannel_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (X : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    dfsChannel p hp0 hp1 X =
      CStarMatrix.ofMatrix
        (dfsKraus1 p * CStarMatrix.ofMatrix.symm X * (dfsKraus1 p)ᴴ +
         dfsKraus2 p * CStarMatrix.ofMatrix.symm X * (dfsKraus2 p)ᴴ) := by
  rw [dfsChannel_def, schrodingerKrausQuantumChannel_apply, Fin.sum_univ_two]
  simp [dfsKrausFamily_apply]

private lemma compProj_dfsSubspaceBasis_eq :
    compProj dfsSubspaceBasis =
      Matrix.of fun i j ↦
        if (i = (0, 1) ∧ j = (0, 1)) ∨ (i = (1, 0) ∧ j = (1, 0)) then 1 else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [compProj_def, subspaceProj_def, Matrix.mul_apply]

private lemma compProj_mul_dfsKraus1 (p : ℝ) :
    compProj dfsSubspaceBasis * dfsKraus1 p * compProj dfsSubspaceBasis =
      Matrix.of fun i j ↦ if i = (0, 1) ∧ j = (1, 0) then (Real.sqrt p : ℂ) else 0 := by
  rw [compProj_dfsSubspaceBasis_eq]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma compProj_mul_dfsKraus2 (p : ℝ) :
    compProj dfsSubspaceBasis * dfsKraus2 p * compProj dfsSubspaceBasis =
      Matrix.of fun i j ↦
        if i = (0, 1) ∧ j = (0, 1) then 1
        else if i = (1, 0) ∧ j = (1, 0) then (Real.sqrt (1 - p) : ℂ) else 0 := by
  rw [compProj_dfsSubspaceBasis_eq]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- `dfsKrausFamily p` satisfies the literal direct-sum DFS Kraus condition
`IsDirectSumDFSKraus dfsSubspaceBasis (dfsKrausFamily p)`. -/
theorem isDirectSumDFSKraus_dfsExample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IsDirectSumDFSKraus dfsSubspaceBasis (dfsKrausFamily p) := by
  rw [isDirectSumDFSKraus_def]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨subspacePauliX, subspacePauliX_mem_unitaryGroup⟩
  let q : Fin 2 → ℝ := ![p, 1 - p]
  refine ⟨U, q, ?_, ?_, ?_, ?_⟩
  · intro μ
    fin_cases μ
    · exact ⟨hp0, hp1.le⟩
    · exact ⟨sub_pos.mpr hp1, sub_le_self 1 hp0.le⟩
  · simp [q, Fin.sum_univ_two]
  · intro μ
    fin_cases μ <;> refine ⟨?_, ?_, ?_⟩ <;> first
      | (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          simp [subspaceProj_def, compProj_dfsSubspaceBasis_eq, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two])
      | (ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, q, Matrix.mul_apply, Fintype.sum_prod_type])
  · rw [Fin.sum_univ_two]
    simp only [dfsKrausFamily_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [compProj_mul_dfsKraus1, compProj_mul_dfsKraus2, compProj_dfsSubspaceBasis_eq]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.mul_apply, sqrt_mul_sqrt hp0.le, sqrt_mul_sqrt (sub_nonneg.mpr hp1.le)]

/-- `dfsChannel p hp0 hp1` is a literal DFS operation on `dfsSubspaceBasis`. -/
theorem isLiteralDFSOperation_dfsExample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IsLiteralDFSOperation (dfsChannel p hp0 hp1) dfsSubspaceBasis := by
  rw [isLiteralDFSOperation_def]
  exact ⟨2, dfsKrausFamily p, dfsKrausFamily_complete hp0.le hp1.le,
    dfsChannel_def p hp0 hp1, isDirectSumDFSKraus_dfsExample p hp0 hp1⟩

private lemma dfsKraus1_mul_subspaceBasis (p : ℝ) :
    dfsKraus1 p * dfsSubspaceBasis = (Real.sqrt p : ℂ) • (dfsSubspaceBasis * subspacePauliX) := by
  ext ⟨a, b⟩ j; fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma dfsKraus2_mul_subspaceBasis (p : ℝ) :
    dfsKraus2 p * dfsSubspaceBasis =
      (Real.sqrt (1 - p) : ℂ) • (dfsSubspaceBasis * subspacePauliX) := by
  ext ⟨a, b⟩ j; fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma conj_subspace_mul_eq (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (r : ℝ)
    (hr : 0 ≤ r)
    (hL : K * dfsSubspaceBasis = (Real.sqrt r : ℂ) • (dfsSubspaceBasis * subspacePauliX))
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    K * (dfsSubspaceBasis * A * dfsSubspaceBasisᴴ) * Kᴴ =
      (r : ℂ) • (dfsSubspaceBasis * (subspacePauliX * A * subspacePauliXᴴ) *
        dfsSubspaceBasisᴴ) := by
  have hR : dfsSubspaceBasisᴴ * Kᴴ =
      star (Real.sqrt r : ℂ) • (subspacePauliXᴴ * dfsSubspaceBasisᴴ) := by
    calc dfsSubspaceBasisᴴ * Kᴴ = (K * dfsSubspaceBasis)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = ((Real.sqrt r : ℂ) • (dfsSubspaceBasis * subspacePauliX))ᴴ := by rw [hL]
      _ = star (Real.sqrt r : ℂ) • (subspacePauliXᴴ * dfsSubspaceBasisᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  calc K * (dfsSubspaceBasis * A * dfsSubspaceBasisᴴ) * Kᴴ
      = (K * dfsSubspaceBasis) * A * (dfsSubspaceBasisᴴ * Kᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = ((Real.sqrt r : ℂ) • (dfsSubspaceBasis * subspacePauliX)) * A *
          (star (Real.sqrt r : ℂ) • (subspacePauliXᴴ * dfsSubspaceBasisᴴ)) := by rw [hL, hR]
    _ = (star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) •
          (dfsSubspaceBasis * (subspacePauliX * A * subspacePauliXᴴ) * dfsSubspaceBasisᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (r : ℂ) •
          (dfsSubspaceBasis * (subspacePauliX * A * subspacePauliXᴴ) * dfsSubspaceBasisᴴ) := by
        rw [star_sqrt_mul_sqrt hr]

/-- `dfsChannel p hp0 hp1` acts on `dfsSubspaceBasis * A * dfsSubspaceBasisᴴ` via conjugation by
`subspacePauliX`. -/
theorem dfsChannel_subspace_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    dfsChannel p hp0 hp1 (CStarMatrix.ofMatrix (dfsSubspaceBasis * A * dfsSubspaceBasisᴴ)) =
      CStarMatrix.ofMatrix
        (dfsSubspaceBasis * (subspacePauliX * A * subspacePauliXᴴ) * dfsSubspaceBasisᴴ) := by
  have h1 := conj_subspace_mul_eq (dfsKraus1 p) p hp0.le (dfsKraus1_mul_subspaceBasis p) A
  have h2 := conj_subspace_mul_eq (dfsKraus2 p) (1 - p) (sub_nonneg.mpr hp1.le)
    (dfsKraus2_mul_subspaceBasis p) A
  rw [dfsChannel_apply, Equiv.symm_apply_apply, h1, h2, ← add_smul, ← Complex.ofReal_add,
    add_sub_cancel, Complex.ofReal_one, one_smul]

/-- `dfsChannel p hp0 hp1` acts unitarily (specifically as `subspacePauliX`) on the subspace
spanned by `dfsSubspaceBasis`. -/
theorem actsUnitarilyOnSubspace_dfsExample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ActsUnitarilyOnSubspace (dfsChannel p hp0 hp1) dfsSubspaceBasis := by
  rw [actsUnitarilyOnSubspace_def]
  exact ⟨⟨subspacePauliX, subspacePauliX_mem_unitaryGroup⟩, dfsChannel_subspace_eq p hp0 hp1⟩

end KrausAndBlocks

/-! ### Section 3: Envariance Verification and Non-Unitarity Witness -/

section EnvarianceAndNonUnitarity

/-- Intermediate flipped entangled state `(1 / √2)(|1,1⟩_S ⊗ |0,0⟩_E + |0,0⟩_S ⊗ |1,1⟩_E)`
appearing after applying `Φ_S ⊗ I_E` or `I_S ⊗ Φ_E` to `|ψ⟩` (lines `689`–`699`). -/
def dfsFlippedVec : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ
  | ((1, 1), (0, 0)) => 1 / (Real.sqrt 2 : ℂ)
  | ((0, 0), (1, 1)) => 1 / (Real.sqrt 2 : ℂ)
  | _ => 0

/-- Entrywise evaluation of `dfsFlippedVec`. -/
@[simp, grind =]
theorem dfsFlippedVec_apply (s e : Fin 2 × Fin 2) :
    dfsFlippedVec (s, e) =
      if (s = (1, 1) ∧ e = (0, 0)) ∨ (s = (0, 0) ∧ e = (1, 1))
      then 1 / (Real.sqrt 2 : ℂ) else 0 := by
  rcases s with ⟨a, b⟩; rcases e with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private lemma single_subspace_eq (i j : Fin 2) :
    Matrix.single (if i = 0 then ((0, 0) : Fin 2 × Fin 2) else (1, 1))
      (if j = 0 then ((0, 0) : Fin 2 × Fin 2) else (1, 1)) (1 : ℂ) =
      dfsSubspaceBasis * Matrix.single i j (1 : ℂ) * dfsSubspaceBasisᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> simp [Matrix.mul_apply]

private lemma pauliX_conj_single (i j : Fin 2) :
    subspacePauliX * Matrix.single i j (1 : ℂ) * subspacePauliXᴴ =
      Matrix.single (1 - i) (1 - j) (1 : ℂ) := by
  ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

private lemma dfsChannel_subspace_single (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i j : Fin 2) :
    CStarMatrix.ofMatrix.symm
      (dfsChannel p hp0 hp1
        (CStarMatrix.ofMatrix
          (Matrix.single (if i = 0 then ((0, 0) : Fin 2 × Fin 2) else (1, 1))
            (if j = 0 then ((0, 0) : Fin 2 × Fin 2) else (1, 1)) (1 : ℂ)))) =
      Matrix.single (if i = 0 then ((1, 1) : Fin 2 × Fin 2) else (0, 0))
        (if j = 0 then ((1, 1) : Fin 2 × Fin 2) else (0, 0)) (1 : ℂ) := by
  have h :
      dfsChannel p hp0 hp1
        (CStarMatrix.ofMatrix (dfsSubspaceBasis * Matrix.single i j (1 : ℂ) * dfsSubspaceBasisᴴ)) =
        CStarMatrix.ofMatrix
          (dfsSubspaceBasis * Matrix.single (1 - i) (1 - j) (1 : ℂ) * dfsSubspaceBasisᴴ) := by
    rw [dfsChannel_subspace_eq, pauliX_conj_single]
  rw [single_subspace_eq]
  have h' := congrArg CStarMatrix.ofMatrix.symm h
  rw [Equiv.symm_apply_apply] at h'
  rw [h', ← single_subspace_eq]
  fin_cases i <;> fin_cases j <;> rfl

private lemma dfsChannel_symm_E00 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    CStarMatrix.ofMatrix.symm
      (dfsChannel p hp0 hp1 (CStarMatrix.ofMatrix (Matrix.single (0, 0) (0, 0) 1))) =
      Matrix.single (1, 1) (1, 1) 1 := by
  simpa using dfsChannel_subspace_single p hp0 hp1 0 0

private lemma dfsChannel_symm_E01 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    CStarMatrix.ofMatrix.symm
      (dfsChannel p hp0 hp1 (CStarMatrix.ofMatrix (Matrix.single (0, 0) (1, 1) 1))) =
      Matrix.single (1, 1) (0, 0) 1 := by
  simpa using dfsChannel_subspace_single p hp0 hp1 0 1

private lemma dfsChannel_symm_E10 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    CStarMatrix.ofMatrix.symm
      (dfsChannel p hp0 hp1 (CStarMatrix.ofMatrix (Matrix.single (1, 1) (0, 0) 1))) =
      Matrix.single (0, 0) (1, 1) 1 := by
  simpa using dfsChannel_subspace_single p hp0 hp1 1 0

private lemma dfsChannel_symm_E11 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    CStarMatrix.ofMatrix.symm
      (dfsChannel p hp0 hp1 (CStarMatrix.ofMatrix (Matrix.single (1, 1) (1, 1) 1))) =
      Matrix.single (0, 0) (0, 0) 1 := by
  simpa using dfsChannel_subspace_single p hp0 hp1 1 1

private lemma pureState_dfsExampleVec_eq_kronecker :
    CStarMatrix.pureState dfsExampleVec =
      (1 / 2 : ℂ) • (
        CStarMatrix.ofMatrix (Matrix.single (0, 0) (0, 0) 1 ⊗ₖ Matrix.single (0, 0) (0, 0) 1) +
        CStarMatrix.ofMatrix (Matrix.single (0, 0) (1, 1) 1 ⊗ₖ Matrix.single (0, 0) (1, 1) 1) +
        CStarMatrix.ofMatrix (Matrix.single (1, 1) (0, 0) 1 ⊗ₖ Matrix.single (1, 1) (0, 0) 1) +
        CStarMatrix.ofMatrix (Matrix.single (1, 1) (1, 1) 1 ⊗ₖ Matrix.single (1, 1) (1, 1) 1)) := by
  apply CStarMatrix.ext
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;>
    simp [CStarMatrix.ofMatrix_apply, CStarMatrix.smul_apply, inv_sqrt_two_mul_self]

private lemma pureState_dfsFlippedVec_eq_kronecker :
    CStarMatrix.pureState dfsFlippedVec =
      (1 / 2 : ℂ) • (
        CStarMatrix.ofMatrix (Matrix.single (1, 1) (1, 1) 1 ⊗ₖ Matrix.single (0, 0) (0, 0) 1) +
        CStarMatrix.ofMatrix (Matrix.single (1, 1) (0, 0) 1 ⊗ₖ Matrix.single (0, 0) (1, 1) 1) +
        CStarMatrix.ofMatrix (Matrix.single (0, 0) (1, 1) 1 ⊗ₖ Matrix.single (1, 1) (0, 0) 1) +
        CStarMatrix.ofMatrix (Matrix.single (0, 0) (0, 0) 1 ⊗ₖ Matrix.single (1, 1) (1, 1) 1)) := by
  apply CStarMatrix.ext
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> fin_cases d' <;>
    simp [CStarMatrix.ofMatrix_apply, CStarMatrix.smul_apply, inv_sqrt_two_mul_self]

/-- Intermediate state under `Φ_S ⊗ I_E`: `(Φ_S ⊗ I_E)(|ψ⟩⟨ψ|) = |φ⟩⟨φ|` (line `689`). -/
theorem intermediateLeft_dfsExample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    intermediateLeft (CStarMatrix.pureState dfsExampleVec) (dfsChannel p hp0 hp1) =
      CStarMatrix.pureState dfsFlippedVec := by
  rw [intermediateLeft_def, pureState_dfsExampleVec_eq_kronecker,
    pureState_dfsFlippedVec_eq_kronecker, map_smul, map_add, map_add, map_add]
  simp only [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
    Equiv.symm_apply_apply, dfsChannel_symm_E00, dfsChannel_symm_E01, dfsChannel_symm_E10,
    dfsChannel_symm_E11]

/-- Intermediate state under `I_S ⊗ Φ_E`: `(I_S ⊗ Φ_E)(|ψ⟩⟨ψ|) = |φ⟩⟨φ|` (line `699`). -/
theorem intermediateRight_dfsExample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    intermediateRight (CStarMatrix.pureState dfsExampleVec) (dfsChannel p hp0 hp1) =
      CStarMatrix.pureState dfsFlippedVec := by
  rw [intermediateRight_def, pureState_dfsExampleVec_eq_kronecker,
    pureState_dfsFlippedVec_eq_kronecker, map_smul, map_add, map_add, map_add]
  simp only [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
    Equiv.symm_apply_apply, dfsChannel_symm_E00, dfsChannel_symm_E01, dfsChannel_symm_E10,
    dfsChannel_symm_E11]
  abel_nf

/-- Main envariance property (Eq. `(638)`, `\label{app:eq:recover}`):
`(Φ_S ⊗ Φ_E)(|ψ⟩⟨ψ|) = |ψ⟩⟨ψ|` for `Φ_S = Φ_E = dfsChannel p hp0 hp1`. -/
theorem isEnvariancePair_dfsExample (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IsEnvariancePair (CStarMatrix.pureState dfsExampleVec)
      (dfsChannel p hp0 hp1) (dfsChannel p hp0 hp1) := by
  rw [isEnvariancePair_iff_comp, QuantumChannel.comp_apply, ← intermediateRight_def,
    intermediateRight_dfsExample, pureState_dfsFlippedVec_eq_kronecker,
    pureState_dfsExampleVec_eq_kronecker, map_smul, map_add, map_add, map_add]
  simp only [QuantumChannel.kronecker_ofMatrix_kronecker, QuantumChannel.id_apply,
    Equiv.symm_apply_apply, dfsChannel_symm_E00, dfsChannel_symm_E01, dfsChannel_symm_E10,
    dfsChannel_symm_E11]

/-- Action of `dfsChannel p hp0 hp1` on the complementary-subspace pure state `|1,0⟩⟨1,0|`,
producing the mixed state `p |0,1⟩⟨0,1| + (1 - p) |1,0⟩⟨1,0|`. -/
theorem dfsChannel_stdBasis_one_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    dfsChannel p hp0 hp1 (CStarMatrix.stdBasis (1, 0) (1, 0)) =
      (p : ℂ) • CStarMatrix.stdBasis (0, 1) (0, 1) +
      ((1 - p : ℝ) : ℂ) • CStarMatrix.stdBasis (1, 0) (1, 0) := by
  rw [dfsChannel_apply]
  apply CStarMatrix.ext
  intro ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [CStarMatrix.stdBasis_def, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      sqrt_mul_sqrt hp0.le, sqrt_mul_sqrt (sub_nonneg.mpr hp1.le)]

/-- Purity of the output `dfsChannel p hp0 hp1 (|1,0⟩⟨1,0|)` equals `p² + (1 - p)² < 1`. -/
theorem purity_dfsChannel_stdBasis_one_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (CStarMatrix.ofMatrix.symm
      (dfsChannel p hp0 hp1 (CStarMatrix.stdBasis (1, 0) (1, 0)))).purity =
      p ^ 2 + (1 - p) ^ 2 := by
  rw [dfsChannel_stdBasis_one_zero, Matrix.purity_def]
  let S01 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.single (0, 1) (0, 1) 1
  let S10 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.single (1, 0) (1, 0) 1
  have hM :
      CStarMatrix.ofMatrix.symm
        ((p : ℂ) • CStarMatrix.stdBasis ((0, 1) : Fin 2 × Fin 2) (0, 1) +
         ((1 - p : ℝ) : ℂ) • CStarMatrix.stdBasis ((1, 0) : Fin 2 × Fin 2) (1, 0)) =
        (p : ℂ) • S01 + ((1 - p : ℝ) : ℂ) • S10 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [S01, S10, CStarMatrix.stdBasis_def]
  rw [hM]
  have htr :
      (((p : ℂ) • S01 + ((1 - p : ℝ) : ℂ) • S10) *
       ((p : ℂ) • S01 + ((1 - p : ℝ) : ℂ) • S10)).trace =
        ((p ^ 2 + (1 - p) ^ 2 : ℝ) : ℂ) := by
    simp [S01, S10, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [htr, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Non-unitarity witness: for `p ∈ (0, 1)`, `dfsChannel p hp0 hp1` is not a unitary channel. -/
theorem not_unitary_dfsChannel (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ,
      dfsChannel p hp0 hp1 = unitaryQuantumChannel U := by
  rintro ⟨U, hU⟩
  let X : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := CStarMatrix.stdBasis (1, 0) (1, 0)
  have hpur_dfs : (CStarMatrix.ofMatrix.symm (dfsChannel p hp0 hp1 X)).purity =
      p ^ 2 + (1 - p) ^ 2 := purity_dfsChannel_stdBasis_one_zero p hp0 hp1
  have hpur_u : (CStarMatrix.ofMatrix.symm (unitaryQuantumChannel U X)).purity = 1 := by
    rw [unitaryQuantumChannel_apply, Equiv.symm_apply_apply]
    have hX : CStarMatrix.ofMatrix.symm X = Matrix.single (1, 0) (1, 0) (1 : ℂ) := by
      simp [X, CStarMatrix.stdBasis_def]
    have hX2 : CStarMatrix.ofMatrix.symm X * CStarMatrix.ofMatrix.symm X =
        CStarMatrix.ofMatrix.symm X := by
      rw [hX]
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hXtr : (CStarMatrix.ofMatrix.symm X).trace = 1 := by
      rw [hX]
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.single_apply]
      norm_num
    have hUU : (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ *
        (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp U.2
    let Y := (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * CStarMatrix.ofMatrix.symm X *
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ
    have hY2 : Y * Y = Y := by
      calc Y * Y
          = (U : Matrix _ _ ℂ) * CStarMatrix.ofMatrix.symm X *
              ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) *
              CStarMatrix.ofMatrix.symm X * (U : Matrix _ _ ℂ)ᴴ := by
            simp only [Y, Matrix.mul_assoc]
        _ = (U : Matrix _ _ ℂ) *
              (CStarMatrix.ofMatrix.symm X * CStarMatrix.ofMatrix.symm X) *
              (U : Matrix _ _ ℂ)ᴴ := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Y := by rw [hX2]
    have hYtr : Y.trace = 1 := by
      calc Y.trace
          = ((U : Matrix _ _ ℂ) * CStarMatrix.ofMatrix.symm X *
              (U : Matrix _ _ ℂ)ᴴ).trace := rfl
        _ = ((U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * CStarMatrix.ofMatrix.symm X)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * CStarMatrix.ofMatrix.symm X).trace := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.one_mul, hXtr]
    rw [Matrix.purity_def, hY2, hYtr]
    simp
  have heq : p ^ 2 + (1 - p) ^ 2 = 1 := by
    rw [← hpur_dfs, hU, hpur_u]
  nlinarith

end EnvarianceAndNonUnitarity

end Papers.arxiv_2503_10400
