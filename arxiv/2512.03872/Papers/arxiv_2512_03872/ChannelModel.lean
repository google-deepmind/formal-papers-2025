module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Movable
   Signals with Dual-Polarized Fixed Intelligent Surfaces: Beyond Diagonal Reflection Matrices",
   arXiv:2512.03872 (v1), https://arxiv.org/abs/2512.03872. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Dual-Polarized RIS/FIS-Aided Channel Model and General Received-Power Bounds

This module formalizes the dual-polarized line-of-sight (LoS) channel model, received-power
objective with structural scattering, general diagonal RIS (D-RIS) and beyond-diagonal RIS
(BD-RIS) upper bounds and attainability, and LoS inner-product alignment at the optimal
wavelength for movable signals with fixed intelligent surfaces (FIS).

## Main declarations

- `Polarization`: vertical or horizontal antenna polarization.
- `polarizationVecRx`, `polarizationVecTx`: receiver and transmitter polarization vectors
  capturing the inverse cross-polar discrimination (XPD) parameter `χ`.
- `losChannelRx`, `losChannelTx`: uniform linear array (ULA) far-field LoS channel vectors.
- `dualPolChannelRx`, `dualPolChannelTx`: Kronecker-product dual-polarized channel vectors.
- `receivedPower`: SISO received power `‖(hR * Θ * hT - hR * hT) 0 0‖ ^ 2` with structural
  specular reflection.
- `IsDiagonalPhaseMatrix`: diagonal unit-modulus phase-shift reflection matrices.
- `receivedPower_le_drisBound`, `drisOptimalMatrix`, `receivedPower_drisOptimalMatrix`:
  general D-RIS upper bound and closed-form optimal phase shifts.
- `receivedPower_le_bdrisBound`, `exists_unitary_receivedPower_eq_bdrisBound`:
  general BD-RIS upper bound over unitary matrices and achievability via generalized
  Householder reflections.
- `optimalWavelength`, `losChannel_inner_norm_le`,
  `losChannel_inner_norm_eq_of_optimalWavelength`, `losChannel_inner_norm_eq_of_sin_add_eq_zero`:
  LoS inner-product upper bound and constructive wavelength alignment.

## Source correspondence

- `main.tex` (`arXiv:2512.03872v2`), Section II (`eq:hRhT`,
  `eq:gR`, `eq:gT`, `eq:PR`), Section III (`eq:PR-DRIS`, `eq:PR-BDRIS`, `eq:f`), and
  Section IV.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03872

open Complex Matrix

/-- Antenna polarization state (vertical or horizontal) in a dual-polarized system. -/
inductive Polarization
  | vertical
  | horizontal
  deriving DecidableEq, Repr

/-- Receiver polarization row vector `p_R ∈ ℂ^{1 × 2}` capturing power imbalance `χ`
(inverse cross-polar discrimination). -/
@[expose] noncomputable def polarizationVecRx (pol : Polarization) (χ : ℝ) :
    Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun (_ : Fin 1) (i : Fin 2) ↦
    match pol, i with
    | .vertical, 0 => 1
    | .vertical, 1 => (Real.sqrt χ : ℂ)
    | .horizontal, 0 => (Real.sqrt χ : ℂ)
    | .horizontal, 1 => 1

theorem polarizationVecRx_def (pol : Polarization) (χ : ℝ) :
    polarizationVecRx pol χ =
      Matrix.of fun (_ : Fin 1) (i : Fin 2) ↦
        match pol, i with
        | .vertical, 0 => 1
        | .vertical, 1 => (Real.sqrt χ : ℂ)
        | .horizontal, 0 => (Real.sqrt χ : ℂ)
        | .horizontal, 1 => 1 := rfl

@[simp]
theorem polarizationVecRx_vertical_zero (χ : ℝ) :
    polarizationVecRx .vertical χ 0 0 = 1 := rfl

@[simp]
theorem polarizationVecRx_vertical_one (χ : ℝ) :
    polarizationVecRx .vertical χ 0 1 = (Real.sqrt χ : ℂ) := rfl

@[simp]
theorem polarizationVecRx_horizontal_zero (χ : ℝ) :
    polarizationVecRx .horizontal χ 0 0 = (Real.sqrt χ : ℂ) := rfl

@[simp]
theorem polarizationVecRx_horizontal_one (χ : ℝ) :
    polarizationVecRx .horizontal χ 0 1 = 1 := rfl

/-- Transmitter polarization column vector `p_T ∈ ℂ^{2 × 1}` capturing power imbalance `χ`
(inverse cross-polar discrimination). -/
@[expose] noncomputable def polarizationVecTx (pol : Polarization) (χ : ℝ) :
    Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
    match pol, i with
    | .vertical, 0 => 1
    | .vertical, 1 => (Real.sqrt χ : ℂ)
    | .horizontal, 0 => (Real.sqrt χ : ℂ)
    | .horizontal, 1 => 1

theorem polarizationVecTx_def (pol : Polarization) (χ : ℝ) :
    polarizationVecTx pol χ =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        match pol, i with
        | .vertical, 0 => 1
        | .vertical, 1 => (Real.sqrt χ : ℂ)
        | .horizontal, 0 => (Real.sqrt χ : ℂ)
        | .horizontal, 1 => 1 := rfl

@[simp]
theorem polarizationVecTx_vertical_zero (χ : ℝ) :
    polarizationVecTx .vertical χ 0 0 = 1 := rfl

@[simp]
theorem polarizationVecTx_vertical_one (χ : ℝ) :
    polarizationVecTx .vertical χ 1 0 = (Real.sqrt χ : ℂ) := rfl

@[simp]
theorem polarizationVecTx_horizontal_zero (χ : ℝ) :
    polarizationVecTx .horizontal χ 0 0 = (Real.sqrt χ : ℂ) := rfl

@[simp]
theorem polarizationVecTx_horizontal_one (χ : ℝ) :
    polarizationVecTx .horizontal χ 1 0 = 1 := rfl

/-- Uni-polarized far-field LoS channel row vector `g_R ∈ ℂ^{1 × M}` between an `M`-element
uniform linear array (element spacing `dA`, center distance `dR`, angle `θR`, wavelength `lam`)
and the receiver. -/
@[expose] noncomputable def losChannelRx (M : ℕ) (dR dA θR lam : ℝ) :
    Matrix (Fin 1) (Fin M) ℂ :=
  Matrix.of fun (_ : Fin 1) (k : Fin M) ↦
    Complex.exp
      (-Complex.I * (2 * Real.pi / lam) *
        (dR - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θR))

theorem losChannelRx_def (M : ℕ) (dR dA θR lam : ℝ) :
    losChannelRx M dR dA θR lam =
      Matrix.of fun (_ : Fin 1) (k : Fin M) ↦
        Complex.exp
          (-Complex.I * (2 * Real.pi / lam) *
            (dR - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θR)) := rfl

@[simp]
theorem losChannelRx_apply (M : ℕ) (dR dA θR lam : ℝ) (k : Fin M) :
    losChannelRx M dR dA θR lam 0 k =
      Complex.exp
        (-Complex.I * (2 * Real.pi / lam) *
          (dR - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θR)) := rfl

/-- Each entry of `losChannelRx` has unit complex modulus. -/
theorem norm_losChannelRx_apply (M : ℕ) (dR dA θR lam : ℝ) (k : Fin M) :
    ‖losChannelRx M dR dA θR lam 0 k‖ = 1 := by
  rw [losChannelRx_apply]
  have h :
      -Complex.I * (2 * Real.pi / lam) *
          (dR - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θR) =
        (((-(2 * Real.pi / lam) *
          (dR - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θR) : ℝ) : ℂ) *
          Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Uni-polarized far-field LoS channel column vector `g_T ∈ ℂ^{M × 1}` between the transmitter
and an `M`-element uniform linear array (element spacing `dA`, center distance `dT`, angle `θT`,
wavelength `lam`). -/
@[expose] noncomputable def losChannelTx (M : ℕ) (dT dA θT lam : ℝ) :
    Matrix (Fin M) (Fin 1) ℂ :=
  Matrix.of fun (k : Fin M) (_ : Fin 1) ↦
    Complex.exp
      (-Complex.I * (2 * Real.pi / lam) *
        (dT - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θT))

theorem losChannelTx_def (M : ℕ) (dT dA θT lam : ℝ) :
    losChannelTx M dT dA θT lam =
      Matrix.of fun (k : Fin M) (_ : Fin 1) ↦
        Complex.exp
          (-Complex.I * (2 * Real.pi / lam) *
            (dT - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θT)) := rfl

@[simp]
theorem losChannelTx_apply (M : ℕ) (dT dA θT lam : ℝ) (k : Fin M) :
    losChannelTx M dT dA θT lam k 0 =
      Complex.exp
        (-Complex.I * (2 * Real.pi / lam) *
          (dT - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θT)) := rfl

/-- Each entry of `losChannelTx` has unit complex modulus. -/
theorem norm_losChannelTx_apply (M : ℕ) (dT dA θT lam : ℝ) (k : Fin M) :
    ‖losChannelTx M dT dA θT lam k 0‖ = 1 := by
  rw [losChannelTx_apply]
  have h :
      -Complex.I * (2 * Real.pi / lam) *
          (dT - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θT) =
        (((-(2 * Real.pi / lam) *
          (dT - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θT) : ℝ) : ℂ) *
          Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Dual-polarized receiver channel row vector `h_R = p_R ⊗ g_R ∈ ℂ^{1 × 2M}`, with the first `M`
indices corresponding to vertical polarization and the last `M` to horizontal polarization. -/
@[expose] noncomputable def dualPolChannelRx (M : ℕ) (polR : Polarization) (χ dR dA θR lam : ℝ) :
    Matrix (Fin 1) (Fin (2 * M)) ℂ :=
  (Matrix.kronecker (polarizationVecRx polR χ) (losChannelRx M dR dA θR lam)).reindex
    (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1)
    (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))

theorem dualPolChannelRx_def (M : ℕ) (polR : Polarization) (χ dR dA θR lam : ℝ) :
    dualPolChannelRx M polR χ dR dA θR lam =
      (Matrix.kronecker (polarizationVecRx polR χ) (losChannelRx M dR dA θR lam)).reindex
        (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1)
        (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)) := rfl

@[simp]
theorem dualPolChannelRx_apply_fst (M : ℕ) (polR : Polarization) (χ dR dA θR lam : ℝ)
    (k : Fin M) :
    dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.castAdd M k).cast (two_mul M).symm) =
      polarizationVecRx polR χ 0 0 * losChannelRx M dR dA θR lam 0 k := by
  have h0 : (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1).symm 0 = (0, 0) :=
    (finProdFinEquiv.symm_apply_eq).2 rfl
  have hk : (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).symm
      ((Fin.castAdd M k).cast (two_mul M).symm) = (0, k) := by
    apply (finProdFinEquiv.symm_apply_eq).2
    ext
    simp [finProdFinEquiv]
  rw [dualPolChannelRx_def, Matrix.reindex_apply, Matrix.submatrix_apply, h0, hk]
  rfl

theorem dualPolChannelRx_apply_snd (M : ℕ) (polR : Polarization) (χ dR dA θR lam : ℝ)
    (k : Fin M) :
    dualPolChannelRx M polR χ dR dA θR lam 0 ((Fin.natAdd M k).cast (two_mul M).symm) =
      polarizationVecRx polR χ 0 1 * losChannelRx M dR dA θR lam 0 k := by
  have h0 : (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1).symm 0 = (0, 0) :=
    (finProdFinEquiv.symm_apply_eq).2 rfl
  have hk : (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).symm
      ((Fin.natAdd M k).cast (two_mul M).symm) = (1, k) := by
    apply (finProdFinEquiv.symm_apply_eq).2
    ext
    simp [finProdFinEquiv]
  rw [dualPolChannelRx_def, Matrix.reindex_apply, Matrix.submatrix_apply, h0, hk]
  rfl

@[simp]
theorem dualPolChannelRx_apply_addNat (M : ℕ) (polR : Polarization) (χ dR dA θR lam : ℝ)
    (k : Fin M) :
    dualPolChannelRx M polR χ dR dA θR lam 0 ((k.addNat M).cast (two_mul M).symm) =
      polarizationVecRx polR χ 0 1 * losChannelRx M dR dA θR lam 0 k := by
  rw [← Fin.natAdd_eq_addNat]
  exact dualPolChannelRx_apply_snd M polR χ dR dA θR lam k

/-- Dual-polarized transmitter channel column vector `h_T = p_T ⊗ g_T ∈ ℂ^{2M × 1}`, with the
first `M` indices corresponding to vertical polarization and the last `M` to horizontal
polarization. -/
@[expose] noncomputable def dualPolChannelTx (M : ℕ) (polT : Polarization) (χ dT dA θT lam : ℝ) :
    Matrix (Fin (2 * M)) (Fin 1) ℂ :=
  (Matrix.kronecker (polarizationVecTx polT χ) (losChannelTx M dT dA θT lam)).reindex
    (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))
    (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1)

theorem dualPolChannelTx_def (M : ℕ) (polT : Polarization) (χ dT dA θT lam : ℝ) :
    dualPolChannelTx M polT χ dT dA θT lam =
      (Matrix.kronecker (polarizationVecTx polT χ) (losChannelTx M dT dA θT lam)).reindex
        (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M))
        (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1) := rfl

@[simp]
theorem dualPolChannelTx_apply_fst (M : ℕ) (polT : Polarization) (χ dT dA θT lam : ℝ)
    (k : Fin M) :
    dualPolChannelTx M polT χ dT dA θT lam ((Fin.castAdd M k).cast (two_mul M).symm) 0 =
      polarizationVecTx polT χ 0 0 * losChannelTx M dT dA θT lam k 0 := by
  have h0 : (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1).symm 0 = (0, 0) :=
    (finProdFinEquiv.symm_apply_eq).2 rfl
  have hk : (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).symm
      ((Fin.castAdd M k).cast (two_mul M).symm) = (0, k) := by
    apply (finProdFinEquiv.symm_apply_eq).2
    ext
    simp [finProdFinEquiv]
  rw [dualPolChannelTx_def, Matrix.reindex_apply, Matrix.submatrix_apply, h0, hk]
  rfl

theorem dualPolChannelTx_apply_snd (M : ℕ) (polT : Polarization) (χ dT dA θT lam : ℝ)
    (k : Fin M) :
    dualPolChannelTx M polT χ dT dA θT lam ((Fin.natAdd M k).cast (two_mul M).symm) 0 =
      polarizationVecTx polT χ 1 0 * losChannelTx M dT dA θT lam k 0 := by
  have h0 : (finProdFinEquiv : Fin 1 × Fin 1 ≃ Fin 1).symm 0 = (0, 0) :=
    (finProdFinEquiv.symm_apply_eq).2 rfl
  have hk : (finProdFinEquiv : Fin 2 × Fin M ≃ Fin (2 * M)).symm
      ((Fin.natAdd M k).cast (two_mul M).symm) = (1, k) := by
    apply (finProdFinEquiv.symm_apply_eq).2
    ext
    simp [finProdFinEquiv]
  rw [dualPolChannelTx_def, Matrix.reindex_apply, Matrix.submatrix_apply, h0, hk]
  rfl

@[simp]
theorem dualPolChannelTx_apply_addNat (M : ℕ) (polT : Polarization) (χ dT dA θT lam : ℝ)
    (k : Fin M) :
    dualPolChannelTx M polT χ dT dA θT lam ((k.addNat M).cast (two_mul M).symm) 0 =
      polarizationVecTx polT χ 1 0 * losChannelTx M dT dA θT lam k 0 := by
  rw [← Fin.natAdd_eq_addNat]
  exact dualPolChannelTx_apply_snd M polT χ dT dA θT lam k

/-- Received power `P_R = ‖h_R Θ h_T - h_R h_T‖^2` (with unit transmit power `P_T = 1`)
accounting for both controlled reflection `h_R Θ h_T` and structural specular reflection
`-h_R h_T`. -/
@[expose] noncomputable def receivedPower {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (hT : Matrix (Fin N) (Fin 1) ℂ) : ℝ :=
  ‖(hR * Θ * hT - hR * hT) 0 0‖ ^ 2

theorem receivedPower_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (hT : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPower Θ hR hT = ‖(hR * Θ * hT - hR * hT) 0 0‖ ^ 2 := rfl

/-- Received power is always nonnegative. -/
theorem receivedPower_nonneg {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (hT : Matrix (Fin N) (Fin 1) ℂ) :
    0 ≤ receivedPower Θ hR hT :=
  sq_nonneg _

/-- Predicate characterizing diagonal unit-modulus phase-shift matrices
`Θ = diag(e^{j θ_0}, …, e^{j θ_{N-1}})` used by D-RIS and D-FIS. -/
def IsDiagonalPhaseMatrix {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ θ : Fin N → ℝ, Θ = Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * θ n))

theorem isDiagonalPhaseMatrix_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsDiagonalPhaseMatrix Θ ↔
      ∃ θ : Fin N → ℝ, Θ = Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * θ n)) :=
  Iff.rfl

/-- Every diagonal phase-shift matrix is unitary (`Θ ∈ U(N)`). -/
theorem IsDiagonalPhaseMatrix.mem_unitaryGroup {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsDiagonalPhaseMatrix Θ) : Θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  obtain ⟨θ, rfl⟩ := hΘ
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hstar : star (Complex.exp (Complex.I * θ i)) = Complex.exp (-Complex.I * θ i) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [mul_comm]
      rw [hstar, ← Complex.exp_add]
      have hzero : Complex.I * (θ i : ℂ) + -Complex.I * (θ i : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    · simp [hij, Ne.symm hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The negated identity matrix `-I_N` is a diagonal phase-shift matrix (with phases `θ_n = π`). -/
theorem isDiagonalPhaseMatrix_neg_one (N : ℕ) :
    IsDiagonalPhaseMatrix (-1 : Matrix (Fin N) (Fin N) ℂ) := by
  refine ⟨fun _ ↦ Real.pi, ?_⟩
  ext i j
  simp only [Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [mul_comm, Complex.exp_pi_mul_I]
  · simp

/-- The negated identity matrix `-I_N` belongs to the unitary group `U(N)`. -/
theorem neg_one_mem_unitaryGroup (N : ℕ) :
    (-1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (isDiagonalPhaseMatrix_neg_one N).mem_unitaryGroup

private lemma mul_diagonal_mul_apply {N : ℕ} (d : Fin N → ℂ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (hT : Matrix (Fin N) (Fin 1) ℂ) :
    (hR * Matrix.diagonal d * hT) 0 0 = ∑ n : Fin N, hR 0 n * d n * hT n 0 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    simp [hkn]
  · intro hn
    exact False.elim (hn (Finset.mem_univ n))

/-- General upper bound on received power for any diagonal phase-shift reflection matrix `Θ`:
`P_R ≤ (∑_n |[h_R]_n [h_T]_n| + |h_R h_T|)^2`. -/
theorem receivedPower_le_drisBound {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsDiagonalPhaseMatrix Θ) (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPower Θ hR hT ≤
      (∑ n : Fin N, ‖hR 0 n * hT n 0‖ + ‖(hR * hT) 0 0‖) ^ 2 := by
  obtain ⟨θ, rfl⟩ := hΘ
  rw [receivedPower_def]
  have h1 : ‖(hR * Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * θ n)) * hT - hR * hT) 0 0‖ ≤
      ∑ n : Fin N, ‖hR 0 n * hT n 0‖ + ‖(hR * hT) 0 0‖ := by
    rw [Matrix.sub_apply, mul_diagonal_mul_apply]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    have hexp : ‖Complex.exp (Complex.I * (θ n : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, mul_one, ← norm_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Closed-form optimal D-RIS diagonal reflection matrix with phase shifts
`θ_n = -arg([h_R]_n [h_T]_n) + arg(-h_R h_T)`. -/
@[expose] noncomputable def drisOptimalMatrix {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦
    Complex.exp (Complex.I * (-Complex.arg (hR 0 n * hT n 0) + Complex.arg (-(hR * hT) 0 0)))

theorem drisOptimalMatrix_def {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) :
    drisOptimalMatrix hR hT =
      Matrix.diagonal fun n ↦
        Complex.exp
          (Complex.I * (-Complex.arg (hR 0 n * hT n 0) + Complex.arg (-(hR * hT) 0 0))) := rfl

/-- The optimal D-RIS reflection matrix is a diagonal phase-shift matrix. -/
theorem isDiagonalPhaseMatrix_drisOptimalMatrix {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) :
    IsDiagonalPhaseMatrix (drisOptimalMatrix hR hT) := by
  refine ⟨fun n ↦ -Complex.arg (hR 0 n * hT n 0) + Complex.arg (-(hR * hT) 0 0), ?_⟩
  ext i j
  simp [drisOptimalMatrix]

/-- The optimal D-RIS reflection matrix attains the upper bound
`P_R^{DRIS} = (∑_n |[h_R]_n [h_T]_n| + |h_R h_T|)^2`. -/
theorem receivedPower_drisOptimalMatrix {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPower (drisOptimalMatrix hR hT) hR hT =
      (∑ n : Fin N, ‖hR 0 n * hT n 0‖ + ‖(hR * hT) 0 0‖) ^ 2 := by
  rw [receivedPower_def, drisOptimalMatrix_def, Matrix.sub_apply, mul_diagonal_mul_apply]
  set c : ℂ := -(hR * hT) 0 0
  set φ : ℝ := Complex.arg c
  have hterm : ∀ n : Fin N,
      hR 0 n *
          Complex.exp (Complex.I * (-Complex.arg (hR 0 n * hT n 0) + φ)) * hT n 0 =
        (‖hR 0 n * hT n 0‖ : ℂ) * Complex.exp (Complex.I * φ) := by
    intro n
    set z : ℂ := hR 0 n * hT n 0
    have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    calc
      hR 0 n * Complex.exp (Complex.I * (-Complex.arg z + φ)) * hT n 0
          = z * Complex.exp (Complex.I * (-Complex.arg z + φ)) := by
            simp only [z]
            ring
      _ = ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) *
            Complex.exp (Complex.I * (-Complex.arg z + φ)) := by
            rw [← hz]
      _ = (‖z‖ : ℂ) *
            (Complex.exp (Complex.arg z * Complex.I) *
              Complex.exp (Complex.I * (-Complex.arg z + φ))) := by
            ring
      _ = (‖z‖ : ℂ) * Complex.exp (Complex.I * φ) := by
            rw [← Complex.exp_add]
            congr 2
            ring
  have hsum :
      (∑ n : Fin N,
          hR 0 n *
            Complex.exp (Complex.I * (-Complex.arg (hR 0 n * hT n 0) + φ)) * hT n 0) =
        ((∑ n : Fin N, ‖hR 0 n * hT n 0‖ : ℝ) : ℂ) * Complex.exp (Complex.I * φ) := by
    simp_rw [hterm, ← Finset.sum_mul, Complex.ofReal_sum]
  have hc : -(hR * hT) 0 0 = (‖(hR * hT) 0 0‖ : ℂ) * Complex.exp (Complex.I * φ) := by
    have h0 : c = (‖c‖ : ℂ) * Complex.exp (φ * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I c).symm
    simpa [c, φ, mul_comm] using h0
  have htot :
      (∑ n : Fin N,
          hR 0 n *
            Complex.exp (Complex.I * (-Complex.arg (hR 0 n * hT n 0) + φ)) * hT n 0) -
        (hR * hT) 0 0 =
        ((∑ n : Fin N, ‖hR 0 n * hT n 0‖ + ‖(hR * hT) 0 0‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * φ) := by
    rw [sub_eq_add_neg, hsum, hc]
    push_cast
    ring
  rw [htot, norm_mul, mul_comm (Complex.I) (φ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

private lemma unitary_mul_col_sq_norm {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hT : Matrix (Fin N) (Fin 1) ℂ) :
    ∑ i : Fin N, ‖(Θ * hT) i 0‖ ^ 2 = ∑ j : Fin N, ‖hT j 0‖ ^ 2 := by
  have hu : star Θ * Θ = 1 := (Matrix.mem_unitaryGroup_iff').1 hΘ
  have hsum_c :
      (∑ i : Fin N, (Θ * hT) i 0 * star ((Θ * hT) i 0)) =
        ∑ j : Fin N, hT j 0 * star (hT j 0) := by
    simp only [Matrix.mul_apply, star_sum, star_mul]
    calc
      (∑ i : Fin N, (∑ j : Fin N, Θ i j * hT j 0) * ∑ k : Fin N, star (hT k 0) * star (Θ i k))
          = ∑ j : Fin N, ∑ k : Fin N,
              (∑ i : Fin N, star (Θ i k) * Θ i j) * (hT j 0 * star (hT k 0)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ j : Fin N, ∑ k : Fin N,
            (if k = j then (1 : ℂ) else 0) * (hT j 0 * star (hT k 0)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hkj : (∑ i : Fin N, star (Θ i k) * Θ i j) = if k = j then (1 : ℂ) else 0 := by
              have h := congr_fun (congr_fun hu k) j
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            rw [hkj]
      _ = ∑ j : Fin N, hT j 0 * star (hT j 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              simp [hkj]
            · intro hj
              exact False.elim (hj (Finset.mem_univ j))
  have hre := congr_arg Complex.re hsum_c
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re] at hre
  exact hre

/-- General upper bound on received power for any unitary reflection matrix `Θ ∈ U(N)`:
`P_R ≤ (‖h_R‖ ‖h_T‖ + |h_R h_T|)^2`. -/
theorem receivedPower_le_bdrisBound {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPower Θ hR hT ≤
      (Real.sqrt (∑ n : Fin N, ‖hR 0 n‖ ^ 2) *
          Real.sqrt (∑ n : Fin N, ‖hT n 0‖ ^ 2) + ‖(hR * hT) 0 0‖) ^ 2 := by
  rw [receivedPower_def, Matrix.sub_apply]
  have hmul : (hR * Θ * hT) 0 0 = ∑ i : Fin N, hR 0 i * (Θ * hT) i 0 := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply]
  have h1 : ‖(hR * Θ * hT) 0 0 - (hR * hT) 0 0‖ ≤
      Real.sqrt (∑ n : Fin N, ‖hR 0 n‖ ^ 2) *
        Real.sqrt (∑ n : Fin N, ‖hT n 0‖ ^ 2) + ‖(hR * hT) 0 0‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [hmul]
    refine (norm_sum_le _ _).trans ?_
    have hnorm : (∑ i : Fin N, ‖hR 0 i * (Θ * hT) i 0‖) =
        ∑ i : Fin N, ‖hR 0 i‖ * ‖(Θ * hT) i 0‖ := by
      simp_rw [norm_mul]
    rw [hnorm]
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i ↦ ‖hR 0 i‖) (fun i ↦ ‖(Θ * hT) i 0‖)).trans_eq ?_
    rw [unitary_mul_col_sq_norm hΘ hT]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma exists_unitary_map_vec {N : ℕ} (u v : Fin N → ℂ)
    (hu : ∑ i : Fin N, u i * star (u i) = 1) (hv : ∑ i : Fin N, v i * star (v i) = 1) :
    ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∀ i : Fin N, ∑ j : Fin N, U i j * v j = u i := by
  by_cases huv : u = v
  · subst huv
    refine ⟨1, Submonoid.one_mem _, fun i ↦ ?_⟩
    simp [Matrix.one_apply]
  · set w : Fin N → ℂ := fun i ↦ u i - v i
    set α : ℂ := ∑ i : Fin N, star (u i) * v i
    set d : ℂ := 1 - α
    set S : ℝ := ∑ i : Fin N, ‖w i‖ ^ 2
    have hS_eq : ((S : ℝ) : ℂ) = d + star d := by
      have h1 : ((S : ℝ) : ℂ) = ∑ i : Fin N, w i * star (w i) := by
        simp only [S, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        rfl
      rw [h1]
      have h2 : (∑ i : Fin N, w i * star (w i)) =
          (∑ i : Fin N, u i * star (u i)) + (∑ i : Fin N, v i * star (v i)) -
            (∑ i : Fin N, u i * star (v i)) - (∑ i : Fin N, v i * star (u i)) := by
        simp only [w, star_sub]
        calc
          (∑ i : Fin N, (u i - v i) * (star (u i) - star (v i)))
              = ∑ i : Fin N, (u i * star (u i) + v i * star (v i) -
                  u i * star (v i) - v i * star (u i)) := by
                refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = _ := by
                simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hα_star : star α = ∑ i : Fin N, u i * star (v i) := by
        simp only [α, star_sum, star_mul', star_star]
      have hα : α = ∑ i : Fin N, v i * star (u i) := by
        simp only [α]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h2, hu, hv, ← hα_star, ← hα]
      simp only [d, star_sub, star_one]
      ring
    have hS_pos : 0 < S := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ?_
      have hex : ∃ i, u i ≠ v i := Function.ne_iff.mp huv
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))⟩
    have hd_ne : d ≠ 0 := by
      intro hd0
      have h0 : ((S : ℝ) : ℂ) = 0 := by
        rw [hS_eq, hd0, star_zero, add_zero]
      exact hS_pos.ne' (Complex.ofReal_eq_zero.mp h0)
    have hds_ne : star d ≠ 0 := star_ne_zero.mpr hd_ne
    let U : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun i j ↦ (if i = j then 1 else 0) - w i * star (w j) / d
    refine ⟨U, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i k
      simp only [U, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
        star_sub, star_div₀, star_mul', star_star, apply_ite star, star_one, star_zero]
      have hterm_ik : ∀ j : Fin N,
          ((if i = j then (1 : ℂ) else 0) - w i * star (w j) / d) *
              ((if k = j then (1 : ℂ) else 0) - star (w k) * w j / star d) =
            (if i = j then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) -
              (if i = j then (1 : ℂ) else 0) * (star (w k) * w j / star d) -
              (w i * star (w j) / d) * (if k = j then (1 : ℂ) else 0) +
              (w i * star (w k) / (d * star d)) * (w j * star (w j)) := by
        intro j
        split_ifs <;> simp [div_eq_mul_inv] <;> ring
      refine (Finset.sum_congr rfl fun j _ ↦ hterm_ik j).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs1 : (∑ j : Fin N, (if i = j then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) =
          if i = k then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · by_cases hik : i = k
          · simp [hik]
          · simp [hik, Ne.symm hik]
        · intro j _ hij
          simp [Ne.symm hij]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      have hs2 : (∑ j : Fin N, (if i = j then (1 : ℂ) else 0) * (star (w k) * w j / star d)) =
          star (w k) * w i / star d := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hij
          simp [Ne.symm hij]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      have hs3 : (∑ j : Fin N, (w i * star (w j) / d) * (if k = j then (1 : ℂ) else 0)) =
          w i * star (w k) / d := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hkj
          simp [Ne.symm hkj]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      have hs4 : (∑ j : Fin N, w j * star (w j)) = d + star d := by
        rw [← hS_eq]
        simp only [S, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        rfl
      rw [hs1, hs2, hs3, hs4]
      field_simp [hd_ne, hds_ne]
      ring
    · intro i
      dsimp only [U]
      simp only [Matrix.of_apply, sub_mul]
      rw [Finset.sum_sub_distrib]
      have hs1 : (∑ j : Fin N, (if i = j then (1 : ℂ) else 0) * v j) = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hij
          simp [Ne.symm hij]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      have hs2 : (∑ j : Fin N, star (w j) * v j) = -d := by
        have h : (∑ j : Fin N, star (w j) * v j) =
            (∑ j : Fin N, star (u j) * v j) - (∑ j : Fin N, star (v j) * v j) := by
          simp only [w, star_sub, sub_mul, Finset.sum_sub_distrib]
        have hv' : (∑ j : Fin N, star (v j) * v j) = 1 := by
          simpa only [mul_comm] using hv
        rw [h, hv']
        simp only [α, d]
        ring
      have hfactor :
          (∑ j : Fin N, w i * star (w j) / d * v j) =
            (w i / d) * ∑ j : Fin N, star (w j) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs1, hfactor, hs2]
      have hdiv : w i / d * (-d) = -w i := by
        field_simp [hd_ne]
      rw [hdiv]
      simp [w]

/-- Achievability of the BD-RIS upper bound: there exists a unitary reflection matrix
`Θ ∈ U(N)` attaining `P_R^{BDRIS} = (‖h_R‖ ‖h_T‖ + |h_R h_T|)^2`. -/
theorem exists_unitary_receivedPower_eq_bdrisBound {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ)
    (hT : Matrix (Fin N) (Fin 1) ℂ) :
    ∃ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ,
      receivedPower Θ hR hT =
        (Real.sqrt (∑ n : Fin N, ‖hR 0 n‖ ^ 2) *
            Real.sqrt (∑ n : Fin N, ‖hT n 0‖ ^ 2) + ‖(hR * hT) 0 0‖) ^ 2 := by
  set nr : ℝ := Real.sqrt (∑ n : Fin N, ‖hR 0 n‖ ^ 2)
  set nt : ℝ := Real.sqrt (∑ n : Fin N, ‖hT n 0‖ ^ 2)
  by_cases hzero : nr = 0 ∨ nt = 0
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    rcases hzero with hr0 | ht0
    · have hsum0 : ∑ n : Fin N, ‖hR 0 n‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 hr0
      have hR0 : hR = 0 := by
        ext i j
        fin_cases i
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1
          hsum0 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      simp [receivedPower, hR0, hr0]
    · have hsum0 : ∑ n : Fin N, ‖hT n 0‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 ht0
      have hT0 : hT = 0 := by
        ext i j
        fin_cases j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1
          hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      simp [receivedPower, hT0, ht0]
  · push Not at hzero
    obtain ⟨hr_ne, ht_ne⟩ := hzero
    have hr_sq : ∑ n : Fin N, ‖hR 0 n‖ ^ 2 = nr ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    have ht_sq : ∑ n : Fin N, ‖hT n 0‖ ^ 2 = nt ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    have hrc_ne : (nr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have htc_ne : (nt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    set c : ℂ := -(hR * hT) 0 0
    set φ : ℝ := Complex.arg c
    let u : Fin N → ℂ := fun i ↦ Complex.exp (Complex.I * φ) * star (hR 0 i) / (nr : ℂ)
    let v : Fin N → ℂ := fun i ↦ hT i 0 / (nt : ℂ)
    have hu_norm : ∑ i : Fin N, u i * star (u i) = 1 := by
      have hexp : Complex.exp (Complex.I * φ) * star (Complex.exp (Complex.I * φ)) = 1 := by
        have hs :
            star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp
        rw [hs, ← Complex.exp_add]
        have hz : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
        rw [hz, Complex.exp_zero]
      have hterm : ∀ i : Fin N,
          u i * star (u i) = (hR 0 i * star (hR 0 i)) * ((nr : ℂ) ^ 2)⁻¹ := by
        intro i
        dsimp only [u]
        rw [star_div₀, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
        calc
          Complex.exp (Complex.I * φ) * star (hR 0 i) / (nr : ℂ) *
              (star (Complex.exp (Complex.I * φ)) * hR 0 i / (nr : ℂ))
              = (Complex.exp (Complex.I * φ) * star (Complex.exp (Complex.I * φ))) *
                  (hR 0 i * star (hR 0 i)) * ((nr : ℂ) ^ 2)⁻¹ := by ring
          _ = (hR 0 i * star (hR 0 i)) * ((nr : ℂ) ^ 2)⁻¹ := by rw [hexp, one_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      have hsumR : (∑ i : Fin N, hR 0 i * star (hR 0 i)) = (nr : ℂ) ^ 2 := by
        have h0 : ((∑ i : Fin N, ‖hR 0 i‖ ^ 2 : ℝ) : ℂ) = ((nr ^ 2 : ℝ) : ℂ) := by
          rw [hr_sq]
        simpa [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h0
      rw [hsumR, mul_inv_cancel₀ (pow_ne_zero 2 hrc_ne)]
    have hv_norm : ∑ i : Fin N, v i * star (v i) = 1 := by
      have hterm : ∀ i : Fin N,
          v i * star (v i) = (hT i 0 * star (hT i 0)) * ((nt : ℂ) ^ 2)⁻¹ := by
        intro i
        dsimp only [v]
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hsumT : (∑ i : Fin N, hT i 0 * star (hT i 0)) = (nt : ℂ) ^ 2 := by
        have h0 : ((∑ i : Fin N, ‖hT i 0‖ ^ 2 : ℝ) : ℂ) = ((nt ^ 2 : ℝ) : ℂ) := by
          rw [ht_sq]
        simpa [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h0
      rw [hsumT, mul_inv_cancel₀ (pow_ne_zero 2 htc_ne)]
    obtain ⟨Θ, hΘ, hΘv⟩ := exists_unitary_map_vec u v hu_norm hv_norm
    refine ⟨Θ, hΘ, ?_⟩
    rw [receivedPower_def, Matrix.sub_apply]
    have hmul : (hR * Θ * hT) 0 0 = ((nr * nt : ℝ) : ℂ) * Complex.exp (Complex.I * φ) := by
      have hcol : ∀ i : Fin N, (∑ j : Fin N, Θ i j * hT j 0) = (nt : ℂ) * u i := by
        intro i
        have hv_eq : ∀ j : Fin N, hT j 0 = (nt : ℂ) * v j := fun j ↦ by
          dsimp only [v]
          field_simp [htc_ne]
        calc
          (∑ j : Fin N, Θ i j * hT j 0)
              = ∑ j : Fin N, Θ i j * ((nt : ℂ) * v j) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hv_eq j]
          _ = (nt : ℂ) * ∑ j : Fin N, Θ i j * v j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (nt : ℂ) * u i := by rw [hΘv i]
      have h1 : (hR * Θ * hT) 0 0 = (nt : ℂ) * ∑ i : Fin N, hR 0 i * u i := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, hcol i]
        ring
      have h2 : (∑ i : Fin N, hR 0 i * u i) = (nr : ℂ) * Complex.exp (Complex.I * φ) := by
        have hterm : ∀ i : Fin N,
            hR 0 i * u i =
              (Complex.exp (Complex.I * φ) / (nr : ℂ)) * (hR 0 i * star (hR 0 i)) := fun i ↦ by
          dsimp only [u]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hsumR : (∑ i : Fin N, hR 0 i * star (hR 0 i)) = (nr : ℂ) ^ 2 := by
          have h0 : ((∑ i : Fin N, ‖hR 0 i‖ ^ 2 : ℝ) : ℂ) = ((nr ^ 2 : ℝ) : ℂ) := by
            rw [hr_sq]
          simpa [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h0
        rw [hsumR]
        field_simp [hrc_ne]
      rw [h1, h2]
      push_cast
      ring
    have hc : -(hR * hT) 0 0 = (‖(hR * hT) 0 0‖ : ℂ) * Complex.exp (Complex.I * φ) := by
      have h0 : c = (‖c‖ : ℂ) * Complex.exp (φ * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I c).symm
      simpa [c, φ, mul_comm] using h0
    have htot :
        (hR * Θ * hT) 0 0 - (hR * hT) 0 0 =
          ((nr * nt + ‖(hR * hT) 0 0‖ : ℝ) : ℂ) * Complex.exp (Complex.I * φ) := by
      rw [sub_eq_add_neg, hmul, hc]
      push_cast
      ring
    rw [htot, norm_mul, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)

/-- Optimal signal wavelength `λ^* = d_A |sin θ_R + sin θ_T|` for movable signals with FIS. -/
@[expose] noncomputable def optimalWavelength (dA θR θT : ℝ) : ℝ :=
  dA * |Real.sin θR + Real.sin θT|

theorem optimalWavelength_def (dA θR θT : ℝ) :
    optimalWavelength dA θR θT = dA * |Real.sin θR + Real.sin θT| := rfl

/-- The optimal wavelength is strictly positive whenever `d_A > 0` and
`sin θ_R + sin θ_T ≠ 0`. -/
theorem optimalWavelength_pos {dA θR θT : ℝ} (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) :
    0 < optimalWavelength dA θR θT :=
  mul_pos hd (abs_pos.mpr hθ)

/-- Optimal signal frequency `f^* = c / (d_A |sin θ_R + sin θ_T|)` for movable signals with FIS. -/
@[expose] noncomputable def optimalFrequency (c dA θR θT : ℝ) : ℝ :=
  c / optimalWavelength dA θR θT

theorem optimalFrequency_def (c dA θR θT : ℝ) :
    optimalFrequency c dA θR θT = c / (dA * |Real.sin θR + Real.sin θT|) := rfl

/-- Converting the optimal frequency `f^*` via `λ = c / f^*` recovers `λ^*` when `c ≠ 0`,
`d_A > 0`, and `sin θ_R + sin θ_T ≠ 0`. -/
theorem div_optimalFrequency_eq_optimalWavelength {c dA θR θT : ℝ} (hc : c ≠ 0)
    (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) :
    c / optimalFrequency c dA θR θT = optimalWavelength dA θR θT := by
  have hlam : optimalWavelength dA θR θT ≠ 0 := (optimalWavelength_pos hd hθ).ne'
  rw [optimalFrequency, div_div_eq_mul_div, mul_div_cancel_left₀ _ hc]

/-- Cauchy-Schwarz / triangle-inequality upper bound `|g_R g_T| ≤ M` on the uni-polarized
LoS channel inner product. -/
theorem losChannel_inner_norm_le (M : ℕ) (dR dT dA θR θT lam : ℝ) :
    ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ ≤ M := by
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      ‖losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0‖ = 1 := by
    intro k _
    rw [norm_mul, norm_losChannelRx_apply, norm_losChannelTx_apply, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma exp_I_mul_two_pi_int_sub_pi (m : ℤ) :
    Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) - Real.pi)) = -1 := by
  have h1 : Complex.I * (2 * Real.pi * (m : ℝ) - Real.pi) =
      (m : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) := by
    rw [Complex.ofReal_intCast]
    ring
  rw [h1, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow]
  norm_num

private lemma exp_I_mul_neg_two_pi_int_add_pi (m : ℤ) :
    Complex.exp (Complex.I * (-(2 * Real.pi * (m : ℝ)) + Real.pi)) = -1 := by
  have h1 : Complex.I * (-(2 * Real.pi * (m : ℝ)) + Real.pi) =
      (-m : ℤ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    rw [Complex.ofReal_intCast]
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
    one_zpow, one_mul]

/-- At the optimal wavelength `λ^* = d_A |sin θ_R + sin θ_T|` (with `d_A > 0` and
`sin θ_R + sin θ_T ≠ 0`), the uni-polarized LoS channel inner product attains its maximum
modulus `|g_R g_T| = M`. -/
theorem losChannel_inner_norm_eq_of_optimalWavelength (M : ℕ) (dR dT dA θR θT : ℝ)
    (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) :
    ‖(losChannelRx M dR dA θR (optimalWavelength dA θR θT) *
        losChannelTx M dT dA θT (optimalWavelength dA θR θT)) 0 0‖ = M := by
  set lam : ℝ := optimalWavelength dA θR θT
  set s : ℝ := Real.sin θR + Real.sin θT
  have hd_ne : dA ≠ 0 := hd.ne'
  have hterm : ∀ k : Fin M,
      losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 =
        -Complex.exp (-Complex.I * (2 * Real.pi / lam) * (dR + dT)) := by
    intro k
    rw [losChannelRx_apply, losChannelTx_apply, ← Complex.exp_add]
    set ck : ℝ := (k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2
    set mk : ℤ := (k : ℤ) + 1 - (M : ℤ)
    have hck : ck = (mk : ℝ) - 1 / 2 := by
      simp only [ck, mk]
      push_cast
      ring
    have hexp_split :
        -Complex.I * (2 * Real.pi / lam) *
              (dR - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θR) +
            -Complex.I * (2 * Real.pi / lam) *
              (dT - ((k : ℝ) + 1 - (2 * (M : ℝ) + 1) / 2) * dA * Real.sin θT) =
          -Complex.I * (2 * Real.pi / lam) * (dR + dT) +
            Complex.I * ((2 * Real.pi / lam) * ck * dA * s) := by
      simp only [ck, s]
      push_cast
      ring
    rw [hexp_split, Complex.exp_add]
    have hphase :
        Complex.exp (Complex.I * (((2 * Real.pi / lam) * ck * dA * s : ℝ) : ℂ)) = -1 := by
      rcases lt_or_gt_of_ne hθ with hneg | hpos
      · have habs : |s| = -s := abs_of_neg hneg
        have hangle :
            (2 * Real.pi / lam) * ck * dA * s = -(2 * Real.pi * (mk : ℝ)) + Real.pi := by
          simp only [lam, optimalWavelength]
          rw [show |Real.sin θR + Real.sin θT| = |s| from rfl, habs, hck]
          field_simp [hd_ne, hθ]
          ring
        rw [hangle]
        push_cast
        exact exp_I_mul_neg_two_pi_int_add_pi mk
      · have habs : |s| = s := abs_of_pos hpos
        have hangle :
            (2 * Real.pi / lam) * ck * dA * s = 2 * Real.pi * (mk : ℝ) - Real.pi := by
          simp only [lam, optimalWavelength]
          rw [show |Real.sin θR + Real.sin θT| = |s| from rfl, habs, hck]
          field_simp [hd_ne, hθ]
        rw [hangle]
        push_cast
        exact exp_I_mul_two_pi_int_sub_pi mk
    push_cast at hphase
    rw [hphase, mul_neg_one]
  simp only [Matrix.mul_apply]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul, norm_neg,
    Complex.norm_natCast]
  have hnorm1 : ‖Complex.exp (-Complex.I * (2 * Real.pi / lam) * (dR + dT))‖ = 1 := by
    have h : -Complex.I * (2 * Real.pi / lam) * (dR + dT) =
        (((-(2 * Real.pi / lam) * (dR + dT) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, mul_one]

/-- Substituting the optimal carrier frequency `f^* = c / (d_A |sin θ_R + sin θ_T|)` via
`λ = c / f^*` attains the maximal inner-product modulus `|g_R g_T| = M` (`eq:f`). -/
theorem losChannel_inner_norm_eq_of_optimalFrequency (M : ℕ) (c dR dT dA θR θT : ℝ)
    (hc : c ≠ 0) (hd : 0 < dA) (hθ : Real.sin θR + Real.sin θT ≠ 0) :
    ‖(losChannelRx M dR dA θR (c / optimalFrequency c dA θR θT) *
        losChannelTx M dT dA θT (c / optimalFrequency c dA θR θT)) 0 0‖ = M := by
  rw [div_optimalFrequency_eq_optimalWavelength hc hd hθ]
  exact losChannel_inner_norm_eq_of_optimalWavelength M dR dT dA θR θT hd hθ

/-- When `sin θ_R + sin θ_T = 0`, the spatial phase terms cancel identically so `|g_R g_T| = M`
for any wavelength `lam`. -/
theorem losChannel_inner_norm_eq_of_sin_add_eq_zero (M : ℕ) (dR dT dA θR θT lam : ℝ)
    (hθ : Real.sin θR + Real.sin θT = 0) :
    ‖(losChannelRx M dR dA θR lam * losChannelTx M dT dA θT lam) 0 0‖ = M := by
  have hterm : ∀ k : Fin M,
      losChannelRx M dR dA θR lam 0 k * losChannelTx M dT dA θT lam k 0 =
        Complex.exp (-Complex.I * (2 * Real.pi / lam) * (dR + dT)) := by
    intro k
    rw [losChannelRx_apply, losChannelTx_apply, ← Complex.exp_add]
    congr 1
    have hsin : Real.sin θT = -Real.sin θR := eq_neg_of_add_eq_zero_right hθ
    rw [hsin]
    push_cast
    ring
  simp only [Matrix.mul_apply]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast]
  have hnorm1 : ‖Complex.exp (-Complex.I * (2 * Real.pi / lam) * (dR + dT))‖ = 1 := by
    have h : -Complex.I * (2 * Real.pi / lam) * (dR + dT) =
        (((-(2 * Real.pi / lam) * (dR + dT) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, mul_one]

end Papers.arxiv_2512_03872

end
