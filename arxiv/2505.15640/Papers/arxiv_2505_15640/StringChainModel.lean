module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninoslav Truhar, Krešimir Veselić,
   "Damping optimization of discrete mechanical systems -- rod/string model", arXiv:2505.15640v1,
   https://arxiv.org/abs/2505.15640. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete Mass-Spring Chain, Continuous String/Rod Modes, and Finite-`n` Trace Sums

Formalization of Section 3.1 (lines 610–743) and the finite-`n` trigonometric
expansions in Sections 3.3–3.4 of Ninoslav Truhar and Krešimir Veselić,
*Damping optimization of discrete mechanical systems -- rod/string model* (`arXiv:2505.15640v1`).

## Main declarations

* Discrete chain (Eq. (5), Eqs. (28)–(29)):
  `stringEigenfreq`, `stringEigenfreqNat`, `stringModeVec`, `stringModeCoeffNat`,
  `stringEigenfreq_pos`, `strictMono_stringEigenfreq`, `stringEigenfreq_sq_eq_poissonTridiagEig`,
  `dstOneMatrix_transpose_mul_one_mul_dstOneMatrix`,
  `dstOneMatrix_transpose_mul_poissonTridiag_mul_dstOneMatrix`,
  `dstOneMatrix_conj_poissonTridiag`, `stringEigenfreq_sq_sub_stringEigenfreq_sq`,
  `stringModeVec_at_grid`, `dstOneMatrix_conj_single`,
  `dstOneMatrix_conj_single_eq_stringModeVec`, `stringModeVec_ne_zero_of_irrational`,
  `sin_pi_mul_pos_ne_zero_of_unitFraction`, `stringModeVec_ne_zero_of_unitFraction`,
  `stringModeVec_two_three_one_eq_zero`.
* Continuous string/rod (Eqs. (24)–(25), Eq. (27)):
  `contStringEigenfreq`, `contRodEigenfreq`, `contStringMode`, `contStringDampingVec`,
  `contStringMode_ode`, `contRodMode_ode`, `normSq_contStringDampingVec`,
  `sum_cos_two_mul_pi_mul`, `normSq_contStringDampingVec_closed`,
  `sin_pi_mul_ne_zero_of_irrational`, `contStringDampingVec_ne_zero_of_irrational`.
* Finite-`n` trace sums (Eqs. (41)–(47), Eqs. (61)–(62)):
  `stringEnergyA`, `stringEnergyB1`, `stringEnergyGamma`, `stringEnergyB2`, `stringEnergyB3`,
  `stringEnergyB`, `stringDispATrue`, `stringDispAPaper`, `stringDispB1`, `stringDispB2`,
  `stringDispB3`, `stringDispB`, `veselicEnergyA`, `veselicEnergyB`, `veselicDispATrue`,
  `veselicDispAPaper`, `veselicDispB`, `veselicEnergyA_eq_stringEnergyA`,
  `veselicEnergyB_eq_stringEnergyB`, `veselicDispATrue_eq_stringDispATrue`,
  `veselicDispAPaper_eq_stringDispAPaper`, `stringDispAPaper_eq_two_mul_stringDispATrue`,
  `veselicDispB_eq_stringDispB`.

## Source correspondence

* `OptDampPositMC2025.tex`:
  * Eq. (5) (line 207): `Matrix.poissonTridiag`,
    `dstOneMatrix_transpose_mul_one_mul_dstOneMatrix`,
    `dstOneMatrix_transpose_mul_poissonTridiag_mul_dstOneMatrix`,
    `dstOneMatrix_conj_poissonTridiag`.
  * Eqs. (24)–(25), Eq. (27) (lines 648–688): `contStringEigenfreq`,
    `contRodEigenfreq`, `contStringMode`, `contStringDampingVec`, `contStringMode_ode`,
    `contRodMode_ode`, `normSq_contStringDampingVec`, `sum_cos_two_mul_pi_mul`,
    `normSq_contStringDampingVec_closed`.
  * Eqs. (28)–(29) (lines 723–742): `stringEigenfreq`, `stringEigenfreqNat`,
    `stringModeVec`, `stringModeCoeffNat`, `stringModeVec_at_grid`, `dstOneMatrix_conj_single`,
    `stringModeVec_ne_zero_of_irrational`.
  * Eqs. (41)–(47), Eqs. (61)–(62) (lines 929–951, 1222–1231): `stringEnergyA`–
    `stringEnergyB`, `stringDispATrue`–`stringDispB`, and `veselic*` reduction theorems.
-/

public section

namespace Papers.arxiv_2505_15640

open scoped Matrix

/-! ### 1. Discrete Mass-Spring Chain and DST-I Spectral Reduction -/

section DiscreteMassSpring

/-- `j`-th undamped eigenfrequency (`0`-indexed `j : Fin n`, mode `j + 1`) of the uniform
`n`-mass spring chain: `ω_{j+1} = 2 sin((j + 1) π / (2(n + 1)))`. -/
noncomputable def stringEigenfreq (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)))

theorem stringEigenfreq_def (n : ℕ) (j : Fin n) :
    stringEigenfreq n j = 2 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) := by
  rfl

/-- `1`-indexed undamped eigenfrequency of the uniform `n`-mass spring chain:
`ω_j = 2 sin(j π / (2(n + 1)))`. -/
noncomputable def stringEigenfreqNat (n j : ℕ) : ℝ :=
  2 * Real.sin ((j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)))

theorem stringEigenfreqNat_def (n j : ℕ) :
    stringEigenfreqNat n j = 2 * Real.sin ((j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) := by rfl

@[simp]
theorem stringEigenfreq_eq_stringEigenfreqNat (n : ℕ) (j : Fin n) :
    stringEigenfreq n j = stringEigenfreqNat n (j.1 + 1) := by rfl

/-- Continuous-position modal damping vector `c(p) ∈ ℝⁿ` (`0`-indexed `j : Fin n`):
`c_{j+1}(p) = √(2 / (n + 1)) sin((j + 1) p n π / (n + 1))`. -/
noncomputable def stringModeVec (n : ℕ) (p : ℝ) (j : Fin n) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) + 1)) *
    Real.sin (((j.1 + 1 : ℕ) : ℝ) * p * (n : ℝ) * Real.pi / ((n : ℝ) + 1))

theorem stringModeVec_def (n : ℕ) (p : ℝ) (j : Fin n) :
    stringModeVec n p j = Real.sqrt (2 / ((n : ℝ) + 1)) *
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * p * (n : ℝ) * Real.pi / ((n : ℝ) + 1)) := by rfl

/-- `1`-indexed continuous-position modal damping coefficient:
`c_j(p, n) = √(2 / (n + 1)) sin(j p n π / (n + 1))`. -/
noncomputable def stringModeCoeffNat (n j : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) + 1)) *
    Real.sin ((j : ℝ) * p * (n : ℝ) * Real.pi / ((n : ℝ) + 1))

theorem stringModeCoeffNat_def (n j : ℕ) (p : ℝ) :
    stringModeCoeffNat n j p = Real.sqrt (2 / ((n : ℝ) + 1)) *
      Real.sin ((j : ℝ) * p * (n : ℝ) * Real.pi / ((n : ℝ) + 1)) := by rfl

@[simp]
theorem stringModeVec_eq_stringModeCoeffNat (n : ℕ) (p : ℝ) (j : Fin n) :
    stringModeVec n p j = stringModeCoeffNat n (j.1 + 1) p := by rfl

private lemma angle_mem_Icc_pi_div_two {n j : ℕ} (hjn : j ≤ n) :
    (j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    have hjn' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    nlinarith [Real.pi_pos]

/-- Positivity of `stringEigenfreqNat n j` for `1 ≤ j ≤ n`. -/
theorem stringEigenfreqNat_pos {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    0 < stringEigenfreqNat n j := by
  rw [stringEigenfreqNat_def]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hlt : (j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hjn' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  positivity

/-- Positivity of every discrete eigenfrequency `stringEigenfreq n j` (`j : Fin n`). -/
theorem stringEigenfreq_pos (n : ℕ) (j : Fin n) : 0 < stringEigenfreq n j :=
  stringEigenfreqNat_pos (Nat.succ_pos j.1) j.isLt

/-- Strict monotonicity of `stringEigenfreqNat n` on `0 ≤ j < k ≤ n`. -/
theorem stringEigenfreqNat_lt {n j k : ℕ} (hjk : j < k) (hkn : k ≤ n) :
    stringEigenfreqNat n j < stringEigenfreqNat n k := by
  rw [stringEigenfreqNat_def, stringEigenfreqNat_def]
  have hlt_ang : (j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) <
      (k : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hjk' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    nlinarith [Real.pi_pos]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin
    (angle_mem_Icc_pi_div_two (hjk.le.trans hkn)) (angle_mem_Icc_pi_div_two hkn) hlt_ang) two_pos

/-- The discrete eigenfrequencies `stringEigenfreq n : Fin n → ℝ` are strictly increasing:
`0 < ω₁ < ω₂ < ... < ω_n`. -/
theorem strictMono_stringEigenfreq (n : ℕ) : StrictMono (stringEigenfreq n) := fun _ _ hjk ↦
  stringEigenfreqNat_lt (Nat.succ_lt_succ hjk) (Nat.succ_le_of_lt (Fin.isLt _))

/-- Squared discrete eigenfrequency matches `Matrix.poissonTridiagEig`:
`stringEigenfreq n j ^ 2 = Matrix.poissonTridiagEig n j`. -/
theorem stringEigenfreq_sq_eq_poissonTridiagEig (n : ℕ) (j : Fin n) :
    stringEigenfreq n j ^ 2 = Matrix.poissonTridiagEig n j := by
  rw [stringEigenfreq_def, Matrix.poissonTridiagEig_def]
  have hang : ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * ((n : ℝ) + 1)) =
      ((j.1 : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) := by push_cast; rfl
  rw [hang]; ring

/-- Cosine identity for squared `1`-indexed discrete eigenfrequencies:
`ω_j² = 2 - 2 cos(j π / (n + 1))`. -/
theorem stringEigenfreqNat_sq_eq_two_sub_two_cos (n j : ℕ) :
    stringEigenfreqNat n j ^ 2 = 2 - 2 * Real.cos ((j : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  rw [stringEigenfreqNat_def]
  let θ : ℝ := (j : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))
  have h2θ : (j : ℝ) * Real.pi / ((n : ℝ) + 1) = 2 * θ := by
    dsimp [θ]
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h2θ, Real.cos_two_mul, Real.cos_sq']
  change (2 * Real.sin θ) ^ 2 = 2 - 2 * (2 * (1 - Real.sin θ ^ 2) - 1)
  ring

/-- Cosine identity for squared `0`-indexed discrete eigenfrequencies:
`ω_{j+1}² = 2 - 2 cos((j + 1) π / (n + 1))`. -/
theorem stringEigenfreq_sq_eq_two_sub_two_cos (n : ℕ) (j : Fin n) :
    stringEigenfreq n j ^ 2 =
      2 - 2 * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  rw [stringEigenfreq_sq_eq_poissonTridiagEig, Matrix.poissonTridiagEig_eq_two_sub_two_cos]
  push_cast; rfl

/-- Difference of squared eigenfrequencies in cosine form:
`ω_k² - ω_j² = 2 (cos(π j / (n + 1)) - cos(π k / (n + 1)))`. -/
theorem stringEigenfreqNat_sq_sub_sq (n j k : ℕ) :
    stringEigenfreqNat n k ^ 2 - stringEigenfreqNat n j ^ 2 =
      2 * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) := by
  rw [stringEigenfreqNat_sq_eq_two_sub_two_cos, stringEigenfreqNat_sq_eq_two_sub_two_cos,
    mul_comm (j : ℝ) Real.pi, mul_comm (k : ℝ) Real.pi]
  ring

/-- Difference of squared `0`-indexed eigenfrequencies in cosine form:
`ω_{k+1}² - ω_{j+1}² = 2 (cos(π (j + 1) / (n + 1)) - cos(π (k + 1) / (n + 1)))`. -/
theorem stringEigenfreq_sq_sub_stringEigenfreq_sq (n : ℕ) (j k : Fin n) :
    stringEigenfreq n k ^ 2 - stringEigenfreq n j ^ 2 =
      2 * (Real.cos (Real.pi * ((j.1 : ℝ) + 1) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * ((k.1 : ℝ) + 1) / ((n : ℝ) + 1))) := by
  rw [stringEigenfreq_eq_stringEigenfreqNat, stringEigenfreq_eq_stringEigenfreqNat,
    stringEigenfreqNat_sq_sub_sq]
  push_cast; rfl

/-- Squared `1`-indexed continuous modal damping coefficient:
`c_j(p, n)² = (2 / (n + 1)) sin²(π j n p / (n + 1))`. -/
theorem stringModeCoeffNat_sq (n j : ℕ) (p : ℝ) :
    stringModeCoeffNat n j p ^ 2 =
      (2 / ((n : ℝ) + 1)) * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 := by
  rw [stringModeCoeffNat_def, mul_pow, Real.sq_sqrt (by positivity)]
  rw [show (j : ℝ) * p * (n : ℝ) * Real.pi / ((n : ℝ) + 1) =
    Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1) by ring]

/-- DST-I orthogonality on the unit mass matrix `M = I_n`: `Qᵀ * 1 * Q = 1`. -/
theorem dstOneMatrix_transpose_mul_one_mul_dstOneMatrix (n : ℕ) :
    (Matrix.dstOneMatrix n)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.dstOneMatrix n = 1 := by
  rw [Matrix.mul_one, (Matrix.isSymm_dstOneMatrix n).eq, Matrix.dstOneMatrix_mul_self]

/-- **Exact DST-I diagonalization of the uniform mass-spring stiffness matrix** `K = T_n`:
`Qᵀ * T_n * Q = diag(ω₁², …, ω_n²)`. -/
theorem dstOneMatrix_transpose_mul_poissonTridiag_mul_dstOneMatrix (n : ℕ) :
    (Matrix.dstOneMatrix n)ᵀ * Matrix.poissonTridiag n * Matrix.dstOneMatrix n =
      Matrix.diagonal (fun j ↦ stringEigenfreq n j ^ 2) := by
  rw [(Matrix.isSymm_dstOneMatrix n).eq, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal]
  calc Matrix.dstOneMatrix n *
          (Matrix.dstOneMatrix n * Matrix.diagonal (Matrix.poissonTridiagEig n) *
            Matrix.dstOneMatrix n) * Matrix.dstOneMatrix n
      = (Matrix.dstOneMatrix n * Matrix.dstOneMatrix n) *
          Matrix.diagonal (Matrix.poissonTridiagEig n) *
          (Matrix.dstOneMatrix n * Matrix.dstOneMatrix n) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (Matrix.poissonTridiagEig n) := by
          rw [Matrix.dstOneMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal (fun j ↦ stringEigenfreq n j ^ 2) := by
          congr 1; ext j; exact (stringEigenfreq_sq_eq_poissonTridiagEig n j).symm

/-- Symmetric DST-I conjugation of `Matrix.poissonTridiag n`:
`Q * T_n * Q = diag(ω₁², …, ω_n²)`. -/
theorem dstOneMatrix_conj_poissonTridiag (n : ℕ) :
    Matrix.dstOneMatrix n * Matrix.poissonTridiag n * Matrix.dstOneMatrix n =
      Matrix.diagonal (fun j ↦ stringEigenfreq n j ^ 2) := by
  calc Matrix.dstOneMatrix n * Matrix.poissonTridiag n * Matrix.dstOneMatrix n
      = (Matrix.dstOneMatrix n)ᵀ * Matrix.poissonTridiag n * Matrix.dstOneMatrix n := by
          rw [(Matrix.isSymm_dstOneMatrix n).eq]
    _ = Matrix.diagonal (fun j ↦ stringEigenfreq n j ^ 2) :=
          dstOneMatrix_transpose_mul_poissonTridiag_mul_dstOneMatrix n

/-- At the discrete grid positions `p = (k + 1) / n` (`0 < n`), `stringModeVec n p` equals the
`k`-th column `u_k` of `Matrix.dstOneMatrix n`. -/
theorem stringModeVec_at_grid (n : ℕ) (hn : 0 < n) (k j : Fin n) :
    stringModeVec n (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) j = Matrix.dstOneMatrix n j k := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [stringModeVec_def, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply]
  congr 2
  have hmul : ((j.1 + 1 : ℕ) : ℝ) * (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) * Real.pi /
      ((n : ℝ) + 1) = ((((j.1 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi) / ((n : ℝ) + 1) := by
    push_cast; field_simp
  rw [hmul]

/-- Conjugating `e_k e_kᵀ` by `Matrix.dstOneMatrix n` yields `u_k u_kᵀ`. -/
theorem dstOneMatrix_conj_single (n : ℕ) (k : Fin n) :
    (Matrix.dstOneMatrix n)ᵀ * Matrix.single k k (1 : ℝ) * Matrix.dstOneMatrix n =
      Matrix.vecMulVec (fun j ↦ Matrix.dstOneMatrix n j k)
        (fun j ↦ Matrix.dstOneMatrix n j k) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hrow : ∀ r : Fin n, ((Matrix.dstOneMatrix n)ᵀ * Matrix.single k k (1 : ℝ)) i r =
      Matrix.dstOneMatrix n i k * Matrix.single k k (1 : ℝ) k r := fun r ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [Matrix.transpose_apply, (Matrix.isSymm_dstOneMatrix n).apply k i]
    · intro t _ htk; rw [Matrix.single_apply_of_row_ne htk.symm, mul_zero]
    · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim
  simp_rw [hrow]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.single_apply_same, mul_one, (Matrix.isSymm_dstOneMatrix n).apply k j]
  · intro r _ hrk; rw [Matrix.single_apply_of_col_ne k k hrk.symm, mul_zero, zero_mul]
  · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim

/-- Conjugating `e_k e_kᵀ` by `Matrix.dstOneMatrix n` yields `c((k + 1) / n) c((k + 1) / n)ᵀ`
whenever `0 < n`. -/
theorem dstOneMatrix_conj_single_eq_stringModeVec (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (Matrix.dstOneMatrix n)ᵀ * Matrix.single k k (1 : ℝ) * Matrix.dstOneMatrix n =
      Matrix.vecMulVec (stringModeVec n (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ)))
        (stringModeVec n (((k.1 + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  rw [dstOneMatrix_conj_single]
  congr 1 <;> ext j <;> exact (stringModeVec_at_grid n hn k j).symm

/-- For an irrational number `p` and a nonzero integer `m`, `sin(m π p) ≠ 0`. -/
theorem sin_pi_mul_ne_zero_of_irrational {p : ℝ} (hp : Irrational p) {m : ℤ} (hm : m ≠ 0) :
    Real.sin ((m : ℝ) * Real.pi * p) ≠ 0 := by
  rw [ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmul : (m : ℝ) * p = (k : ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith [hk]
  have hp_rat : p = (((k : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hm_ne]
    linarith
  exact hp ⟨(k : ℚ) / (m : ℚ), hp_rat.symm⟩

/-- Every component of `stringModeVec n p` is nonzero when `0 < n` and `p` is irrational. -/
theorem stringModeVec_ne_zero_of_irrational {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : Irrational p)
    (j : Fin n) : stringModeVec n p j ≠ 0 := by
  rw [stringModeVec_def]
  refine mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) ?_
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcross : (k : ℝ) * ((n : ℝ) + 1) * Real.pi =
      (((j.1 + 1) * n : ℕ) : ℝ) * Real.pi * p := by
    have hk' := congr_arg (fun x ↦ x * ((n : ℝ) + 1)) hk
    rw [div_mul_cancel₀ _ hn1_ne] at hk'
    push_cast at hk' ⊢
    linarith
  have hm_ne : (((j.1 + 1) * n : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.succ_ne_zero j.1) hn.ne'
  apply sin_pi_mul_ne_zero_of_irrational hp hm_ne
  rw [Real.sin_eq_zero_iff]
  refine ⟨k * ((n : ℤ) + 1), ?_⟩
  push_cast at hcross ⊢
  linarith

/-- For a unit-fraction damper position `p = 1 / q` and mode `1 ≤ k < q`,
`sin(π k / q) ≠ 0`. -/
theorem sin_pi_mul_pos_ne_zero_of_unitFraction {k q : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) :
    Real.sin (Real.pi * (k : ℝ) * (1 / (q : ℝ))) ≠ 0 := by
  have hpos : 0 < Real.pi * (k : ℝ) * (1 / (q : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans hk1 hkq)
    have hpi := Real.pi_pos
    positivity
  have hlt : Real.pi * (k : ℝ) * (1 / (q : ℝ)) < Real.pi := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_trans hk1 hkq)
    rw [mul_one_div, div_lt_iff₀ hq_pos]
    have hkq' : (k : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hkq
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

/-- Every component of `stringModeVec n (1 / q)` is nonzero when `0 < n` and `2 ≤ q`. -/
theorem stringModeVec_ne_zero_of_unitFraction {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (j : Fin n) : stringModeVec n (1 / (q : ℝ)) j ≠ 0 := by
  rw [stringModeVec_def]
  refine mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) ?_
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hm' := congr_arg (fun x ↦ x * ((q : ℝ) * ((n : ℝ) + 1))) hm
  field_simp [hq_ne, hn1_ne] at hm'
  have hmul_eq : ((j.1 + 1) * n : ℤ) = m * (q : ℤ) * ((n : ℤ) + 1) := by
    refine Int.cast_injective (α := ℝ) ?_
    push_cast at hm' ⊢
    linear_combination -hm'
  have hdvd : ((n : ℤ) + 1) ∣ ((j.1 + 1 : ℕ) : ℤ) * (n : ℤ) := by
    refine ⟨m * (q : ℤ), ?_⟩
    push_cast at hmul_eq ⊢
    linarith [hmul_eq]
  have hdvd_nat : n + 1 ∣ (j.1 + 1) * n := by exact_mod_cast hdvd
  have hcop : Nat.Coprime (n + 1) n := by simp
  have hdvd_j : n + 1 ∣ j.1 + 1 := hcop.dvd_of_dvd_mul_right hdvd_nat
  have hj_le : j.1 + 1 ≤ n := j.isLt
  have hle : n + 1 ≤ j.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd_j
  omega

/-- Explicit rational non-unit-fraction nodal example in `(0, 1)`: at `p = 2 / 3` and `n = 3`,
the second mode entry `stringModeVec 3 (2 / 3) 1` vanishes. -/
theorem stringModeVec_two_three_one_eq_zero :
    stringModeVec 3 (2 / 3) ⟨1, by decide⟩ = 0 := by
  rw [stringModeVec_def]
  suffices hsin : Real.sin ((((1 + 1 : ℕ) : ℝ) * (2 / 3) * (3 : ℕ) * Real.pi /
      ((3 : ℕ) + 1))) = 0 by
    simpa using Or.inr hsin
  rw [show (((1 + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) * Real.pi /
      (((3 : ℕ) : ℝ) + 1)) = Real.pi by norm_num, Real.sin_pi]

end DiscreteMassSpring

/-! ### 2. Continuous String and Rod Dispersion Formulas -/

section ContinuousStringRod

/-- `k`-th undamped eigenfrequency of the unit homogeneous Dirichlet string: `ω_k = k π`. -/
noncomputable def contStringEigenfreq (k : ℕ) : ℝ := (k : ℝ) * Real.pi

theorem contStringEigenfreq_def (k : ℕ) : contStringEigenfreq k = (k : ℝ) * Real.pi := by rfl

/-- Positivity of `contStringEigenfreq k` for `k > 0`. -/
theorem contStringEigenfreq_pos {k : ℕ} (hk : 0 < k) : 0 < contStringEigenfreq k := by
  rw [contStringEigenfreq_def]
  exact mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos

/-- `k`-th undamped eigenfrequency of the homogeneous rod/string model:
`ω_k = k π √(k² π² a₀ + k₀)`. -/
noncomputable def contRodEigenfreq (k : ℕ) (a₀ k₀ : ℝ) : ℝ :=
  (k : ℝ) * Real.pi * Real.sqrt ((k : ℝ) ^ 2 * Real.pi ^ 2 * a₀ + k₀)

theorem contRodEigenfreq_def (k : ℕ) (a₀ k₀ : ℝ) :
    contRodEigenfreq k a₀ k₀ =
      (k : ℝ) * Real.pi * Real.sqrt ((k : ℝ) ^ 2 * Real.pi ^ 2 * a₀ + k₀) := by rfl

/-- At `a₀ = 0, k₀ = 1`, `contRodEigenfreq` specializes to `contStringEigenfreq`. -/
theorem contRodEigenfreq_zero_one (k : ℕ) : contRodEigenfreq k 0 1 = contStringEigenfreq k := by
  rw [contRodEigenfreq_def, contStringEigenfreq_def]; simp

/-- Positivity of `contRodEigenfreq k a₀ k₀` when `k > 0` and `k² π² a₀ + k₀ > 0`. -/
theorem contRodEigenfreq_pos {k : ℕ} (hk : 0 < k) {a₀ k₀ : ℝ}
    (hpos : 0 < (k : ℝ) ^ 2 * Real.pi ^ 2 * a₀ + k₀) : 0 < contRodEigenfreq k a₀ k₀ := by
  rw [contRodEigenfreq_def]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos) (Real.sqrt_pos.mpr hpos)

/-- `k`-th `L²([0, 1])`-orthonormal Dirichlet eigenmode: `u_k(x) = (1 / √2) sin(k π x)`. -/
noncomputable def contStringMode (k : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Real.sin ((k : ℝ) * Real.pi * x)

theorem contStringMode_def (k : ℕ) (x : ℝ) :
    contStringMode k x = (1 / Real.sqrt 2) * Real.sin ((k : ℝ) * Real.pi * x) := by rfl

/-- Truncated continuous point-damper vector `c(y) ∈ ℝⁿ` with `j`-th component
`(1 / √2) sin((j + 1) π y)`. -/
noncomputable def contStringDampingVec (n : ℕ) (y : ℝ) : Fin n → ℝ :=
  fun j ↦ contStringMode (j.1 + 1) y

@[simp]
theorem contStringDampingVec_apply (n : ℕ) (y : ℝ) (j : Fin n) :
    contStringDampingVec n y j =
      (1 / Real.sqrt 2) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * y) := by rfl

@[simp] theorem contStringMode_zero (k : ℕ) : contStringMode k 0 = 0 := by
  simp [contStringMode_def]

@[simp] theorem contStringMode_one (k : ℕ) : contStringMode k 1 = 0 := by
  simp [contStringMode_def, Real.sin_nat_mul_pi]

/-- Every component of `contStringDampingVec n y` is nonzero when `y` is irrational. -/
theorem contStringDampingVec_ne_zero_of_irrational (n : ℕ) {y : ℝ} (hy : Irrational y)
    (j : Fin n) : contStringDampingVec n y j ≠ 0 := by
  rw [contStringDampingVec_apply]
  refine mul_ne_zero (by positivity) ?_
  have hm : ((j.1 + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j.1
  simpa using sin_pi_mul_ne_zero_of_irrational hy hm

/-- Cosine-sum expansion (Eq. (25)) of the squared Euclidean norm of
`contStringDampingVec n y`:
`‖c(y)‖² = n / 4 - (1 / 4) ∑_{j=0}^{n-1} cos(2 (j + 1) π y)`. -/
theorem normSq_contStringDampingVec (n : ℕ) (y : ℝ) :
    ∑ j : Fin n, (contStringDampingVec n y j) ^ 2 =
      (n : ℝ) / 4 -
        (1 / 4) * ∑ j : Fin n, Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * y)) := by
  have hterm : ∀ j : Fin n, (contStringDampingVec n y j) ^ 2 =
      (1 / 4) - (1 / 4) * Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * y)) := fun j ↦ by
    rw [contStringDampingVec_apply, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.cos_two_mul, Real.cos_sq']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma sin_mul_sum_cos_two_mul (n : ℕ) (θ : ℝ) :
    Real.sin θ * ∑ j : Fin n, Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) * θ) =
      Real.sin ((n : ℝ) * θ) * Real.cos (((n : ℝ) + 1) * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc]
    rw [ih]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    have h1 : 2 * (Real.sin ((n : ℝ) * θ) * Real.cos (((n : ℝ) + 1) * θ)) =
        Real.sin ((2 * (n : ℝ) + 1) * θ) - Real.sin θ := by
      have h : 2 * (Real.sin ((n : ℝ) * θ) * Real.cos (((n : ℝ) + 1) * θ)) =
          Real.sin ((n : ℝ) * θ + ((n : ℝ) + 1) * θ) +
            Real.sin ((n : ℝ) * θ - ((n : ℝ) + 1) * θ) := by
        linarith [Real.sin_add ((n : ℝ) * θ) (((n : ℝ) + 1) * θ),
          Real.sin_sub ((n : ℝ) * θ) (((n : ℝ) + 1) * θ)]
      have ha : (n : ℝ) * θ + ((n : ℝ) + 1) * θ = (2 * (n : ℝ) + 1) * θ := by ring
      have hb : (n : ℝ) * θ - ((n : ℝ) + 1) * θ = -θ := by ring
      rw [ha, hb, Real.sin_neg] at h
      linarith
    have h2 : 2 * (Real.sin θ * Real.cos (2 * ((n : ℝ) + 1) * θ)) =
        Real.sin ((2 * (n : ℝ) + 3) * θ) - Real.sin ((2 * (n : ℝ) + 1) * θ) := by
      have h : 2 * (Real.sin θ * Real.cos (2 * ((n : ℝ) + 1) * θ)) =
          Real.sin (θ + 2 * ((n : ℝ) + 1) * θ) + Real.sin (θ - 2 * ((n : ℝ) + 1) * θ) := by
        linarith [Real.sin_add θ (2 * ((n : ℝ) + 1) * θ), Real.sin_sub θ (2 * ((n : ℝ) + 1) * θ)]
      have ha : θ + 2 * ((n : ℝ) + 1) * θ = (2 * (n : ℝ) + 3) * θ := by ring
      have hb : θ - 2 * ((n : ℝ) + 1) * θ = -((2 * (n : ℝ) + 1) * θ) := by ring
      rw [ha, hb, Real.sin_neg] at h
      linarith
    have h3 : 2 * (Real.sin (((n : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1 + 1) * θ)) =
        Real.sin ((2 * (n : ℝ) + 3) * θ) - Real.sin θ := by
      have h : 2 * (Real.sin (((n : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1 + 1) * θ)) =
          Real.sin (((n : ℝ) + 1) * θ + ((n : ℝ) + 1 + 1) * θ) +
            Real.sin (((n : ℝ) + 1) * θ - ((n : ℝ) + 1 + 1) * θ) := by
        linarith [Real.sin_add (((n : ℝ) + 1) * θ) (((n : ℝ) + 1 + 1) * θ),
          Real.sin_sub (((n : ℝ) + 1) * θ) (((n : ℝ) + 1 + 1) * θ)]
      have ha : ((n : ℝ) + 1) * θ + ((n : ℝ) + 1 + 1) * θ = (2 * (n : ℝ) + 3) * θ := by ring
      have hb : ((n : ℝ) + 1) * θ - ((n : ℝ) + 1 + 1) * θ = -θ := by ring
      rw [ha, hb, Real.sin_neg] at h
      linarith
    linarith

/-- Closed-form Dirichlet cosine sum (Eq. (25)) for `sin(π y) ≠ 0`:
`∑_{j=0}^{n-1} cos(2 (j + 1) π y) = sin(n π y) cos((n + 1) π y) / sin(π y)`. -/
theorem sum_cos_two_mul_pi_mul (n : ℕ) {y : ℝ} (hy : Real.sin (Real.pi * y) ≠ 0) :
    ∑ j : Fin n, Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * y)) =
      Real.sin ((n : ℝ) * (Real.pi * y)) * Real.cos (((n : ℝ) + 1) * (Real.pi * y)) /
        Real.sin (Real.pi * y) := by
  have h := sin_mul_sum_cos_two_mul n (Real.pi * y)
  have hrew : ∀ j : Fin n,
      Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) * (Real.pi * y)) =
        Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * y)) := fun j ↦ by
    congr 1; ring
  simp_rw [hrew] at h
  rw [eq_div_iff hy]
  linarith

/-- Closed form (Eq. (25)) of `‖c(y)‖²` for `sin(π y) ≠ 0`. -/
theorem normSq_contStringDampingVec_closed (n : ℕ) {y : ℝ} (hy : Real.sin (Real.pi * y) ≠ 0) :
    ∑ j : Fin n, (contStringDampingVec n y j) ^ 2 =
      (n : ℝ) / 4 -
        (1 / 4) * (Real.sin ((n : ℝ) * (Real.pi * y)) *
          Real.cos (((n : ℝ) + 1) * (Real.pi * y)) / Real.sin (Real.pi * y)) := by
  rw [normSq_contStringDampingVec, sum_cos_two_mul_pi_mul n hy]

/-- First derivative of `contStringMode k`. -/
theorem hasDerivAt_contStringMode (k : ℕ) (x : ℝ) :
    HasDerivAt (contStringMode k)
      ((1 / Real.sqrt 2) * ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t))
      (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi)) x :=
    (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * x)).comp x hlin
  rw [show (1 / Real.sqrt 2) * ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * x) =
    (1 / Real.sqrt 2) * (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi)) by ring]
  exact hsin.const_mul (1 / Real.sqrt 2)

/-- Derivative formula `deriv (contStringMode k) x`. -/
theorem deriv_contStringMode (k : ℕ) (x : ℝ) :
    deriv (contStringMode k) x =
      (1 / Real.sqrt 2) * ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * x) :=
  (hasDerivAt_contStringMode k x).deriv

/-- Even-order iterated spatial derivatives of `contStringMode k`:
`(d^{2m}/dx^{2m}) u_k(x) = (-1)^m (k π)^{2m} u_k(x)`. -/
theorem iteratedDeriv_even_contStringMode (k m : ℕ) (x : ℝ) :
    iteratedDeriv (2 * m) (contStringMode k) x =
      (-1 : ℝ) ^ m * ((k : ℝ) * Real.pi) ^ (2 * m) * contStringMode k x := by
  have hfn : contStringMode k = fun t ↦ (1 / Real.sqrt 2) * Real.sin ((k : ℝ) * Real.pi * t) :=
    rfl
  rw [hfn, iteratedDeriv_const_mul_field (1 / Real.sqrt 2)
    (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t))]
  have hcomp := congr_fun
    (iteratedDeriv_comp_const_mul (n := 2 * m) Real.contDiff_sin ((k : ℝ) * Real.pi)) x
  rw [hcomp, Real.iteratedDeriv_even_sin m]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  ring

/-- Second spatial derivative of `contStringMode k`: `u_k''(x) = -(k π)² u_k(x)`. -/
theorem iteratedDeriv_two_contStringMode (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (contStringMode k) x = -(((k : ℝ) * Real.pi) ^ 2) * contStringMode k x := by
  have h := iteratedDeriv_even_contStringMode k 1 x; norm_num at h; linarith

/-- Fourth spatial derivative of `contStringMode k`: `u_k''''(x) = (k π)⁴ u_k(x)`. -/
theorem iteratedDeriv_four_contStringMode (k : ℕ) (x : ℝ) :
    iteratedDeriv 4 (contStringMode k) x = ((k : ℝ) * Real.pi) ^ 4 * contStringMode k x := by
  have h := iteratedDeriv_even_contStringMode k 2 x; norm_num at h; linarith

@[simp] theorem iteratedDeriv_two_contStringMode_zero (k : ℕ) :
    iteratedDeriv 2 (contStringMode k) 0 = 0 := by
  rw [iteratedDeriv_two_contStringMode, contStringMode_zero, mul_zero]

@[simp] theorem iteratedDeriv_two_contStringMode_one (k : ℕ) :
    iteratedDeriv 2 (contStringMode k) 1 = 0 := by
  rw [iteratedDeriv_two_contStringMode, contStringMode_one, mul_zero]

/-- Continuous string Helmholtz eigenvalue equation `ω_k² u_k + u_k'' = 0`. -/
theorem contStringMode_ode (k : ℕ) (x : ℝ) :
    contStringEigenfreq k ^ 2 * contStringMode k x + iteratedDeriv 2 (contStringMode k) x = 0 := by
  rw [contStringEigenfreq_def, iteratedDeriv_two_contStringMode]; ring

/-- Continuous stationary rod/string eigenvalue equation `-ω_k² u - k₀ u'' + a₀ u'''' = 0` at
`u = contStringMode k` and `ω_k = contRodEigenfreq k a₀ k₀`. -/
theorem contRodMode_ode (k : ℕ) {a₀ k₀ : ℝ}
    (hnonneg : 0 ≤ (k : ℝ) ^ 2 * Real.pi ^ 2 * a₀ + k₀) (x : ℝ) :
    -(contRodEigenfreq k a₀ k₀ ^ 2) * contStringMode k x +
        (-k₀ * iteratedDeriv 2 (contStringMode k) x +
          a₀ * iteratedDeriv 4 (contStringMode k) x) = 0 := by
  rw [iteratedDeriv_two_contStringMode, iteratedDeriv_four_contStringMode]
  have hsq : contRodEigenfreq k a₀ k₀ ^ 2 =
      ((k : ℝ) * Real.pi) ^ 2 * ((k : ℝ) ^ 2 * Real.pi ^ 2 * a₀ + k₀) := by
    rw [contRodEigenfreq_def, mul_pow, Real.sq_sqrt hnonneg]
  rw [hsq]; ring

end ContinuousStringRod

/-! ### 3. Finite-`n` Trigonometric Expressions for Energy and Displacement Criteria -/

section FiniteNTrigonometric

/-- Finite-`n` energy-criterion coefficient `a(n)`. -/
noncomputable def stringEnergyA (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s,
    ((n : ℝ) + 1) / Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2

theorem stringEnergyA_def (s n : ℕ) (p : ℝ) : stringEnergyA s n p = ∑ k ∈ Finset.Icc 1 s,
    ((n : ℝ) + 1) / Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 := by rfl

/-- Finite-`n` energy-criterion first block `b₁(n)`. -/
noncomputable def stringEnergyB1 (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
    (4 * ((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2)

theorem stringEnergyB1_def (s n : ℕ) (p : ℝ) : stringEnergyB1 s n p = ∑ k ∈ Finset.Icc 1 s,
    Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
      (4 * ((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2) := by rfl

/-- Pairwise coupling kernel `n * Γ(j, k, p)` appearing in the finite-`n` sum `b₂(n)`. -/
noncomputable def stringEnergyGamma (j k n : ℕ) (p : ℝ) : ℝ :=
  (2 * Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
      (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) +
    2 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
      (3 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)) /
    (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
      Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2)

theorem stringEnergyGamma_def (j k n : ℕ) (p : ℝ) : stringEnergyGamma j k n p =
    (2 * Real.sin (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
        (Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) +
      2 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 *
        (3 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
          Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)) /
      (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2) := by rfl

/-- Finite-`n` energy-criterion second block `b₂(n)`. -/
noncomputable def stringEnergyB2 (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k, stringEnergyGamma j k n p

theorem stringEnergyB2_def (s n : ℕ) (p : ℝ) : stringEnergyB2 s n p =
    ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k, stringEnergyGamma j k n p := by rfl

/-- Finite-`n` energy-criterion third block `b₃(n)`. -/
noncomputable def stringEnergyB3 (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 4 * ((n : ℝ) + 1) *
    (Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 /
      Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) *
    (∑ j ∈ (Finset.Icc 1 n).erase k,
      Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
        (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2

theorem stringEnergyB3_def (s n : ℕ) (p : ℝ) : stringEnergyB3 s n p =
    ∑ k ∈ Finset.Icc 1 s, 4 * ((n : ℝ) + 1) *
      (Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 /
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) *
      (∑ j ∈ (Finset.Icc 1 n).erase k,
        Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
          (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2 := by rfl

/-- Total finite-`n` energy-criterion coefficient `b(n) = b₁(n) + b₂(n) + b₃(n)`. -/
noncomputable def stringEnergyB (s n : ℕ) (p : ℝ) : ℝ :=
  stringEnergyB1 s n p + stringEnergyB2 s n p + stringEnergyB3 s n p

theorem stringEnergyB_def (s n : ℕ) (p : ℝ) :
    stringEnergyB s n p =
      stringEnergyB1 s n p + stringEnergyB2 s n p + stringEnergyB3 s n p := by rfl

/-- Exact finite-`n` displacement-criterion coefficient `a_K^{true}(n)` for `Ω_s⁻² ⊕ 0_n`. -/
noncomputable def stringDispATrue (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ((n : ℝ) + 1) /
    (8 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
      Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)

theorem stringDispATrue_def (s n : ℕ) (p : ℝ) : stringDispATrue s n p =
    ∑ k ∈ Finset.Icc 1 s, ((n : ℝ) + 1) /
      (8 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) := by rfl

/-- Printed finite-`n` displacement-criterion coefficient `a_K(n)` carrying numerator factor `2`. -/
noncomputable def stringDispAPaper (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ((n : ℝ) + 1) /
    (4 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
      Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)

theorem stringDispAPaper_def (s n : ℕ) (p : ℝ) : stringDispAPaper s n p =
    ∑ k ∈ Finset.Icc 1 s, ((n : ℝ) + 1) /
      (4 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 *
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) := by rfl

/-- Exact factor-of-two relation `stringDispAPaper s n p = 2 * stringDispATrue s n p`. -/
theorem stringDispAPaper_eq_two_mul_stringDispATrue (s n : ℕ) (p : ℝ) :
    stringDispAPaper s n p = 2 * stringDispATrue s n p := by
  rw [stringDispAPaper_def, stringDispATrue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set A := Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2
  set B := Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2
  by_cases hAB : A * B = 0
  · have h4 : 4 * A * B = 0 := by rw [mul_assoc, hAB, mul_zero]
    have h8 : 8 * A * B = 0 := by rw [mul_assoc, hAB, mul_zero]
    rw [h4, h8, div_zero, mul_zero]
  · field_simp [hAB]; ring

/-- Finite-`n` displacement-criterion first block `b_{K1}(n)`. -/
noncomputable def stringDispB1 (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
    (16 * ((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 4)

theorem stringDispB1_def (s n : ℕ) (p : ℝ) : stringDispB1 s n p = ∑ k ∈ Finset.Icc 1 s,
    Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
      (16 * ((n : ℝ) + 1) * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 4) := by rfl

/-- Finite-`n` displacement-criterion second block `b_{K2}(n)` from the `Ω_s⁻² ⊕ 0_n`
Lyapunov trace formula. -/
noncomputable def stringDispB2 (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k,
    (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
      Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
      (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
        Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2)

theorem stringDispB2_def (s n : ℕ) (p : ℝ) : stringDispB2 s n p =
    ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k,
      (2 * Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 +
        Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2) /
        (2 * ((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))) ^ 2) := by rfl

/-- Finite-`n` displacement-criterion third block `b_{K3}(n)`. -/
noncomputable def stringDispB3 (s n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s,
    (((n : ℝ) + 1) / (2 * Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)) *
      (∑ j ∈ (Finset.Icc 1 n).erase k,
        Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
          (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
            Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2

theorem stringDispB3_def (s n : ℕ) (p : ℝ) : stringDispB3 s n p =
    ∑ k ∈ Finset.Icc 1 s,
      (((n : ℝ) + 1) / (2 * Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2)) *
        (∑ j ∈ (Finset.Icc 1 n).erase k,
          Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
            (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
              Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))))) ^ 2 := by rfl

/-- Total finite-`n` displacement-criterion coefficient
`b_K(n) = b_{K1}(n) + b_{K2}(n) + b_{K3}(n)`. -/
noncomputable def stringDispB (s n : ℕ) (p : ℝ) : ℝ :=
  stringDispB1 s n p + stringDispB2 s n p + stringDispB3 s n p

theorem stringDispB_def (s n : ℕ) (p : ℝ) :
    stringDispB s n p = stringDispB1 s n p + stringDispB2 s n p + stringDispB3 s n p := by rfl

/-! #### `1`-Indexed Veselić Trace Sums and Trigonometric Simplifications -/

/-- Restricted `s`-mode Veselić energy `a` sum `∑_{k=1}^s 2 / c_k²`. -/
noncomputable def veselicEnergyA (s : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 2 / c k ^ 2

theorem veselicEnergyA_def (s : ℕ) (c : ℕ → ℝ) :
    veselicEnergyA s c = ∑ k ∈ Finset.Icc 1 s, 2 / c k ^ 2 := by rfl

/-- Restricted `s`-mode Veselić energy first sum `∑_{k=1}^s c_k² / (2 ω_k²)`. -/
noncomputable def veselicEnergyB1 (s : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, c k ^ 2 / (2 * ω k ^ 2)

theorem veselicEnergyB1_def (s : ℕ) (ω c : ℕ → ℝ) :
    veselicEnergyB1 s ω c = ∑ k ∈ Finset.Icc 1 s, c k ^ 2 / (2 * ω k ^ 2) := by rfl

/-- Restricted `s`-mode Veselić energy second sum over `k ∈ [1, s]` and `j ∈ [1, n] \ {k}`. -/
noncomputable def veselicEnergyB2 (s n : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k,
    (ω k ^ 2 * (3 * c j ^ 2 + c k ^ 2) + ω j ^ 2 * (c j ^ 2 + c k ^ 2)) /
      (ω k ^ 2 - ω j ^ 2) ^ 2

theorem veselicEnergyB2_def (s n : ℕ) (ω c : ℕ → ℝ) : veselicEnergyB2 s n ω c =
    ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ (Finset.Icc 1 n).erase k,
      (ω k ^ 2 * (3 * c j ^ 2 + c k ^ 2) + ω j ^ 2 * (c j ^ 2 + c k ^ 2)) /
        (ω k ^ 2 - ω j ^ 2) ^ 2 := by rfl

/-- Restricted `s`-mode Veselić energy third sum over `k ∈ [1, s]` and `j ∈ [1, n] \ {k}`. -/
noncomputable def veselicEnergyB3 (s n : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 2 * (ω k ^ 2 / c k ^ 2) *
    (∑ j ∈ (Finset.Icc 1 n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2

theorem veselicEnergyB3_def (s n : ℕ) (ω c : ℕ → ℝ) : veselicEnergyB3 s n ω c =
    ∑ k ∈ Finset.Icc 1 s, 2 * (ω k ^ 2 / c k ^ 2) *
      (∑ j ∈ (Finset.Icc 1 n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2 := by rfl

/-- Total restricted `s`-mode Veselić energy `b` sum. -/
noncomputable def veselicEnergyB (s n : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  veselicEnergyB1 s ω c + veselicEnergyB2 s n ω c + veselicEnergyB3 s n ω c

theorem veselicEnergyB_def (s n : ℕ) (ω c : ℕ → ℝ) : veselicEnergyB s n ω c =
    veselicEnergyB1 s ω c + veselicEnergyB2 s n ω c + veselicEnergyB3 s n ω c := by rfl

/-- Exact restricted `s`-mode Veselić displacement `a_K^{true}` sum `∑_{k=1}^s 1 / (ω_k² c_k²)`. -/
noncomputable def veselicDispATrue (s : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 1 / (ω k ^ 2 * c k ^ 2)

theorem veselicDispATrue_def (s : ℕ) (ω c : ℕ → ℝ) :
    veselicDispATrue s ω c = ∑ k ∈ Finset.Icc 1 s, 1 / (ω k ^ 2 * c k ^ 2) := by rfl

/-- Printed restricted `s`-mode Veselić displacement `a_K` sum `∑_{k=1}^s 2 / (ω_k² c_k²)`. -/
noncomputable def veselicDispAPaper (s : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, 2 / (ω k ^ 2 * c k ^ 2)

theorem veselicDispAPaper_def (s : ℕ) (ω c : ℕ → ℝ) :
    veselicDispAPaper s ω c = ∑ k ∈ Finset.Icc 1 s, 2 / (ω k ^ 2 * c k ^ 2) := by rfl

/-- Restricted `s`-mode Veselić displacement first sum `∑_{k=1}^s c_k² / (2 ω_k⁴)`. -/
noncomputable def veselicDispB1 (s : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, c k ^ 2 / (2 * ω k ^ 4)

theorem veselicDispB1_def (s : ℕ) (ω c : ℕ → ℝ) :
    veselicDispB1 s ω c = ∑ k ∈ Finset.Icc 1 s, c k ^ 2 / (2 * ω k ^ 4) := by rfl

/-- Restricted `s`-mode Veselić displacement second sum from the `Ω_s⁻² ⊕ 0_n` trace formula. -/
noncomputable def veselicDispB2 (s n : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, (1 / ω k ^ 2) * ∑ j ∈ (Finset.Icc 1 n).erase k,
    (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2

theorem veselicDispB2_def (s n : ℕ) (ω c : ℕ → ℝ) : veselicDispB2 s n ω c =
    ∑ k ∈ Finset.Icc 1 s, (1 / ω k ^ 2) * ∑ j ∈ (Finset.Icc 1 n).erase k,
      (2 * ω k ^ 2 * c j ^ 2 + ω k ^ 2 * c k ^ 2) / (ω k ^ 2 - ω j ^ 2) ^ 2 := by rfl

/-- Restricted `s`-mode Veselić displacement third sum from the `Ω_s⁻² ⊕ 0_n` trace formula. -/
noncomputable def veselicDispB3 (s n : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 s, (1 / ω k ^ 2) * (ω k ^ 2 / c k ^ 2) *
    (∑ j ∈ (Finset.Icc 1 n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2

theorem veselicDispB3_def (s n : ℕ) (ω c : ℕ → ℝ) : veselicDispB3 s n ω c =
    ∑ k ∈ Finset.Icc 1 s, (1 / ω k ^ 2) * (ω k ^ 2 / c k ^ 2) *
      (∑ j ∈ (Finset.Icc 1 n).erase k, c j ^ 2 / (ω k ^ 2 - ω j ^ 2)) ^ 2 := by rfl

/-- Total restricted `s`-mode Veselić displacement `b_K` sum. -/
noncomputable def veselicDispB (s n : ℕ) (ω c : ℕ → ℝ) : ℝ :=
  veselicDispB1 s ω c + veselicDispB2 s n ω c + veselicDispB3 s n ω c

theorem veselicDispB_def (s n : ℕ) (ω c : ℕ → ℝ) : veselicDispB s n ω c =
    veselicDispB1 s ω c + veselicDispB2 s n ω c + veselicDispB3 s n ω c := by rfl

private lemma stringEigenfreqNat_sq_eq_four_sin_sq (n k : ℕ) :
    stringEigenfreqNat n k ^ 2 = 4 * Real.sin (Real.pi * (k : ℝ) / (2 * (n : ℝ) + 2)) ^ 2 := by
  rw [stringEigenfreqNat_def, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  congr 3; ring

private lemma stringEigenfreqNat_sq_eq_four_sin_sq' (n k : ℕ) :
    stringEigenfreqNat n k ^ 2 = 4 * Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2 := by
  rw [stringEigenfreqNat_sq_eq_four_sin_sq]
  congr 3; ring

private lemma sum_stringMode_inner_ratio_eq (k n : ℕ) (p : ℝ) :
    (∑ j ∈ (Finset.Icc 1 n).erase k,
      stringModeCoeffNat n j p ^ 2 / (stringEigenfreqNat n k ^ 2 - stringEigenfreqNat n j ^ 2)) =
    ∑ j ∈ (Finset.Icc 1 n).erase k,
      Real.sin (Real.pi * (j : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2 /
        (((n : ℝ) + 1) * (Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
          Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1)))) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stringModeCoeffNat_sq, stringEigenfreqNat_sq_sub_sq]
  set D := Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
    Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))
  by_cases hD : D = 0
  · simp [hD]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Trigonometric expansion of `veselicEnergyA` at `c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicEnergyA_eq_stringEnergyA (s n : ℕ) (p : ℝ) :
    veselicEnergyA s (fun k ↦ stringModeCoeffNat n k p) = stringEnergyA s n p := by
  rw [veselicEnergyA_def, stringEnergyA_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stringModeCoeffNat_sq]
  set S := Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2
  by_cases hS : S = 0
  · simp [hS]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Trigonometric expansion of `veselicEnergyB1` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicEnergyB1_eq_stringEnergyB1 (s n : ℕ) (p : ℝ) :
    veselicEnergyB1 s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringEnergyB1 s n p := by
  rw [veselicEnergyB1_def, stringEnergyB1_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stringModeCoeffNat_sq, stringEigenfreqNat_sq_eq_four_sin_sq']
  set W := Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2
  by_cases hW : W = 0
  · simp [hW]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Trigonometric expansion of `veselicEnergyB2` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicEnergyB2_eq_stringEnergyB2 (s n : ℕ) (p : ℝ) :
    veselicEnergyB2 s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringEnergyB2 s n p := by
  rw [veselicEnergyB2_def, stringEnergyB2_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stringEnergyGamma_def, stringEigenfreqNat_sq_sub_sq,
    stringEigenfreqNat_sq_eq_four_sin_sq n k, stringEigenfreqNat_sq_eq_four_sin_sq n j,
    stringModeCoeffNat_sq, stringModeCoeffNat_sq]
  set D := Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
    Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))
  by_cases hD : D = 0
  · simp [hD]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

/-- Trigonometric expansion of `veselicEnergyB3` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicEnergyB3_eq_stringEnergyB3 (s n : ℕ) (p : ℝ) :
    veselicEnergyB3 s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringEnergyB3 s n p := by
  rw [veselicEnergyB3_def, stringEnergyB3_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_stringMode_inner_ratio_eq, stringEigenfreqNat_sq_eq_four_sin_sq, stringModeCoeffNat_sq]
  congr 1
  set Sk := Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2
  by_cases hSk : Sk = 0
  · simp [hSk]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Trigonometric expansion of `veselicEnergyB` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicEnergyB_eq_stringEnergyB (s n : ℕ) (p : ℝ) :
    veselicEnergyB s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringEnergyB s n p := by
  rw [veselicEnergyB_def, stringEnergyB_def, veselicEnergyB1_eq_stringEnergyB1,
    veselicEnergyB2_eq_stringEnergyB2, veselicEnergyB3_eq_stringEnergyB3]

/-- Trigonometric expansion of `veselicDispATrue` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicDispATrue_eq_stringDispATrue (s n : ℕ) (p : ℝ) :
    veselicDispATrue s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringDispATrue s n p := by
  rw [veselicDispATrue_def, stringDispATrue_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stringEigenfreqNat_sq_eq_four_sin_sq', stringModeCoeffNat_sq]
  set W := Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1))) ^ 2
  set S := Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2
  by_cases hW : W = 0
  · simp [hW]
  · by_cases hS : S = 0
    · simp [hS]
    · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring

/-- Trigonometric expansion of `veselicDispAPaper` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicDispAPaper_eq_stringDispAPaper (s n : ℕ) (p : ℝ) :
    veselicDispAPaper s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringDispAPaper s n p := by
  have h2 : veselicDispAPaper s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      2 * veselicDispATrue s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) := by
    rw [veselicDispAPaper_def, veselicDispATrue_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h2, veselicDispATrue_eq_stringDispATrue, stringDispAPaper_eq_two_mul_stringDispATrue]

/-- Trigonometric expansion of `veselicDispB1` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p`. -/
theorem veselicDispB1_eq_stringDispB1 (s n : ℕ) (p : ℝ) :
    veselicDispB1 s (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringDispB1 s n p := by
  rw [veselicDispB1_def, stringDispB1_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show stringEigenfreqNat n k ^ 4 = (stringEigenfreqNat n k ^ 2) ^ 2 by ring,
    stringEigenfreqNat_sq_eq_four_sin_sq', stringModeCoeffNat_sq]
  set w := Real.sin (Real.pi * (k : ℝ) / (2 * ((n : ℝ) + 1)))
  by_cases hw : w = 0
  · simp [hw]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

/-- Trigonometric expansion of `veselicDispB2` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p` for `s ≤ n`. -/
theorem veselicDispB2_eq_stringDispB2 {s n : ℕ} (hs : s ≤ n) (p : ℝ) :
    veselicDispB2 s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringDispB2 s n p := by
  rw [veselicDispB2_def, stringDispB2_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  have hω_ne : stringEigenfreqNat n k ≠ 0 :=
    (stringEigenfreqNat_pos hk_mem.1 (hk_mem.2.trans hs)).ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcancel :
      (1 / stringEigenfreqNat n k ^ 2) *
          ((2 * stringEigenfreqNat n k ^ 2 * stringModeCoeffNat n j p ^ 2 +
            stringEigenfreqNat n k ^ 2 * stringModeCoeffNat n k p ^ 2) /
          (stringEigenfreqNat n k ^ 2 - stringEigenfreqNat n j ^ 2) ^ 2) =
        (2 * stringModeCoeffNat n j p ^ 2 + stringModeCoeffNat n k p ^ 2) /
          (stringEigenfreqNat n k ^ 2 - stringEigenfreqNat n j ^ 2) ^ 2 := by
    field_simp
  rw [hcancel, stringModeCoeffNat_sq, stringModeCoeffNat_sq, stringEigenfreqNat_sq_sub_sq]
  set D := Real.cos (Real.pi * (j : ℝ) / ((n : ℝ) + 1)) -
    Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 1))
  by_cases hD : D = 0
  · simp [hD]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Trigonometric expansion of `veselicDispB3` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p` for `s ≤ n`. -/
theorem veselicDispB3_eq_stringDispB3 {s n : ℕ} (hs : s ≤ n) (p : ℝ) :
    veselicDispB3 s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringDispB3 s n p := by
  rw [veselicDispB3_def, stringDispB3_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  have hω_ne : stringEigenfreqNat n k ≠ 0 :=
    (stringEigenfreqNat_pos hk_mem.1 (hk_mem.2.trans hs)).ne'
  rw [sum_stringMode_inner_ratio_eq]
  congr 1
  have hcancel : (1 / stringEigenfreqNat n k ^ 2) *
      (stringEigenfreqNat n k ^ 2 / stringModeCoeffNat n k p ^ 2) =
      1 / stringModeCoeffNat n k p ^ 2 := by field_simp
  rw [hcancel, stringModeCoeffNat_sq]
  set Sk := Real.sin (Real.pi * (k : ℝ) * (n : ℝ) * p / ((n : ℝ) + 1)) ^ 2
  by_cases hSk : Sk = 0
  · simp [hSk]
  · have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Trigonometric expansion of `veselicDispB` at `ω = stringEigenfreqNat n` and
`c = fun k ↦ stringModeCoeffNat n k p` for `s ≤ n`. -/
theorem veselicDispB_eq_stringDispB {s n : ℕ} (hs : s ≤ n) (p : ℝ) :
    veselicDispB s n (stringEigenfreqNat n) (fun k ↦ stringModeCoeffNat n k p) =
      stringDispB s n p := by
  rw [veselicDispB_def, stringDispB_def, veselicDispB1_eq_stringDispB1,
    veselicDispB2_eq_stringDispB2 hs, veselicDispB3_eq_stringDispB3 hs]

end FiniteNTrigonometric

end Papers.arxiv_2505_15640
