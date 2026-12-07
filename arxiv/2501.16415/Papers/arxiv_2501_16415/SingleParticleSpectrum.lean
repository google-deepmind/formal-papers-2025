module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v2), https://arxiv.org/abs/2501.16415v2, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2501_16415.MajoranaMapping

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Particle Spectrum, Phase Shift, Bound Mode, and Ground-State Energy

Formalizes single-particle quantization, boundary scattering phase shift, boundary bound mode,
and ground-state energy integrals for the two decoupled Majorana chains of the boundary-defect
quantum $XX$ chain (Eqs. (4)–(6) of Tang–Kattel–Pixley–Andrei, `arXiv:2501.16415v2`).

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open QuantumInformation
open scoped Matrix

noncomputable section

private lemma chebyshevU_eval_add_two (R : Type*) [CommRing R] (k : ℕ) (y : R) :
    (Polynomial.Chebyshev.U R (k + 2 : ℕ)).eval y =
      2 * y * (Polynomial.Chebyshev.U R (k + 1 : ℕ)).eval y -
        (Polynomial.Chebyshev.U R k).eval y := by
  have hrec := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.U_add_two R k)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hrec
  rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]; exact hrec

private lemma sum_fin_ite_eq {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (hf : n ≤ k → f k = 0) :
    (∑ j : Fin n, if (j : ℕ) = k then f j else 0) = f k := by
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ k from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hf (by omega)]; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma sq_lt_two_of_lt_sqrt {J : ℝ} (hJ0 : 0 ≤ J) (hJ2 : J < Real.sqrt 2) : J ^ 2 < 2 := by
  have hsq := mul_self_lt_mul_self hJ0 hJ2; rwa [Real.mul_self_sqrt (by norm_num), ← sq] at hsq

private lemma matrix_map_real {m n : Type*} (M : Matrix m n ℝ) : M.map (algebraMap ℝ ℝ) = M := by
  ext a b; simp

private lemma sin_three_term (a k : ℝ) :
    Real.sin (a + k) + Real.sin (a - k) = 2 * Real.cos k * Real.sin a := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma sinh_three_term (a t : ℝ) :
    Real.sinh (a + t) + Real.sinh (a - t) = 2 * Real.cosh t * Real.sinh a := by
  rw [Real.sinh_add, Real.sinh_sub]; ring

private lemma hasDerivAt_sinh_mul (c t : ℝ) :
    HasDerivAt (fun x ↦ Real.sinh (c * x)) (c * Real.cosh (c * t)) t :=
  ((Real.hasDerivAt_sinh _).scomp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp)

/-! ### 1. Path Adjacency and Uncoupled Chain Quantization -/

/-- Symmetry of the $n \times n$ open-boundary path adjacency matrix. -/
theorem isSymm_pathAdjacencyMatrix (n : ℕ) : (pathAdjacencyMatrix n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, pathAdjacencyMatrix_apply, or_comm]

/-- Hermitian property of the $n \times n$ open-boundary path adjacency matrix. -/
theorem isHermitian_pathAdjacencyMatrix (n : ℕ) : (pathAdjacencyMatrix n).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, pathAdjacencyMatrix_apply, or_comm]

/-- Characteristic polynomial of `pathAdjacencyMatrix n`: $\det(2 y I_n - A_n) = U_n(y)$. -/
theorem det_sub_pathAdjacencyMatrix (R : Type*) [CommRing R] [Algebra ℝ R] (n : ℕ) (y : R) :
    ((2 * y) • (1 : Matrix (Fin n) (Fin n) R) -
      (pathAdjacencyMatrix n).map (algebraMap ℝ R)).det =
      (Polynomial.Chebyshev.U R n).eval y := by
  have hmat : (2 * y) • (1 : Matrix (Fin n) (Fin n) R) -
      (pathAdjacencyMatrix n).map (algebraMap ℝ R) =
      Matrix.tridiagonalMatrix (fun _ ↦ (-1 : R)) (fun _ ↦ 2 * y) (fun _ ↦ (-1 : R)) n := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, pathAdjacencyMatrix_apply, Matrix.tridiagonalMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp only [hij, hval, ↓reduceIte, mul_zero, zero_sub]
      split_ifs <;> first | (exfalso; omega) | simp
  rw [hmat]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun k ↦ (Polynomial.Chebyshev.U R k).eval y) (by simp) (fun _ ↦ by simp) fun k _ ↦ ?_
  rw [chebyshevU_eval_add_two]; ring

/-- Open-boundary standing-wave momentum $k_{j,1} = \pi j / (N + 1)$ of the uncoupled chain. -/
def uncoupledMomentum (N j : ℕ) : ℝ := Real.pi * (j : ℝ) / ((N : ℝ) + 1)

/-- Definitional expansion of `uncoupledMomentum`. -/
lemma uncoupledMomentum_def (N j : ℕ) :
    uncoupledMomentum N j = Real.pi * (j : ℝ) / ((N : ℝ) + 1) := by rfl

/-- Zero mode momentum vanishes. -/
@[simp]
lemma uncoupledMomentum_zero (N : ℕ) : uncoupledMomentum N 0 = 0 := by simp [uncoupledMomentum_def]

/-- Positivity of `uncoupledMomentum N j` for $j \ge 1$. -/
lemma uncoupledMomentum_pos {N j : ℕ} (hj : 0 < j) : 0 < uncoupledMomentum N j :=
  div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hj)) (by positivity)

/-- Upper bound `uncoupledMomentum N j < Real.pi` for $j \le N$. -/
lemma uncoupledMomentum_lt_pi {N j : ℕ} (hj : j ≤ N) : uncoupledMomentum N j < Real.pi := by
  rw [uncoupledMomentum_def, div_lt_iff₀ (by positivity)]
  have hj' : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj; nlinarith [Real.pi_pos]

/-- Half-band bound `uncoupledMomentum N j < Real.pi / 2` for $2j \le N$. -/
lemma uncoupledMomentum_lt_pi_div_two {N j : ℕ} (hj : 2 * j ≤ N) :
    uncoupledMomentum N j < Real.pi / 2 := by
  rw [uncoupledMomentum_def, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hj' : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

/-- Strict monotonicity of `uncoupledMomentum N` in the mode index $j$. -/
lemma uncoupledMomentum_strictMono (N : ℕ) : StrictMono (uncoupledMomentum N) := fun _ _ hab ↦
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) Real.pi_pos) (by positivity)

/-- Standing-wave spatial profile $w_r(k) = \sin((r + 1) k)$ on the $n$-site open chain. -/
def uncoupledModeVec (n : ℕ) (k : ℝ) : Fin n → ℝ := fun r ↦ Real.sin (((r : ℕ) + 1 : ℝ) * k)

/-- Definitional expansion of `uncoupledModeVec`. -/
lemma uncoupledModeVec_def (n : ℕ) (k : ℝ) :
    uncoupledModeVec n k = fun r : Fin n ↦ Real.sin (((r : ℕ) + 1 : ℝ) * k) := by rfl

/-- Entrywise evaluation of `uncoupledModeVec`. -/
@[simp]
lemma uncoupledModeVec_apply (n : ℕ) (k : ℝ) (r : Fin n) :
    uncoupledModeVec n k r = Real.sin (((r : ℕ) + 1 : ℝ) * k) := by rfl

/-- Standing-wave eigenvector equation: if $\sin((n + 1)k) = 0$, $A_n w(k) = 2 \cos(k)\, w(k)$. -/
theorem pathAdjacencyMatrix_mulVec_sin (n : ℕ) (k : ℝ)
    (hk : Real.sin (((n : ℝ) + 1) * k) = 0) :
    pathAdjacencyMatrix n *ᵥ uncoupledModeVec n k = (2 * Real.cos k) • uncoupledModeVec n k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, pathAdjacencyMatrix_apply, uncoupledModeVec_apply,
    Pi.smul_apply, smul_eq_mul]
  let f : ℕ → ℝ := fun r ↦ Real.sin ((r : ℝ) * k)
  simp_rw [show ∀ j : Fin n, (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (1 : ℝ) else 0) *
      Real.sin (((j : ℕ) + 1 : ℝ) * k) =
      (if (j : ℕ) = (i : ℕ) - 1 ∧ 1 ≤ (i : ℕ) then f ((j : ℕ) + 1) else 0) +
      (if (j : ℕ) = (i : ℕ) + 1 then f ((j : ℕ) + 1) else 0) from fun j ↦ by
    dsimp only [f]; split_ifs <;> first | (exfalso; omega) | (push_cast; ring),
    Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin n, if (j : ℕ) = (i : ℕ) - 1 ∧ 1 ≤ (i : ℕ) then f ((j : ℕ) + 1) else 0) =
      f (i : ℕ) := by
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0, f]
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      simp_rw [show ∀ j : Fin n,
        (if (j : ℕ) = (i : ℕ) - 1 ∧ 1 ≤ (i : ℕ) then f ((j : ℕ) + 1) else 0) =
          if (j : ℕ) = (i : ℕ) - 1 then f ((j : ℕ) + 1) else 0 from fun j ↦ by simp [hi1]]
      rw [sum_fin_ite_eq ((i : ℕ) - 1) (fun r ↦ f (r + 1)) (fun _ ↦ by omega),
        show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
  have hs2 : (∑ j : Fin n, if (j : ℕ) = (i : ℕ) + 1 then f ((j : ℕ) + 1) else 0) =
      f ((i : ℕ) + 2) :=
    sum_fin_ite_eq ((i : ℕ) + 1) (fun r ↦ f (r + 1)) fun hm ↦ by
      rw [show (i : ℕ) + 1 + 1 = n + 1 by have := i.isLt; omega]; simpa [f, Nat.cast_add] using hk
  rw [hs1, hs2]; dsimp only [f]
  rw [show (((i : ℕ) + 2 : ℕ) : ℝ) * k = (((i : ℕ) : ℝ) + 1) * k + k by push_cast; ring,
    show ((i : ℕ) : ℝ) * k = (((i : ℕ) : ℝ) + 1) * k - k by ring, add_comm, sin_three_term]

/-- Specialization of `pathAdjacencyMatrix_mulVec_sin` to $k_{j,1} = \pi j / (N + 1)$. -/
theorem pathAdjacencyMatrix_mulVec_uncoupledMode (N j : ℕ) :
    pathAdjacencyMatrix N *ᵥ uncoupledModeVec N (uncoupledMomentum N j) =
      (2 * Real.cos (uncoupledMomentum N j)) • uncoupledModeVec N (uncoupledMomentum N j) :=
  pathAdjacencyMatrix_mulVec_sin N _ <| by
    rw [uncoupledMomentum_def,
      show ((N : ℝ) + 1) * (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) = (j : ℝ) * Real.pi by
        field_simp [(by positivity : ((N : ℝ) + 1) ≠ 0)], Real.sin_nat_mul_pi]

/-- Non-vanishing of `uncoupledModeVec n (uncoupledMomentum n j)` for $1 \le j \le n$. -/
theorem uncoupledModeVec_ne_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    uncoupledModeVec n (uncoupledMomentum n j) ≠ 0 := fun hzero ↦ by
  have h0 := congr_fun hzero ⟨0, by omega⟩
  simp only [uncoupledModeVec_apply, Nat.cast_zero, zero_add, one_mul, Pi.zero_apply] at h0
  linarith [Real.sin_pos_of_pos_of_lt_pi
    (uncoupledMomentum_pos (by omega)) (uncoupledMomentum_lt_pi hjn)]

/-- Spin-Hamiltonian commutator eigenoperator for an uncoupled-chain mode $k_{j,1}$. -/
theorem commutatorOp_spinHamiltonian_uncoupledMode (N : ℕ) (J : ℝ) (j : ℕ) :
    commutatorOp (spinHamiltonian N J)
      (majoranaCombo chain1Majorana
        (fun r ↦ (-Complex.I) ^ r.1 * (uncoupledModeVec N (uncoupledMomentum N j) r : ℂ))) =
      (-(4 * Real.cos (uncoupledMomentum N j) : ℂ)) •
        majoranaCombo chain1Majorana (fun r ↦ (-Complex.I) ^ r.1 *
          (uncoupledModeVec N (uncoupledMomentum N j) r : ℂ)) := by
  rw [commutatorOp_spinHamiltonian_majoranaCombo_chain1 N J
    (pathAdjacencyMatrix_mulVec_uncoupledMode N j)]
  congr 1; push_cast; ring

private lemma chebyshevU_eval_zero_eq_zero_iff_odd (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ n).eval 0 = 0 ↔ Odd n := by
  have hval : ∀ m : ℕ,
      (Polynomial.Chebyshev.U ℝ m).eval 0 = if Even m then (-1 : ℝ) ^ (m / 2) else 0 := by
    intro m; induction m using Nat.twoStepInduction with
    | zero | one => simp
    | more k ih0 _ =>
      rw [chebyshevU_eval_add_two, ih0]
      by_cases hev : Even k
      · have hev2 : Even (k + 2) := hev.add (by decide)
        simp only [hev, hev2, ↓reduceIte, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]; ring
      · have hev2 : ¬ Even (k + 2) := fun h ↦ hev ((Nat.even_add.mp h).mpr (by decide))
        simp [hev, hev2]
  rw [hval n]; by_cases hev : Even n
  · simp [hev, Nat.not_odd_iff_even.mpr hev]
  · simp [hev, Nat.not_even_iff_odd.mp hev]

/-- Zero-mode criterion: `pathAdjacencyMatrix n` is singular if and only if $n$ is odd. -/
theorem pathAdjacencyMatrix_det_eq_zero_iff_odd (n : ℕ) :
    (pathAdjacencyMatrix n).det = 0 ↔ Odd n := by
  have hdet := det_sub_pathAdjacencyMatrix ℝ n 0
  rw [matrix_map_real] at hdet
  simp only [mul_zero, zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hdet
  rw [← (by simp : ((-1 : ℝ) ^ n * (pathAdjacencyMatrix n).det = 0) ↔
    (pathAdjacencyMatrix n).det = 0), hdet, chebyshevU_eval_zero_eq_zero_iff_odd]

/-! ### 2. Boundary-Defect Characteristic Polynomial and Complex Quantization -/

/-- Symmetry of the boundary-defect matrix. -/
theorem isSymm_boundaryDefectMatrix (n : ℕ) (J : ℝ) : (boundaryDefectMatrix n J).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, boundaryDefectMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Hermitian property of the boundary-defect matrix. -/
theorem isHermitian_boundaryDefectMatrix (n : ℕ) (J : ℝ) :
    (boundaryDefectMatrix n J).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, boundaryDefectMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Chebyshev characteristic polynomial of `boundaryDefectMatrix (N + 1) J` for $N \ge 1$. -/
theorem det_sub_boundaryDefectMatrix (R : Type*) [CommRing R] [Algebra ℝ R] {N : ℕ} (hN : 1 ≤ N)
    (J : ℝ) (y : R) :
    ((2 * y) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R) -
      (boundaryDefectMatrix (N + 1) J).map (algebraMap ℝ R)).det =
      (Polynomial.Chebyshev.U R (N + 1)).eval y +
        (1 - algebraMap ℝ R (J ^ 2)) * (Polynomial.Chebyshev.U R (N - 1)).eval y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let a : ℕ → R := fun k ↦ if k = m then -algebraMap ℝ R J else -1
  have hrev_val : ∀ x : Fin (m + 2), ((Fin.revPerm x : Fin (m + 2)) : ℕ) = m + 1 - x.1 :=
    fun x ↦ by change (Fin.rev x : ℕ) = m + 1 - x.1; rw [Fin.val_rev]; omega
  have hrev : (((2 * y) • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R) -
      (boundaryDefectMatrix (m + 2) J).map (algebraMap ℝ R)).submatrix Fin.revPerm Fin.revPerm) =
      Matrix.tridiagonalMatrix a (fun _ ↦ 2 * y) a (m + 2) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.map_apply, boundaryDefectMatrix_apply, Matrix.tridiagonalMatrix_apply, a]
    have hri := hrev_val i; have hrj := hrev_val j
    by_cases hij : i = j
    · subst hij; rw [hri]; simp [show ¬ (m + 1 - (i : ℕ) = 0 ∧ m + 1 - (i : ℕ) = 1 ∨
        m + 1 - (i : ℕ) = 1 ∧ m + 1 - (i : ℕ) = 0) by omega]
    · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      have hrij : Fin.revPerm i ≠ Fin.revPerm j := Fin.revPerm.injective.ne hij
      simp only [hrij, ↓reduceIte, mul_zero, zero_sub, hval]; rw [hri, hrj]
      have hi : (i : ℕ) < m + 2 := i.2; have hj : (j : ℕ) < m + 2 := j.2
      clear hrij; split_ifs <;> simp_all only [not_or, not_and, map_zero, map_one, neg_zero] <;>
        (exfalso; omega)
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm, hrev, Matrix.det_tridiagonalMatrix_add_two]
  have hsub : ∀ k ≤ m + 1, Matrix.tridiagonalMatrix a (fun _ ↦ 2 * y) a k =
      (2 * y) • (1 : Matrix (Fin k) (Fin k) R) - (pathAdjacencyMatrix k).map (algebraMap ℝ R) := by
    intro k hk; ext i j
    simp only [Matrix.tridiagonalMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.map_apply, pathAdjacencyMatrix_apply, a]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp only [hij, hval, ↓reduceIte, mul_zero, zero_sub]
      have hi : (i : ℕ) < k := i.2; have hj : (j : ℕ) < k := j.2
      split_ifs <;> first | (exfalso; omega) | simp
  rw [hsub (m + 1) le_rfl, hsub m (Nat.le_succ m), det_sub_pathAdjacencyMatrix R (m + 1) y,
    det_sub_pathAdjacencyMatrix R m y, show ((m.succ : ℕ) + 1 : ℤ) = ((m + 2 : ℕ) : ℤ) by rfl,
    show ((m.succ : ℕ) - 1 : ℤ) = (m : ℤ) by simp,
    show a m * a m = algebraMap ℝ R (J ^ 2) by simp [a, sq], chebyshevU_eval_add_two]
  push_cast; ring

/-- Boundary scattering amplitude $A_B(z) = \frac{(1 - J^2) + z^2}{1 + (1 - J^2) z^2}$ (Eq. (5)). -/
def boundaryScatteringAmp (J : ℝ) (z : ℂ) : ℂ :=
  ((1 - (J : ℂ) ^ 2) + z ^ 2) / (1 + (1 - (J : ℂ) ^ 2) * z ^ 2)

/-- Definitional expansion of `boundaryScatteringAmp`. -/
lemma boundaryScatteringAmp_def (J : ℝ) (z : ℂ) :
    boundaryScatteringAmp J z =
      ((1 - (J : ℂ) ^ 2) + z ^ 2) / (1 + (1 - (J : ℂ) ^ 2) * z ^ 2) := by rfl

private lemma sub_inv_mul_chebyshevU_eval (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z - z⁻¹) * (Polynomial.Chebyshev.U ℂ n).eval ((z + z⁻¹) / 2) =
      z ^ (n + 1) - z ^ (-(n + 1 : ℤ)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Nat.reduceAdd,
      show -((1 : ℤ) + 1) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; ring
  | more k ih0 ih1 =>
    have ih1' : (z - z⁻¹) * (Polynomial.Chebyshev.U ℂ (k + 1 : ℕ)).eval ((z + z⁻¹) / 2) =
        z ^ (k + 2) - z ^ (-(k + 2 : ℤ)) := by convert ih1 using 2; push_cast; rfl
    rw [show (Polynomial.Chebyshev.U ℂ (k + 2 : ℕ)).eval ((z + z⁻¹) / 2) =
        (z + z⁻¹) * (Polynomial.Chebyshev.U ℂ (k + 1 : ℕ)).eval ((z + z⁻¹) / 2) -
          (Polynomial.Chebyshev.U ℂ k).eval ((z + z⁻¹) / 2) by
        rw [chebyshevU_eval_add_two]; ring,
      mul_sub, ← mul_assoc, mul_comm (z - z⁻¹) (z + z⁻¹), mul_assoc (z + z⁻¹), ih1', ih0]
    calc (z + z⁻¹) * (z ^ (k + 2) - z ^ (-(k + 2 : ℤ))) - (z ^ (k + 1) - z ^ (-(k + 1 : ℤ)))
      _ = z * z ^ (k + 2) + (z⁻¹ * z) * z ^ (k + 1) - z * z ^ (-(k + 2 : ℤ)) -
            z⁻¹ * z ^ (-(k + 2 : ℤ)) - z ^ (k + 1) + z ^ (-(k + 1 : ℤ)) := by
          rw [pow_succ' z (k + 1)]; ring
      _ = z ^ (k + 3) - z ^ (-(k + 3 : ℤ)) := by
          rw [inv_mul_cancel₀ hz, one_mul, ← pow_succ', ← zpow_one_add₀ hz, ← zpow_neg_one,
            ← zpow_add₀ hz, show (1 : ℤ) + -(k + 2 : ℤ) = -(k + 1 : ℤ) by omega,
            show (-1 : ℤ) + -(k + 2 : ℤ) = -(k + 3 : ℤ) by omega]; ring

/-- Complex quantization condition (Eq. (5)): $\det((z + z^{-1}) I_{N+1} - B_{N+1}(J)) = 0
\iff z^{-2(N+1)} = A_B(z)$. -/
theorem quantization_condition_complex_iff {N : ℕ} (hN : 1 ≤ N) (J : ℝ) {z : ℂ} (hz0 : z ≠ 0)
    (hz2 : z ^ 2 ≠ 1) (hden : 1 + (1 - (J : ℂ) ^ 2) * z ^ 2 ≠ 0) :
    ((z + z⁻¹) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
      (boundaryDefectMatrix (N + 1) J).map Complex.ofReal).det = 0 ↔
      z ^ (-(2 * (N + 1) : ℤ)) = boundaryScatteringAmp J z := by
  have hdet := det_sub_boundaryDefectMatrix ℂ hN J ((z + z⁻¹) / 2)
  rw [show 2 * ((z + z⁻¹) / 2) = z + z⁻¹ by ring] at hdet
  have hsub_ne : z - z⁻¹ ≠ 0 := fun h ↦ hz2 <| by
    have h1 : z = z⁻¹ := sub_eq_zero.mp h
    calc z ^ 2 = z * z := sq z
      _ = z * z⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hz0
  have hpoly : z ^ (N + 2) * ((z - z⁻¹) *
      ((z + z⁻¹) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        (boundaryDefectMatrix (N + 1) J).map Complex.ofReal).det) =
      z ^ (2 * (N + 1)) * ((1 - (J : ℂ) ^ 2) + z ^ 2) - (1 + (1 - (J : ℂ) ^ 2) * z ^ 2) := by
    rw [← Complex.coe_algebraMap, hdet]
    simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, Complex.ofReal_pow, mul_one]
    have hc1 := sub_inv_mul_chebyshevU_eval (N + 1) hz0
    have hc2 := sub_inv_mul_chebyshevU_eval (N - 1) hz0
    rw [Nat.sub_add_cancel hN, Nat.cast_sub hN, Nat.cast_one,
      show -((N : ℤ) - 1 + 1) = -(N : ℤ) by ring] at hc2
    rw [Nat.cast_add, Nat.cast_one, show N + 1 + 1 = N + 2 by omega,
      show -((N : ℤ) + 1 + 1) = -((N : ℤ) + 2) by ring] at hc1
    rw [mul_add, mul_left_comm (z - z⁻¹) (1 - (J : ℂ) ^ 2), hc1, hc2, mul_add, mul_sub, mul_sub,
      mul_sub, mul_left_comm (z ^ (N + 2)) (1 - (J : ℂ) ^ 2),
      mul_left_comm (z ^ (N + 2)) (1 - (J : ℂ) ^ 2),
      show z ^ (N + 2) * z ^ (N + 2) = z ^ (2 * (N + 1)) * z ^ 2 by
        rw [← pow_add, ← pow_add]; congr 1; omega,
      show z ^ (N + 2) * z ^ (-(N + 2 : ℤ)) = 1 by rw [← zpow_natCast, ← zpow_add₀ hz0]; simp,
      show z ^ (N + 2) * z ^ N = z ^ (2 * (N + 1)) by rw [← pow_add]; congr 1; omega,
      show z ^ (N + 2) * z ^ (-(N : ℤ)) = z ^ 2 by
        rw [← zpow_natCast, ← zpow_add₀ hz0, show ((N + 2 : ℕ) : ℤ) + -(N : ℤ) = 2 by omega]
        norm_cast]; ring
  rw [boundaryScatteringAmp_def, eq_div_iff hden,
    show z ^ (-(2 * (N + 1) : ℤ)) = (z ^ (2 * (N + 1)))⁻¹ by
      rw [show (-(2 * (N + 1) : ℤ)) = -((2 * (N + 1) : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast], inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hz0)]
  constructor
  · intro h0; rw [h0, mul_zero, mul_zero, eq_comm, sub_eq_zero] at hpoly; exact hpoly.symm
  · intro hamp
    have h0 : z ^ (N + 2) * ((z - z⁻¹) *
        ((z + z⁻¹) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
          (boundaryDefectMatrix (N + 1) J).map Complex.ofReal).det) = 0 := by
      rw [hpoly, ← hamp, sub_self]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hz0))).resolve_left
      hsub_ne

/-- Exponential form of Eq. (5): $\det(2 \cos k\, I_{N+1} - B_{N+1}(J)) = 0 \iff
e^{-2ik(N+1)} = A_B(e^{ik})$. -/
theorem quantization_condition_exp_iff {N : ℕ} (hN : 1 ≤ N) (J : ℝ) {k : ℝ} (hsin : Real.sin k ≠ 0)
    (hden : 1 + (1 - (J : ℂ) ^ 2) * Complex.exp (2 * Complex.I * k) ≠ 0) :
    ((2 * (Real.cos k : ℂ)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
      (boundaryDefectMatrix (N + 1) J).map Complex.ofReal).det = 0 ↔
      Complex.exp (-2 * Complex.I * k * (N + 1)) =
        boundaryScatteringAmp J (Complex.exp (Complex.I * k)) := by
  let z : ℂ := Complex.exp (Complex.I * k)
  have hz_sum : z + z⁻¹ = 2 * (Real.cos k : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; dsimp only [z]
    rw [mul_comm (k : ℂ) Complex.I,
      show -(k : ℂ) * Complex.I = -(Complex.I * (k : ℂ)) by ring, Complex.exp_neg]; ring
  have hz2_eq : z ^ 2 = Complex.exp (2 * Complex.I * k) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hz2_ne : z ^ 2 ≠ 1 := by
    rw [hz2_eq, ne_eq, Complex.exp_eq_one_iff]; rintro ⟨m, hm⟩
    have him := congr_arg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
      Complex.intCast_im] at him
    rw [show k = (m : ℝ) * Real.pi by linarith, Real.sin_int_mul_pi] at hsin; exact hsin rfl
  rw [← hz_sum, quantization_condition_complex_iff hN J (Complex.exp_ne_zero _) hz2_ne
    (by rwa [hz2_eq]), show z ^ (-(2 * (N + 1) : ℤ)) = Complex.exp (-2 * Complex.I * k * (N + 1)) by
      dsimp only [z]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring]

/-! ### 3. Phase Shift, Kondo Temperature, and Boundary-Bound Mode -/

/-- Kondo temperature $T_K = J^2 / (2 - J^2)$ of the boundary-defect XX chain. -/
def kondoTemp (J : ℝ) : ℝ := J ^ 2 / (2 - J ^ 2)

/-- Definitional expansion of `kondoTemp`. -/
lemma kondoTemp_def (J : ℝ) : kondoTemp J = J ^ 2 / (2 - J ^ 2) := by rfl

/-- Positivity of $T_K$ in the Kondo regime $0 < J < \sqrt{2}$. -/
lemma kondoTemp_pos {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 < 2) : 0 < kondoTemp J :=
  div_pos (sq_pos_of_pos hJ0) (sub_pos.mpr hJ2)

/-- Negativity of $T_K$ in the bound-mode regime $J > \sqrt{2}$. -/
lemma kondoTemp_neg {J : ℝ} (hJ2 : 2 < J ^ 2) : kondoTemp J < 0 :=
  div_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hJ2)

/-- Momentum derivative $\delta_J'(k)$ of the boundary scattering phase shift. -/
def phaseShiftDeriv (J k : ℝ) : ℝ :=
  J ^ 2 * (2 - J ^ 2) / ((2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2)

/-- Definitional expansion of `phaseShiftDeriv`. -/
lemma phaseShiftDeriv_def (J k : ℝ) :
    phaseShiftDeriv J k =
      J ^ 2 * (2 - J ^ 2) / ((2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2) := by
  rfl

/-- At the Fermi momentum $k = \pi / 2$, $\delta_J'(\pi / 2) = (2 - J^2) / J^2 = 1 / T_K$. -/
lemma phaseShiftDeriv_pi_div_two {J : ℝ} (hJ : J ≠ 0) :
    phaseShiftDeriv J (Real.pi / 2) = (2 - J ^ 2) / J ^ 2 := by
  rw [phaseShiftDeriv_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp [pow_ne_zero 2 hJ]; ring

/-- Positivity of $\delta_J'(k)$ for $0 < J < \sqrt{2}$. -/
lemma phaseShiftDeriv_pos {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 < 2) (k : ℝ) :
    0 < phaseShiftDeriv J k := by
  rw [phaseShiftDeriv_def]
  refine div_pos (mul_pos (sq_pos_of_pos hJ0) (sub_pos.mpr hJ2))
    (lt_of_le_of_ne (by positivity) fun h0 ↦ ?_)
  have h1 : 0 ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 := by positivity
  have h2 : 0 ≤ J ^ 4 * Real.sin k ^ 2 := by positivity
  have hc : (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 = 0 := by linarith
  have hs : J ^ 4 * Real.sin k ^ 2 = 0 := by linarith
  have hcos0 : Real.cos k = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero 2 (by linarith)))
  have hsin0 : Real.sin k = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left (pow_ne_zero 4 hJ0.ne'))
  have hid := Real.sin_sq_add_cos_sq k; rw [hsin0, hcos0] at hid; norm_num at hid

/-- Continuous branch of the boundary phase shift $\delta_J(k)$ on $[0, \pi)$ vanishing at $0$. -/
def phaseShift (J k : ℝ) : ℝ :=
  if J = 0 then 0
  else if J ^ 2 < 2 then
    if k = 0 then 0
    else Real.pi / 2 - Real.arctan (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k))
  else if 2 < J ^ 2 then
    if k = 0 then 0
    else -Real.pi / 2 - Real.arctan (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k))
  else
    if k = 0 then 0 else Real.pi / 2

/-- Definitional expansion of `phaseShift`. -/
lemma phaseShift_def (J k : ℝ) :
    phaseShift J k =
      if J = 0 then 0
      else if J ^ 2 < 2 then
        if k = 0 then 0
        else Real.pi / 2 - Real.arctan (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k))
      else if 2 < J ^ 2 then
        if k = 0 then 0
        else -Real.pi / 2 - Real.arctan (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k))
      else
        if k = 0 then 0 else Real.pi / 2 := by rfl

/-- Boundary phase shift vanishes at $k = 0$. -/
@[simp]
lemma phaseShift_zero (J : ℝ) : phaseShift J 0 = 0 := by simp [phaseShift_def]

/-- Boundary phase shift at the Fermi point $k = \pi / 2$. -/
lemma phaseShift_pi_div_two {J : ℝ} (hJ : J ≠ 0) :
    phaseShift J (Real.pi / 2) = if 2 < J ^ 2 then -Real.pi / 2 else Real.pi / 2 := by
  have hpi2 : Real.pi / 2 ≠ 0 := by positivity [Real.pi_pos]
  simp only [phaseShift_def, hJ, hpi2, ↓reduceIte]
  split_ifs <;> first | linarith | simp

/-- Differentiability of `phaseShift J` on $(0, \pi)$ with derivative `phaseShiftDeriv J k`
for $J \ne 0$. -/
theorem hasDerivAt_phaseShift {J : ℝ} (hJ0 : J ≠ 0) {k : ℝ} (hk0 : 0 < k)
    (hkpi : k < Real.pi) :
    HasDerivAt (phaseShift J) (phaseShiftDeriv J k) k := by
  have hkne : k ≠ 0 := hk0.ne'
  by_cases hJeq2 : J ^ 2 = 2
  · have hlt2 : ¬ J ^ 2 < 2 := by linarith
    have hgt2 : ¬ 2 < J ^ 2 := by linarith
    rw [show phaseShiftDeriv J k = 0 by simp [phaseShiftDeriv_def, hJeq2]]
    refine (hasDerivAt_const k (Real.pi / 2)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hkne] with x hx; simp [phaseShift_def, hJ0, hlt2, hgt2, hx]
  · have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
    have hsin_ne : Real.sin k ≠ 0 := hsin_pos.ne'; have hJ2_ne : J ^ 2 ≠ 0 := pow_ne_zero 2 hJ0
    let c : ℝ := (2 - J ^ 2) / J ^ 2
    have hcot : HasDerivAt (fun x ↦ Real.cos x / Real.sin x) (-1 / Real.sin k ^ 2) k := by
      convert (Real.hasDerivAt_cos k).div (Real.hasDerivAt_sin k) hsin_ne using 1
      have hid := Real.sin_sq_add_cos_sq k; field_simp [hsin_ne]; linarith
    have harctan := (Real.hasDerivAt_arctan' _).comp k (hcot.const_mul c)
    have hval : 0 - ((1 + (c * (Real.cos k / Real.sin k)) ^ 2)⁻¹ * (c * (-1 / Real.sin k ^ 2))) =
        phaseShiftDeriv J k := by
      have hden_pos : 0 < (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := by
        have h2 : 0 < J ^ 4 * Real.sin k ^ 2 := by
          rw [show J ^ 4 = (J ^ 2) ^ 2 by ring]
          exact mul_pos (pow_pos (sq_pos_of_ne_zero hJ0) 2) (sq_pos_of_pos hsin_pos)
        linarith [show 0 ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 by positivity]
      rw [phaseShiftDeriv_def]; dsimp only [c]
      field_simp [hJ2_ne, hsin_ne, (by positivity : 1 + (c * (Real.cos k / Real.sin k)) ^ 2 ≠ 0),
        hden_pos.ne']; ring
    by_cases hlt2 : J ^ 2 < 2
    · refine ((hasDerivAt_const k (Real.pi / 2)).sub harctan).congr_deriv hval
        |>.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hkne] with x hx; simp [phaseShift_def, hJ0, hlt2, hx, c]
    · have hgt2 : 2 < J ^ 2 := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hJeq2)
      refine ((hasDerivAt_const k (-Real.pi / 2)).sub harctan).congr_deriv hval
        |>.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hkne] with x hx
      simp [phaseShift_def, hJ0, hlt2, hgt2, hx, c]

/-- Continuity of `phaseShift J` on $[0, \pi / 2]$ for $J^2 \ne 2$. -/
theorem continuousOn_phaseShift {J : ℝ} (hJ2 : J ^ 2 ≠ 2) :
    ContinuousOn (phaseShift J) (Set.Icc 0 (Real.pi / 2)) := by
  by_cases hJ0 : J = 0
  · subst hJ0; rw [show phaseShift 0 = fun _ ↦ (0 : ℝ) by ext x; simp [phaseShift_def]]
    exact continuousOn_const
  · intro k hk; by_cases hk0 : k = 0
    · subst hk0; rw [ContinuousWithinAt, phaseShift_zero]
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ (2 * J ^ 2 / |2 - J ^ 2|) * ‖x‖) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
            (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 3)),
          self_mem_nhdsWithin] with x hx3 hx
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          have hsin_pos : 0 < Real.sin x :=
            Real.sin_pos_of_pos_of_lt_pi hxpos (lt_of_lt_of_le hx3 (by linarith [Real.pi_pos]))
          have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos x := by
            rw [← Real.cos_pi_div_three]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos]) hx3.le
          have hcos_pos : 0 < Real.cos x := by linarith
          let r : ℝ := |2 - J ^ 2| / J ^ 2; let y : ℝ := r * (Real.cos x / Real.sin x)
          have hr_pos : 0 < r :=
            div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hJ2))) (sq_pos_of_ne_zero hJ0)
          have hy_pos : 0 < y := mul_pos hr_pos (div_pos hcos_pos hsin_pos)
          have habs_eq : |phaseShift J x| = Real.arctan y⁻¹ := by
            by_cases hlt2 : J ^ 2 < 2
            · rw [show phaseShift J x = Real.arctan y⁻¹ by
                simp only [phaseShift_def, hJ0, hlt2, hx0, ↓reduceIte]
                rw [show ((2 - J ^ 2) / J ^ 2) * (Real.cos x / Real.sin x) = y by
                  simp only [y, r, abs_of_pos (sub_pos.mpr hlt2)], ← Real.arctan_inv_of_pos hy_pos],
                abs_of_nonneg (Real.arctan_nonneg.mpr (inv_nonneg.mpr hy_pos.le))]
            · have hgt2 : 2 < J ^ 2 := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hJ2)
              rw [show phaseShift J x = -Real.arctan y⁻¹ by
                simp only [phaseShift_def, hJ0, hlt2, hgt2, hx0, ↓reduceIte]
                rw [show ((2 - J ^ 2) / J ^ 2) * (Real.cos x / Real.sin x) = -y by
                  simp only [y, r, abs_of_neg (sub_neg.mpr hgt2)]; ring, Real.arctan_neg,
                  show -Real.pi / 2 - -Real.arctan y = -(Real.pi / 2 - Real.arctan y) by ring,
                  ← Real.arctan_inv_of_pos hy_pos],
                abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr (inv_nonneg.mpr hy_pos.le))]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, habs_eq, abs_of_pos hxpos]
          have hdiv_le : Real.sin x / Real.cos x ≤ 2 * x := by
            rw [div_le_iff₀ hcos_pos]; nlinarith [(Real.sin_lt hxpos).le]
          calc Real.arctan y⁻¹ ≤ y⁻¹ := Real.arctan_le_self (inv_nonneg.mpr hy_pos.le)
            _ = (J ^ 2 / |2 - J ^ 2|) * (Real.sin x / Real.cos x) := by
                simp only [y, r]; field_simp [hr_pos.ne', hcos_pos.ne', hsin_pos.ne']
            _ ≤ (J ^ 2 / |2 - J ^ 2|) * (2 * x) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = (2 * J ^ 2 / |2 - J ^ 2|) * x := by ring
      · simpa using ((by fun_prop : Continuous fun x : ℝ ↦
          (2 * J ^ 2 / |2 - J ^ 2|) * ‖x‖).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact (hasDerivAt_phaseShift hJ0 (lt_of_le_of_ne hk.1 (Ne.symm hk0))
        (lt_of_le_of_lt hk.2 (by linarith [Real.pi_pos]))).continuousAt.continuousWithinAt

/-- Strict monotonicity of `phaseShift J` on $[0, \pi / 2]$ for $0 < J < \sqrt{2}$. -/
theorem phaseShift_strictMonoOn {J : ℝ} (hJ0 : 0 < J) (hJ2 : J ^ 2 < 2) :
    StrictMonoOn (phaseShift J) (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (continuousOn_phaseShift (by linarith)) fun k hk ↦ ?_
  rw [interior_Icc] at hk
  rw [(hasDerivAt_phaseShift hJ0.ne' hk.1 (lt_trans hk.2 (by linarith [Real.pi_pos]))).deriv]
  exact phaseShiftDeriv_pos hJ0 hJ2 k

private lemma exp_two_mul_I_mul_arctan (u : ℝ) :
    Complex.exp (2 * Complex.I * (Real.arctan u : ℂ)) =
      (1 + Complex.I * (u : ℂ)) / (1 - Complex.I * (u : ℂ)) := by
  rw [show Complex.exp (2 * Complex.I * (Real.arctan u : ℂ)) =
      (Complex.exp ((Real.arctan u : ℂ) * Complex.I)) ^ 2 by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]; push_cast
  let r : ℂ := ((Real.sqrt (1 + u ^ 2) : ℝ) : ℂ)
  have hr2 : r ^ 2 = 1 + (u : ℂ) ^ 2 := by
    dsimp only [r]; norm_cast; exact Real.sq_sqrt (by positivity)
  have hden1 : 1 - Complex.I * (u : ℂ) ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre; linarith
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    have h0 : r ^ 2 = 0 := by simp [hr0]
    rw [hr2] at h0; have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at hre; nlinarith
  have hprod : (1 + Complex.I * (u : ℂ)) * (1 - Complex.I * (u : ℂ)) = 1 + (u : ℂ) ^ 2 := by
    linear_combination -(u : ℂ) ^ 2 * Complex.I_sq
  calc ((1 / r) + ((u : ℂ) / r) * Complex.I) ^ 2
    _ = (1 + Complex.I * (u : ℂ)) ^ 2 /
          ((1 + Complex.I * (u : ℂ)) * (1 - Complex.I * (u : ℂ))) := by
        rw [hprod, ← hr2]; field_simp [hr_ne]
    _ = (1 + Complex.I * (u : ℂ)) / (1 - Complex.I * (u : ℂ)) := by field_simp [hden1]

/-- Relation $e^{2i \delta_J(k)} = A_B(e^{ik})$ on $(0, \pi)$ where
$1 + (1 - J^2) e^{2ik} \ne 0$. -/
theorem exp_two_mul_I_mul_phaseShift (J : ℝ) {k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi)
    (hden : 1 + (1 - (J : ℂ) ^ 2) * Complex.exp (2 * Complex.I * k) ≠ 0) :
    Complex.exp (2 * Complex.I * (phaseShift J k : ℂ)) =
      boundaryScatteringAmp J (Complex.exp (Complex.I * (k : ℂ))) := by
  have hkne : k ≠ 0 := hk0.ne'
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
  let e : ℂ := Complex.exp (Complex.I * (k : ℂ))
  have he2 : e ^ 2 = Complex.exp (2 * Complex.I * k) := by
    dsimp only [e]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have he_euler : e ^ 2 = ((Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I) ^ 2 := by
    dsimp only [e]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hdenA : 1 + (1 - (J : ℂ) ^ 2) * e ^ 2 ≠ 0 := by rwa [he2]
  by_cases hJ0 : J = 0
  · subst hJ0; simp only [phaseShift_def, ↓reduceIte, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, boundaryScatteringAmp_def, sq, sub_zero, one_mul]
    exact (div_self (by simpa [e, sq] using hdenA)).symm
  by_cases hJeq2 : J ^ 2 = 2
  · have hlt2 : ¬ J ^ 2 < 2 := by linarith
    have hgt2 : ¬ 2 < J ^ 2 := by linarith
    simp only [phaseShift_def, hJ0, hlt2, hgt2, hkne, ↓reduceIte, boundaryScatteringAmp_def,
      show 2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I, show (J : ℂ) ^ 2 = 2 by exact_mod_cast hJeq2]
    rw [eq_comm, div_eq_iff (by simpa [show (J : ℂ) ^ 2 = 2 by exact_mod_cast hJeq2] using hdenA)]
    ring
  · have hJ_ne : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ0
    have hJ2_ne : (J : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hJ_ne
    have hsin_ne : (Real.sin k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    let u : ℝ := ((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k)
    have hdenU : Complex.I * (u : ℂ) + 1 ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.zero_re] at hre; linarith
    have hpi_pm : ∀ s : ℝ, s = 1 ∨ s = -1 →
        Complex.exp (2 * Complex.I * ((s * (Real.pi / 2) - Real.arctan u : ℝ) : ℂ)) =
          (Complex.I * (u : ℂ) - 1) / (Complex.I * (u : ℂ) + 1) := fun s hs ↦ by
      have hspi : Complex.exp ((s : ℂ) * ((Real.pi : ℂ) * Complex.I)) = -1 := by
        rcases hs with rfl | rfl
        · simp [Complex.exp_pi_mul_I]
        · rw [show ((-1 : ℝ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
              -((Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
            Complex.exp_pi_mul_I]; norm_num
      rw [show 2 * Complex.I * ((s * (Real.pi / 2) - Real.arctan u : ℝ) : ℂ) =
          (s : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-(2 * Complex.I * (Real.arctan u : ℂ))) by
          push_cast; ring, Complex.exp_add, Complex.exp_neg, hspi, exp_two_mul_I_mul_arctan]
      field_simp [show 1 + Complex.I * (u : ℂ) ≠ 0 from fun h ↦ hdenU (by linear_combination h),
        hdenU]; ring
    have hlhs : Complex.exp (2 * Complex.I * (phaseShift J k : ℂ)) =
        (Complex.I * (u : ℂ) - 1) / (Complex.I * (u : ℂ) + 1) := by
      by_cases hlt2 : J ^ 2 < 2
      · rw [show phaseShift J k = 1 * (Real.pi / 2) - Real.arctan u by
          simp only [phaseShift_def, hJ0, hlt2, hkne, ↓reduceIte, u, one_mul]]
        exact hpi_pm 1 (Or.inl rfl)
      · have hgt2 : 2 < J ^ 2 := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hJeq2)
        rw [show phaseShift J k = (-1) * (Real.pi / 2) - Real.arctan u by
          simp only [phaseShift_def, hJ0, hlt2, hgt2, hkne, ↓reduceIte, u]; ring]
        exact hpi_pm (-1) (Or.inr rfl)
    have hquot : (Complex.I * (u : ℂ) + 1) * ((J : ℂ) ^ 2 * (Real.sin k : ℂ)) =
        Complex.I * (2 - (J : ℂ) ^ 2) * (Real.cos k : ℂ) + (J : ℂ) ^ 2 * (Real.sin k : ℂ) := by
      simp only [u, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_ofNat, Complex.ofReal_pow]; field_simp [hJ_ne, hsin_ne]
    have hdenS : Complex.I * (2 - (J : ℂ) ^ 2) * (Real.cos k : ℂ) +
        (J : ℂ) ^ 2 * (Real.sin k : ℂ) ≠ 0 := fun h ↦ hdenU <|
      (mul_eq_zero.mp (hquot.trans h)).resolve_right (mul_ne_zero hJ2_ne hsin_ne)
    have hsimp_lhs : (Complex.I * (u : ℂ) - 1) / (Complex.I * (u : ℂ) + 1) =
        (Complex.I * (2 - (J : ℂ) ^ 2) * (Real.cos k : ℂ) - (J : ℂ) ^ 2 * (Real.sin k : ℂ)) /
          (Complex.I * (2 - (J : ℂ) ^ 2) * (Real.cos k : ℂ) +
            (J : ℂ) ^ 2 * (Real.sin k : ℂ)) := by
      rw [div_eq_div_iff hdenU hdenS]; linear_combination 2 * hquot
    rw [hlhs, hsimp_lhs, boundaryScatteringAmp_def, div_eq_div_iff hdenS hdenA, he_euler]; ring_nf
    have hsin2 : (Real.sin k : ℂ) ^ 2 = 1 - (Real.cos k : ℂ) ^ 2 := by
      linear_combination (by exact_mod_cast Real.sin_sq_add_cos_sq k :
        (Real.sin k : ℂ) ^ 2 + (Real.cos k : ℂ) ^ 2 = 1)
    simp only [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq,
      show (Real.sin k : ℂ) ^ 3 = (Real.sin k : ℂ) * (1 - (Real.cos k : ℂ) ^ 2) by
        rw [pow_succ', hsin2], hsin2]; ring

private lemma chebyshevU_eval_cosh_mul_sinh (n : ℕ) (t : ℝ) :
    (Polynomial.Chebyshev.U ℝ n).eval (Real.cosh t) * Real.sinh t =
      Real.sinh (((n + 1 : ℕ) : ℝ) * t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Nat.reduceAdd]
    rw [show ((2 : ℕ) : ℝ) * t = 2 * t by norm_num, Real.sinh_two_mul]; ring
  | more k ih0 ih1 =>
    rw [show k + 1 + 1 = k + 2 by omega] at ih1
    have hsinh := sinh_three_term (((k + 2 : ℕ) : ℝ) * t) t
    rw [show (((k + 2 : ℕ) : ℝ) * t) + t = ((k + 3 : ℕ) : ℝ) * t by push_cast; ring,
      show (((k + 2 : ℕ) : ℝ) * t) - t = ((k + 1 : ℕ) : ℝ) * t by push_cast; ring] at hsinh
    rw [chebyshevU_eval_add_two, show k + 2 + 1 = k + 3 by omega]
    linear_combination (2 * Real.cosh t) * ih1 - ih0 - hsinh

private lemma self_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hpos
      (fun x _ ↦ Real.continuous_sinh.continuousWithinAt) (fun x _ ↦ Real.hasDerivAt_sinh x)
    rw [Real.sinh_zero, sub_zero, sub_zero] at hslope
    have hslope' : Real.sinh u = Real.cosh c * u := (div_eq_iff hpos.ne').mp hslope.symm
    nlinarith [Real.one_le_cosh c]

private lemma sinh_mul_gt_mul_sinh {M : ℝ} (hM : 1 < M) {u : ℝ} (hu : 0 < u) :
    M * Real.sinh u < Real.sinh (M * u) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.sinh (M * x) - M * Real.sinh x)
      (M * (Real.cosh (M * s) - Real.cosh s)) s := fun s ↦ by
    convert (hasDerivAt_sinh_mul M s).sub ((Real.hasDerivAt_sinh s).const_mul M) using 1; ring
  have hmono : StrictMonoOn (fun x ↦ Real.sinh (M * x) - M * Real.sinh x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs; rw [(hderiv s).deriv]
    have hlt : s < M * s := by nlinarith
    exact mul_pos (by linarith) (sub_pos.mpr (Real.cosh_lt_cosh.mpr
      (by rw [abs_of_pos hs, abs_of_pos (lt_trans hs hlt)]; exact hlt)))
  have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  simp only [mul_zero, Real.sinh_zero, sub_self] at hlt; linarith

/-- Absence of a bound mode for $J^2 \le 2 + 2 / N$: $\det(x I_{N+1} - B_{N+1}(J)) > 0$ for
every $x > 2$. -/
theorem no_boundMode_of_le_threshold {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : J ^ 2 ≤ 2 + 2 / (N : ℝ)) {x : ℝ} (hx : 2 < x) :
    0 < (x • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
      boundaryDefectMatrix (N + 1) J).det := by
  let y : ℝ := x / 2; have hsq_pos : 0 < y ^ 2 - 1 := by dsimp only [y]; nlinarith
  let r : ℝ := y + Real.sqrt (y ^ 2 - 1)
  have hr_gt1 : 1 < r := by
    have : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos; dsimp only [r, y]; linarith
  let t : ℝ := Real.log r; have ht : 0 < t := Real.log_pos hr_gt1
  have hxt : x = 2 * Real.cosh t := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith),
      inv_eq_of_mul_eq_one_right (show r * (y - Real.sqrt (y ^ 2 - 1)) = 1 by
        dsimp only [r]; linear_combination -(Real.sq_sqrt hsq_pos.le))]
    dsimp only [r, y]; ring
  rw [hxt]
  have hdet := det_sub_boundaryDefectMatrix ℝ hN J (Real.cosh t)
  rw [matrix_map_real] at hdet
  simp only [Algebra.algebraMap_self, RingHom.id_apply,
    show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; rfl] at hdet
  have hU1 := chebyshevU_eval_cosh_mul_sinh (N + 1) t
  have hU2 := chebyshevU_eval_cosh_mul_sinh (N - 1) t
  rw [Nat.sub_add_cancel hN, Nat.cast_sub hN, Nat.cast_one] at hU2
  have hprod : ((2 * Real.cosh t) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
      boundaryDefectMatrix (N + 1) J).det * Real.sinh t =
      Real.sinh (((N + 2 : ℕ) : ℝ) * t) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * t) := by
    rw [hdet, add_mul, mul_assoc, hU1, hU2]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : ((N + 2 : ℕ) : ℝ) / (N : ℝ) = 1 + 2 / (N : ℝ) := by push_cast; field_simp [hNpos.ne']
  have hgt := sinh_mul_gt_mul_sinh
    (by rw [hdiv]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hNpos] :
      1 < ((N + 2 : ℕ) : ℝ) / (N : ℝ)) (mul_pos hNpos ht)
  rw [show (((N + 2 : ℕ) : ℝ) / (N : ℝ)) * ((N : ℝ) * t) = ((N + 2 : ℕ) : ℝ) * t by
    field_simp [hNpos.ne']] at hgt
  have hsinhN : 0 < Real.sinh ((N : ℝ) * t) := Real.sinh_pos_iff.mpr (mul_pos hNpos ht)
  have hJbound : (J ^ 2 - 1) * Real.sinh ((N : ℝ) * t) ≤
      (((N + 2 : ℕ) : ℝ) / (N : ℝ)) * Real.sinh ((N : ℝ) * t) :=
    mul_le_mul_of_nonneg_right (by linarith) hsinhN.le
  exact pos_of_mul_pos_left (by linarith) (Real.sinh_pos_iff.mpr ht).le

private lemma boundaryDefectMatrix_mulVec_rec {N : ℕ} (hN : 1 ≤ N) {J lam : ℝ} (hJ : J ≠ 0)
    (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hw_rec : ∀ r : ℕ, 1 ≤ r → w (r + 1) + w (r - 1) = lam * w r)
    (hw_bc : w (N + 2) + (1 - J ^ 2) * w N = 0) :
    boundaryDefectMatrix (N + 1) J *ᵥ
      (fun r : Fin (N + 1) ↦ if r.1 = 0 then w (N + 1) / J else w (N + 1 - r.1)) =
      lam • (fun r : Fin (N + 1) ↦ if r.1 = 0 then w (N + 1) / J else w (N + 1 - r.1)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, boundaryDefectMatrix_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi0 : (i : ℕ) = 0
  · simp_rw [show ∀ j : Fin (N + 1),
        (if (i : ℕ) = 0 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 0 then J
          else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0) *
        (if (j : ℕ) = 0 then w (N + 1) / J else w (N + 1 - (j : ℕ))) =
        if (j : ℕ) = 1 then J * w (N + 1 - (j : ℕ)) else 0 from fun j ↦ by
      split_ifs <;> first | (exfalso; omega) | ring]
    rw [sum_fin_ite_eq 1 (fun r ↦ J * w (N + 1 - r)) (fun _ ↦ by omega)]
    simp only [hi0, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := hw_rec (N + 1) (by omega); simp only [Nat.add_sub_cancel] at h1
    field_simp [hJ]; linarith
  · by_cases hi1 : (i : ℕ) = 1
    · simp_rw [show ∀ j : Fin (N + 1),
          (if (i : ℕ) = 0 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 0 then J
            else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0) *
          (if (j : ℕ) = 0 then w (N + 1) / J else w (N + 1 - (j : ℕ))) =
          (if (j : ℕ) = 0 then w (N + 1) else 0) +
          (if (j : ℕ) = 2 then w (N + 1 - (j : ℕ)) else 0) from fun j ↦ by
        split_ifs <;> first | (exfalso; omega) | (field_simp [hJ]; ring), Finset.sum_add_distrib]
      rw [sum_fin_ite_eq 0 (fun _ ↦ w (N + 1)) (fun _ ↦ by omega),
        sum_fin_ite_eq 2 (fun r ↦ w (N + 1 - r))
          (fun _ ↦ by simp [show N + 1 - 2 = 0 by omega, hw0])]
      simp only [hi1, one_ne_zero, ↓reduceIte, show N + 1 - 2 = N - 1 by omega]; exact hw_rec N hN
    · have hi_leN : (i : ℕ) ≤ N := by have := i.isLt; omega
      simp_rw [show ∀ j : Fin (N + 1),
          (if (i : ℕ) = 0 ∧ (j : ℕ) = 1 ∨ (i : ℕ) = 1 ∧ (j : ℕ) = 0 then J
            else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0) *
          (if (j : ℕ) = 0 then w (N + 1) / J else w (N + 1 - (j : ℕ))) =
          (if (j : ℕ) = (i : ℕ) - 1 then w (N + 1 - (j : ℕ)) else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then w (N + 1 - (j : ℕ)) else 0) from fun j ↦ by
        split_ifs <;> first | (exfalso; omega) | ring, Finset.sum_add_distrib]
      rw [sum_fin_ite_eq ((i : ℕ) - 1) (fun r ↦ w (N + 1 - r)) (fun _ ↦ by omega),
        sum_fin_ite_eq ((i : ℕ) + 1) (fun r ↦ w (N + 1 - r))
          (fun _ ↦ by simp [show N + 1 - ((i : ℕ) + 1) = 0 by omega, hw0])]
      simp only [hi0, ↓reduceIte, show N + 1 - ((i : ℕ) - 1) = (N + 1 - (i : ℕ)) + 1 by omega,
        show N + 1 - ((i : ℕ) + 1) = (N + 1 - (i : ℕ)) - 1 by omega]
      exact hw_rec (N + 1 - (i : ℕ)) (by omega)

/-- Exponentially localized bound-mode spatial profile $v_r(t)$ on the $(N + 1)$-site chain. -/
def boundModeVec (N : ℕ) (J t : ℝ) : Fin (N + 1) → ℝ :=
  fun r ↦ if r.1 = 0 then Real.sinh (((N : ℝ) + 1) * t) / J
    else Real.sinh (((N + 1 - r.1 : ℕ) : ℝ) * t)

/-- Definitional expansion of `boundModeVec`. -/
lemma boundModeVec_def (N : ℕ) (J t : ℝ) :
    boundModeVec N J t = fun r ↦ if r.1 = 0 then Real.sinh (((N : ℝ) + 1) * t) / J
      else Real.sinh (((N + 1 - r.1 : ℕ) : ℝ) * t) := by rfl

/-- Entrywise evaluation of `boundModeVec`. -/
@[simp]
lemma boundModeVec_apply (N : ℕ) (J t : ℝ) (r : Fin (N + 1)) :
    boundModeVec N J t r = if r.1 = 0 then Real.sinh (((N : ℝ) + 1) * t) / J
      else Real.sinh (((N + 1 - r.1 : ℕ) : ℝ) * t) := by rfl

/-- Bound-mode eigenvector equation $B_{N+1}(J) v(t) = 2 \cosh(t)\, v(t)$. -/
theorem boundaryDefectMatrix_mulVec_boundMode {N : ℕ} (hN : 1 ≤ N) {J t : ℝ} (hJ : J ≠ 0)
    (ht : Real.sinh (((N + 2 : ℕ) : ℝ) * t) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * t) = 0) :
    boundaryDefectMatrix (N + 1) J *ᵥ boundModeVec N J t =
      (2 * Real.cosh t) • boundModeVec N J t := by
  rw [show boundModeVec N J t = fun r : Fin (N + 1) ↦ if r.1 = 0 then
      Real.sinh (((N + 1 : ℕ) : ℝ) * t) / J else Real.sinh (((N + 1 - r.1 : ℕ) : ℝ) * t) by
    ext r; simp only [boundModeVec_apply, Nat.cast_add, Nat.cast_one]]
  refine boundaryDefectMatrix_mulVec_rec hN hJ (fun r ↦ Real.sinh ((r : ℝ) * t)) (by simp) ?_ ht
  intro r hr
  rw [show ((r + 1 : ℕ) : ℝ) * t = (r : ℝ) * t + t by push_cast; ring,
    show ((r - 1 : ℕ) : ℝ) * t = (r : ℝ) * t - t by rw [Nat.cast_sub hr]; push_cast; ring,
    sinh_three_term]

/-- Exponential spatial localization $0 \le v_r(t) / v_1(t) \le e^{-(r - 1)t}$ ($1 \le r \le N$). -/
theorem boundModeVec_localization {N : ℕ} (J : ℝ) {t : ℝ} (ht : 0 < t) {r : Fin (N + 1)}
    (hr1 : 1 ≤ r.1) :
    0 ≤ boundModeVec N J t r / boundModeVec N J t ⟨1, by omega⟩ ∧
      boundModeVec N J t r / boundModeVec N J t ⟨1, by omega⟩ ≤
        Real.exp (-((r.1 : ℝ) - 1) * t) := by
  simp only [boundModeVec_apply, show r.1 ≠ 0 by omega, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hden : 0 < Real.sinh ((N : ℝ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
  refine ⟨div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Nat.cast_nonneg _) ht.le)) hden.le, ?_⟩
  rw [div_le_iff₀ hden, Real.sinh_eq, Real.sinh_eq]
  let a : ℝ := ((N + 1 - r.1 : ℕ) : ℝ) * t; let b : ℝ := (N : ℝ) * t
  have hab : a ≤ b := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show N + 1 - r.1 ≤ N by omega)) ht.le
  rw [show -((r.1 : ℝ) - 1) * t = a - b by
    dsimp only [a, b]; rw [Nat.cast_sub (by have := r.isLt; omega)]; push_cast; ring]
  have hexp2 : Real.exp (a - b) * Real.exp (-b) ≤ Real.exp (-a) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc (Real.exp a - Real.exp (-a)) / 2
    _ ≤ (Real.exp (a - b) * Real.exp b - Real.exp (a - b) * Real.exp (-b)) / 2 := by
        rw [← Real.exp_add, show a - b + b = a by ring]
        exact div_le_div_of_nonneg_right (sub_le_sub_left hexp2 _) (by norm_num)
    _ = Real.exp (a - b) * ((Real.exp b - Real.exp (-b)) / 2) := by ring

private def boundRatio (N : ℕ) (t : ℝ) : ℝ :=
  Real.sinh (((N + 2 : ℕ) : ℝ) * t) / Real.sinh ((N : ℝ) * t)

private lemma boundRatio_strictMonoOn {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (boundRatio N) (Set.Ioi 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (boundRatio N)
      ((((N + 2 : ℕ) : ℝ) * Real.cosh (((N + 2 : ℕ) : ℝ) * t) * Real.sinh ((N : ℝ) * t) -
        (N : ℝ) * Real.sinh (((N + 2 : ℕ) : ℝ) * t) * Real.cosh ((N : ℝ) * t)) /
        Real.sinh ((N : ℝ) * t) ^ 2) t := fun t ht ↦ by
    change HasDerivAt ((fun s ↦ Real.sinh (((N + 2 : ℕ) : ℝ) * s)) /
      (fun s ↦ Real.sinh ((N : ℝ) * s))) _ t
    convert (hasDerivAt_sinh_mul ((N + 2 : ℕ) : ℝ) t).div (hasDerivAt_sinh_mul (N : ℝ) t)
      (Real.sinh_pos_iff.mpr (mul_pos hNpos ht)).ne' using 1; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at ht; rw [(hderiv t ht).deriv]
  rw [show (((N + 2 : ℕ) : ℝ) * Real.cosh (((N + 2 : ℕ) : ℝ) * t) * Real.sinh ((N : ℝ) * t) -
      (N : ℝ) * Real.sinh (((N + 2 : ℕ) : ℝ) * t) * Real.cosh ((N : ℝ) * t)) =
      Real.sinh (((2 * N + 2 : ℕ) : ℝ) * t) - ((N + 1 : ℕ) : ℝ) * Real.sinh (2 * t) by
    rw [show ((2 * N + 2 : ℕ) : ℝ) * t = ((N + 2 : ℕ) : ℝ) * t + (N : ℝ) * t by push_cast; ring,
      show 2 * t = ((N + 2 : ℕ) : ℝ) * t - (N : ℝ) * t by push_cast; ring,
      Real.sinh_add, Real.sinh_sub]; push_cast; ring]
  have hgt := sinh_mul_gt_mul_sinh (by push_cast; linarith : (1 : ℝ) < ((N + 1 : ℕ) : ℝ))
    (by positivity : 0 < 2 * t)
  rw [show ((N + 1 : ℕ) : ℝ) * (2 * t) = ((2 * N + 2 : ℕ) : ℝ) * t by push_cast; ring] at hgt
  exact div_pos (sub_pos.mpr hgt) (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hNpos ht)))

/-- Sharp existence and uniqueness of the boundary bound mode for $J^2 > 2 + 2 / N$. -/
theorem exists_unique_boundMode_of_gt_threshold {N : ℕ} (hN : 1 ≤ N) {J : ℝ}
    (hJ : 2 + 2 / (N : ℝ) < J ^ 2) :
    ∃! t : ℝ, 0 < t ∧
      Real.sinh (((N + 2 : ℕ) : ℝ) * t) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * t) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_iff : ∀ t : ℝ, 0 < t →
      (Real.sinh (((N + 2 : ℕ) : ℝ) * t) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * t) = 0 ↔
        boundRatio N t = J ^ 2 - 1) := fun t ht ↦ by
    dsimp only [boundRatio]; rw [div_eq_iff (Real.sinh_pos_iff.mpr (mul_pos hNpos ht)).ne']
    constructor <;> intro h <;> linarith
  have hpos1 : 0 < 1 + 2 / (N : ℝ) := by positivity
  let u : ℝ := 1 + ((J ^ 2 - 1) - (1 + 2 / (N : ℝ))) / (2 * (1 + 2 / (N : ℝ)))
  have hu1 : 1 < u := by
    have : 0 < ((J ^ 2 - 1) - (1 + 2 / (N : ℝ))) / (2 * (1 + 2 / (N : ℝ))) :=
      div_pos (by linarith) (by positivity)
    dsimp only [u]; linarith
  let a : ℝ := Real.log u / ((N + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := div_pos (Real.log_pos hu1) (by positivity)
  have hfa : boundRatio N a ≤ J ^ 2 - 1 := by
    dsimp only [boundRatio]
    have hsinhN : 0 < Real.sinh ((N : ℝ) * a) := Real.sinh_pos_iff.mpr (mul_pos hNpos ha_pos)
    rw [div_le_iff₀ hsinhN]
    have hcosh_le : Real.cosh (((N + 2 : ℕ) : ℝ) * a) ≤ u := by
      rw [show ((N + 2 : ℕ) : ℝ) * a = Real.log u by
        dsimp only [a]; field_simp [show ((N + 2 : ℕ) : ℝ) ≠ 0 by positivity],
        Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith)]
      linarith [inv_le_one_of_one_le₀ hu1.le]
    have hsinh_num : Real.sinh (((N + 2 : ℕ) : ℝ) * a) ≤
        ((N + 2 : ℕ) : ℝ) * a * Real.cosh (((N + 2 : ℕ) : ℝ) * a) := by
      let v : ℝ := ((N + 2 : ℕ) : ℝ) * a; have hv : 0 < v := mul_pos (by positivity) ha_pos
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hv
        (fun x _ ↦ Real.continuous_sinh.continuousWithinAt) (fun x _ ↦ Real.hasDerivAt_sinh x)
      rw [Real.sinh_zero, sub_zero, sub_zero] at hslope
      have hslope' : Real.sinh v = Real.cosh c * v := (div_eq_iff hv.ne').mp hslope.symm
      have hcc : Real.cosh c ≤ Real.cosh v :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_pos hc.1, abs_of_pos hv]; exact hc.2.le)
      nlinarith
    have hcoeff : (1 + 2 / (N : ℝ)) * u ≤ J ^ 2 - 1 := by
      have : (1 + 2 / (N : ℝ)) * u = (1 + 2 / (N : ℝ)) + ((J ^ 2 - 1) - (1 + 2 / (N : ℝ))) / 2 := by
        dsimp only [u]; field_simp [hpos1.ne']
      linarith
    calc Real.sinh (((N + 2 : ℕ) : ℝ) * a)
      _ ≤ (1 + 2 / (N : ℝ)) * ((N : ℝ) * a) * Real.cosh (((N + 2 : ℕ) : ℝ) * a) := by
          rw [show (1 + 2 / (N : ℝ)) * ((N : ℝ) * a) = ((N + 2 : ℕ) : ℝ) * a by
            push_cast; field_simp [hNpos.ne']]; exact hsinh_num
      _ ≤ ((1 + 2 / (N : ℝ)) * u) * Real.sinh ((N : ℝ) * a) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (self_le_sinh (mul_pos hNpos ha_pos).le)
            hpos1.le) hcosh_le (Real.cosh_pos _).le (by positivity)
          linarith [show (1 + 2 / (N : ℝ)) * Real.sinh ((N : ℝ) * a) * u =
            ((1 + 2 / (N : ℝ)) * u) * Real.sinh ((N : ℝ) * a) by ring]
      _ ≤ (J ^ 2 - 1) * Real.sinh ((N : ℝ) * a) := mul_le_mul_of_nonneg_right hcoeff hsinhN.le
  let b : ℝ := max (a + 1) (Real.log (J ^ 2) / 2)
  have hb_gt : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_pos : 0 < b := lt_trans ha_pos hb_gt
  have hfb : J ^ 2 - 1 ≤ boundRatio N b := by
    dsimp only [boundRatio]
    have hsinhN : 0 < Real.sinh ((N : ℝ) * b) := Real.sinh_pos_iff.mpr (mul_pos hNpos hb_pos)
    rw [le_div_iff₀ hsinhN]
    have hJ2_pos : 0 < J ^ 2 := by linarith [show 0 ≤ 2 / (N : ℝ) by positivity]
    have hexp_ge : J ^ 2 - 1 ≤ Real.exp (2 * b) := by
      calc J ^ 2 - 1 ≤ Real.exp (Real.log (J ^ 2)) := by rw [Real.exp_log hJ2_pos]; linarith
        _ ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr
            (by have := le_max_right (a + 1) (Real.log (J ^ 2) / 2); linarith)
    refine le_trans (mul_le_mul_of_nonneg_right hexp_ge hsinhN.le) ?_
    rw [Real.sinh_eq, Real.sinh_eq,
      show Real.exp (((N + 2 : ℕ) : ℝ) * b) = Real.exp (2 * b) * Real.exp ((N : ℝ) * b) by
        rw [← Real.exp_add]; congr 1; push_cast; ring]
    have h2 : Real.exp (-(((N + 2 : ℕ) : ℝ) * b)) ≤
        Real.exp (2 * b) * Real.exp (-((N : ℝ) * b)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    linarith
  have hcont : ContinuousOn (boundRatio N) (Set.Icc a b) := fun t ht ↦
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt.div
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt
      (Real.sinh_pos_iff.mpr (mul_pos hNpos (lt_of_lt_of_le ha_pos ht.1))).ne').continuousWithinAt
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hb_gt.le hcont ⟨hfa, hfb⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_mem.1
  exact ⟨t, ⟨ht_pos, (hratio_iff t ht_pos).mpr ht_eq⟩, fun t' ⟨ht'_pos, ht'_eq⟩ ↦
    (boundRatio_strictMonoOn hN).injOn ht'_pos ht_pos
      (((hratio_iff t' ht'_pos).mp ht'_eq).trans ht_eq.symm)⟩

/-- Thermodynamic asymptotics of the boundary bound mode for $J > \sqrt{2}$:
$t_N \to \frac{1}{2} \ln(J^2 - 1)$ and $2 \cosh t_N \to J^2 / \sqrt{J^2 - 1}$. -/
theorem boundMode_asymptotics {J : ℝ} (hJ : Real.sqrt 2 < J) {t : ℕ → ℝ}
    (ht : ∀ᶠ N in Filter.atTop, 0 < t N ∧
      Real.sinh (((N + 2 : ℕ) : ℝ) * t N) + (1 - J ^ 2) * Real.sinh ((N : ℝ) * t N) = 0) :
    Filter.Tendsto t Filter.atTop (nhds ((1 / 2) * Real.log (J ^ 2 - 1))) ∧
      Filter.Tendsto (fun N ↦ 2 * Real.cosh (t N)) Filter.atTop
        (nhds (J ^ 2 / Real.sqrt (J ^ 2 - 1))) := by
  have hJ2 : 2 < J ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hJ
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at hsq
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ht
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (J ^ 2 - 2))
  let N₀ : ℕ := max (max N₁ N₂) 1; have hN₀_ge1 : 1 ≤ N₀ := le_max_right _ _
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthresh₀ : 2 + 2 / (N₀ : ℝ) < J ^ 2 := by
    have hlt : 2 / (J ^ 2 - 2) < (N₀ : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
    rw [div_lt_iff₀ (by linarith)] at hlt
    have hdiv : 2 / (N₀ : ℝ) < J ^ 2 - 2 := by rw [div_lt_iff₀ hN₀_pos]; linarith
    linarith
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, _⟩ := exists_unique_boundMode_of_gt_threshold hN₀_ge1 hthresh₀
  have hratio_dec : ∀ {M N : ℕ}, 1 ≤ M → M ≤ N → ∀ s : ℝ, 0 < s →
      boundRatio N s ≤ boundRatio M s := by
    intro M N hM hMN s hs; induction hMN with
    | refl => exact le_rfl
    | @step k hk ih =>
      refine le_trans ?_ ih; dsimp only [boundRatio]
      have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans hM hk)
      rw [div_le_div_iff₀ (Real.sinh_pos_iff.mpr (by positivity))
        (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hk_pos) hs))]
      have hid : Real.sinh (((k + 3 : ℕ) : ℝ) * s) * Real.sinh ((k : ℝ) * s) -
          Real.sinh (((k + 2 : ℕ) : ℝ) * s) * Real.sinh (((k + 1 : ℕ) : ℝ) * s) =
          -(Real.sinh s * Real.sinh (2 * s)) := by
        rw [show ((k + 3 : ℕ) : ℝ) * s = (((k + 1 : ℕ) : ℝ) * s) + (2 * s) by push_cast; ring,
          show ((k + 2 : ℕ) : ℝ) * s = (((k + 1 : ℕ) : ℝ) * s) + s by push_cast; ring,
          show (k : ℝ) * s = (((k + 1 : ℕ) : ℝ) * s) - s by push_cast; ring,
          Real.sinh_add, Real.sinh_add, Real.sinh_sub, show 2 * s = s + s by ring,
          Real.sinh_add s s, Real.cosh_add s s, ← sq (Real.cosh s), ← sq (Real.sinh s)]
        linear_combination -(2 * Real.sinh s ^ 2 * Real.cosh s) *
            Real.cosh_sq_sub_sinh_sq (((k + 1 : ℕ) : ℝ) * s) +
          (Real.sinh (((k + 1 : ℕ) : ℝ) * s) * Real.cosh (((k + 1 : ℕ) : ℝ) * s) *
            Real.sinh s + Real.sinh (((k + 1 : ℕ) : ℝ) * s) ^ 2 * Real.cosh s) *
            Real.cosh_sq_sub_sinh_sq s
      have hpos : 0 < Real.sinh s * Real.sinh (2 * s) :=
        mul_pos (Real.sinh_pos_iff.mpr hs) (Real.sinh_pos_iff.mpr (by positivity))
      linarith
  have hexp_tendsto : Filter.Tendsto (fun N ↦ Real.exp (2 * t N)) Filter.atTop
      (nhds (J ^ 2 - 1)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N₀, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun k : ℕ ↦ (J ^ 2 - 1) / (Real.exp (2 * ((k + N₀ : ℕ) : ℝ) * t₀) - 1)) ?_ ?_
    · intro k; let N : ℕ := k + N₀; have hN : N₀ ≤ N := Nat.le_add_left N₀ k
      obtain ⟨htN_pos, htN_eq⟩ := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratN : boundRatio N (t N) = J ^ 2 - 1 := by
        dsimp only [boundRatio]
        rw [div_eq_iff (Real.sinh_pos_iff.mpr (mul_pos hNpos htN_pos)).ne']; linarith
      have htN_ge : t₀ ≤ t N := by
        by_contra hlt; push Not at hlt
        have h1 := (boundRatio_strictMonoOn (by omega)) htN_pos ht₀_pos hlt
        have h2 := hratio_dec hN₀_ge1 hN (t N) htN_pos
        have h3 : boundRatio N₀ t₀ = J ^ 2 - 1 := by
          dsimp only [boundRatio]
          rw [div_eq_iff (Real.sinh_pos_iff.mpr (mul_pos hN₀_pos ht₀_pos)).ne']; linarith
        linarith
      have hdiff : (J ^ 2 - 1) - Real.exp (2 * t N) =
          (Real.exp (2 * t N) - Real.exp (-2 * t N)) / (Real.exp (2 * (N : ℝ) * t N) - 1) := by
        have hsinh_eq : Real.exp (((N + 2 : ℕ) : ℝ) * t N) - Real.exp (-(((N + 2 : ℕ) : ℝ) * t N)) =
            (J ^ 2 - 1) * (Real.exp ((N : ℝ) * t N) - Real.exp (-((N : ℝ) * t N))) := by
          have h := hratN; dsimp only [boundRatio] at h
          rwa [Real.sinh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
            div_eq_iff (sub_pos.mpr (Real.exp_lt_exp.mpr
              (by linarith [mul_pos hNpos htN_pos]))).ne'] at h
        have hmul := congr_arg (· * Real.exp ((N : ℝ) * t N)) hsinh_eq
        simp only [sub_mul, mul_sub, mul_assoc, ← Real.exp_add] at hmul
        rw [show ((N + 2 : ℕ) : ℝ) * t N + (N : ℝ) * t N = 2 * (N : ℝ) * t N + 2 * t N by
              push_cast; ring,
          show -(((N + 2 : ℕ) : ℝ) * t N) + (N : ℝ) * t N = -2 * t N by push_cast; ring,
          show (N : ℝ) * t N + (N : ℝ) * t N = 2 * (N : ℝ) * t N by ring,
          show -((N : ℝ) * t N) + (N : ℝ) * t N = 0 by ring, Real.exp_zero, Real.exp_add] at hmul
        rw [eq_div_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne']
        linear_combination -hmul
      have hden_pos : 0 < Real.exp (2 * (N : ℝ) * t N) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
      have hdiff_pos : 0 < (J ^ 2 - 1) - Real.exp (2 * t N) := by
        rw [hdiff]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) hden_pos
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hdiff_pos, hdiff]
      exact le_trans (div_le_div_of_nonneg_right
          (by linarith [Real.exp_pos (-2 * t N), hdiff_pos]) hden_pos.le)
        (div_le_div_of_nonneg_left (by linarith)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
          (by linarith [Real.exp_le_exp.mpr (by nlinarith : 2 * (N : ℝ) * t₀ ≤ 2 * (N : ℝ) * t N)]))
    · simpa [sub_eq_add_neg, Nat.cast_add] using tendsto_const_nhds.div_atTop
        ((Real.tendsto_exp_atTop.comp
          ((((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))).atTop_mul_const ht₀_pos)).atTop_add tendsto_const_nhds)
  have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds ((1 / 2) * Real.log (J ^ 2 - 1))) := by
    refine ((((Real.continuousAt_log (by linarith : J ^ 2 - 1 ≠ 0)).tendsto.comp
      hexp_tendsto)).const_mul (1 / 2 : ℝ)).congr fun N ↦ ?_
    simp only [Function.comp_apply, Real.log_exp]; ring
  refine ⟨ht_tendsto, ?_⟩
  have hcosh := (Real.continuous_cosh.tendsto _).comp ht_tendsto |>.const_mul (2 : ℝ)
  have hval : 2 * Real.cosh ((1 / 2) * Real.log (J ^ 2 - 1)) = J ^ 2 / Real.sqrt (J ^ 2 - 1) := by
    rw [Real.cosh_eq, Real.exp_neg,
      show Real.exp ((1 / 2) * Real.log (J ^ 2 - 1)) = Real.sqrt (J ^ 2 - 1) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; ring]
    have hsq_pos : 0 < Real.sqrt (J ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
    calc 2 * ((Real.sqrt (J ^ 2 - 1) + (Real.sqrt (J ^ 2 - 1))⁻¹) / 2)
      _ = (Real.sqrt (J ^ 2 - 1) ^ 2 + 1) / Real.sqrt (J ^ 2 - 1) := by field_simp [hsq_pos.ne']
      _ = J ^ 2 / Real.sqrt (J ^ 2 - 1) := by rw [Real.sq_sqrt (by linarith)]; ring
  rwa [hval] at hcosh

/-! ### 4. Root Localization for $0 < J < \sqrt{2}$ and Ground-State Energy -/

/-- Existence and uniqueness of $k_{j,2} \in [0, \pi / 2]$ solving
$(N + 1) k + \delta_J(k) = \pi j$ for $0 < J < \sqrt{2}$. -/
theorem exists_unique_quantized_root {J : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    ∃! k : ℝ, k ∈ Set.Icc 0 (Real.pi / 2) ∧
      ((N : ℝ) + 1) * k + phaseShift J k = Real.pi * (j : ℝ) := by
  have hJsq : J ^ 2 < 2 := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  let f : ℝ → ℝ := fun k ↦ ((N : ℝ) + 1) * k + phaseShift J k
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) :=
    (Continuous.continuousOn (by fun_prop)).add (continuousOn_phaseShift (by linarith))
  have hmono : StrictMonoOn f (Set.Icc 0 (Real.pi / 2)) := fun a ha b hb hab ↦ by
    have h1 := mul_lt_mul_of_pos_left hab (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    have h2 := phaseShift_strictMonoOn hJ0 hJsq ha hb hab; dsimp only [f]; linarith
  have hlo : f 0 ≤ Real.pi * (j : ℝ) := by rw [show f 0 = 0 by simp [f]]; positivity [Real.pi_pos]
  have hhi : Real.pi * (j : ℝ) ≤ f (Real.pi / 2) := by
    dsimp only [f]
    rw [phaseShift_pi_div_two hJ0.ne', ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))]
    have hj' : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hjN
    nlinarith [Real.pi_pos]
  obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Icc (by positivity [Real.pi_pos]) hcont ⟨hlo, hhi⟩
  exact ⟨k, ⟨hk_mem, hk_eq⟩, fun k' ⟨hk'_mem, hk'_eq⟩ ↦
    hmono.injOn hk'_mem hk_mem (hk'_eq.trans hk_eq.symm)⟩

/-- Quantized momentum $k_{j,2} \in (0, \pi / 2)$ in the Kondo regime $0 < J < \sqrt{2}$. -/
def quantizedMomentum (J : ℝ) (N j : ℕ) : ℝ :=
  if h : 0 < J ∧ J < Real.sqrt 2 ∧ 1 ≤ j ∧ 2 * j ≤ N + 1 then
    Classical.choose (exists_unique_quantized_root h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    uncoupledMomentum N j

/-- Definitional expansion of `quantizedMomentum`. -/
lemma quantizedMomentum_def (J : ℝ) (N j : ℕ) :
    quantizedMomentum J N j =
      if h : 0 < J ∧ J < Real.sqrt 2 ∧ 1 ≤ j ∧ 2 * j ≤ N + 1 then
        Classical.choose (exists_unique_quantized_root h.1 h.2.1 h.2.2.1 h.2.2.2)
      else
        uncoupledMomentum N j := by rfl

/-- Specification of `quantizedMomentum J N j`: $k_{j,2} \in (0, \pi / 2)$ and
$(N + 1) k_{j,2} + \delta_J(k_{j,2}) = \pi j$. -/
theorem quantizedMomentum_spec {J : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    quantizedMomentum J N j ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ((N : ℝ) + 1) * quantizedMomentum J N j +
        phaseShift J (quantizedMomentum J N j) = Real.pi * (j : ℝ) := by
  have hcond : 0 < J ∧ J < Real.sqrt 2 ∧ 1 ≤ j ∧ 2 * j ≤ N + 1 := ⟨hJ0, hJ2, hj1, hjN⟩
  have hspec := Classical.choose_spec (exists_unique_quantized_root hJ0 hJ2 hj1 hjN)
  have hq : quantizedMomentum J N j =
      Classical.choose (exists_unique_quantized_root hJ0 hJ2 hj1 hjN) := by
    rw [quantizedMomentum_def]; split_ifs; rfl
  rw [hq]
  refine ⟨⟨lt_of_le_of_ne hspec.1.1.1 fun h0 ↦ ?_, lt_of_le_of_ne hspec.1.1.2 fun hpi ↦ ?_⟩,
    hspec.1.2⟩
  · have heq := hspec.1.2; rw [← h0, mul_zero, phaseShift_zero, add_zero] at heq
    linarith [mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega : 0 < j))]
  · have heq := hspec.1.2; have hJsq : J ^ 2 < 2 := sq_lt_two_of_lt_sqrt hJ0.le hJ2
    rw [hpi, phaseShift_pi_div_two hJ0.ne',
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))] at heq
    have hj' : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hjN
    nlinarith [Real.pi_pos]

/-- Uniqueness of `quantizedMomentum J N j` on $[0, \pi / 2]$. -/
theorem quantizedMomentum_unique {J : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) {k : ℝ} (hk0 : 0 ≤ k) (hkpi : k ≤ Real.pi / 2)
    (heq : ((N : ℝ) + 1) * k + phaseShift J k = Real.pi * (j : ℝ)) :
    k = quantizedMomentum J N j := by
  have hcond : 0 < J ∧ J < Real.sqrt 2 ∧ 1 ≤ j ∧ 2 * j ≤ N + 1 := ⟨hJ0, hJ2, hj1, hjN⟩
  rw [show quantizedMomentum J N j =
    Classical.choose (exists_unique_quantized_root hJ0 hJ2 hj1 hjN) by
    rw [quantizedMomentum_def]; split_ifs; rfl]
  exact (Classical.choose_spec (exists_unique_quantized_root hJ0 hJ2 hj1 hjN)).2 k
    ⟨⟨hk0, hkpi⟩, heq⟩

/-- Strict monotonicity of `quantizedMomentum J N j` in the mode index $j$. -/
theorem quantizedMomentum_strictMono {J : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2) (N : ℕ)
    {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hj12 : j₁ < j₂) (hj2 : 2 * j₂ ≤ N + 1) :
    quantizedMomentum J N j₁ < quantizedMomentum J N j₂ := by
  have hJsq : J ^ 2 < 2 := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  obtain ⟨hk1_mem, hk1_eq⟩ := quantizedMomentum_spec hJ0 hJ2 hj1 (by omega : 2 * j₁ ≤ N + 1)
  obtain ⟨hk2_mem, hk2_eq⟩ := quantizedMomentum_spec hJ0 hJ2 (by omega : 1 ≤ j₂) hj2
  by_contra hle; push Not at hle
  have hps := (phaseShift_strictMonoOn hJ0 hJsq).monotoneOn
    ⟨hk2_mem.1.le, hk2_mem.2.le⟩ ⟨hk1_mem.1.le, hk1_mem.2.le⟩ hle
  have hjlt : Real.pi * (j₁ : ℝ) < Real.pi * (j₂ : ℝ) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj12) Real.pi_pos
  nlinarith

/-- Interlacing bound $|k_{j,2} - k_{j,1}| \le \frac{\pi / 2}{N + 1}$. -/
theorem abs_quantizedMomentum_sub_uncoupledMomentum_le {J : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    |quantizedMomentum J N j - uncoupledMomentum N j| ≤ (Real.pi / 2) / ((N : ℝ) + 1) := by
  have hJsq : J ^ 2 < 2 := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  obtain ⟨hk_mem, hk_eq⟩ := quantizedMomentum_spec hJ0 hJ2 hj1 hjN
  have hmono := (phaseShift_strictMonoOn hJ0 hJsq).monotoneOn
  have hps0 : 0 ≤ phaseShift J (quantizedMomentum J N j) := by
    rw [← phaseShift_zero J]
    exact hmono ⟨le_rfl, by positivity [Real.pi_pos]⟩ ⟨hk_mem.1.le, hk_mem.2.le⟩ hk_mem.1.le
  have hpspi : phaseShift J (quantizedMomentum J N j) ≤ Real.pi / 2 := by
    have h := hmono ⟨hk_mem.1.le, hk_mem.2.le⟩ ⟨by positivity [Real.pi_pos], le_rfl⟩ hk_mem.2.le
    rwa [phaseShift_pi_div_two hJ0.ne', ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))] at h
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [show quantizedMomentum J N j - uncoupledMomentum N j =
      -(phaseShift J (quantizedMomentum J N j) / ((N : ℝ) + 1)) by
      rw [uncoupledMomentum_def, ← hk_eq]; field_simp [hden.ne']; ring,
    abs_neg, abs_of_nonneg (div_nonneg hps0 hden.le)]
  exact div_le_div_of_nonneg_right hpspi hden.le

/-- Coupled-chain standing-wave spatial profile $u_r(k)$ on the $(N + 1)$-site chain. -/
def coupledModeVec (N : ℕ) (J k : ℝ) : Fin (N + 1) → ℝ :=
  fun r ↦ if r.1 = 0 then Real.sin (((N : ℝ) + 1) * k) / J
    else Real.sin (((N + 1 - r.1 : ℕ) : ℝ) * k)

/-- Definitional expansion of `coupledModeVec`. -/
lemma coupledModeVec_def (N : ℕ) (J k : ℝ) :
    coupledModeVec N J k = fun r ↦ if r.1 = 0 then Real.sin (((N : ℝ) + 1) * k) / J
      else Real.sin (((N + 1 - r.1 : ℕ) : ℝ) * k) := by rfl

/-- Entrywise evaluation of `coupledModeVec`. -/
@[simp]
lemma coupledModeVec_apply (N : ℕ) (J k : ℝ) (r : Fin (N + 1)) :
    coupledModeVec N J k r = if r.1 = 0 then Real.sin (((N : ℝ) + 1) * k) / J
      else Real.sin (((N + 1 - r.1 : ℕ) : ℝ) * k) := by rfl

/-- Non-vanishing of `coupledModeVec N J k` for $N \ge 1$, $J \ne 0$, and $k \in (0, \pi)$. -/
theorem coupledModeVec_ne_zero {N : ℕ} (hN : 1 ≤ N) {J : ℝ} (hJ : J ≠ 0) {k : ℝ} (hk0 : 0 < k)
    (hkpi : k < Real.pi) :
    coupledModeVec N J k ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero ⟨0, by omega⟩; have h1 := congr_fun hzero ⟨1, by omega⟩
  simp only [coupledModeVec_apply, ↓reduceIte, one_ne_zero, Nat.add_sub_cancel,
    Pi.zero_apply, div_eq_zero_iff, hJ, or_false] at h0 h1
  have hadd : Real.sin (((N : ℝ) + 1) * k) =
      Real.sin ((N : ℝ) * k) * Real.cos k + Real.cos ((N : ℝ) * k) * Real.sin k := by
    rw [add_mul, one_mul, Real.sin_add]
  rw [h0, h1, zero_mul, zero_add] at hadd
  have hid := Real.sin_sq_add_cos_sq ((N : ℝ) * k); rw [h1] at hid
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
  have : (Real.cos ((N : ℝ) * k) * Real.sin k) ^ 2 = 0 := by rw [← hadd]; norm_num
  nlinarith [sq_pos_of_pos hsin_pos, show Real.cos ((N : ℝ) * k) ^ 2 = 1 by linarith]

/-- Eigenvector equation $B_{N+1}(J) u(k_{j,2}) = 2 \cos(k_{j,2})\, u(k_{j,2})$. -/
theorem boundaryDefectMatrix_mulVec_quantized {J : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    boundaryDefectMatrix (N + 1) J *ᵥ coupledModeVec N J (quantizedMomentum J N j) =
      (2 * Real.cos (quantizedMomentum J N j)) •
        coupledModeVec N J (quantizedMomentum J N j) := by
  have hJsq : J ^ 2 < 2 := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  obtain ⟨hk_mem, hk_eq⟩ := quantizedMomentum_spec hJ0 hJ2 hj1 hjN
  let k : ℝ := quantizedMomentum J N j
  have hsin_pos : 0 < Real.sin k :=
    Real.sin_pos_of_pos_of_lt_pi hk_mem.1 (lt_trans hk_mem.2 (by linarith [Real.pi_pos]))
  have hps : phaseShift J k =
      Real.pi / 2 - Real.arctan (((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k)) := by
    simp only [phaseShift_def, hJ0.ne', hJsq, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk_mem.1.ne'
  let u : ℝ := ((2 - J ^ 2) / J ^ 2) * (Real.cos k / Real.sin k)
  have hrel_ps : (2 - J ^ 2) * Real.sin (phaseShift J k) * Real.cos k =
      J ^ 2 * Real.cos (phaseShift J k) * Real.sin k := by
    rw [show Real.sin (phaseShift J k) = 1 / Real.sqrt (1 + u ^ 2) by
        rw [hps, Real.sin_pi_div_two_sub, Real.cos_arctan],
      show Real.cos (phaseShift J k) = u / Real.sqrt (1 + u ^ 2) by
        rw [hps, Real.cos_pi_div_two_sub, Real.sin_arctan]]
    dsimp only [u]
    field_simp [hJ0.ne', hsin_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + u ^ 2)).ne']
  have harg : ((N : ℝ) + 1) * k = (j : ℝ) * Real.pi - phaseShift J k := by linarith
  have hsinN1 : Real.sin (((N : ℝ) + 1) * k) = -(((-1 : ℝ) ^ j) * Real.sin (phaseShift J k)) := by
    rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  have hcosN1 : Real.cos (((N : ℝ) + 1) * k) = ((-1 : ℝ) ^ j) * Real.cos (phaseShift J k) := by
    rw [harg, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  have hrelN1 : -(2 - J ^ 2) * Real.sin (((N : ℝ) + 1) * k) * Real.cos k =
      J ^ 2 * Real.cos (((N : ℝ) + 1) * k) * Real.sin k := by
    rw [hsinN1, hcosN1]; linear_combination ((-1 : ℝ) ^ j) * hrel_ps
  have hbc : Real.sin (((N + 2 : ℕ) : ℝ) * k) + (1 - J ^ 2) * Real.sin ((N : ℝ) * k) = 0 := by
    rw [show ((N + 2 : ℕ) : ℝ) * k = (((N : ℝ) + 1) * k) + k by push_cast; ring,
      show (N : ℝ) * k = (((N : ℝ) + 1) * k) - k by ring, Real.sin_add, Real.sin_sub]
    linarith
  change boundaryDefectMatrix (N + 1) J *ᵥ coupledModeVec N J k =
    (2 * Real.cos k) • coupledModeVec N J k
  rw [show coupledModeVec N J k = fun r : Fin (N + 1) ↦ if r.1 = 0 then
      Real.sin (((N + 1 : ℕ) : ℝ) * k) / J else Real.sin (((N + 1 - r.1 : ℕ) : ℝ) * k) by
    ext r; simp only [coupledModeVec_apply, Nat.cast_add, Nat.cast_one]]
  refine boundaryDefectMatrix_mulVec_rec (by omega) hJ0.ne'
    (fun r ↦ Real.sin ((r : ℝ) * k)) (by simp) ?_ hbc
  intro r hr
  rw [show ((r + 1 : ℕ) : ℝ) * k = (r : ℝ) * k + k by push_cast; ring,
    show ((r - 1 : ℕ) : ℝ) * k = (r : ℝ) * k - k by rw [Nat.cast_sub hr]; push_cast; ring,
    sin_three_term]

/-- Spin-Hamiltonian commutator eigenoperator for a coupled-chain mode $k_{j,2}$. -/
theorem commutatorOp_spinHamiltonian_coupledMode {J : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    {N j : ℕ} (hj1 : 1 ≤ j) (hjN : 2 * j ≤ N + 1) :
    commutatorOp (spinHamiltonian N J)
      (majoranaCombo chain2Majorana
        (fun r ↦ (-Complex.I) ^ r.1 * (coupledModeVec N J (quantizedMomentum J N j) r : ℂ))) =
      (-(4 * Real.cos (quantizedMomentum J N j) : ℂ)) •
        majoranaCombo chain2Majorana
          (fun r ↦ (-Complex.I) ^ r.1 *
            (coupledModeVec N J (quantizedMomentum J N j) r : ℂ)) := by
  rw [commutatorOp_spinHamiltonian_majoranaCombo_chain2 N J
    (boundaryDefectMatrix_mulVec_quantized hJ0 hJ2 hj1 hjN)]
  congr 1; push_cast; ring

/-- Zero-energy Fermi mode ($k = \pi / 2$) of `boundaryDefectMatrix (N + 1) J` when $N$ is even. -/
theorem zero_eigenvalue_boundaryDefectMatrix_of_even {N : ℕ} (hN : Even N) (J : ℝ) :
    (boundaryDefectMatrix (N + 1) J).det = 0 := by
  rcases hN with ⟨m, rfl⟩; by_cases hm0 : m = 0
  · subst hm0; simp [boundaryDefectMatrix_apply]
  · have hdet := det_sub_boundaryDefectMatrix ℝ (by omega : 1 ≤ m + m) J 0
    simp only [mul_zero, zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin,
      Algebra.algebraMap_self, RingHom.id_apply] at hdet
    have hU1 : (Polynomial.Chebyshev.U ℝ ((m + m : ℕ) + 1 : ℤ)).eval 0 = 0 :=
      (chebyshevU_eval_zero_eq_zero_iff_odd (m + m + 1)).mpr ⟨m, by omega⟩
    have hU2 : (Polynomial.Chebyshev.U ℝ ((m + m : ℕ) - 1 : ℤ)).eval 0 = 0 := by
      have h := (chebyshevU_eval_zero_eq_zero_iff_odd (m + m - 1)).mpr ⟨m - 1, by omega⟩
      rwa [show ((m + m - 1 : ℕ) : ℤ) = ((m + m : ℕ) : ℤ) - 1 by omega] at h
    rw [hU1, hU2, mul_zero, add_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (pow_ne_zero _ (by norm_num))

/-- Exact bulk cosine sum $\sum_{j=1}^M \cos(\pi j / (2M + 1))$. -/
theorem bulkSum_cos_eq (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1)) =
      (1 / 2) * (1 / Real.sin (Real.pi / (2 * (2 * (M : ℝ) + 1))) - 1) := by
  let θ : ℝ := Real.pi / (2 * (M : ℝ) + 1)
  have htele : ∀ m : ℕ, (2 * Real.sin (θ / 2)) *
        (∑ j ∈ Finset.Icc 1 m, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1))) =
        Real.sin (((m : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
    intro m; induction m with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, mul_zero,
        Nat.cast_zero, zero_add]; ring_nf
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih,
        show Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (M : ℝ) + 1) = ((k : ℝ) + 1) * θ by
          dsimp only [θ]; push_cast; ring,
        show 2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) + 1) * θ) =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ + θ / 2) - Real.sin (((k : ℝ) + 1 / 2) * θ) by
          rw [show ((k + 1 : ℕ) : ℝ) * θ + θ / 2 = ((k : ℝ) + 1) * θ + θ / 2 by push_cast; ring,
            show ((k : ℝ) + 1 / 2) * θ = ((k : ℝ) + 1) * θ - θ / 2 by ring,
            Real.sin_add, Real.sin_sub]; ring,
        show (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ / 2 by ring]
      linarith
  have hM := htele M; have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((M : ℝ) + 1 / 2) * θ = Real.pi / 2 by dsimp only [θ]; field_simp [hden],
    Real.sin_pi_div_two] at hM
  have hdiv : 2 * (∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1))) =
      1 / Real.sin (θ / 2) - 1 := by
    rw [eq_sub_iff_add_eq]; exact eq_one_div_of_mul_eq_one_right (by linarith)
  rw [show θ / 2 = Real.pi / (2 * (2 * (M : ℝ) + 1)) by dsimp only [θ]; field_simp [hden]] at hdiv
  linarith

/-- Ground-state bulk energy asymptotic (Eq. (6)):
$-4 \sum_{j=1}^M \cos(\pi j / (2M + 1)) + 4(2M + 1) / \pi - 2 \to 0$ as $M \to \infty$. -/
theorem bulkSum_cos_asymptotic :
    Filter.Tendsto
      (fun M : ℕ ↦ -4 * (∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1))) +
        (4 * ((2 * (M : ℝ) + 1) / Real.pi) - 2))
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun M ↦ Real.pi / (2 * (2 * (M : ℝ) + 1))
  simp_rw [show ∀ M : ℕ,
      -4 * (∑ j ∈ Finset.Icc 1 M, Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1))) +
        (4 * ((2 * (M : ℝ) + 1) / Real.pi) - 2) = -2 * (1 / Real.sin (u M) - 1 / u M) from
    fun M ↦ by rw [bulkSum_cos_eq]; dsimp only [u]; field_simp [Real.pi_ne_zero]; ring]
  have hu_pos : ∀ M : ℕ, 0 < u M := fun M ↦ by dsimp only [u]; positivity [Real.pi_pos]
  have hu_le2 : ∀ M : ℕ, u M ≤ Real.pi / 2 := fun M ↦ by
    dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith [Real.pi_pos]
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u] using tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hdiff_tendsto : Filter.Tendsto (fun M : ℕ ↦ 1 / Real.sin (u M) - 1 / u M)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun M ↦ ?_) (fun M ↦ ?_) (by simpa using hu_tendsto.const_mul (2 : ℝ))
    · have hsin_pos : 0 < Real.sin (u M) := Real.sin_pos_of_pos_of_lt_pi (hu_pos M)
          (lt_of_le_of_lt (hu_le2 M) (by linarith [Real.pi_pos]))
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hsin_pos (Real.sin_lt (hu_pos M)).le)
    · rcases eq_or_ne M 0 with rfl | hM0
      · rw [show u 0 = Real.pi / 2 by simp [u], Real.sin_pi_div_two]
        linarith [show 0 < 1 / (Real.pi / 2) by positivity [Real.pi_pos],
          show (1 : ℝ) < Real.pi by linarith [Real.two_le_pi]]
      · have hu_le3 : u M ≤ Real.pi / 3 := by
          dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (u M) := Real.sin_pos_of_pos_of_lt_pi (hu_pos M)
            (lt_of_le_of_lt hu_le3 (by linarith [Real.pi_pos]))
        have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (u M) := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi
            (hu_pos M).le (by linarith [Real.pi_pos]) hu_le3
        have hcos_pos : 0 < Real.cos (u M) := by linarith
        have htan_ge : u M ≤ Real.tan (u M) :=
          (Real.lt_tan (hu_pos M) (lt_of_le_of_lt hu_le3 (by linarith [Real.pi_pos]))).le
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan_ge
        rw [show 1 / Real.sin (u M) - 1 / u M = (u M - Real.sin (u M)) / (Real.sin (u M) * u M) by
          field_simp [hsin_pos.ne', (hu_pos M).ne'], div_le_iff₀ (mul_pos hsin_pos (hu_pos M))]
        have h1 : 1 - Real.cos (u M) ≤ Real.sin (u M) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (u M)]
        have hnonneg : 0 ≤ u M * (Real.sin (u M) * u M) := by
          positivity [hsin_pos.le, (hu_pos M).le]
        calc u M - Real.sin (u M)
          _ ≤ u M * (1 - Real.cos (u M)) := by
              linarith [show u M * (1 - Real.cos (u M)) = u M - u M * Real.cos (u M) by ring]
          _ ≤ u M * Real.sin (u M) ^ 2 := mul_le_mul_of_nonneg_left h1 (hu_pos M).le
          _ ≤ u M * (Real.sin (u M) * u M) := by
              rw [show u M * Real.sin (u M) ^ 2 = (u M * Real.sin (u M)) * Real.sin (u M) by ring,
                show u M * (Real.sin (u M) * u M) = (u M * Real.sin (u M)) * u M by ring]
              exact mul_le_mul_of_nonneg_left (Real.sin_lt (hu_pos M)).le (by positivity)
          _ ≤ 2 * u M * (Real.sin (u M) * u M) := by linarith
  simpa using hdiff_tendsto.const_mul (-2 : ℝ)

/-- Ground-state impurity energy integral (Eq. (6)) for $1 < J < \sqrt{2}$:
$\frac{1}{\pi} \int_0^{\pi/2} 2 \cos(k)\, \delta_J'(k)\, dk
= \frac{2 J^2 \arccos(1 / J)}{\pi \sqrt{J^2 - 1}}$. -/
theorem integral_two_mul_cos_mul_phaseShiftDeriv {J : ℝ} (hJ1 : 1 < J) (hJ2 : J < Real.sqrt 2) :
    (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), (2 * Real.cos k) * phaseShiftDeriv J k =
      2 * J ^ 2 * Real.arccos (1 / J) / (Real.pi * Real.sqrt (J ^ 2 - 1)) := by
  have hJ0 : 0 < J := by linarith
  have hJsq_lt2 : J ^ 2 < 2 := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  have h2mJ : 0 < 2 - J ^ 2 := sub_pos.mpr hJsq_lt2; have hJm1 : 0 < J ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (J ^ 2 - 1) := Real.sqrt_pos.mpr hJm1
  have hden_pos : ∀ k : ℝ,
      0 < (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := fun k ↦ by
    have hp := phaseShiftDeriv_pos hJ0 hJsq_lt2 k; rw [phaseShiftDeriv_def] at hp
    exact (div_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos hJ0) h2mJ)).mp hp
  let c : ℝ := 2 * Real.sqrt (J ^ 2 - 1) / (2 - J ^ 2)
  let F : ℝ → ℝ := fun k ↦ (J ^ 2 / Real.sqrt (J ^ 2 - 1)) * Real.arctan (c * Real.sin k)
  have hderiv : ∀ k ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 * Real.cos k) * phaseShiftDeriv J k) k := fun k _ ↦ by
    refine (((Real.hasDerivAt_arctan' _).comp k
      ((Real.hasDerivAt_sin k).const_mul c)).const_mul
        (J ^ 2 / Real.sqrt (J ^ 2 - 1))).congr_deriv ?_
    have hden1 : 1 + (c * Real.sin k) ^ 2 ≠ 0 := by positivity
    have htrig := Real.cos_sq_add_sin_sq k; rw [phaseShiftDeriv_def]; dsimp only [c]
    field_simp [hsqrt_pos.ne', h2mJ.ne', hden1, (hden_pos k).ne']
    rw [Real.sq_sqrt hJm1.le]; linear_combination ((2 - J ^ 2) ^ 2 * Real.cos k) * htrig
  have hint : IntervalIntegrable (fun k ↦ (2 * Real.cos k) * phaseShiftDeriv J k)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable ((Real.continuous_cos.const_mul 2).mul
      (continuous_const.div (by fun_prop) (fun k ↦ (hden_pos k).ne'))) 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFpi : F (Real.pi / 2) =
      (J ^ 2 / Real.sqrt (J ^ 2 - 1)) * (2 * Real.arccos (1 / J)) := by
    dsimp only [F]; rw [Real.sin_pi_div_two, mul_one]; congr 1; let θ : ℝ := Real.arccos (1 / J)
    have hinv_gt : -1 < 1 / J := by linarith [div_pos zero_lt_one hJ0]
    have hinv_lt : 1 / J < 1 := (div_lt_one hJ0).mpr hJ1
    have hcosθ : Real.cos θ = 1 / J := Real.cos_arccos hinv_gt.le hinv_lt.le
    have hcos2 : Real.cos (2 * θ) = (2 - J ^ 2) / J ^ 2 := by
      rw [Real.cos_two_mul, hcosθ]; field_simp [hJ0.ne']
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sqrt (J ^ 2 - 1) / J ^ 2 := by
      rw [Real.sin_two_mul, Real.sin_arccos (1 / J), hcosθ,
        show 1 - (1 / J) ^ 2 = (J ^ 2 - 1) / J ^ 2 by field_simp [hJ0.ne'],
        Real.sqrt_div hJm1.le, Real.sqrt_sq hJ0.le]; ring
    have h2θ_lt : 2 * θ < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hcos_le := Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [Real.arccos_lt_pi_div_two.mpr (div_pos zero_lt_one hJ0)])
      rw [hcos2] at hcos_le; linarith [div_pos h2mJ (sq_pos_of_pos hJ0)]
    have htan : Real.tan (2 * θ) = c := by
      rw [Real.tan_eq_sin_div_cos, hsin2, hcos2]; dsimp only [c]; field_simp [hJ0.ne', h2mJ.ne']
    rw [← htan, Real.arctan_tan (by linarith [Real.arccos_pos.mpr hinv_lt]) h2θ_lt]
  rw [show F 0 = 0 by simp [F], sub_zero, hFpi]
  field_simp [Real.pi_ne_zero, hsqrt_pos.ne']

end

end Papers.arxiv_2501_16415
