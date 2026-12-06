module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Floquet Matrices and Momentum Operator

Appendix A and Appendix B of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for
limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean axioms:
- The $q \times q$ Floquet matrix $\mathfrak{J}_q(\theta)$ and momentum matrix $A_q(\theta)$,
  their self-adjointness, $1$-periodicity, measurability, operator-norm bounds, and
  Hilbert–Schmidt bounds.
- The bounded self-adjoint momentum operator $A = i[\mathfrak{J}, X]$ on $\ell^2(\mathbb{Z})$ and
  its exact commutator identity on $\mathfrak{D}(X)$.

## Main declarations

- `floquetMatrix`, `isHermitian_floquetMatrix`, `norm_floquetMatrix_le`,
  `norm_floquetMatrix_le_three_mul`: $q \times q$ Floquet matrix $\mathfrak{J}_q(\theta)$,
  Hermiticity, and $\ell^2$ operator norm bounds.
- `momentumMatrix`, `isHermitian_momentumMatrix`, `norm_momentumMatrix_le`,
  `frobeniusNormSq`, `frobeniusNormSq_momentumMatrix_le`: $q \times q$ momentum matrix
  $A_q(\theta)$ and bounds.
- `momentumOperator`, `isSelfAdjoint_momentumOperator`, `norm_momentumOperator_le`,
  `inPositionDomain_jacobiOperator`, `momentumOperator_eq_commutator_positionOp`: whole-line
  momentum operator $A = i[\mathfrak{J}, X]$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Appendix A: `floquetMatrix`, `isHermitian_floquetMatrix`.
- Appendix B:
  `momentumOperator`, `momentumMatrix`, `momentumOperator_eq_commutator_positionOp`.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Phase Factor and $q \times q$ Floquet & Momentum Matrices -/

/-- The Floquet quasi-momentum phase $e^{2\pi i \theta}$. -/
@[nolint defsWithUnderscore]
def floquetPhase (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I)

lemma floquetPhase_def (θ : ℝ) :
    floquetPhase θ = Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) := by rfl

/-- Conjugate/inverse of `floquetPhase θ` is `floquetPhase (-θ)`. -/
@[simp]
lemma star_floquetPhase (θ : ℝ) : star (floquetPhase θ) = floquetPhase (-θ) := by
  simp only [floquetPhase, RCLike.star_def, ← Complex.exp_conj, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
  congr 1; ring

/-- Modulus of `floquetPhase θ` is `1`. -/
@[simp]
lemma norm_floquetPhase (θ : ℝ) : ‖floquetPhase θ‖ = 1 := by
  have h : 2 * Real.pi * (θ : ℂ) * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [floquetPhase, h, Complex.norm_exp_ofReal_mul_I]

/-- Derivative of `floquetPhase` with respect to `θ : ℝ`. -/
lemma hasDerivAt_floquetPhase (θ : ℝ) :
    HasDerivAt floquetPhase (2 * Real.pi * Complex.I * floquetPhase θ) θ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (x : ℂ) * Complex.I)
      (2 * Real.pi * (1 : ℂ) * Complex.I) θ := by
    simpa using (((hasDerivAt_id θ).ofReal_comp.const_mul (2 * (Real.pi : ℂ))).mul_const Complex.I)
  exact ((Complex.hasDerivAt_exp (2 * Real.pi * (θ : ℂ) * Complex.I)).comp θ hlin).congr_deriv
    (by simp [floquetPhase]; ring)

/-- The $q \times q$ Hermitian Floquet matrix $\mathfrak{J}_q(\theta)$ with quasi-periodic
boundary condition $e^{2\pi i \theta}$ (valid for all $q \ge 1$). -/
@[nolint defsWithUnderscore]
def floquetMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
    (if (i.1 + 1) % q = j.1 then
      (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
    else 0) +
    (if (j.1 + 1) % q = i.1 then
      (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
    else 0)

/-- Entrywise evaluation of `floquetMatrix`. -/
@[simp]
lemma floquetMatrix_apply (q : ℕ) (a b : LInftyReal) (θ : ℝ) (i j : Fin q) :
    floquetMatrix q a b θ i j =
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
      (if (i.1 + 1) % q = j.1 then
        (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
      else 0) +
      (if (j.1 + 1) % q = i.1 then
        (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
      else 0) := by rfl

/-- The Floquet matrix $\mathfrak{J}_q(\theta)$ is Hermitian for every $\theta \in \mathbb{R}$. -/
theorem isHermitian_floquetMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    (floquetMatrix q a b θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, floquetMatrix_apply, RCLike.star_def, map_add]
  have h1 : (starRingEnd ℂ) (if j = i then (b (j.1 : ℤ) : ℂ) else 0) =
      if i = j then (b (i.1 : ℤ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have h2 : (starRingEnd ℂ) (if (j.1 + 1) % q = i.1 then
      (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase θ else 1) else 0) =
      if (j.1 + 1) % q = i.1 then
        (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0 := by
    split_ifs <;> simp [← RCLike.star_def]
  have h3 : (starRingEnd ℂ) (if (i.1 + 1) % q = j.1 then
      (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase (-θ) else 1) else 0) =
      if (i.1 + 1) % q = j.1 then
        (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0 := by
    split_ifs <;> simp [← RCLike.star_def]
  rw [h1, h2, h3]
  ring

/-- Linearity of `floquetMatrix` under subtraction of coefficients. -/
lemma floquetMatrix_sub (q : ℕ) (a₁ b₁ a₂ b₂ : LInftyReal) (θ : ℝ) :
    floquetMatrix q a₁ b₁ θ - floquetMatrix q a₂ b₂ θ =
      floquetMatrix q (a₁ - a₂) (b₁ - b₂) θ := by
  ext i j
  simp only [Matrix.sub_apply, floquetMatrix_apply, lp.coeFn_sub, Pi.sub_apply, Complex.ofReal_sub]
  split_ifs <;> ring

/-- The $q \times q$ Hermitian momentum matrix $A_q(\theta)$ in Eq. (118) (Appendix B, line 953). -/
@[nolint defsWithUnderscore]
def momentumMatrix (q : ℕ) (a : LInftyReal) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    (if (i.1 + 1) % q = j.1 then
      Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
    else 0) +
    (if (j.1 + 1) % q = i.1 then
      -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
    else 0)

/-- Entrywise evaluation of `momentumMatrix`. -/
@[simp]
lemma momentumMatrix_apply (q : ℕ) (a : LInftyReal) (θ : ℝ) (i j : Fin q) :
    momentumMatrix q a θ i j =
      (if (i.1 + 1) % q = j.1 then
        Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
      else 0) +
      (if (j.1 + 1) % q = i.1 then
        -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
      else 0) := by rfl

/-- The momentum matrix $A_q(\theta)$ is Hermitian for every $\theta \in \mathbb{R}$. -/
theorem isHermitian_momentumMatrix (q : ℕ) (a : LInftyReal) (θ : ℝ) :
    (momentumMatrix q a θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, momentumMatrix_apply, RCLike.star_def, map_add]
  have h1 : (starRingEnd ℂ) (if (j.1 + 1) % q = i.1 then
      Complex.I * (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase θ else 1) else 0) =
      if (j.1 + 1) % q = i.1 then
        -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
      else 0 := by
    split_ifs <;> simp [← RCLike.star_def]
  have h2 : (starRingEnd ℂ) (if (i.1 + 1) % q = j.1 then
      -(Complex.I * (a (i.1 : ℤ) : ℂ)) * (if i.1 + 1 = q then floquetPhase (-θ) else 1)
      else 0) =
      if (i.1 + 1) % q = j.1 then
        Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0 := by
    split_ifs <;> simp [← RCLike.star_def]
  rw [h1, h2, add_comm]

/-! ### Euclidean Operator Norm and Hilbert–Schmidt Bounds -/

private def cyclicShiftWeighted (q : ℕ) (w : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ if (i.1 + 1) % q = j.1 then w i else 0

private lemma norm_mulVec_cyclicShiftWeighted_le {q : ℕ} (w : Fin q → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i : Fin q, ‖w i‖ ≤ C) (x : EuclideanSpace ℂ (Fin q)) :
    ‖(cyclicShiftWeighted q w).toEuclideanLin x‖ ≤ C * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hC,
    ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hstep (i : Fin q) :
        ‖(cyclicShiftWeighted q w).toEuclideanLin x i‖ ^ 2 ≤
          C ^ 2 * ‖x ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩‖ ^ 2 := by
      have happ : (cyclicShiftWeighted q w).toEuclideanLin x i =
          w i * x ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩ := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec, dotProduct, cyclicShiftWeighted, Matrix.of_apply]
        rw [Finset.sum_eq_single ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩]
        · simp
        · intro j _ hj
          have hne : (i.1 + 1) % q ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [happ, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hw i))
        (sq_nonneg _)
    calc ∑ i : Fin q, ‖(cyclicShiftWeighted q w).toEuclideanLin x i‖ ^ 2
        ≤ ∑ i : Fin q, C ^ 2 * ‖x ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = ∑ i : Fin q, C ^ 2 * ‖x i‖ ^ 2 := by
          let e : Fin q ≃ Fin q :=
            { toFun := fun i ↦ ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩
              invFun := fun i ↦ ⟨(i.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
              left_inv := fun i ↦ by
                ext; simp only
                have hi : i.1 < q := i.2
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have hsum : i.1 + 1 + (q - 1) = i.1 + q := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
              right_inv := fun i ↦ by
                ext; simp only
                have hi : i.1 < q := i.2
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have hsum : i.1 + (q - 1) + 1 = i.1 + q := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
          exact Equiv.sum_comp e (fun j ↦ C ^ 2 * ‖x j‖ ^ 2)

private lemma norm_cyclicShiftWeighted_le {q : ℕ} (w : Fin q → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i : Fin q, ‖w i‖ ≤ C) : ‖cyclicShiftWeighted q w‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  simpa using norm_mulVec_cyclicShiftWeighted_le w hC hw x

/-- The $\ell^2$ operator norm of $\mathfrak{J}_q(\theta)$ is at most
$2\|a\|_\infty + \|b\|_\infty$. -/
theorem norm_floquetMatrix_le (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    ‖floquetMatrix q a b θ‖ ≤ 2 * ‖a‖ + ‖b‖ := by
  let w : Fin q → ℂ := fun i ↦ (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
  have hw : ∀ i : Fin q, ‖w i‖ ≤ ‖a‖ := fun i ↦ by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : |a (i.1 : ℤ)| ≤ ‖a‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a (i.1 : ℤ)
    have hph : ‖if i.1 + 1 = q then floquetPhase θ else 1‖ = 1 := by split_ifs <;> simp
    rw [hph, mul_one]; exact ha
  have hdecomp : floquetMatrix q a b θ =
      Matrix.diagonal (fun i : Fin q ↦ (b (i.1 : ℤ) : ℂ)) +
      cyclicShiftWeighted q w + (cyclicShiftWeighted q w)ᴴ := by
    ext i j
    simp only [Matrix.add_apply, floquetMatrix_apply, Matrix.diagonal_apply, cyclicShiftWeighted,
      Matrix.of_apply, Matrix.conjTranspose_apply, w]
    split_ifs <;> simp
  rw [hdecomp]
  have hdiag : ‖Matrix.diagonal (fun i : Fin q ↦ (b (i.1 : ℤ) : ℂ))‖ ≤ ‖b‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun i ↦ ?_
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero b (i.1 : ℤ)
  have hshift := norm_cyclicShiftWeighted_le w (norm_nonneg a) hw
  have hadj : ‖(cyclicShiftWeighted q w)ᴴ‖ ≤ ‖a‖ := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hshift
  calc ‖Matrix.diagonal (fun i : Fin q ↦ (b (i.1 : ℤ) : ℂ)) +
          cyclicShiftWeighted q w + (cyclicShiftWeighted q w)ᴴ‖
      ≤ ‖Matrix.diagonal (fun i : Fin q ↦ (b (i.1 : ℤ) : ℂ)) + cyclicShiftWeighted q w‖ +
        ‖(cyclicShiftWeighted q w)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖Matrix.diagonal (fun i : Fin q ↦ (b (i.1 : ℤ) : ℂ))‖ + ‖cyclicShiftWeighted q w‖ +
        ‖(cyclicShiftWeighted q w)ᴴ‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖b‖ + ‖a‖ + ‖a‖ := by linarith
    _ = 2 * ‖a‖ + ‖b‖ := by ring

/-- For $\mathfrak{J} \in \mathcal{J}_q(R)$, $\|\mathfrak{J}_q(\theta)\| \le 3R$. -/
theorem norm_floquetMatrix_le_three_mul {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) (θ : ℝ) :
    ‖floquetMatrix q a b θ‖ ≤ 3 * R := by
  have hR0 : 0 ≤ R := hR.1.le
  have ha : ‖a‖ ≤ R := lp.norm_le_of_forall_le hR0 fun n ↦ by
    obtain ⟨h1, h2, _⟩ := hR.2 n
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h1)]
    exact h2
  have hb : ‖b‖ ≤ R := lp.norm_le_of_forall_le hR0 fun n ↦ by
    rw [Real.norm_eq_abs]; exact (hR.2 n).2.2
  linarith [norm_floquetMatrix_le q a b θ]

/-- The $\ell^2$ operator norm of $A_q(\theta)$ is bounded by $2\|a\|_\infty$. -/
theorem norm_momentumMatrix_le (q : ℕ) (a : LInftyReal) (θ : ℝ) :
    ‖momentumMatrix q a θ‖ ≤ 2 * ‖a‖ := by
  let w : Fin q → ℂ := fun i ↦
    Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
  have hw : ∀ i : Fin q, ‖w i‖ ≤ ‖a‖ := fun i ↦ by
    simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : |a (i.1 : ℤ)| ≤ ‖a‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a (i.1 : ℤ)
    have hph : ‖if i.1 + 1 = q then floquetPhase θ else 1‖ = 1 := by split_ifs <;> simp
    rw [hph, mul_one]; exact ha
  have hdecomp : momentumMatrix q a θ = cyclicShiftWeighted q w + (cyclicShiftWeighted q w)ᴴ := by
    ext i j
    simp only [Matrix.add_apply, momentumMatrix_apply, cyclicShiftWeighted, Matrix.of_apply,
      Matrix.conjTranspose_apply, w]
    split_ifs <;> simp
  rw [hdecomp]
  have hshift := norm_cyclicShiftWeighted_le w (norm_nonneg a) hw
  have hadj : ‖(cyclicShiftWeighted q w)ᴴ‖ ≤ ‖a‖ := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hshift
  linarith [norm_add_le (cyclicShiftWeighted q w) (cyclicShiftWeighted q w)ᴴ]

/-- Frobenius / Hilbert–Schmidt norm squared of any $q \times q$ complex matrix. -/
@[nolint defsWithUnderscore]
def frobeniusNormSq {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  ∑ i : Fin q, ∑ j : Fin q, ‖M i j‖ ^ 2

lemma frobeniusNormSq_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    frobeniusNormSq M = ∑ i : Fin q, ∑ j : Fin q, ‖M i j‖ ^ 2 := by rfl

/-- Hilbert–Schmidt norm squared of $A_q(\theta)$ is bounded by $8 q \|a\|_\infty^2$. -/
theorem frobeniusNormSq_momentumMatrix_le (q : ℕ) (a : LInftyReal) (θ : ℝ) :
    frobeniusNormSq (momentumMatrix q a θ) ≤ 8 * (q : ℝ) * ‖a‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [frobeniusNormSq]
  · simp only [frobeniusNormSq]
    have hrow (i : Fin q) : ∑ j : Fin q, ‖momentumMatrix q a θ i j‖ ^ 2 ≤ 8 * ‖a‖ ^ 2 := by
      let j₁ : Fin q := ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩
      let j₂ : Fin q := ⟨(i.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
      have hout : ∀ j ∈ (Finset.univ : Finset (Fin q)), j ∉ ({j₁, j₂} : Finset (Fin q)) →
          ‖momentumMatrix q a θ i j‖ ^ 2 = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne1 : (i.1 + 1) % q ≠ j.1 := fun h ↦ hj.1 (Fin.ext h.symm)
        have hne2 : (j.1 + 1) % q ≠ i.1 := by
          intro h
          apply hj.2
          ext
          have hj_lt : j.1 < q := j.2
          calc j.1 = (j.1 + q) % q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
            _ = (j.1 + 1 + (q - 1)) % q := by congr 1; omega
            _ = ((j.1 + 1) % q + (q - 1)) % q := by rw [Nat.mod_add_mod]
            _ = (i.1 + (q - 1)) % q := by rw [h]
        simp [momentumMatrix_apply, hne1, hne2]
      have hentry (j : Fin q) : ‖momentumMatrix q a θ i j‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by
        have h1 : ‖(if (i.1 + 1) % q = j.1 then
            Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1)
          else 0)‖ ≤ ‖a‖ := by
          split_ifs with h1' h2'
          · simp only [norm_mul, Complex.norm_I, one_mul, norm_floquetPhase, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a (i.1 : ℤ)
          · simp only [norm_mul, Complex.norm_I, one_mul, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a (i.1 : ℤ)
          · simp [norm_nonneg]
        have h2 : ‖(if (j.1 + 1) % q = i.1 then
            -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
          else 0)‖ ≤ ‖a‖ := by
          split_ifs with h1' h2'
          · simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_floquetPhase, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a (j.1 : ℤ)
          · simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a (j.1 : ℤ)
          · simp [norm_nonneg]
        have htot : ‖momentumMatrix q a θ i j‖ ≤ 2 * ‖a‖ := by
          rw [momentumMatrix_apply]
          linarith [norm_add_le
            (if (i.1 + 1) % q = j.1 then
              Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0)
            (if (j.1 + 1) % q = i.1 then
              -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
            else 0)]
        nlinarith [norm_nonneg (momentumMatrix q a θ i j), norm_nonneg a]
      rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin q))) hout]
      by_cases heq : j₁ = j₂
      · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
        linarith [hentry j₂, sq_nonneg ‖a‖]
      · rw [Finset.sum_pair heq]
        linarith [hentry j₁, hentry j₂]
    calc ∑ i : Fin q, ∑ j : Fin q, ‖momentumMatrix q a θ i j‖ ^ 2
        ≤ ∑ _ : Fin q, 8 * ‖a‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (q : ℝ) * (8 * ‖a‖ ^ 2) := by simp
      _ = 8 * (q : ℝ) * ‖a‖ ^ 2 := by ring

/-! ### Bounded Self-Adjoint Momentum Operator $A = i[\mathfrak{J}, X]$ on $\ell^2(\mathbb{Z})$ -/

/-- Pointwise multiplication by an $\ell^\infty(\mathbb{Z}; \mathbb{R})$ sequence preserves
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
lemma memℓp_mul_of_lInfty (c : LInftyReal) (ψ : L2Z) :
    Memℓp (fun n : ℤ ↦ (c n : ℂ) * ψ n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hψ2 : Summable (fun n : ℤ ↦ ‖ψ n‖ ^ (2 : ℝ)) :=
    ψ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hψ2.mul_left (‖c‖ ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow]
  have hc : |c n| ≤ ‖c‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero c n
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg c)] using hc)) (sq_nonneg _)

/-- Bounded diagonal multiplication operator on $\ell^2(\mathbb{Z}; \mathbb{C})$ by a real
$\ell^\infty(\mathbb{Z})$ sequence. -/
@[nolint defsWithUnderscore]
def diagMulL2 (c : LInftyReal) : L2Z →L[ℂ] L2Z :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ (c n : ℂ) * ψ n, memℓp_mul_of_lInfty c ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext n
        change (c n : ℂ) * (ψ₁ n + ψ₂ n) = (c n : ℂ) * ψ₁ n + (c n : ℂ) * ψ₂ n
        ring
      map_smul' := fun r ψ ↦ by
        ext n
        change (c n : ℂ) * (r * ψ n) = r * ((c n : ℂ) * ψ n)
        ring }
    ‖c‖
    fun ψ ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hψ2 : Summable (fun n : ℤ ↦ ‖ψ n‖ ^ (2 : ℝ)) :=
        ψ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hmul2 : Summable (fun n : ℤ ↦ ‖(c n : ℂ) * ψ n‖ ^ (2 : ℝ)) :=
        (memℓp_mul_of_lInfty c ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hsum_le : (∑' n : ℤ, ‖(c n : ℂ) * ψ n‖ ^ (2 : ℝ)) ≤
          ‖c‖ ^ 2 * ∑' n : ℤ, ‖ψ n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hmul2 (hψ2.mul_left _)
        simp only [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hc : |c n| ≤ ‖c‖ := by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero c n
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg c)] using hc)) (sq_nonneg _)
      calc (∑' n : ℤ, ‖(c n : ℂ) * ψ n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (‖c‖ ^ 2 * ∑' n : ℤ, ‖ψ n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hsum_le (by norm_num)
        _ = (‖c‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
              (∑' n : ℤ, ‖ψ n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [Real.mul_rpow (sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity), Real.rpow_two]
        _ = ‖c‖ * (∑' n : ℤ, ‖ψ n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [← Real.rpow_mul (norm_nonneg c), (by norm_num : (2 : ℝ) * (1 / 2) = 1),
              Real.rpow_one]

/-- Coordinate evaluation of `diagMulL2 c ψ` at site `n`. -/
@[simp]
lemma diagMulL2_apply (c : LInftyReal) (ψ : L2Z) (n : ℤ) :
    diagMulL2 c ψ n = (c n : ℂ) * ψ n := by rfl

private lemma norm_diagMulL2_le (c : LInftyReal) : ‖diagMulL2 c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

private lemma adjoint_diagMulL2 (c : LInftyReal) :
    ContinuousLinearMap.adjoint (diagMulL2 c) = diagMulL2 c := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  simp only [lp.inner_eq_tsum, diagMulL2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  refine tsum_congr fun n ↦ ?_
  ring

/-- The bounded momentum operator $A = i[\mathfrak{J}_{a,b}, X]$ acting on
$\ell^2(\mathbb{Z}; \mathbb{C})$ by $(A\psi)_n = i a_n \psi_{n+1} - i a_{n-1} \psi_{n-1}$. -/
@[nolint defsWithUnderscore]
def momentumOperator (a : LInftyReal) : L2Z →L[ℂ] L2Z :=
  Complex.I •
    (diagMulL2 a ∘L JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap -
      JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap ∘L diagMulL2 a)

/-- Coordinate evaluation of `momentumOperator a ψ` at site `n`. -/
@[simp, grind =]
lemma momentumOperator_apply (a : LInftyReal) (ψ : L2Z) (n : ℤ) :
    momentumOperator a ψ n =
      Complex.I * ((a n : ℂ) * ψ (n + 1) - (a (n - 1) : ℂ) * ψ (n - 1)) := by
  simp only [momentumOperator, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, diagMulL2_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    JacobiOperator.bilateralShift_apply, JacobiOperator.bilateralShift_symm_apply]

/-- `momentumOperator a` is self-adjoint on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isSelfAdjoint_momentumOperator (a : LInftyReal) :
    IsSelfAdjoint (momentumOperator a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  simp only [momentumOperator, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_I]
  let S : L2Z →L[ℂ] L2Z := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Sinv : L2Z →L[ℂ] L2Z :=
    JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  change -Complex.I * (⟪diagMulL2 a (S ϕ), ψ⟫_ℂ - ⟪Sinv (diagMulL2 a ϕ), ψ⟫_ℂ) =
    Complex.I * (⟪ϕ, diagMulL2 a (S ψ)⟫_ℂ - ⟪ϕ, Sinv (diagMulL2 a ψ)⟫_ℂ)
  have h1 : ⟪diagMulL2 a (S ϕ), ψ⟫_ℂ = ⟪ϕ, Sinv (diagMulL2 a ψ)⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_diagMulL2,
      ← ContinuousLinearMap.adjoint_inner_right, JacobiOperator.adjoint_bilateralShift]
  have h2 : ⟪Sinv (diagMulL2 a ϕ), ψ⟫_ℂ = ⟪ϕ, diagMulL2 a (S ψ)⟫_ℂ := by
    have hadj : ContinuousLinearMap.adjoint Sinv = S := by
      dsimp only [S, Sinv]
      rw [← JacobiOperator.adjoint_bilateralShift, ContinuousLinearMap.adjoint_adjoint]
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_diagMulL2]
  rw [h1, h2]
  ring

/-- Operator-norm bound `‖momentumOperator a‖ ≤ 2 * ‖a‖`. -/
theorem norm_momentumOperator_le (a : LInftyReal) :
    ‖momentumOperator a‖ ≤ 2 * ‖a‖ := by
  simp only [momentumOperator, norm_smul, Complex.norm_I, one_mul]
  have h1 : ‖diagMulL2 a ∘L
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap‖ ≤ ‖a‖ := by
    calc _ ≤ ‖diagMulL2 a‖ *
            ‖JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖a‖ * 1 := by
          gcongr
          · exact norm_diagMulL2_le a
          · exact LinearIsometry.norm_toContinuousLinearMap_le _
      _ = ‖a‖ := mul_one _
  have h2 : ‖JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap ∘L
      diagMulL2 a‖ ≤ ‖a‖ := by
    calc _ ≤ ‖JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap‖ *
            ‖diagMulL2 a‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖a‖ := by
          gcongr
          · exact LinearIsometry.norm_toContinuousLinearMap_le _
          · exact norm_diagMulL2_le a
      _ = ‖a‖ := one_mul _
  linarith [norm_sub_le
    (diagMulL2 a ∘L JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap)
    (JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap ∘L diagMulL2 a)]

/-- Difference of momentum operators is linear in the hopping sequence. -/
lemma momentumOperator_sub (a₁ a₂ : LInftyReal) :
    momentumOperator a₁ - momentumOperator a₂ = momentumOperator (a₁ - a₂) := by
  ext ψ n
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, momentumOperator_apply, Complex.ofReal_sub]
  ring

/-- A bounded Jacobi operator preserves the position domain $\mathfrak{D}(X)$. -/
theorem inPositionDomain_jacobiOperator (a b : LInftyReal) {ϕ : L2Z} (hϕ : inPositionDomain ϕ) :
    inPositionDomain (JacobiOperator.jacobiOperator a b ϕ) := by
  let S := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let S' := JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  let da := diagMulL2 a
  let db := diagMulL2 b
  let Xϕ : L2Z := positionOp ϕ hϕ
  let ψ : L2Z := da (S Xϕ) - da (S ϕ) + db Xϕ + S' (da Xϕ) + S' (da ϕ)
  have heq : (fun n : ℤ ↦ (n : ℂ) * JacobiOperator.jacobiOperator a b ϕ n) = (ψ : ℤ → ℂ) := by
    ext n
    simp only [ψ, Xϕ, S, S', da, db, JacobiOperator.jacobiOperator_apply, lp.coeFn_add,
      lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, diagMulL2_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      JacobiOperator.bilateralShift_apply, JacobiOperator.bilateralShift_symm_apply,
      positionOp_apply, Int.cast_add, Int.cast_one, Int.cast_sub]
    ring
  rw [inPositionDomain_iff, heq]
  exact ψ.2

/-- Exact commutator identity $A_a \phi = i (\mathfrak{J}_{a,b} X \phi - X \mathfrak{J}_{a,b} \phi)$
on $\mathfrak{D}(X)$. -/
theorem momentumOperator_eq_commutator_positionOp (a b : LInftyReal) {ϕ : L2Z}
    (hϕ : inPositionDomain ϕ) :
    momentumOperator a ϕ =
      Complex.I • (JacobiOperator.jacobiOperator a b (positionOp ϕ hϕ) -
        positionOp (JacobiOperator.jacobiOperator a b ϕ)
          (inPositionDomain_jacobiOperator a b hϕ)) := by
  ext n
  simp only [momentumOperator_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, JacobiOperator.jacobiOperator_apply, positionOp_apply, Int.cast_add,
    Int.cast_one, Int.cast_sub]
  ring


/-! ### Measurability and $1$-Periodicity of Floquet & Momentum Matrix Families -/

/-- Measurability of `floquetPhase`. -/
lemma measurable_floquetPhase : Measurable floquetPhase := by
  have heq : floquetPhase = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) :=
    funext floquetPhase_def
  rw [heq]
  exact Complex.continuous_exp.measurable.comp
    ((measurable_const.mul Complex.measurable_ofReal).mul measurable_const)

/-- $1$-periodicity of `floquetPhase`. -/
lemma periodic_floquetPhase : Function.Periodic floquetPhase 1 := by
  intro θ
  simp only [floquetPhase_def, Complex.ofReal_add, Complex.ofReal_one]
  have h : 2 * ↑π * (↑θ + 1) * Complex.I =
      2 * ↑π * ↑θ * Complex.I + 2 * ↑π * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Entrywise measurability of `floquetMatrix q a b`. -/
lemma measurable_floquetMatrix (q : ℕ) (a b : LInftyReal) (i j : Fin q) :
    Measurable fun θ ↦ floquetMatrix q a b θ i j := by
  simp only [floquetMatrix_apply]
  have h1 : Measurable fun θ : ℝ ↦
      (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) := by
    by_cases h : i.1 + 1 = q
    · simp only [h, ↓reduceIte]; exact measurable_const.mul measurable_floquetPhase
    · simp only [h, ↓reduceIte]; exact measurable_const
  have h2 : Measurable fun θ : ℝ ↦
      (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) := by
    by_cases h : j.1 + 1 = q
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul (measurable_floquetPhase.comp measurable_neg)
    · simp only [h, ↓reduceIte]; exact measurable_const
  refine (measurable_const.add ?_).add ?_
  · by_cases h' : (i.1 + 1) % q = j.1
    · simp only [h', ↓reduceIte]; exact h1
    · simp only [h', ↓reduceIte]; exact measurable_const
  · by_cases h' : (j.1 + 1) % q = i.1
    · simp only [h', ↓reduceIte]; exact h2
    · simp only [h', ↓reduceIte]; exact measurable_const

/-- $1$-periodicity of `floquetMatrix q a b`. -/
lemma periodic_floquetMatrix (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    floquetMatrix q a b (θ + 1) = floquetMatrix q a b θ := by
  ext i j
  simp only [floquetMatrix_apply, periodic_floquetPhase θ]
  have hneg : floquetPhase (-(θ + 1)) = floquetPhase (-θ) := by
    have h1 : -(θ + 1) + 1 = -θ := by ring
    rw [← h1, periodic_floquetPhase (-(θ + 1))]
  rw [hneg]

/-- Entrywise measurability of `momentumMatrix q a`. -/
lemma measurable_momentumMatrix (q : ℕ) (a : LInftyReal) (i j : Fin q) :
    Measurable fun θ ↦ momentumMatrix q a θ i j := by
  simp only [momentumMatrix_apply]
  have h1 : Measurable fun θ : ℝ ↦
      Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) := by
    by_cases h : i.1 + 1 = q
    · simp only [h, ↓reduceIte]; exact measurable_const.mul measurable_floquetPhase
    · simp only [h, ↓reduceIte]; exact measurable_const
  have h2 : Measurable fun θ : ℝ ↦
      -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) := by
    by_cases h : j.1 + 1 = q
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul (measurable_floquetPhase.comp measurable_neg)
    · simp only [h, ↓reduceIte]; exact measurable_const
  refine Measurable.add ?_ ?_
  · by_cases h' : (i.1 + 1) % q = j.1
    · simp only [h', ↓reduceIte]; exact h1
    · simp only [h', ↓reduceIte]; exact measurable_const
  · by_cases h' : (j.1 + 1) % q = i.1
    · simp only [h', ↓reduceIte]; exact h2
    · simp only [h', ↓reduceIte]; exact measurable_const

/-- $1$-periodicity of `momentumMatrix q a`. -/
lemma periodic_momentumMatrix (q : ℕ) (a : LInftyReal) (θ : ℝ) :
    momentumMatrix q a (θ + 1) = momentumMatrix q a θ := by
  ext i j
  simp only [momentumMatrix_apply, periodic_floquetPhase θ]
  have hneg : floquetPhase (-(θ + 1)) = floquetPhase (-θ) := by
    have h1 : -(θ + 1) + 1 = -θ := by ring
    rw [← h1, periodic_floquetPhase (-(θ + 1))]
  rw [hneg]

end Papers.arxiv_2509_16787
