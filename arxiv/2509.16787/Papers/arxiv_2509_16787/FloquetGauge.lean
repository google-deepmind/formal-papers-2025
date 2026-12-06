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

public import Papers.arxiv_2509_16787.Floquet

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Floquet Gauge Unitary and Group-Velocity Derivative Identity

Unitary gauge transformation $U_q(\theta) = \mathrm{diag}(e^{2\pi i j \theta / q})$ and the
Hellmann–Feynman / gauge-commutator identity relating $\partial_\theta \mathfrak{J}_q(\theta)$ to
$\frac{2\pi}{q} A_q(\theta)$ modulo a diagonal commutator with $\mathfrak{J}_q(\theta)$, proved
under standard Lean axioms.

## Main declarations

- `gaugeUnitaryMatrix`, `conjTranspose_gaugeUnitary_mul_floquetMatrix_mul_gaugeUnitary`:
  diagonal unitary gauge distributing the Floquet boundary twist uniformly across all $q$ bonds.
- `floquetMatrixDeriv`, `hasDerivAt_floquetMatrix_apply`,
  `floquetMatrixDeriv_eq_momentumMatrix_add_commutator`: entrywise derivative of
  $\mathfrak{J}_q(\theta)$ and its commutator decomposition.
- `inner_floquetMatrixDeriv_eq_momentumMatrix`:
  $\langle v, \dot{\mathfrak{J}}_q(\theta) v \rangle =
  \frac{2\pi}{q} \langle v, A_q(\theta) v \rangle$ for eigenvectors $v$ of $\mathfrak{J}_q(\theta)$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 4 (Eq. (51), lines 617–624) and Appendix B.

## Formalization notes

See `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for the $2\pi$ parameterization
factor in the Floquet group-velocity identity
(`P_k(θ) A_q(θ) P_k(θ) = (q / 2π) \dot{\lambda}_{q,k}(θ) P_k(θ)` when $\theta \in [0, 1)$ is
parameterized via $e^{2\pi i \theta}$).
-/

public section

noncomputable section

open Complex
open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2509_16787

/-! ### Unitary Gauge Derivative Identity for $\mathfrak{J}_q(\theta)$ -/

private lemma conjTranspose_diagonal_mul_mul_diagonal {q : ℕ} (d : Fin q → ℂ)
    (M : Matrix (Fin q) (Fin q) ℂ) (i j : Fin q) :
    ((Matrix.diagonal d)ᴴ * M * Matrix.diagonal d) i j = star (d i) * M i j * d j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Pi.star_apply]

/-- Diagonal unitary gauge matrix $U_q(\theta) = \mathrm{diag}(e^{2\pi i j \theta / q})$
distributing the Floquet boundary twist uniformly across all $q$ bonds. -/
@[nolint defsWithUnderscore]
def gaugeUnitaryMatrix (q : ℕ) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun j : Fin q ↦
    Complex.exp (2 * Real.pi * (j.1 : ℂ) * (θ : ℂ) / (q : ℂ) * Complex.I)

lemma gaugeUnitaryMatrix_def (q : ℕ) (θ : ℝ) :
    gaugeUnitaryMatrix q θ =
      Matrix.diagonal fun j : Fin q ↦
        Complex.exp (2 * Real.pi * (j.1 : ℂ) * (θ : ℂ) / (q : ℂ) * Complex.I) := by rfl

/-- The gauge-transformed matrix $U_q(\theta)^* \mathfrak{J}_q(\theta) U_q(\theta)$ has
uniform bond phases $e^{\pm 2\pi i \theta / q}$ on every edge (for $q \ge 1$). -/
theorem conjTranspose_gaugeUnitary_mul_floquetMatrix_mul_gaugeUnitary
    {q : ℕ} (hq : 0 < q) (a b : LInftyReal) (θ : ℝ) :
    (gaugeUnitaryMatrix q θ)ᴴ * floquetMatrix q a b θ * gaugeUnitaryMatrix q θ =
      Matrix.of fun i j ↦
        (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
        (if (i.1 + 1) % q = j.1 then
          (a (i.1 : ℤ) : ℂ) *
            Complex.exp (2 * Real.pi * (θ : ℂ) / (q : ℂ) * Complex.I)
        else 0) +
        (if (j.1 + 1) % q = i.1 then
          (a (j.1 : ℤ) : ℂ) *
            Complex.exp (-(2 * Real.pi * (θ : ℂ) / (q : ℂ) * Complex.I))
        else 0) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  ext i j
  rw [gaugeUnitaryMatrix_def, conjTranspose_diagonal_mul_mul_diagonal, floquetMatrix_apply,
    Matrix.of_apply]
  have hstar (k : Fin q) :
      star (Complex.exp (2 * Real.pi * (k.1 : ℂ) * (θ : ℂ) / (q : ℂ) * Complex.I)) =
        Complex.exp (-(2 * Real.pi * (k.1 : ℂ) * (θ : ℂ) / (q : ℂ) * Complex.I)) := by
    simp only [RCLike.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_I]
    congr 1; ring
  rw [hstar i]
  have h1 : Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) *
      Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) =
      if i = j then (b (i.1 : ℤ) : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      calc Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) * (b (i.1 : ℤ) : ℂ) *
              Complex.exp (2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)
          = (b (i.1 : ℤ) : ℂ) * (Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
              Complex.exp (2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) := by ring
        _ = (b (i.1 : ℤ) : ℂ) * Complex.exp 0 := by
              rw [← Complex.exp_add, neg_add_cancel]
        _ = (b (i.1 : ℤ) : ℂ) := by rw [Complex.exp_zero, mul_one]
    · simp [hij]
  have h2 : Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
      (if (i.1 + 1) % q = j.1 then
        (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) *
      Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) =
      if (i.1 + 1) % q = j.1 then
        (a (i.1 : ℤ) : ℂ) * Complex.exp (2 * ↑π * ↑θ / ↑q * Complex.I) else 0 := by
    by_cases hmod : (i.1 + 1) % q = j.1
    · simp only [hmod, ↓reduceIte]
      by_cases hwrap : i.1 + 1 = q
      · have hj0 : j.1 = 0 := by rw [← hmod, hwrap, Nat.mod_self]
        have hi_cast : (i.1 : ℂ) + 1 = (q : ℂ) := by exact_mod_cast hwrap
        simp only [hwrap, ↓reduceIte, hj0, Nat.cast_zero, mul_zero, zero_mul, zero_div,
          Complex.exp_zero, mul_one, floquetPhase_def]
        calc Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
                ((a (i.1 : ℤ) : ℂ) * Complex.exp (2 * ↑π * ↑θ * Complex.I))
            = (a (i.1 : ℤ) : ℂ) * (Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
                Complex.exp (2 * ↑π * ↑θ * Complex.I)) := by ring
          _ = (a (i.1 : ℤ) : ℂ) *
                Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I) +
                  2 * ↑π * ↑θ * Complex.I) := by rw [← Complex.exp_add]
          _ = (a (i.1 : ℤ) : ℂ) * Complex.exp (2 * ↑π * ↑θ / ↑q * Complex.I) := by
                congr 2
                apply mul_right_cancel₀ hq0
                calc (-(2 * (↑π : ℂ) * ↑i.1 * ↑θ / ↑q * Complex.I) +
                        2 * ↑π * ↑θ * Complex.I) * ↑q
                    = -(2 * ↑π * ↑i.1 * ↑θ * Complex.I) + 2 * ↑π * ↑θ * Complex.I * ↑q := by
                        field_simp [hq0]
                  _ = -(2 * ↑π * ↑i.1 * ↑θ * Complex.I) +
                        2 * ↑π * ↑θ * Complex.I * (↑i.1 + 1) := by rw [hi_cast]
                  _ = 2 * ↑π * ↑θ * Complex.I := by ring
                  _ = (2 * ↑π * ↑θ / ↑q * Complex.I) * ↑q := by field_simp [hq0]
      · have hj_eq : j.1 = i.1 + 1 := by
          rw [← hmod]; exact Nat.mod_eq_of_lt (lt_of_le_of_ne i.2 hwrap)
        simp only [hwrap, ↓reduceIte, mul_one, hj_eq, Nat.cast_add, Nat.cast_one]
        calc Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) * (a (i.1 : ℤ) : ℂ) *
                Complex.exp (2 * ↑π * (↑i.1 + 1) * ↑θ / ↑q * Complex.I)
            = (a (i.1 : ℤ) : ℂ) * (Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
                Complex.exp (2 * ↑π * (↑i.1 + 1) * ↑θ / ↑q * Complex.I)) := by ring
          _ = (a (i.1 : ℤ) : ℂ) *
                Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I) +
                  2 * ↑π * (↑i.1 + 1) * ↑θ / ↑q * Complex.I) := by rw [← Complex.exp_add]
          _ = (a (i.1 : ℤ) : ℂ) * Complex.exp (2 * ↑π * ↑θ / ↑q * Complex.I) := by
                congr 2; ring
    · simp [hmod]
  have h3 : Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
      (if (j.1 + 1) % q = i.1 then
        (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0) *
      Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) =
      if (j.1 + 1) % q = i.1 then
        (a (j.1 : ℤ) : ℂ) * Complex.exp (-(2 * ↑π * ↑θ / ↑q * Complex.I)) else 0 := by
    by_cases hmod : (j.1 + 1) % q = i.1
    · simp only [hmod, ↓reduceIte]
      by_cases hwrap : j.1 + 1 = q
      · have hi0 : i.1 = 0 := by rw [← hmod, hwrap, Nat.mod_self]
        have hj_cast : (j.1 : ℂ) + 1 = (q : ℂ) := by exact_mod_cast hwrap
        simp only [hwrap, ↓reduceIte, hi0, Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero,
          Complex.exp_zero, one_mul, floquetPhase_def, ofReal_neg]
        calc (a (j.1 : ℤ) : ℂ) * Complex.exp (2 * ↑π * -↑θ * Complex.I) *
                Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I)
            = (a (j.1 : ℤ) : ℂ) * (Complex.exp (2 * ↑π * -↑θ * Complex.I) *
                Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I)) := by ring
          _ = (a (j.1 : ℤ) : ℂ) *
                Complex.exp (2 * ↑π * -↑θ * Complex.I +
                  2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) := by rw [← Complex.exp_add]
          _ = (a (j.1 : ℤ) : ℂ) * Complex.exp (-(2 * ↑π * ↑θ / ↑q * Complex.I)) := by
                congr 2
                apply mul_right_cancel₀ hq0
                calc (2 * (↑π : ℂ) * -↑θ * Complex.I +
                        2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) * ↑q
                    = -(2 * ↑π * ↑θ * Complex.I * ↑q) + 2 * ↑π * ↑j.1 * ↑θ * Complex.I := by
                        field_simp [hq0]
                  _ = -(2 * ↑π * ↑θ * Complex.I * (↑j.1 + 1)) +
                        2 * ↑π * ↑j.1 * ↑θ * Complex.I := by rw [hj_cast]
                  _ = -(2 * ↑π * ↑θ * Complex.I) := by ring
                  _ = -(2 * ↑π * ↑θ / ↑q * Complex.I) * ↑q := by field_simp [hq0]
      · have hi_eq : i.1 = j.1 + 1 := by
          rw [← hmod]; exact Nat.mod_eq_of_lt (lt_of_le_of_ne j.2 hwrap)
        simp only [hwrap, ↓reduceIte, mul_one, hi_eq, Nat.cast_add, Nat.cast_one]
        calc Complex.exp (-(2 * ↑π * (↑j.1 + 1) * ↑θ / ↑q * Complex.I)) * (a (j.1 : ℤ) : ℂ) *
                Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I)
            = (a (j.1 : ℤ) : ℂ) * (Complex.exp (-(2 * ↑π * (↑j.1 + 1) * ↑θ / ↑q * Complex.I)) *
                Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I)) := by ring
          _ = (a (j.1 : ℤ) : ℂ) *
                Complex.exp (-(2 * ↑π * (↑j.1 + 1) * ↑θ / ↑q * Complex.I) +
                  2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) := by rw [← Complex.exp_add]
          _ = (a (j.1 : ℤ) : ℂ) * Complex.exp (-(2 * ↑π * ↑θ / ↑q * Complex.I)) := by
                congr 2; ring
    · simp [hmod]
  calc Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
          ((if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
            (if (i.1 + 1) % q = j.1 then
              (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) +
            (if (j.1 + 1) % q = i.1 then
              (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0)) *
          Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I)
      = Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
            (if i = j then (b (i.1 : ℤ) : ℂ) else 0) *
            Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) +
          Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
            (if (i.1 + 1) % q = j.1 then
              (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) *
            Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) +
          Complex.exp (-(2 * ↑π * ↑i.1 * ↑θ / ↑q * Complex.I)) *
            (if (j.1 + 1) % q = i.1 then
              (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0) *
            Complex.exp (2 * ↑π * ↑j.1 * ↑θ / ↑q * Complex.I) := by ring
    _ = _ := by rw [h1, h2, h3]

/-- Entrywise derivative of $\mathfrak{J}_q(\theta)$ with respect to $\theta \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def floquetMatrixDeriv (q : ℕ) (a : LInftyReal) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    (if (i.1 + 1) % q = j.1 ∧ i.1 + 1 = q then
      2 * Real.pi * Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ
    else 0) +
    (if (j.1 + 1) % q = i.1 ∧ j.1 + 1 = q then
      -(2 * Real.pi * Complex.I) * (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ)
    else 0)

@[simp]
lemma floquetMatrixDeriv_apply (q : ℕ) (a : LInftyReal) (θ : ℝ) (i j : Fin q) :
    floquetMatrixDeriv q a θ i j =
      (if (i.1 + 1) % q = j.1 ∧ i.1 + 1 = q then
        2 * Real.pi * Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ
      else 0) +
      (if (j.1 + 1) % q = i.1 ∧ j.1 + 1 = q then
        -(2 * Real.pi * Complex.I) * (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ)
      else 0) := by rfl

/-- Entrywise `HasDerivAt` for `floquetMatrix q a b`. -/
lemma hasDerivAt_floquetMatrix_apply (q : ℕ) (a b : LInftyReal) (θ : ℝ) (i j : Fin q) :
    HasDerivAt (fun x : ℝ ↦ floquetMatrix q a b x i j) (floquetMatrixDeriv q a θ i j) θ := by
  simp only [floquetMatrix_apply, floquetMatrixDeriv_apply]
  refine (HasDerivAt.const_add (if i = j then (b (i.1 : ℤ) : ℂ) else 0) ?_).add ?_
  · by_cases h1 : (i.1 + 1) % q = j.1
    · by_cases h2 : i.1 + 1 = q
      · simp only [h1, ↓reduceIte, true_and]
        simp only [h2, ↓reduceIte]
        convert (hasDerivAt_floquetPhase θ).const_mul (a (i.1 : ℤ) : ℂ) using 1
        ring
      · simp [h1, h2, hasDerivAt_const]
    · simp [h1, hasDerivAt_const]
  · by_cases h1 : (j.1 + 1) % q = i.1
    · by_cases h2 : j.1 + 1 = q
      · simp only [h1, ↓reduceIte, true_and]
        simp only [h2, ↓reduceIte]
        have hneg : HasDerivAt (fun x : ℝ ↦ floquetPhase (-x))
            (-(2 * Real.pi * Complex.I * floquetPhase (-θ))) θ := by
          have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (-(x : ℂ)) * Complex.I)
              (-(2 * Real.pi * (1 : ℂ) * Complex.I)) θ := by
            simpa using (((hasDerivAt_id θ).ofReal_comp.neg.const_mul
              (2 * (Real.pi : ℂ))).mul_const Complex.I)
          convert hlin.cexp using 1
          · ext x
            simp only [floquetPhase_def, Complex.ofReal_neg]
          · simp only [floquetPhase_def, Complex.ofReal_neg]; ring
        convert hneg.const_mul (a (j.1 : ℤ) : ℂ) using 1
        ring
      · simp [h1, h2, hasDerivAt_const]
    · simp [h1, hasDerivAt_const]

/-- Gauge-commutator identity: $\dot{\mathfrak{J}}_q(\theta) = \frac{2\pi}{q} A_q(\theta) +
i [D_q, \mathfrak{J}_q(\theta)]$ where $D_q = \mathrm{diag}(0, \frac{2\pi}{q}, \dots,
\frac{2\pi(q-1)}{q})$. -/
theorem floquetMatrixDeriv_eq_momentumMatrix_add_commutator {q : ℕ} (hq : 0 < q)
    (a b : LInftyReal) (θ : ℝ) :
    floquetMatrixDeriv q a θ =
      ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) • momentumMatrix q a θ +
        Complex.I •
          (Matrix.diagonal (fun k : Fin q ↦ (2 * Real.pi * (k.1 : ℝ) / (q : ℝ) : ℂ)) *
            floquetMatrix q a b θ -
          floquetMatrix q a b θ *
            Matrix.diagonal (fun k : Fin q ↦ (2 * Real.pi * (k.1 : ℝ) / (q : ℝ) : ℂ))) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  ext i j
  simp only [floquetMatrixDeriv_apply, Matrix.add_apply, Matrix.smul_apply,
    momentumMatrix_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    floquetMatrix_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have h1 : (if (i.1 + 1) % q = j.1 ∧ i.1 + 1 = q then
      2 * ↑π * Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ else 0) =
      2 * ↑π / ↑q * (if (i.1 + 1) % q = j.1 then
        Complex.I * (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) +
      Complex.I * ((2 * ↑π * ↑i.1 / ↑q) *
        (if (i.1 + 1) % q = j.1 then
          (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) -
        (if (i.1 + 1) % q = j.1 then
          (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then floquetPhase θ else 1) else 0) *
          (2 * ↑π * ↑j.1 / ↑q)) := by
    by_cases hmod : (i.1 + 1) % q = j.1
    · by_cases hwrap : i.1 + 1 = q
      · have hj0 : j.1 = 0 := by rw [← hmod, hwrap, Nat.mod_self]
        have hi_cast : (i.1 : ℂ) + 1 = (q : ℂ) := by exact_mod_cast hwrap
        simp only [hwrap, Nat.mod_self, hj0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div,
          sub_zero]
        apply mul_right_cancel₀ hq0
        calc 2 * (↑π : ℂ) * Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ * ↑q
            = 2 * ↑π * Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ * (↑i.1 + 1) := by
                rw [hi_cast]
          _ = (2 * ↑π / ↑q * (Complex.I * (a (i.1 : ℤ) : ℂ) * floquetPhase θ) +
                Complex.I * ((2 * ↑π * ↑i.1 / ↑q) *
                  ((a (i.1 : ℤ) : ℂ) * floquetPhase θ))) * ↑q := by
                field_simp [hq0]; ring
      · have hj_eq : j.1 = i.1 + 1 := by
          rw [← hmod]; exact Nat.mod_eq_of_lt (lt_of_le_of_ne i.2 hwrap)
        simp only [hmod, hwrap, and_false, ↓reduceIte, mul_one, hj_eq, Nat.cast_add, Nat.cast_one]
        apply mul_right_cancel₀ hq0
        field_simp [hq0]; ring
    · simp [hmod]
  have h2 : (if (j.1 + 1) % q = i.1 ∧ j.1 + 1 = q then
      -(2 * ↑π * Complex.I) * (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) else 0) =
      2 * ↑π / ↑q * (if (j.1 + 1) % q = i.1 then
        -(Complex.I * (a (j.1 : ℤ) : ℂ)) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0) +
      Complex.I * ((2 * ↑π * ↑i.1 / ↑q) *
        (if (j.1 + 1) % q = i.1 then
          (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0) -
        (if (j.1 + 1) % q = i.1 then
          (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1) else 0) *
          (2 * ↑π * ↑j.1 / ↑q)) := by
    by_cases hmod : (j.1 + 1) % q = i.1
    · by_cases hwrap : j.1 + 1 = q
      · have hi0 : i.1 = 0 := by rw [← hmod, hwrap, Nat.mod_self]
        have hj_cast : (j.1 : ℂ) + 1 = (q : ℂ) := by exact_mod_cast hwrap
        simp only [hwrap, Nat.mod_self, hi0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul,
          zero_div, zero_sub]
        apply mul_right_cancel₀ hq0
        calc -(2 * (↑π : ℂ) * Complex.I) * (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) * ↑q
            = -(2 * ↑π * Complex.I) * (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) * (↑j.1 + 1) := by
                rw [hj_cast]
          _ = (2 * ↑π / ↑q * (-(Complex.I * (a (j.1 : ℤ) : ℂ)) * floquetPhase (-θ)) +
                Complex.I * -((a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) *
                  (2 * ↑π * ↑j.1 / ↑q))) * ↑q := by
                field_simp [hq0]; ring
      · have hi_eq : i.1 = j.1 + 1 := by
          rw [← hmod]; exact Nat.mod_eq_of_lt (lt_of_le_of_ne j.2 hwrap)
        simp only [hmod, hwrap, and_false, ↓reduceIte, mul_one, hi_eq, Nat.cast_add, Nat.cast_one]
        apply mul_right_cancel₀ hq0
        field_simp [hq0]; ring
    · simp [hmod]
  have hdiag : Complex.I * ((2 * ↑π * ↑i.1 / ↑q) * (if i = j then (b (i.1 : ℤ) : ℂ) else 0) -
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) * (2 * ↑π * ↑j.1 / ↑q)) = 0 := by
    by_cases hij : i = j <;> simp [hij]; ring
  linear_combination h1 + h2 - hdiag

private lemma toEuclideanLin_mul_apply {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℂ)
    (v : EuclideanSpace ℂ (Fin q)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_hermitian_inner {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (x y : EuclideanSpace ℂ (Fin q)) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, A.toEuclideanLin y⟫_ℂ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, RCLike.inner_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : starRingEnd ℂ (A i j) = A j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA j) i
  rw [hij]
  ring

/-- Hellmann–Feynman / Floquet group-velocity identity: for an eigenvector $v \in \mathbb{C}^q$
of $\mathfrak{J}_q(\theta)$ with real eigenvalue $\lambda$,
$\langle v, \dot{\mathfrak{J}}_q(\theta) v \rangle =
\frac{2\pi}{q} \langle v, A_q(\theta) v \rangle$. -/
theorem inner_floquetMatrixDeriv_eq_momentumMatrix {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (θ : ℝ) {lam : ℝ} {v : EuclideanSpace ℂ (Fin q)}
    (hv : (floquetMatrix q a b θ).toEuclideanLin v = (lam : ℂ) • v) :
    ⟪v, (floquetMatrixDeriv q a θ).toEuclideanLin v⟫_ℂ =
      ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * ⟪v, (momentumMatrix q a θ).toEuclideanLin v⟫_ℂ := by
  rw [floquetMatrixDeriv_eq_momentumMatrix_add_commutator hq a b θ,
    map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right]
  let D : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.diagonal fun k : Fin q ↦ (2 * Real.pi * (k.1 : ℝ) / (q : ℝ) : ℂ)
  have hJ_herm : (floquetMatrix q a b θ).IsHermitian := isHermitian_floquetMatrix q a b θ
  have hcomm : ⟪v, (D * floquetMatrix q a b θ - floquetMatrix q a b θ * D).toEuclideanLin v⟫_ℂ =
      0 := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      inner_sub_right, hv, map_smul, inner_smul_right]
    rw [← toEuclideanLin_hermitian_inner hJ_herm, hv, inner_smul_left, starRingEnd_apply,
      Complex.star_def, Complex.conj_ofReal, sub_self]
  rw [hcomm, mul_zero, add_zero]

end Papers.arxiv_2509_16787
