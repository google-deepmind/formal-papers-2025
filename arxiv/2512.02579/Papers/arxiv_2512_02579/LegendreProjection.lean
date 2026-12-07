module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shifted Legendre Polynomials, Projection Dynamics, and Appendix A Bessel Inequality

Formalizes the shifted Legendre polynomial basis $L_k(\zeta)$ on $[0, D]$, the endpoint vectors
$L(D)$ and $L(0)$, the lower-triangular derivative matrix $M \in \mathbb{R}^{l \times l}$, the
spatial derivative expansion of $L_k(\zeta)$, the Legendre projection vector
$\Omega(t) \in \mathbb{R}^l$ and its integration-by-parts transport dynamics, the diagonal weight
matrix $Q = \mathrm{diag}(1, 3, 5, \dots, 2l - 1)$, and the Appendix A $L^2([0, D])$ Bessel
inequality for the reduced-order Smith predictor state-feedback stability analysis.

## Main declarations

* **Shifted Legendre polynomials on $[0, D]$**:
  - `Papers.arxiv_2512_02579.legendreBinomCoeff`: signed binomial coefficient
    $p_i^k = (-1)^i \binom{k}{i} \binom{k+i}{i}$.
  - `Papers.arxiv_2512_02579.shiftedLegendreOn`: shifted Legendre polynomial
    $L_k(\zeta) = (-1)^k \sum_{i=0}^k p_i^k \frac{\zeta^i}{D^i}$ on $[0, D]$.
  - `Papers.arxiv_2512_02579.shiftedLegendreOn_eq_aeval_shiftedLegendre`,
    `Papers.arxiv_2512_02579.shiftedLegendreOn_eq_aeval_legendre`: affine bridges to
    `Polynomial.shiftedLegendre` and `PaperLib.Polynomial.legendre`.
  - `Papers.arxiv_2512_02579.shiftedLegendreOn_zero_left`,
    `Papers.arxiv_2512_02579.shiftedLegendreOn_one_left`,
    `Papers.arxiv_2512_02579.shiftedLegendreOn_at_zero`,
    `Papers.arxiv_2512_02579.shiftedLegendreOn_at_self`: low-degree and endpoint evaluations.
* **Endpoint vectors, derivative matrix $M$, and derivative expansion**:
  - `Papers.arxiv_2512_02579.vecLD`, `Papers.arxiv_2512_02579.vecL0`,
    `Papers.arxiv_2512_02579.legendreVec`: boundary vectors
    $L(D), L(0) \in \mathbb{R}^{l \times 1}$ and basis evaluation vector
    $L(\zeta) \in \mathbb{R}^l$.
  - `Papers.arxiv_2512_02579.matrixM`: strictly lower-triangular Legendre derivative matrix $M$.
  - `Papers.arxiv_2512_02579.derivative_legendre_eq_sum`: expansion of $P_k'(X)$ in terms of
    $\{P_0(X), \dots, P_{k-1}(X)\}$.
  - `Papers.arxiv_2512_02579.hasDerivAt_shiftedLegendreOn`,
    `Papers.arxiv_2512_02579.deriv_shiftedLegendreOn`,
    `Papers.arxiv_2512_02579.deriv_shiftedLegendreOn_eq_matrixM_mulVec`: spatial derivative
    expansion
    $\frac{d L_k}{d\zeta}(\zeta) = \sum_{i=0}^{k-1} \frac{2i+1}{D}(1 - (-1)^{k+i})L_i(\zeta)$
    and matrix form $\frac{dL}{d\zeta}(\zeta) = \frac{1}{D} M L(\zeta)$.
* **Orthogonality, projection dynamics, and Appendix A Bessel inequality**:
  - `Papers.arxiv_2512_02579.integral_shiftedLegendreOn_mul`: $L^2([0, D])$ orthogonality
    $\int_0^D L_m(\zeta) L_n(\zeta)\,d\zeta = \delta_{mn} \frac{D}{2n+1}$.
  - `Papers.arxiv_2512_02579.legendreProj`, `Papers.arxiv_2512_02579.legendreProjVec`:
    Legendre projections $\Omega_k(t) = \int_0^D L_k(\zeta) u(\zeta, t)\,d\zeta$ and
    $\Omega(t) \in \mathbb{R}^l$.
  - `Papers.arxiv_2512_02579.integral_shiftedLegendreOn_mul_deriv`,
    `Papers.arxiv_2512_02579.integral_shiftedLegendreOn_mul_deriv_eq_matrixM`,
    `Papers.arxiv_2512_02579.hasDerivAt_legendreProjVec`: integration-by-parts dynamics
    $\dot{\Omega}(t) = L(D) u(D, t) - L(0) u(0, t) - \frac{1}{D} M \Omega(t)$.
  - `Papers.arxiv_2512_02579.matrixQ`, `Papers.arxiv_2512_02579.matrixQ_isSymm`,
    `Papers.arxiv_2512_02579.matrixQ_posDef`: diagonal weight matrix $Q$ and its positive
    definiteness.
  - `Papers.arxiv_2512_02579.dotProduct_matrixQ_mulVec`,
    `Papers.arxiv_2512_02579.legendreTruncApprox`,
    `Papers.arxiv_2512_02579.integral_sub_legendreTruncApprox_sq`,
    `Papers.arxiv_2512_02579.legendre_orthogonality_ineq`,
    `Papers.arxiv_2512_02579.sum_legendreProj_sq_le_integral_sq`: exact $L^2([0, D])$
    Pythagorean residual identity and Appendix A Bessel inequality
    $\frac{1}{D}\Omega(t)^\top Q \Omega(t) \le \int_0^D u(\zeta, t)^2\,d\zeta$.

## Source correspondence

* `ToledoZucco2026ECC.tex`, Section IV and
  Appendix A:
  - Equation (22): `matrixM` and its entry theorems.
  - Equation (23): `vecLD`, `vecL0`.
  - Equation (24): `matrixQ`, `matrixQ_isSymm`, `matrixQ_posDef`.
  - Equation (30): `legendreProj`, `legendreProjVec`.
  - Equation (31): `legendreBinomCoeff`, `shiftedLegendreOn`.
  - Equation (32): `integral_shiftedLegendreOn_mul_deriv`.
  - Equation (33): `hasDerivAt_shiftedLegendreOn`,
    `deriv_shiftedLegendreOn`.
  - Equation (34): `legendreVec`.
  - Equation (35): `integral_shiftedLegendreOn_mul_deriv_eq_matrixM`,
    `hasDerivAt_legendreProjVec`.
  - Equation (46) (Appendix A): `dotProduct_matrixQ_mulVec`,
    `integral_sub_legendreTruncApprox_sq`, `legendre_orthogonality_ineq`,
    `sum_legendreProj_sq_le_integral_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_02579

open Finset Matrix MeasureTheory Polynomial

/-! ### 1. Shifted Legendre Polynomials on `[0, D]` -/

/-- Signed binomial coefficient $p_i^k = (-1)^i \binom{k}{i} \binom{k+i}{i}$ appearing in the
explicit monomial expansion of the shifted Legendre polynomial $L_k(\zeta)$ on $[0, D]$. -/
def legendreBinomCoeff (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k + i).choose i : ℝ)

/-- Definitional formula for `legendreBinomCoeff`. -/
theorem legendreBinomCoeff_def (k i : ℕ) :
    legendreBinomCoeff k i = (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k + i).choose i : ℝ) := by
  unfold legendreBinomCoeff; rfl

/-- At $i = 0$, the binomial coefficient $p_0^k$ is always $1$. -/
@[simp, grind =]
theorem legendreBinomCoeff_zero_right (k : ℕ) : legendreBinomCoeff k 0 = 1 := by
  simp [legendreBinomCoeff]

/-- At $k = 0$ and $i = 0$, the binomial coefficient $p_0^0$ is $1$. -/
theorem legendreBinomCoeff_zero_left : legendreBinomCoeff 0 0 = 1 :=
  legendreBinomCoeff_zero_right 0

/-- Rewriting `legendreBinomCoeff k i` using symmetry $\binom{k+i}{i} = \binom{k+i}{k}$. -/
theorem legendreBinomCoeff_eq_choose_left (k i : ℕ) :
    legendreBinomCoeff k i = (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k + i).choose k : ℝ) := by
  rw [legendreBinomCoeff, Nat.choose_symm_add]

/-- Shifted Legendre polynomial $L_k(\zeta) = (-1)^k \sum_{i=0}^k p_i^k \frac{\zeta^i}{D^i}$ on the
spatial delay interval $[0, D]$. -/
noncomputable def shiftedLegendreOn (D : ℝ) (k : ℕ) (ζ : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1), legendreBinomCoeff k i * (ζ ^ i / D ^ i)

/-- Definitional formula for `shiftedLegendreOn`. -/
theorem shiftedLegendreOn_def (D : ℝ) (k : ℕ) (ζ : ℝ) :
    shiftedLegendreOn D k ζ =
      (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1), legendreBinomCoeff k i * (ζ ^ i / D ^ i) := by
  unfold shiftedLegendreOn; rfl

/-- Bridge expressing `shiftedLegendreOn D k ζ` in terms of Mathlib's integer polynomial
`Polynomial.shiftedLegendre k` evaluated at $\zeta / D$. -/
theorem shiftedLegendreOn_eq_aeval_shiftedLegendre (D : ℝ) (k : ℕ) (ζ : ℝ) :
    shiftedLegendreOn D k ζ =
      (-1 : ℝ) ^ k * Polynomial.aeval (ζ / D) (Polynomial.shiftedLegendre k) := by
  rw [shiftedLegendreOn, Polynomial.shiftedLegendre, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [legendreBinomCoeff_eq_choose_left, ← div_pow, map_mul, map_pow, aeval_X, aeval_C,
    eq_intCast]
  push_cast
  ring

/-- Bridge expressing `shiftedLegendreOn D k ζ` as the classical Legendre polynomial
`PaperLib.Polynomial.legendre k` evaluated at $2(\zeta / D) - 1 \in [-1, 1]$. -/
theorem shiftedLegendreOn_eq_aeval_legendre (D : ℝ) (k : ℕ) (ζ : ℝ) :
    shiftedLegendreOn D k ζ =
      Polynomial.aeval (2 * (ζ / D) - 1) (PaperLib.Polynomial.legendre k) := by
  rw [shiftedLegendreOn_eq_aeval_shiftedLegendre]
  have hsymm :
      (-1 : ℝ) ^ k * Polynomial.aeval (ζ / D) (Polynomial.shiftedLegendre k) =
        Polynomial.aeval (1 - ζ / D) (Polynomial.shiftedLegendre k) := by
    have h := Polynomial.shiftedLegendre_eval_symm k (1 - ζ / D)
    rw [sub_sub_cancel] at h
    exact h.symm
  rw [hsymm, PaperLib.Polynomial.aeval_shiftedLegendre_eq_legendre]
  exact congrArg (fun x : ℝ ↦ Polynomial.aeval x (PaperLib.Polynomial.legendre k)) (by ring)

/-- Bridge expressing `shiftedLegendreOn D k ζ` as `Polynomial.eval` of `(legendre k).map` over
`ℝ`. -/
theorem shiftedLegendreOn_eq_eval_map_legendre (D : ℝ) (k : ℕ) (ζ : ℝ) :
    shiftedLegendreOn D k ζ =
      ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval (2 * (ζ / D) - 1) := by
  rw [shiftedLegendreOn_eq_aeval_legendre, Polynomial.eval_map, Polynomial.aeval_def]

/-- The degree-0 shifted Legendre polynomial on $[0, D]$ is identically $1$. -/
@[simp, grind =]
theorem shiftedLegendreOn_zero_left (D : ℝ) (ζ : ℝ) :
    shiftedLegendreOn D 0 ζ = 1 := by
  simp [shiftedLegendreOn_eq_aeval_legendre, PaperLib.Polynomial.legendre_zero]

/-- The degree-1 shifted Legendre polynomial on $[0, D]$ is $2(\zeta / D) - 1$. -/
@[simp, grind =]
theorem shiftedLegendreOn_one_left (D : ℝ) (ζ : ℝ) :
    shiftedLegendreOn D 1 ζ = 2 * (ζ / D) - 1 := by
  simp [shiftedLegendreOn_eq_aeval_legendre, PaperLib.Polynomial.legendre_one]

/-- The degree-2 shifted Legendre polynomial on $[0, D]$ is
$\frac{3}{2}(2(\zeta / D) - 1)^2 - \frac{1}{2}$. -/
theorem shiftedLegendreOn_two_left (D : ℝ) (ζ : ℝ) :
    shiftedLegendreOn D 2 ζ = (3 / 2 : ℝ) * (2 * (ζ / D) - 1) ^ 2 - 1 / 2 := by
  rw [shiftedLegendreOn_eq_aeval_legendre, PaperLib.Polynomial.legendre_two]
  simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]
  push_cast
  ring

/-- Endpoint value of `shiftedLegendreOn` at $\zeta = 0$: $L_k(0) = (-1)^k$. -/
@[simp, grind =]
theorem shiftedLegendreOn_at_zero {D : ℝ} (k : ℕ) :
    shiftedLegendreOn D k 0 = (-1 : ℝ) ^ k := by
  rw [shiftedLegendreOn_eq_aeval_legendre, zero_div, mul_zero, zero_sub,
    PaperLib.Polynomial.aeval_neg_one_legendre]

/-- Endpoint value of `shiftedLegendreOn` at $\zeta = D$: $L_k(D) = 1$ whenever $D \ne 0$. -/
@[simp, grind =]
theorem shiftedLegendreOn_at_self {D : ℝ} (hD : D ≠ 0) (k : ℕ) :
    shiftedLegendreOn D k D = 1 := by
  rw [shiftedLegendreOn_eq_aeval_legendre, div_self hD, mul_one,
    show (2 : ℝ) - 1 = 1 by norm_num, PaperLib.Polynomial.aeval_one_legendre]

/-- Every shifted Legendre polynomial `shiftedLegendreOn D k` is continuous on `ℝ`. -/
theorem continuous_shiftedLegendreOn (D : ℝ) (k : ℕ) :
    Continuous (shiftedLegendreOn D k) := by
  change Continuous fun ζ ↦ shiftedLegendreOn D k ζ
  simp_rw [shiftedLegendreOn_eq_eval_map_legendre]
  exact ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).continuous.comp
    ((continuous_const.mul (continuous_id.div_const D)).sub continuous_const)

/-! ### 2. Endpoint Vectors `L(D)`, `L(0)`, Derivative Matrix `M`, and Derivative Identity -/

/-- Upper boundary evaluation vector $L(D) = [1, 1, \dots, 1]^\top \in \mathbb{R}^{l \times 1}$. -/
@[expose] def vecLD (l : ℕ) : Matrix (Fin l) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional entry of `vecLD`. -/
@[simp, grind =]
theorem vecLD_apply (l : ℕ) (k : Fin l) (j : Fin 1) : vecLD l k j = 1 :=
  rfl

/-- Lower boundary evaluation vector
$L(0) = [1, -1, 1, -1, \dots]^\top \in \mathbb{R}^{l \times 1}$. -/
@[expose] def vecL0 (l : ℕ) : Matrix (Fin l) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦ (-1 : ℝ) ^ (k : ℕ)

/-- Definitional entry of `vecL0`. -/
@[simp, grind =]
theorem vecL0_apply (l : ℕ) (k : Fin l) (j : Fin 1) :
    vecL0 l k j = (-1 : ℝ) ^ (k : ℕ) :=
  rfl

/-- Vector $L(\zeta) = [L_0(\zeta), L_1(\zeta), \dots, L_{l-1}(\zeta)]^\top \in \mathbb{R}^l$ of the
first $l$ shifted Legendre polynomials on $[0, D]$. -/
noncomputable def legendreVec (D : ℝ) (l : ℕ) (ζ : ℝ) : Fin l → ℝ :=
  fun k ↦ shiftedLegendreOn D k ζ

/-- Definitional component of `legendreVec`. -/
@[simp, grind =]
theorem legendreVec_apply (D : ℝ) (l : ℕ) (ζ : ℝ) (k : Fin l) :
    legendreVec D l ζ k = shiftedLegendreOn D k ζ := by
  unfold legendreVec; rfl

/-- At $\zeta = 0$, the Legendre basis vector `legendreVec D l 0` agrees with `vecL0 l`. -/
theorem legendreVec_zero (D : ℝ) (l : ℕ) (k : Fin l) :
    legendreVec D l 0 k = vecL0 l k 0 := by
  simp [legendreVec, vecL0]

/-- At $\zeta = D$ ($D \ne 0$), the Legendre basis vector `legendreVec D l D` agrees with
`vecLD l`. -/
theorem legendreVec_self {D : ℝ} (hD : D ≠ 0) (l : ℕ) (k : Fin l) :
    legendreVec D l D k = vecLD l k 0 := by
  simp [legendreVec, vecLD, shiftedLegendreOn_at_self hD]

/-- Strictly lower-triangular Legendre derivative matrix $M \in \mathbb{R}^{l \times l}$ with
entries $M_{k, i} = (2i + 1)(1 - (-1)^{k+i})$ for $i < k$ and $0$ for $i \ge k$. -/
@[expose] def matrixM (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun k i ↦
    if (i : ℕ) < (k : ℕ) then (2 * (i : ℝ) + 1) * (1 - (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) else 0

/-- Definitional entry of `matrixM`. -/
theorem matrixM_apply (l : ℕ) (k i : Fin l) :
    matrixM l k i =
      if (i : ℕ) < (k : ℕ) then (2 * (i : ℝ) + 1) * (1 - (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ)))
      else 0 :=
  rfl

/-- Upper-triangular and diagonal vanishing of `matrixM`: $M_{k, i} = 0$ whenever $k \le i$. -/
theorem matrixM_eq_zero_of_le {l : ℕ} {k i : Fin l} (h : (k : ℕ) ≤ (i : ℕ)) :
    matrixM l k i = 0 := by
  rw [matrixM_apply, ite_eq_right_iff]
  intro hlt
  omega

/-- Every diagonal entry of `matrixM` is zero. -/
@[simp]
theorem matrixM_diag (l : ℕ) (k : Fin l) : matrixM l k k = 0 :=
  matrixM_eq_zero_of_le le_rfl

/-- Row $0$ of `matrixM` is identically zero. -/
@[simp]
theorem matrixM_zero_row {l : ℕ} (k i : Fin l) (hk : (k : ℕ) = 0) :
    matrixM l k i = 0 :=
  matrixM_eq_zero_of_le (by omega)

/-- Checkerboard parity vanishing of `matrixM`: $M_{k, i} = 0$ whenever $k + i$ is even. -/
theorem matrixM_even_sum_eq_zero {l : ℕ} (k i : Fin l) (heven : Even ((k : ℕ) + (i : ℕ))) :
    matrixM l k i = 0 := by
  rw [matrixM_apply, heven.neg_one_pow, sub_self, mul_zero, ite_self]

/-- Nonzero odd-parity subdiagonal formula for `matrixM`: when $i < k$ and $k + i$ is odd,
$M_{k, i} = 2(2i + 1) = 4i + 2$. -/
theorem matrixM_odd_sum_eq {l : ℕ} {k i : Fin l} (hlt : (i : ℕ) < (k : ℕ))
    (hodd : Odd ((k : ℕ) + (i : ℕ))) :
    matrixM l k i = 2 * (2 * (i : ℝ) + 1) := by
  rw [matrixM_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hodd.neg_one_pow]
  ring

/-- First subdiagonal of `matrixM`: $M_{i+1, i} = 2(2i + 1)$, yielding the sequence
$2, 6, 10, 14, 18, 22, \dots$. -/
theorem matrixM_subdiag {l : ℕ} (k i : Fin l) (hki : (k : ℕ) = (i : ℕ) + 1) :
    matrixM l k i = 2 * (2 * (i : ℝ) + 1) := by
  have hlt : (i : ℕ) < (k : ℕ) := by omega
  have hodd : Odd ((k : ℕ) + (i : ℕ)) := ⟨(i : ℕ), by omega⟩
  exact matrixM_odd_sum_eq hlt hodd

/-- Concrete verification of the non-zero subdiagonal entries $2, 6, 10, 14, 18, 22$ in the
leading $7 \times 7$ principal block of $M$. -/
theorem matrixM_seven_subdiag_values :
    matrixM 7 1 0 = 2 ∧
    matrixM 7 2 1 = 6 ∧
    matrixM 7 3 0 = 2 ∧
    matrixM 7 3 2 = 10 ∧
    matrixM 7 4 1 = 6 ∧
    matrixM 7 4 3 = 14 ∧
    matrixM 7 5 0 = 2 ∧
    matrixM 7 5 2 = 10 ∧
    matrixM 7 5 4 = 18 ∧
    matrixM 7 6 1 = 6 ∧
    matrixM 7 6 3 = 14 ∧
    matrixM 7 6 5 = 22 := by
  simp only [matrixM_apply, Fin.coe_ofNat_eq_mod]
  norm_num

/-- Expansion of the derivative of the classical Legendre polynomial $P_k'(X)$ in terms of
lower-degree Legendre polynomials $\{P_0(X), \dots, P_{k-1}(X)\}$:
$$P_k'(X) = \sum_{i=0}^{k-1} \frac{2i + 1}{2}\bigl(1 - (-1)^{k+i}\bigr) P_i(X).$$ -/
theorem derivative_legendre_eq_sum (k : ℕ) :
    Polynomial.derivative (PaperLib.Polynomial.legendre k) =
      ∑ i ∈ Finset.range k,
        Polynomial.C (((2 * (i : ℚ) + 1) / 2) * (1 - (-1 : ℚ) ^ (k + i))) *
          PaperLib.Polynomial.legendre i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · rw [Finset.sum_range_one, PaperLib.Polynomial.legendre_one,
        PaperLib.Polynomial.legendre_zero, Polynomial.derivative_X]
      norm_num
    · have hrec :=
        PaperLib.Polynomial.derivative_legendre_add_two_sub_derivative_legendre k
      have hder : Polynomial.derivative (PaperLib.Polynomial.legendre (k + 2)) =
          Polynomial.derivative (PaperLib.Polynomial.legendre k) +
            Polynomial.C (2 * (k : ℚ) + 3) * PaperLib.Polynomial.legendre (k + 1) :=
        eq_add_of_sub_eq' hrec
      rw [hder, ih k (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      have hsum :
          ∑ i ∈ Finset.range k,
            Polynomial.C (((2 * (i : ℚ) + 1) / 2) * (1 - (-1 : ℚ) ^ (k + 2 + i))) *
              PaperLib.Polynomial.legendre i =
          ∑ i ∈ Finset.range k,
            Polynomial.C (((2 * (i : ℚ) + 1) / 2) * (1 - (-1 : ℚ) ^ (k + i))) *
              PaperLib.Polynomial.legendre i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpow : (-1 : ℚ) ^ (k + 2 + i) = (-1 : ℚ) ^ (k + i) := by
          rw [show k + 2 + i = (k + i) + 2 by omega, pow_add]
          norm_num
        rw [hpow]
      have heven : (-1 : ℚ) ^ (k + 2 + k) = 1 := by
        have he : Even (k + 2 + k) := ⟨k + 1, by omega⟩
        exact he.neg_one_pow
      have hodd : (-1 : ℚ) ^ (k + 2 + (k + 1)) = -1 := by
        have ho : Odd (k + 2 + (k + 1)) := ⟨k + 1, by omega⟩
        exact ho.neg_one_pow
      rw [hsum, heven, sub_self, mul_zero, C_0, zero_mul, add_zero, hodd]
      congr 1
      congr 1
      apply congrArg Polynomial.C
      push_cast
      ring

/-- Expansion of the derivative of `(PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)` over
`ℝ`. -/
theorem derivative_map_legendre_eq_sum (k : ℕ) :
    Polynomial.derivative ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)) =
      ∑ i ∈ Finset.range k,
        Polynomial.C (((2 * (i : ℝ) + 1) / 2) * (1 - (-1 : ℝ) ^ (k + i))) *
          (PaperLib.Polynomial.legendre i).map (algebraMap ℚ ℝ) := by
  rw [Polynomial.derivative_map, derivative_legendre_eq_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C]
  congr 1
  apply congrArg Polynomial.C
  rw [eq_ratCast]
  push_cast
  rfl

/-- Spatial derivative formula for the shifted Legendre polynomial $L_k(\zeta)$ on $[0, D]$:
$$\frac{d L_k}{d\zeta}(\zeta) =
\sum_{i=0}^{k-1} \frac{2i+1}{D}\bigl(1 - (-1)^{k+i}\bigr)L_i(\zeta).$$ -/
theorem hasDerivAt_shiftedLegendreOn (D : ℝ) (k : ℕ) (ζ : ℝ) :
    HasDerivAt (shiftedLegendreOn D k)
      (∑ i ∈ Finset.range k,
        ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ (k + i)) * shiftedLegendreOn D i ζ) ζ := by
  have hfun : shiftedLegendreOn D k =
      fun x : ℝ ↦
        ((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval (2 * (x / D) - 1) := by
    ext x
    exact shiftedLegendreOn_eq_eval_map_legendre D k x
  rw [hfun]
  have hinner : HasDerivAt (fun x : ℝ ↦ 2 * (x / D) - 1) (2 * (1 / D)) ζ :=
    (((hasDerivAt_id ζ).div_const D).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have hcomp :=
    (((PaperLib.Polynomial.legendre k).map (algebraMap ℚ ℝ)).hasDerivAt
      (2 * (ζ / D) - 1)).comp ζ hinner
  refine hcomp.congr_deriv ?_
  rw [derivative_map_legendre_eq_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    ← shiftedLegendreOn_eq_eval_map_legendre]
  ring

/-- `shiftedLegendreOn D k` is differentiable everywhere on `ℝ`. -/
theorem differentiable_shiftedLegendreOn (D : ℝ) (k : ℕ) :
    Differentiable ℝ (shiftedLegendreOn D k) :=
  fun ζ ↦ (hasDerivAt_shiftedLegendreOn D k ζ).differentiableAt

/-- Pointwise `deriv` expansion of `shiftedLegendreOn D k` in terms of lower-degree shifted
Legendre polynomials on $[0, D]$. -/
theorem deriv_shiftedLegendreOn (D : ℝ) (k : ℕ) (ζ : ℝ) :
    deriv (shiftedLegendreOn D k) ζ =
      ∑ i ∈ Finset.range k,
        ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ (k + i)) * shiftedLegendreOn D i ζ :=
  (hasDerivAt_shiftedLegendreOn D k ζ).deriv

/-- Continuous derivative of `shiftedLegendreOn D k` on `ℝ`. -/
theorem continuous_deriv_shiftedLegendreOn (D : ℝ) (k : ℕ) :
    Continuous (deriv (shiftedLegendreOn D k)) := by
  have hfun : deriv (shiftedLegendreOn D k) =
      fun ζ ↦ ∑ i ∈ Finset.range k,
        ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ (k + i)) * shiftedLegendreOn D i ζ := by
    ext ζ
    exact deriv_shiftedLegendreOn D k ζ
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_shiftedLegendreOn D i)

private lemma sum_fin_lt_eq_sum_range {l : ℕ} (k : Fin l) (g : ℕ → ℝ) :
    (∑ i : Fin l, if (i : ℕ) < (k : ℕ) then g i else 0) =
      ∑ i ∈ Finset.range (k : ℕ), g i := by
  have hsub : Finset.range (k : ℕ) = Finset.map ⟨Fin.val, Fin.val_injective⟩
      (Finset.univ.filter fun i : Fin l ↦ (i : ℕ) < (k : ℕ)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hm
      exact ⟨⟨m, lt_trans hm k.isLt⟩, hm, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hsub, Finset.sum_map, ← Finset.sum_filter]
  rfl

/-- Matrix-vector form of the shifted Legendre derivative identity: for every
$k \in \{0, \dots, l-1\}$, $\frac{d L_k}{d\zeta}(\zeta) = \frac{1}{D} (M L(\zeta))_k$. -/
theorem deriv_shiftedLegendreOn_eq_matrixM_mulVec (D : ℝ) {l : ℕ} (k : Fin l) (ζ : ℝ) :
    deriv (shiftedLegendreOn D k) ζ =
      (1 / D) * (matrixM l *ᵥ legendreVec D l ζ) k := by
  rw [deriv_shiftedLegendreOn, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [matrixM_apply, legendreVec_apply]
  have hite :
      (∑ i : Fin l,
        (1 / D) *
          ((if (i : ℕ) < (k : ℕ) then (2 * (i : ℝ) + 1) * (1 - (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ)))
            else 0) * shiftedLegendreOn D i ζ)) =
      ∑ i : Fin l,
        if (i : ℕ) < (k : ℕ) then
          ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) *
            shiftedLegendreOn D i ζ
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hite, sum_fin_lt_eq_sum_range k fun i ↦
    ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ ((k : ℕ) + i)) * shiftedLegendreOn D i ζ]

/-- `HasDerivAt` in matrix-vector form for `shiftedLegendreOn D k`. -/
theorem hasDerivAt_shiftedLegendreOn_matrixM (D : ℝ) {l : ℕ} (k : Fin l) (ζ : ℝ) :
    HasDerivAt (shiftedLegendreOn D k)
      ((1 / D) * (matrixM l *ᵥ legendreVec D l ζ) k) ζ := by
  rw [← deriv_shiftedLegendreOn_eq_matrixM_mulVec, deriv_shiftedLegendreOn]
  exact hasDerivAt_shiftedLegendreOn D k ζ

/-! ### 3. Orthogonality on `[0, D]`, Projection Dynamics, and Appendix A Bessel Inequality -/

/-- $L^2([0, D])$ orthogonality and squared norm of the shifted Legendre polynomials on $[0, D]$
for $D > 0$:
$$\int_0^D L_m(\zeta) L_n(\zeta)\,d\zeta = \begin{cases} \frac{D}{2n+1} & \text{if } m = n, \\
0 & \text{if } m \ne n. \end{cases}$$ -/
theorem integral_shiftedLegendreOn_mul {D : ℝ} (hD : 0 < D) (m n : ℕ) :
    ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D m ζ * shiftedLegendreOn D n ζ =
      if m = n then D / (2 * (n : ℝ) + 1) else 0 := by
  have hDne : D ≠ 0 := hD.ne'
  have hrew :
      (fun ζ : ℝ ↦ shiftedLegendreOn D m ζ * shiftedLegendreOn D n ζ) =
        fun ζ : ℝ ↦
          Polynomial.aeval ((2 / D) * ζ - 1) (PaperLib.Polynomial.legendre m) *
            Polynomial.aeval ((2 / D) * ζ - 1) (PaperLib.Polynomial.legendre n) := by
    ext ζ
    simp only [shiftedLegendreOn_eq_aeval_legendre]
    rw [show 2 * (ζ / D) - 1 = (2 / D) * ζ - 1 by ring]
  rw [hrew]
  have hsub :=
    intervalIntegral.integral_comp_mul_sub
      (f := fun u : ℝ ↦
        Polynomial.aeval u (PaperLib.Polynomial.legendre m) *
          Polynomial.aeval u (PaperLib.Polynomial.legendre n))
      (a := (0 : ℝ)) (b := D) (c := 2 / D) (d := 1) (by positivity)
  have hlo : (2 / D) * (0 : ℝ) - 1 = -1 := by ring
  have hhi : (2 / D) * D - 1 = 1 := by field_simp [hDne]; ring
  rw [hlo, hhi, smul_eq_mul, Polynomial.integral_aeval_legendre_mul] at hsub
  rw [hsub]
  split_ifs with hmn
  · subst hmn
    have h2m : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hDne, h2m]
  · simp

/-- $k$-th Legendre projection $\Omega_k(t) = \int_0^D L_k(\zeta) u(\zeta, t)\,d\zeta$ of a
spatiotemporal field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ over $[0, D]$. -/
noncomputable def legendreProj (D : ℝ) (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * u ζ t

/-- Definitional formula for `legendreProj`. -/
theorem legendreProj_def (D : ℝ) (u : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    legendreProj D u k t = ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * u ζ t := by
  unfold legendreProj; rfl

/-- The degree-0 Legendre projection $\Omega_0(t)$ equals the spatial integral
$\int_0^D u(\zeta, t)\,d\zeta$. -/
theorem legendreProj_zero (D : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    legendreProj D u 0 t = ∫ ζ in (0 : ℝ)..D, u ζ t := by
  simp [legendreProj_def]

/-- Legendre projection vector
$\Omega(t) = [\Omega_0(t), \Omega_1(t), \dots, \Omega_{l-1}(t)]^\top \in \mathbb{R}^l$. -/
noncomputable def legendreProjVec (D : ℝ) (l : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Fin l → ℝ :=
  fun k ↦ legendreProj D u k t

/-- Definitional component of `legendreProjVec`. -/
@[simp, grind =]
theorem legendreProjVec_apply (D : ℝ) (l : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) (k : Fin l) :
    legendreProjVec D l u t k = legendreProj D u k t := by
  unfold legendreProjVec; rfl

/-- Spatial integration-by-parts identity for the Legendre projection of a spatial derivative:
for $D \ne 0$ and any $f : \mathbb{R} \to \mathbb{R}$ with derivative $f'$ on $\mathrm{uIcc}(0, D)$,
$$\int_0^D L_k(\zeta) f'(\zeta)\,d\zeta = f(D) - (-1)^k f(0) -
\sum_{i=0}^{k-1} \frac{2i+1}{D}\bigl(1 - (-1)^{k+i}\bigr)\int_0^D L_i(\zeta) f(\zeta)\,d\zeta.$$ -/
theorem integral_shiftedLegendreOn_mul_deriv {D : ℝ} (hD : D ≠ 0) (k : ℕ) {f f' : ℝ → ℝ}
    (hf : ∀ ζ ∈ Set.uIcc 0 D, HasDerivAt f (f' ζ) ζ)
    (hf' : IntervalIntegrable f' volume 0 D) :
    ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * f' ζ =
      f D - (-1 : ℝ) ^ k * f 0 -
        ∑ i ∈ Finset.range k,
          ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ (k + i)) *
            ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D i ζ * f ζ := by
  have hu : ∀ ζ ∈ Set.uIcc 0 D,
      HasDerivAt (shiftedLegendreOn D k) (deriv (shiftedLegendreOn D k) ζ) ζ :=
    fun ζ _ ↦ by
      rw [deriv_shiftedLegendreOn]
      exact hasDerivAt_shiftedLegendreOn D k ζ
  have hu' : IntervalIntegrable (deriv (shiftedLegendreOn D k)) volume 0 D :=
    (continuous_deriv_shiftedLegendreOn D k).intervalIntegrable 0 D
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hf hu' hf'
  rw [hibp, shiftedLegendreOn_at_self hD, one_mul, shiftedLegendreOn_at_zero]
  congr 1
  have hcont_f : ContinuousOn f (Set.uIcc 0 D) :=
    fun ζ hζ ↦ (hf ζ hζ).continuousAt.continuousWithinAt
  have hrew :
      (fun ζ : ℝ ↦ deriv (shiftedLegendreOn D k) ζ * f ζ) =
        fun ζ : ℝ ↦
          ∑ i ∈ Finset.range k,
            (((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ (k + i))) *
              (shiftedLegendreOn D i ζ * f ζ) := by
    ext ζ
    rw [deriv_shiftedLegendreOn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  · intro i _
    exact (((continuous_shiftedLegendreOn D i).continuousOn.mul hcont_f).const_mul
      _).intervalIntegrable

/-- Matrix-vector integration-by-parts identity for the Legendre projection of a spatial
derivative:
$$\int_0^D L_k(\zeta) f'(\zeta)\,d\zeta = L_k(D) f(D) - L_k(0) f(0) -
\frac{1}{D}\Bigl(M \int_0^D L(\zeta) f(\zeta)\,d\zeta\Bigr)_k.$$ -/
theorem integral_shiftedLegendreOn_mul_deriv_eq_matrixM {D : ℝ} (hD : D ≠ 0) {l : ℕ} (k : Fin l)
    {f f' : ℝ → ℝ} (hf : ∀ ζ ∈ Set.uIcc 0 D, HasDerivAt f (f' ζ) ζ)
    (hf' : IntervalIntegrable f' volume 0 D) :
    ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * f' ζ =
      vecLD l k 0 * f D - vecL0 l k 0 * f 0 -
        (1 / D) *
          (matrixM l *ᵥ fun i : Fin l ↦ ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D i ζ * f ζ) k := by
  rw [integral_shiftedLegendreOn_mul_deriv hD k hf hf', vecLD_apply, one_mul, vecL0_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [matrixM_apply]
  have hite :
      (∑ i : Fin l,
        (1 / D) *
          ((if (i : ℕ) < (k : ℕ) then (2 * (i : ℝ) + 1) * (1 - (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ)))
            else 0) * ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D i ζ * f ζ)) =
      ∑ i : Fin l,
        if (i : ℕ) < (k : ℕ) then
          ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) *
            ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D i ζ * f ζ
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hite, sum_fin_lt_eq_sum_range k fun i ↦
    ((2 * (i : ℝ) + 1) / D) * (1 - (-1 : ℝ) ^ ((k : ℕ) + i)) *
      ∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D i ζ * f ζ]

/-- Transport dynamics of the Legendre projection vector $\Omega(t)$: when $u$ satisfies the
transport equation $\partial_t u = \partial_\zeta u$ on $[0, D]$ so that
$\frac{d}{dt}\Omega_k(t) = \int_0^D L_k(\zeta)\,\partial_\zeta u(\zeta, t)\,d\zeta$, each component
$\Omega_k(t)$ satisfies
$$\dot{\Omega}_k(t) = L_k(D) u(D, t) - L_k(0) u(0, t) - \frac{1}{D}(M \Omega(t))_k.$$ -/
theorem hasDerivAt_legendreProjVec {D : ℝ} (hD : D ≠ 0) {l : ℕ} (k : Fin l)
    {u u_ζ : ℝ → ℝ → ℝ} {t : ℝ}
    (hdt : HasDerivAt (fun s ↦ legendreProj D u k s)
      (∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * u_ζ ζ t) t)
    (huζ : ∀ ζ ∈ Set.uIcc 0 D, HasDerivAt (fun y ↦ u y t) (u_ζ ζ t) ζ)
    (huζ_int : IntervalIntegrable (fun ζ ↦ u_ζ ζ t) volume 0 D) :
    HasDerivAt (fun s ↦ legendreProjVec D l u s k)
      (vecLD l k 0 * u D t - vecL0 l k 0 * u 0 t -
        (1 / D) * (matrixM l *ᵥ legendreProjVec D l u t) k) t := by
  rw [integral_shiftedLegendreOn_mul_deriv_eq_matrixM hD k huζ huζ_int] at hdt
  exact hdt

/-- Diagonal Legendre norm weight matrix
$Q = \mathrm{diag}(1, 3, 5, \dots, 2l - 1) \in \mathbb{R}^{l \times l}$. -/
@[expose] def matrixQ (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal fun k : Fin l ↦ 2 * (k : ℝ) + 1

/-- Definitional diagonal entry of `matrixQ`. -/
@[simp, grind =]
theorem matrixQ_apply_same (l : ℕ) (k : Fin l) :
    matrixQ l k k = 2 * (k : ℝ) + 1 := by
  simp [matrixQ]

/-- Off-diagonal entries of `matrixQ` vanish. -/
theorem matrixQ_apply_ne (l : ℕ) {k i : Fin l} (h : k ≠ i) :
    matrixQ l k i = 0 := by
  simp [matrixQ, h]

/-- `matrixQ l` is symmetric for every $l \in \mathbb{N}$. -/
theorem matrixQ_isSymm (l : ℕ) : (matrixQ l).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `matrixQ l` is positive definite for every $l \in \mathbb{N}$ since its diagonal entries
$2k + 1 > 0$ are strictly positive. -/
theorem matrixQ_posDef (l : ℕ) : (matrixQ l).PosDef := by
  rw [matrixQ, Matrix.posDef_diagonal_iff]
  intro k
  positivity

/-- Quadratic-form identity linking $\frac{1}{D}\Omega(t)^\top Q \Omega(t)$ to the weighted sum of
squared Legendre projections $\sum_{k=0}^{l-1} \frac{2k+1}{D} \Omega_k(t)^2$. -/
theorem dotProduct_matrixQ_mulVec (D : ℝ) (l : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    (1 / D) * dotProduct (legendreProjVec D l u t) (matrixQ l *ᵥ legendreProjVec D l u t) =
      ∑ k : Fin l, ((2 * (k : ℝ) + 1) / D) * (legendreProj D u k t) ^ 2 := by
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixQ, Matrix.mulVec_diagonal, legendreProjVec_apply, sq]
  ring

/-- Nonnegativity of the Legendre projection quadratic form
$\frac{1}{D}\Omega(t)^\top Q \Omega(t)$ for $D > 0$. -/
theorem dotProduct_matrixQ_mulVec_nonneg {D : ℝ} (hD : 0 < D) (l : ℕ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ (1 / D) * dotProduct (legendreProjVec D l u t) (matrixQ l *ᵥ legendreProjVec D l u t) := by
  rw [dotProduct_matrixQ_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- Order-$l$ truncated Legendre $L^2([0, D])$ orthogonal projection of $u(\cdot, t)$:
$$\hat{u}_l(\zeta, t) = \sum_{k=0}^{l-1} \frac{2k + 1}{D} \Omega_k(t) L_k(\zeta).$$ -/
noncomputable def legendreTruncApprox (D : ℝ) (l : ℕ) (u : ℝ → ℝ → ℝ) (ζ t : ℝ) : ℝ :=
  ∑ k : Fin l, ((2 * (k : ℝ) + 1) / D) * legendreProj D u k t * shiftedLegendreOn D k ζ

/-- Definitional formula for `legendreTruncApprox`. -/
theorem legendreTruncApprox_def (D : ℝ) (l : ℕ) (u : ℝ → ℝ → ℝ) (ζ t : ℝ) :
    legendreTruncApprox D l u ζ t =
      ∑ k : Fin l, ((2 * (k : ℝ) + 1) / D) * legendreProj D u k t * shiftedLegendreOn D k ζ := by
  unfold legendreTruncApprox; rfl

/-- Continuity of `ζ ↦ legendreTruncApprox D l u ζ t` on `ℝ`. -/
theorem continuous_legendreTruncApprox (D : ℝ) (l : ℕ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    Continuous (fun ζ ↦ legendreTruncApprox D l u ζ t) :=
  continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_shiftedLegendreOn D k)

/-- Cross-term inner product between $u(\cdot, t)$ and its truncated Legendre approximation
`legendreTruncApprox`:
$$\int_0^D u(\zeta, t) \hat{u}_l(\zeta, t)\,d\zeta =
\sum_{k=0}^{l-1} \frac{2k+1}{D}\Omega_k(t)^2.$$ -/
theorem integral_mul_legendreTruncApprox {D : ℝ} (hD : 0 < D) (l : ℕ)
    {u : ℝ → ℝ → ℝ} {t : ℝ} (hu : ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D)) :
    ∫ ζ in (0 : ℝ)..D, u ζ t * legendreTruncApprox D l u ζ t =
      ∑ k : Fin l, ((2 * (k : ℝ) + 1) / D) * (legendreProj D u k t) ^ 2 := by
  have hu_uIcc : ContinuousOn (fun ζ ↦ u ζ t) (Set.uIcc 0 D) := by
    rwa [Set.uIcc_of_le hD.le]
  have hrew :
      (fun ζ : ℝ ↦ u ζ t * legendreTruncApprox D l u ζ t) =
        fun ζ : ℝ ↦
          ∑ k : Fin l,
            (((2 * (k : ℝ) + 1) / D) * legendreProj D u k t) *
              (shiftedLegendreOn D k ζ * u ζ t) := by
    ext ζ
    rw [legendreTruncApprox_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← legendreProj_def, sq, mul_assoc]
  · intro k _
    exact (((continuous_shiftedLegendreOn D k).continuousOn.mul hu_uIcc).const_mul
      _).intervalIntegrable

/-- Squared $L^2([0, D])$ norm of the truncated Legendre approximation `legendreTruncApprox`:
$$\int_0^D \hat{u}_l(\zeta, t)^2\,d\zeta = \sum_{k=0}^{l-1} \frac{2k+1}{D}\Omega_k(t)^2.$$ -/
theorem integral_legendreTruncApprox_sq {D : ℝ} (hD : 0 < D) (l : ℕ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    ∫ ζ in (0 : ℝ)..D, (legendreTruncApprox D l u ζ t) ^ 2 =
      ∑ k : Fin l, ((2 * (k : ℝ) + 1) / D) * (legendreProj D u k t) ^ 2 := by
  have hDne : D ≠ 0 := hD.ne'
  have hexp :
      (fun ζ : ℝ ↦ (legendreTruncApprox D l u ζ t) ^ 2) =
        fun ζ : ℝ ↦
          ∑ k : Fin l, ∑ j : Fin l,
            ((((2 * (k : ℝ) + 1) / D) * legendreProj D u k t) *
              (((2 * (j : ℝ) + 1) / D) * legendreProj D u j t)) *
              (shiftedLegendreOn D k ζ * shiftedLegendreOn D j ζ) := by
    ext ζ
    rw [legendreTruncApprox_def, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_shiftedLegendreOn_mul hD]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have h2k : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hDne, h2k]
      · intro j _ hjk
        have hne : (k : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hjk.symm
        simp [hne]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · intro j _
      exact (((continuous_shiftedLegendreOn D k).mul
        (continuous_shiftedLegendreOn D j)).const_mul _).intervalIntegrable 0 D
  · intro k _
    refine Continuous.intervalIntegrable ?_ 0 D
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul
        ((continuous_shiftedLegendreOn D k).mul (continuous_shiftedLegendreOn D j))

/-- Exact $L^2([0, D])$ Pythagorean residual identity for the order-$l$ Legendre projection:
$$\int_0^D \bigl(u(\zeta, t) - \hat{u}_l(\zeta, t)\bigr)^2\,d\zeta =
\int_0^D u(\zeta, t)^2\,d\zeta - \frac{1}{D}\Omega(t)^\top Q \Omega(t).$$ -/
theorem integral_sub_legendreTruncApprox_sq {D : ℝ} (hD : 0 < D) (l : ℕ)
    {u : ℝ → ℝ → ℝ} {t : ℝ} (hu : ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D)) :
    ∫ ζ in (0 : ℝ)..D, (u ζ t - legendreTruncApprox D l u ζ t) ^ 2 =
      (∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) -
        (1 / D) * dotProduct (legendreProjVec D l u t) (matrixQ l *ᵥ legendreProjVec D l u t) := by
  have hu_uIcc : ContinuousOn (fun ζ ↦ u ζ t) (Set.uIcc 0 D) := by
    rwa [Set.uIcc_of_le hD.le]
  have hint_u2 : IntervalIntegrable (fun ζ ↦ (u ζ t) ^ 2) volume 0 D :=
    (hu_uIcc.pow 2).intervalIntegrable
  have hint_cross :
      IntervalIntegrable (fun ζ ↦ 2 * (u ζ t * legendreTruncApprox D l u ζ t)) volume 0 D :=
    ((hu_uIcc.mul (continuous_legendreTruncApprox D l u t).continuousOn).const_mul
      2).intervalIntegrable
  have hint_approx2 :
      IntervalIntegrable (fun ζ ↦ (legendreTruncApprox D l u ζ t) ^ 2) volume 0 D :=
    ((continuous_legendreTruncApprox D l u t).pow 2).intervalIntegrable 0 D
  have hsq :
      (fun ζ : ℝ ↦ (u ζ t - legendreTruncApprox D l u ζ t) ^ 2) =
        fun ζ : ℝ ↦
          ((u ζ t) ^ 2 - 2 * (u ζ t * legendreTruncApprox D l u ζ t)) +
            (legendreTruncApprox D l u ζ t) ^ 2 := by
    ext ζ
    ring
  rw [hsq, intervalIntegral.integral_add (hint_u2.sub hint_cross) hint_approx2,
    intervalIntegral.integral_sub hint_u2 hint_cross,
    intervalIntegral.integral_const_mul,
    integral_mul_legendreTruncApprox hD l hu,
    integral_legendreTruncApprox_sq hD l u t,
    dotProduct_matrixQ_mulVec]
  ring

/-- **Bessel Inequality** for the shifted Legendre projection in matrix quadratic form: for $D > 0$
and any $u(\cdot, t)$ continuous on $[0, D]$,
$$\frac{1}{D}\Omega(t)^\top Q \Omega(t) \le \int_0^D u(\zeta, t)^2\,d\zeta.$$ -/
theorem legendre_orthogonality_ineq {D : ℝ} (hD : 0 < D) (l : ℕ)
    {u : ℝ → ℝ → ℝ} {t : ℝ} (hu : ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D)) :
    (1 / D) * dotProduct (legendreProjVec D l u t) (matrixQ l *ᵥ legendreProjVec D l u t) ≤
      ∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2 := by
  have hnonneg :
      0 ≤ ∫ ζ in (0 : ℝ)..D, (u ζ t - legendreTruncApprox D l u ζ t) ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun ζ _ ↦ sq_nonneg _
  rw [integral_sub_legendreTruncApprox_sq hD l hu] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Bessel Inequality** for the shifted Legendre projection in summation form:
$$\sum_{k=0}^{l-1} \frac{2k + 1}{D} \Omega_k(t)^2 \le \int_0^D u(\zeta, t)^2\,d\zeta.$$ -/
theorem sum_legendreProj_sq_le_integral_sq {D : ℝ} (hD : 0 < D) (l : ℕ)
    {u : ℝ → ℝ → ℝ} {t : ℝ} (hu : ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D)) :
    ∑ k : Fin l, ((2 * (k : ℝ) + 1) / D) * (legendreProj D u k t) ^ 2 ≤
      ∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2 := by
  rw [← dotProduct_matrixQ_mulVec]
  exact legendre_orthogonality_ineq hD l hu

end Papers.arxiv_2512_02579
