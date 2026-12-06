module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reference Element and General Polynomial Bases

Formalizes Section 2.1 (Equations (1)–(9)) of Dufresne-Piché and Nadarajah
(`arXiv:2510.15043v1`):

* Affine reference-to-physical element mappings $\Gamma_k : [x_k, x_{k+1}] \to [-1, 1]$ and
  $\Gamma_k^{-1} : [-1, 1] \to [x_k, x_{k+1}]$, with local normalized advection speed
  $\hat{a}_k = 2a / |\Omega_k|$.
* General degree-$p$ polynomial basis $\bm{\chi} = \{\chi_0, \dots, \chi_p\}$ on
  $\bar{\Omega} = [-1,1]$, mass matrix $\mathbf{M}$, differentiation matrix $\mathbf{D}$,
  boundary vectors $\mathbf{r}, \mathbf{l}$, positive definiteness of $\mathbf{M}$,
  Summation-By-Parts (SBP) identity
  $\mathbf{M}\mathbf{D} + (\mathbf{M}\mathbf{D})^T =
  \mathbf{r}\mathbf{r}^T - \mathbf{l}\mathbf{l}^T$,
  and basis-change transformation laws.

## Main declarations

* `ElementInterval`, `ElementInterval.toRef`, `ElementInterval.fromRef`,
  `ElementInterval.normalizedSpeed`.
* `PolyBasis`, `PolyBasis.massMatrix`, `PolyBasis.rightVec`, `PolyBasis.leftVec`,
  `PolyBasis.massMatrix_posDef`, `PolyBasis.massMatrix_mul_derivMatrix_sbp`,
  `PolyBasis.transform`, `PolyBasis.transform_massMatrix`.

## Source correspondence

* `paper.tex` (`sec:preliminaries`, Eqs. (2)–(13)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2510_15043

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous fun ξ => P.eval ξ := by
  rw [show (fun ξ => P.eval ξ) =
      fun ξ => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ξ ^ i from
    funext fun ξ => P.eval_eq_sum_range ξ]
  fun_prop

/-! ## Reference Element Mapping (Equations (2)–(6), (12)) -/

/-- A non-degenerate 1D mesh element $\Omega_k = [x_k, x_{k+1}]$ with $x_k < x_{k+1}$. -/
structure ElementInterval where
  /-- Left endpoint $x_k$. -/
  left : ℝ
  /-- Right endpoint $x_{k+1}$. -/
  right : ℝ
  /-- Non-degeneracy $x_k < x_{k+1}$. -/
  lt : left < right


namespace ElementInterval

attribute [nolint defsWithUnderscore] left right

/-- Element length $|\Omega_k| := x_{k+1} - x_k$. -/
@[expose, nolint defsWithUnderscore]
def length (I : ElementInterval) : ℝ := I.right - I.left

lemma length_def (I : ElementInterval) : I.length = I.right - I.left := rfl

lemma length_pos (I : ElementInterval) : 0 < I.length := sub_pos.mpr I.lt

lemma length_ne_zero (I : ElementInterval) : I.length ≠ 0 := I.length_pos.ne'

/-- Affine map $\Gamma_k(x) := 2\frac{x - x_k}{x_{k+1} - x_k} - 1$ from $\Omega_k$ to $[-1, 1]$
(Eq. 3). -/
@[expose, nolint defsWithUnderscore]
def toRef (I : ElementInterval) (x : ℝ) : ℝ :=
  2 * (x - I.left) / I.length - 1

lemma toRef_def (I : ElementInterval) (x : ℝ) :
    I.toRef x = 2 * (x - I.left) / I.length - 1 := rfl

/-- Inverse affine map $\Gamma_k^{-1}(\xi) := \frac{1 - \xi}{2} x_k + \frac{1 + \xi}{2} x_{k+1}$
(Eq. 4). -/
@[expose, nolint defsWithUnderscore]
def fromRef (I : ElementInterval) (ξ : ℝ) : ℝ :=
  (1 - ξ) / 2 * I.left + (1 + ξ) / 2 * I.right

lemma fromRef_def (I : ElementInterval) (ξ : ℝ) :
    I.fromRef ξ = (1 - ξ) / 2 * I.left + (1 + ξ) / 2 * I.right := rfl

@[simp]
lemma toRef_fromRef (I : ElementInterval) (ξ : ℝ) : I.toRef (I.fromRef ξ) = ξ := by
  have hL : I.right - I.left ≠ 0 := sub_ne_zero.mpr I.lt.ne'
  rw [toRef_def, fromRef_def, length_def]
  field_simp [hL]
  ring

@[simp]
lemma fromRef_toRef (I : ElementInterval) (x : ℝ) : I.fromRef (I.toRef x) = x := by
  have hL : I.right - I.left ≠ 0 := sub_ne_zero.mpr I.lt.ne'
  rw [toRef_def, fromRef_def, length_def]
  field_simp [hL]
  ring

@[simp]
lemma toRef_left (I : ElementInterval) : I.toRef I.left = -1 := by
  rw [toRef_def I]; ring

@[simp]
lemma toRef_right (I : ElementInterval) : I.toRef I.right = 1 := by
  have hL : I.right - I.left ≠ 0 := sub_ne_zero.mpr I.lt.ne'
  rw [toRef_def, length_def]
  field_simp [hL]
  ring

@[simp]
lemma fromRef_neg_one (I : ElementInterval) : I.fromRef (-1) = I.left := by
  rw [fromRef_def I]; ring

@[simp]
lemma fromRef_one (I : ElementInterval) : I.fromRef 1 = I.right := by
  rw [fromRef_def I]; ring

/-- Normalized advection speed $\hat{a}_k := 2a / |\Omega_k|$ (Eq. 12). -/
@[expose, nolint defsWithUnderscore]
def normalizedSpeed (I : ElementInterval) (a : ℝ) : ℝ :=
  2 * a / I.length

lemma normalizedSpeed_def (I : ElementInterval) (a : ℝ) :
    I.normalizedSpeed a = 2 * a / I.length := rfl

lemma half_length_mul_normalizedSpeed (I : ElementInterval) (a : ℝ) :
    (I.length / 2) * I.normalizedSpeed a = a := by
  have hL : I.length ≠ 0 := I.length_ne_zero
  rw [normalizedSpeed_def]
  field_simp [hL]

end ElementInterval

/-! ## General Polynomial Basis on $\bar{\Omega} = [-1, 1]$ (Equations (7)–(11)) -/

/-- A basis $\{\chi_0, \dots, \chi_p\}$ of $\mathcal{P}^p(\mathbb{R})$ equipped with its
differentiation matrix $\mathbf{D}$ satisfying $\chi_j' = \sum_{i=0}^p \mathbf{D}_{ij} \chi_i$. -/
structure PolyBasis (p : ℕ) where
  /-- Basis polynomials $\chi_0, \dots, \chi_p \in \mathbb{R}[X]$. -/
  poly : Fin (p + 1) → ℝ[X]
  /-- Degree bound $\deg(\chi_i) \le p$. -/
  degree_le : ∀ i, (poly i).natDegree ≤ p
  /-- Linear independence of $\{\chi_0, \dots, \chi_p\}$. -/
  linearIndependent : LinearIndependent ℝ poly
  /-- Differentiation matrix $\mathbf{D}$ with $\chi_j' = \sum_{i=0}^p \mathbf{D}_{ij} \chi_i$. -/
  derivMatrix : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ
  /-- Exact differentiation action in the basis. -/
  deriv_eq : ∀ j, Polynomial.derivative (poly j) = ∑ i, derivMatrix i j • poly i


namespace PolyBasis

attribute [nolint defsWithUnderscore] poly derivMatrix

/-- Elemental mass matrix $(\mathbf{M})_{ij} := \int_{-1}^{1} \chi_i(\xi)\chi_j(\xi)\,d\xi$
(Eq. 9). -/
@[expose, nolint defsWithUnderscore]
def massMatrix {p : ℕ} (B : PolyBasis p) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j => ∫ ξ in (-1 : ℝ)..1, (B.poly i).eval ξ * (B.poly j).eval ξ

lemma massMatrix_def {p : ℕ} (B : PolyBasis p) :
    B.massMatrix =
      Matrix.of fun i j => ∫ ξ in (-1 : ℝ)..1, (B.poly i).eval ξ * (B.poly j).eval ξ := rfl

@[simp]
lemma massMatrix_apply {p : ℕ} (B : PolyBasis p) (i j : Fin (p + 1)) :
    B.massMatrix i j = ∫ ξ in (-1 : ℝ)..1, (B.poly i).eval ξ * (B.poly j).eval ξ := rfl

/-- Right boundary evaluation vector $\mathbf{r}_i := \chi_i(1)$ (Section 2.2). -/
@[expose, nolint defsWithUnderscore]
def rightVec {p : ℕ} (B : PolyBasis p) : Fin (p + 1) → ℝ :=
  fun i => (B.poly i).eval 1

lemma rightVec_def {p : ℕ} (B : PolyBasis p) :
    B.rightVec = fun i => (B.poly i).eval 1 := rfl

@[simp]
lemma rightVec_apply {p : ℕ} (B : PolyBasis p) (i : Fin (p + 1)) :
    B.rightVec i = (B.poly i).eval 1 := rfl

/-- Left boundary evaluation vector $\mathbf{l}_i := \chi_i(-1)$ (Section 2.2). -/
@[expose, nolint defsWithUnderscore]
def leftVec {p : ℕ} (B : PolyBasis p) : Fin (p + 1) → ℝ :=
  fun i => (B.poly i).eval (-1)

lemma leftVec_def {p : ℕ} (B : PolyBasis p) :
    B.leftVec = fun i => (B.poly i).eval (-1) := rfl

@[simp]
lemma leftVec_apply {p : ℕ} (B : PolyBasis p) (i : Fin (p + 1)) :
    B.leftVec i = (B.poly i).eval (-1) := rfl

/-- Symmetry $\mathbf{M}^T = \mathbf{M}$ of the elemental mass matrix. -/
theorem massMatrix_isSymm {p : ℕ} (B : PolyBasis p) : B.massMatrix.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, B.massMatrix_apply, mul_comm]

/-- Quadratic form identity $\mathbf{v}^T \mathbf{M} \mathbf{v} =
$\int_{-1}^1 (\sum_i v_i \chi_i(\xi))^2\,d\xi$. -/
theorem quadForm_massMatrix_eq_integral {p : ℕ} (B : PolyBasis p) (v : Fin (p + 1) → ℝ) :
    star v ⬝ᵥ B.massMatrix.mulVec v =
      ∫ ξ in (-1 : ℝ)..1, ((∑ i, v i • B.poly i).eval ξ) ^ 2 := by
  have hint : ∀ i j : Fin (p + 1),
      IntervalIntegrable (fun ξ => (v i * (B.poly i).eval ξ) * (v j * (B.poly j).eval ξ))
        MeasureTheory.volume (-1) 1 := fun i j =>
    (((continuous_const.mul (continuous_poly_eval (B.poly i))).mul
      (continuous_const.mul (continuous_poly_eval (B.poly j))))).intervalIntegrable _ _
  have hsum :
      (∫ ξ in (-1 : ℝ)..1, ((∑ i, v i • B.poly i).eval ξ) ^ 2) =
        ∑ i, ∑ j, v i * v j * ∫ ξ in (-1 : ℝ)..1, (B.poly i).eval ξ * (B.poly j).eval ξ := by
    have heq :
        (fun ξ => ((∑ i, v i • B.poly i).eval ξ) ^ 2) =
          fun ξ => ∑ i, ∑ j, (v i * (B.poly i).eval ξ) * (v j * (B.poly j).eval ξ) := by
      ext ξ
      simp only [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [heq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => hint i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst :
          (fun ξ => (v i * (B.poly i).eval ξ) * (v j * (B.poly j).eval ξ)) =
            fun ξ => (v i * v j) * ((B.poly i).eval ξ * (B.poly j).eval ξ) := by
        ext ξ; ring
      rw [hconst, intervalIntegral.integral_const_mul]
    · intro i _
      exact (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_const.mul (continuous_poly_eval (B.poly i))).mul
          (continuous_const.mul (continuous_poly_eval (B.poly j)))).intervalIntegrable _ _
  rw [hsum]
  simp only [dotProduct, Matrix.mulVec, massMatrix_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Positive definiteness $\mathbf{M} \succ 0$ of the mass matrix for any linearly independent
polynomial basis. -/
theorem massMatrix_posDef {p : ℕ} (B : PolyBasis p) : B.massMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨B.massMatrix_isSymm, fun v hv => ?_⟩
  rw [B.quadForm_massMatrix_eq_integral]
  set P : ℝ[X] := ∑ i, v i • B.poly i
  have hP_ne : P ≠ 0 := by
    intro h0
    exact hv (funext (Fintype.linearIndependent_iff.mp B.linearIndependent v h0))
  have hcont : ContinuousOn (fun ξ => (P.eval ξ) ^ 2) (Set.Icc (-1 : ℝ) 1) :=
    ((continuous_poly_eval P).pow 2).continuousOn
  have hex : ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, 0 < (P.eval ξ) ^ 2 := by
    by_contra! hall
    have hroots : ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1, P.IsRoot ξ := by
      intro ξ hξ
      have hle := hall ξ hξ
      rw [Polynomial.IsRoot.def]
      nlinarith [sq_nonneg (P.eval ξ)]
    have hinf : Set.Infinite {ξ : ℝ | P.IsRoot ξ} :=
      (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hroots
    exact hP_ne (Polynomial.eq_zero_of_infinite_isRoot P hinf)
  rcases hex with ⟨ξ₀, hξ₀, hpos⟩
  exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont
    (fun ξ _ => sq_nonneg _) ⟨ξ₀, Set.Ioo_subset_Icc_self hξ₀, hpos⟩

/-- Summation-By-Parts (SBP) identity on $[-1, 1]$:
$\mathbf{M}\mathbf{D} + (\mathbf{M}\mathbf{D})^T =
\mathbf{r}\mathbf{r}^T - \mathbf{l}\mathbf{l}^T$. -/
theorem massMatrix_mul_derivMatrix_sbp {p : ℕ} (B : PolyBasis p) :
    B.massMatrix * B.derivMatrix + (B.massMatrix * B.derivMatrix)ᵀ =
      Matrix.vecMulVec B.rightVec B.rightVec - Matrix.vecMulVec B.leftVec B.leftVec := by
  ext i j
  have hMD : ∀ a b : Fin (p + 1),
      (B.massMatrix * B.derivMatrix) a b =
        ∫ ξ in (-1 : ℝ)..1, (B.poly a).eval ξ * (Polynomial.derivative (B.poly b)).eval ξ := by
    intro a b
    simp only [Matrix.mul_apply, massMatrix_apply]
    have hderiv :
        (fun ξ => (B.poly a).eval ξ * (Polynomial.derivative (B.poly b)).eval ξ) =
          fun ξ => ∑ k, (B.poly a).eval ξ * (B.poly k).eval ξ * B.derivMatrix k b := by
      ext ξ
      rw [B.deriv_eq b, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hderiv, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_mul_const]
    · intro k _
      exact (((continuous_poly_eval (B.poly a)).mul (continuous_poly_eval (B.poly k))).mul
        continuous_const).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun ξ => (B.poly i).eval ξ) (v := fun ξ => (B.poly j).eval ξ)
    (u' := fun ξ => (Polynomial.derivative (B.poly i)).eval ξ)
    (v' := fun ξ => (Polynomial.derivative (B.poly j)).eval ξ)
    (a := -1) (b := 1)
    (fun x _ => (B.poly i).hasDerivAt x)
    (fun x _ => (B.poly j).hasDerivAt x)
    ((continuous_poly_eval (Polynomial.derivative (B.poly i))).intervalIntegrable _ _)
    ((continuous_poly_eval (Polynomial.derivative (B.poly j))).intervalIntegrable _ _)
  have hcomm_int :
      (∫ x in (-1 : ℝ)..1, (Polynomial.derivative (B.poly i)).eval x * (B.poly j).eval x) =
        ∫ x in (-1 : ℝ)..1, (B.poly j).eval x * (Polynomial.derivative (B.poly i)).eval x := by
    refine intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [hcomm_int] at hibp
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, rightVec_apply, leftVec_apply, hMD]
  linarith [mul_comm ((B.poly j).eval 1) ((B.poly i).eval 1),
    mul_comm ((B.poly j).eval (-1)) ((B.poly i).eval (-1))]

/-- Change of polynomial basis $\tilde{\chi}_i = \sum_k T_{ik} \chi_k$ by an invertible matrix
$T \in \mathrm{GL}_{p+1}(\mathbb{R})$. -/
@[expose, nolint defsWithUnderscore]
def transform {p : ℕ} (B : PolyBasis p) (T : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hT : IsUnit T.det) : PolyBasis p where
  poly i := ∑ k, T i k • B.poly k
  degree_le i := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le p, fun k _ => ?_⟩
    exact le_trans (Polynomial.natDegree_smul_le _ _) (B.degree_le k)
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ k, (∑ i, c i * T i k) • B.poly k = 0 := by
      calc ∑ k, (∑ i, c i * T i k) • B.poly k
          = ∑ k, ∑ i, (c i * T i k) • B.poly k :=
              Finset.sum_congr rfl fun k _ => Finset.sum_smul
        _ = ∑ i, ∑ k, c i • (T i k • B.poly k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              rw [smul_smul]
        _ = ∑ i, c i • ∑ k, T i k • B.poly k :=
              Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
        _ = 0 := hc
    have hvec : Tᵀ.mulVec c = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have h0 := Fintype.linearIndependent_iff.mp B.linearIndependent _ hc' k
      simpa only [mul_comm] using h0
    have hdetT : IsUnit Tᵀ.det := by simpa [Matrix.det_transpose] using hT
    have hmul := congr_arg Tᵀ⁻¹.mulVec hvec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact fun i => congr_fun hmul i
  derivMatrix := T⁻¹ᵀ * B.derivMatrix * Tᵀ
  deriv_eq j := by
    calc Polynomial.derivative (∑ k, T j k • B.poly k)
        = ∑ k, T j k • Polynomial.derivative (B.poly k) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ => Polynomial.derivative_smul _ _
      _ = ∑ k, T j k • ∑ m, B.derivMatrix m k • B.poly m :=
            Finset.sum_congr rfl fun k _ => by rw [B.deriv_eq k]
      _ = ∑ m, (∑ k, B.derivMatrix m k * T j k) • B.poly m := by
            simp only [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
      _ = ∑ i, (T⁻¹ᵀ * B.derivMatrix * Tᵀ) i j • ∑ m, T i m • B.poly m := by
            simp only [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            calc (∑ k, B.derivMatrix m k * T j k) • B.poly m
                = (∑ i, (T⁻¹ᵀ * B.derivMatrix * Tᵀ) i j * T i m) • B.poly m := by
                    congr 1
                    have hentry :
                        ∑ i, (T⁻¹ᵀ * B.derivMatrix * Tᵀ) i j * T i m =
                          (Tᵀ * (T⁻¹ᵀ * B.derivMatrix * Tᵀ)) m j := by
                      simp only [Matrix.mul_apply, Matrix.transpose_apply]
                      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
                    rw [hentry, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
                      Matrix.nonsing_inv_mul _ hT, Matrix.transpose_one, Matrix.one_mul,
                      Matrix.mul_apply]
                    rfl
              _ = ∑ i, (T⁻¹ᵀ * B.derivMatrix * Tᵀ) i j • (T i m • B.poly m) := by
                    rw [Finset.sum_smul]
                    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm

lemma transform_derivMatrix {p : ℕ} (B : PolyBasis p)
    (T : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hT : IsUnit T.det) :
    (B.transform T hT).derivMatrix = T⁻¹ᵀ * B.derivMatrix * Tᵀ := rfl

theorem transform_massMatrix {p : ℕ} (B : PolyBasis p)
    (T : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hT : IsUnit T.det) :
    (B.transform T hT).massMatrix = T * B.massMatrix * Tᵀ := by
  ext i j
  simp only [massMatrix_apply, transform, Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Matrix.mul_apply, Matrix.transpose_apply]
  have hint : ∀ a b : Fin (p + 1),
      IntervalIntegrable (fun ξ => (T i a * (B.poly a).eval ξ) * (T j b * (B.poly b).eval ξ))
        MeasureTheory.volume (-1) 1 := fun a b =>
    ((continuous_const.mul (continuous_poly_eval (B.poly a))).mul
      (continuous_const.mul (continuous_poly_eval (B.poly b)))).intervalIntegrable _ _
  have heq :
      (fun ξ => (∑ a, T i a * (B.poly a).eval ξ) * (∑ b, T j b * (B.poly b).eval ξ)) =
        fun ξ => ∑ a, ∑ b, (T i a * (B.poly a).eval ξ) * (T j b * (B.poly b).eval ξ) := by
    ext ξ
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum
      (f := fun b ξ => (T i _ * (B.poly _).eval ξ) * (T j b * (B.poly b).eval ξ))
      (fun b _ => hint _ b)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst :
        (fun ξ => (T i a * (B.poly a).eval ξ) * (T j b * (B.poly b).eval ξ)) =
          fun ξ => (T i a * T j b) * ((B.poly a).eval ξ * (B.poly b).eval ξ) := by
      ext ξ; ring
    rw [hconst, intervalIntegral.integral_const_mul]; ring
  · intro a _
    exact (continuous_finsetSum Finset.univ fun b _ =>
      (continuous_const.mul (continuous_poly_eval (B.poly a))).mul
        (continuous_const.mul (continuous_poly_eval (B.poly b)))).intervalIntegrable _ _

theorem transform_rightVec {p : ℕ} (B : PolyBasis p)
    (T : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hT : IsUnit T.det) :
    (B.transform T hT).rightVec = T.mulVec B.rightVec := by
  ext i
  rw [B.rightVec_def]
  simp [transform, rightVec, Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum,
    Polynomial.smul_eq_C_mul]

theorem transform_leftVec {p : ℕ} (B : PolyBasis p)
    (T : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hT : IsUnit T.det) :
    (B.transform T hT).leftVec = T.mulVec B.leftVec := by
  ext i
  rw [B.leftVec_def]
  simp [transform, leftVec, Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum,
    Polynomial.smul_eq_C_mul]

end PolyBasis

end Papers.arxiv_2510_15043
