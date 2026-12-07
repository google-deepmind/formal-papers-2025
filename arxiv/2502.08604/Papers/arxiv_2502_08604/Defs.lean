module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Solutions to the Half-Wave Maps Equation

Core definitions and algebraic/analytic equivalences for rational solutions to the 1D Half-Wave
Maps (HWM) equation, formalized under standard Lean axioms following Gaspard Ohlmann,
"Scattering of Rational Solutions to the Half-Wave Maps Equation" (arXiv:2502.08604):
1. Complexified Pauli algebra `pauliC` (on `TauCeti.pauli`) and Euclidean spin norm `spinNorm`.
2. Rational spin/matrix ansatz, $\mathbb{S}^2$ constraint equivalences, canonical `poleVelocity`,
   single-soliton bound $|v_0| < 1$, and reality of $\sum_j \dot{x}_j$.
3. First-order spin/pole ODE equivalence, second-order Calogero–Moser pole ODE, and conservation
   of $\sum_j \dot{x}_j$ and $\sum_j \mathrm{Im}(x_j)$.
4. Explicit global Blaschke $N$-soliton traveling-wave solutions for all $N \in \mathbb{N}$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate
open Finset

/-! ### 1. Complexified Pauli Matrices and $\mathbb{C}^3$ Spin Algebra -/

/-- Embed a real 3-vector into $\mathbb{C}^3$ coordinatewise. -/
def vecReal (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (v i : ℂ)
theorem vecReal_def (v : Fin 3 → ℝ) : vecReal v = fun i ↦ (v i : ℂ) := rfl
@[simp] theorem vecReal_apply (v : Fin 3 → ℝ) (i : Fin 3) : vecReal v i = (v i : ℂ) := rfl
/-- Real part of a vector in $\mathbb{C}^3$, taken coordinatewise. -/
def vecRe (s : Fin 3 → ℂ) : Fin 3 → ℝ := fun i ↦ (s i).re
theorem vecRe_def (s : Fin 3 → ℂ) : vecRe s = fun i ↦ (s i).re := rfl
@[simp] theorem vecRe_apply (s : Fin 3 → ℂ) (i : Fin 3) : vecRe s i = (s i).re := rfl
/-- Imaginary part of a vector in $\mathbb{C}^3$, taken coordinatewise. -/
def vecIm (s : Fin 3 → ℂ) : Fin 3 → ℝ := fun i ↦ (s i).im
theorem vecIm_def (s : Fin 3 → ℂ) : vecIm s = fun i ↦ (s i).im := rfl
@[simp] theorem vecIm_apply (s : Fin 3 → ℂ) (i : Fin 3) : vecIm s i = (s i).im := rfl
/-- Coordinatewise complex conjugation on $\mathbb{C}^3$. -/
def vecConj (s : Fin 3 → ℂ) : Fin 3 → ℂ := fun i ↦ conj (s i)
theorem vecConj_def (s : Fin 3 → ℂ) : vecConj s = fun i ↦ conj (s i) := rfl
@[simp] theorem vecConj_apply (s : Fin 3 → ℂ) (i : Fin 3) : vecConj s i = conj (s i) := rfl
theorem vecConj_eq_star (s : Fin 3 → ℂ) : vecConj s = star s := rfl
@[simp] theorem vecRe_vecReal (v : Fin 3 → ℝ) : vecRe (vecReal v) = v := by ext i; simp
@[simp] theorem vecIm_vecReal (v : Fin 3 → ℝ) : vecIm (vecReal v) = 0 := by ext i; simp
@[simp] theorem vecConj_vecReal (v : Fin 3 → ℝ) : vecConj (vecReal v) = vecReal v := by ext i; simp
@[simp] theorem vecConj_vecConj (s : Fin 3 → ℂ) : vecConj (vecConj s) = s := by ext i; simp
@[simp] theorem vecConj_zero : vecConj 0 = 0 := by ext i; simp
@[simp] theorem vecConj_add (a b : Fin 3 → ℂ) : vecConj (a + b) = vecConj a + vecConj b :=
  funext fun _ ↦ map_add _ _ _
@[simp] theorem vecConj_neg (a : Fin 3 → ℂ) : vecConj (-a) = -vecConj a :=
  funext fun _ ↦ map_neg _ _
@[simp] theorem vecConj_sub (a b : Fin 3 → ℂ) : vecConj (a - b) = vecConj a - vecConj b :=
  funext fun _ ↦ map_sub _ _ _
@[simp] theorem vecConj_smul (c : ℂ) (a : Fin 3 → ℂ) :
    vecConj (c • a) = conj c • vecConj a := funext fun _ ↦ map_mul _ _ _
theorem vecReal_injective : Function.Injective vecReal :=
  fun _ _ h ↦ funext fun i ↦ Complex.ofReal_injective (congr_fun h i)
theorem eq_vecReal_add_I_smul (s : Fin 3 → ℂ) :
    s = vecReal (vecRe s) + Complex.I • vecReal (vecIm s) := funext fun i ↦ by
  simp only [Pi.add_apply, Pi.smul_apply, vecReal_apply, vecRe_apply, vecIm_apply, smul_eq_mul]
  rw [mul_comm, Complex.re_add_im]
theorem vecReal_dotProduct (u v : Fin 3 → ℝ) :
    dotProduct (vecReal u) (vecReal v) = ((dotProduct u v : ℝ) : ℂ) := by
  simp [dotProduct, Fin.sum_univ_three]
theorem vecReal_crossProduct (u v : Fin 3 → ℝ) :
    crossProduct (vecReal u) (vecReal v) = vecReal (crossProduct u v) := by
  ext i; fin_cases i <;> simp [cross_apply]
theorem star_dotProduct (a b : Fin 3 → ℂ) :
    conj (dotProduct a b) = dotProduct (vecConj a) (vecConj b) := by
  simp [dotProduct, Fin.sum_univ_three]
theorem vecConj_crossProduct (a b : Fin 3 → ℂ) :
    vecConj (crossProduct a b) = crossProduct (vecConj a) (vecConj b) := by
  ext i; fin_cases i <;> simp [cross_apply]
/-- Squared Euclidean $\ell^2$ norm on $\mathbb{C}^3$. -/
def spinNormSq (s : Fin 3 → ℂ) : ℝ := ∑ i : Fin 3, ‖s i‖ ^ 2
theorem spinNormSq_def (s : Fin 3 → ℂ) : spinNormSq s = ∑ i : Fin 3, ‖s i‖ ^ 2 := rfl
/-- Euclidean $\ell^2$ norm on $\mathbb{C}^3$. -/
def spinNorm (s : Fin 3 → ℂ) : ℝ := Real.sqrt (spinNormSq s)
theorem spinNorm_def (s : Fin 3 → ℂ) : spinNorm s = Real.sqrt (spinNormSq s) := rfl
theorem spinNormSq_nonneg (s : Fin 3 → ℂ) : 0 ≤ spinNormSq s := sum_nonneg fun _ _ ↦ sq_nonneg _
theorem spinNorm_nonneg (s : Fin 3 → ℂ) : 0 ≤ spinNorm s := Real.sqrt_nonneg _
@[simp] theorem spinNorm_sq (s : Fin 3 → ℂ) : spinNorm s ^ 2 = spinNormSq s :=
  Real.sq_sqrt (spinNormSq_nonneg s)
theorem spinNorm_eq_euclideanNorm (s : Fin 3 → ℂ) : spinNorm s = ‖WithLp.toLp 2 s‖ := by
  rw [spinNorm_def, spinNormSq_def, PiLp.norm_eq_of_L2]
theorem spinNormSq_eq_zero_iff (s : Fin 3 → ℂ) : spinNormSq s = 0 ↔ s = 0 := by
  rw [spinNormSq_def, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]
theorem spinNormSq_pos_iff (s : Fin 3 → ℂ) : 0 < spinNormSq s ↔ s ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, spinNormSq_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨spinNormSq_nonneg s, h⟩⟩
theorem spinNorm_eq_zero_iff (s : Fin 3 → ℂ) : spinNorm s = 0 ↔ s = 0 := by
  rw [spinNorm_def, Real.sqrt_eq_zero (spinNormSq_nonneg s), spinNormSq_eq_zero_iff]
theorem spinNorm_pos_iff (s : Fin 3 → ℂ) : 0 < spinNorm s ↔ s ≠ 0 := by
  rw [spinNorm_def, Real.sqrt_pos, spinNormSq_pos_iff]
@[simp] theorem spinNormSq_zero : spinNormSq 0 = 0 := by simp [spinNormSq_def]
@[simp] theorem spinNorm_zero : spinNorm 0 = 0 := by simp [spinNorm_def]
@[simp] theorem spinNormSq_neg (s : Fin 3 → ℂ) : spinNormSq (-s) = spinNormSq s := by
  simp [spinNormSq_def]
@[simp] theorem spinNorm_neg (s : Fin 3 → ℂ) : spinNorm (-s) = spinNorm s := by
  simp [spinNorm_def]
@[simp] theorem spinNormSq_conj (s : Fin 3 → ℂ) : spinNormSq (vecConj s) = spinNormSq s := by
  simp [spinNormSq_def]
@[simp] theorem spinNorm_conj (s : Fin 3 → ℂ) : spinNorm (vecConj s) = spinNorm s := by
  simp [spinNorm_def]
@[simp] theorem spinNormSq_smul (c : ℂ) (s : Fin 3 → ℂ) :
    spinNormSq (c • s) = ‖c‖ ^ 2 * spinNormSq s := by simp [spinNormSq_def, mul_pow, mul_sum]
@[simp] theorem spinNorm_smul (c : ℂ) (s : Fin 3 → ℂ) :
    spinNorm (c • s) = ‖c‖ * spinNorm s := by
  rw [spinNorm_def, spinNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]; rfl
theorem spinNorm_add_le (a b : Fin 3 → ℂ) : spinNorm (a + b) ≤ spinNorm a + spinNorm b := by
  simp only [spinNorm_eq_euclideanNorm]; exact norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
theorem spinNorm_sub_le (a b : Fin 3 → ℂ) : spinNorm (a - b) ≤ spinNorm a + spinNorm b := by
  simp only [spinNorm_eq_euclideanNorm]; exact norm_sub_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
theorem spinNormSq_vecReal (v : Fin 3 → ℝ) : spinNormSq (vecReal v) = dotProduct v v := by
  simp [spinNormSq_def, dotProduct, Fin.sum_univ_three, sq]
theorem dotProduct_vecConj_self (s : Fin 3 → ℂ) :
    dotProduct s (vecConj s) = (spinNormSq s : ℂ) := by
  simp only [dotProduct, spinNormSq_def, vecConj_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun i _ ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
theorem spinNormSq_eq_sum_re_im (s : Fin 3 → ℂ) :
    spinNormSq s = (∑ i : Fin 3, (s i).re ^ 2) + ∑ i : Fin 3, (s i).im ^ 2 := by
  rw [spinNormSq_def, ← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
theorem norm_dotProduct_le_spinNorm_mul (a b : Fin 3 → ℂ) :
    ‖dotProduct a b‖ ≤ spinNorm a * spinNorm b := by
  refine ((norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ ↦ norm_mul _ _)).trans ?_
  rw [← Real.sqrt_sq (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    spinNorm_def, spinNorm_def, ← Real.sqrt_mul (spinNormSq_nonneg a)]
  simpa only [spinNormSq_def] using Real.sqrt_le_sqrt <|
    sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3)) (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖)
theorem spinNormSq_crossProduct_add_norm_dotProduct_conj (a b : Fin 3 → ℂ) :
    spinNormSq (crossProduct a b) + ‖dotProduct a (vecConj b)‖ ^ 2 =
      spinNormSq a * spinNormSq b := Complex.ofReal_injective <| by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, ← dotProduct_vecConj_self,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, dotProduct, vecConj_apply, cross_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add,
    map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
theorem spinNorm_crossProduct_le (a b : Fin 3 → ℂ) :
    spinNorm (crossProduct a b) ≤ spinNorm a * spinNorm b := by
  rw [spinNorm_def, spinNorm_def, spinNorm_def, ← Real.sqrt_mul (spinNormSq_nonneg a)]
  have h0 : 0 ≤ ‖dotProduct a (vecConj b)‖ ^ 2 := sq_nonneg _
  exact Real.sqrt_le_sqrt (by nlinarith [spinNormSq_crossProduct_add_norm_dotProduct_conj a b])
theorem dotProduct_self_eq_zero_re_im {s : Fin 3 → ℂ} (hs : dotProduct s s = 0) :
    (∑ i : Fin 3, (s i).re ^ 2 = ∑ i : Fin 3, (s i).im ^ 2) ∧
    (∑ i : Fin 3, (s i).re * (s i).im = 0) ∧
    (spinNorm (vecReal (vecIm s)) = spinNorm s / Real.sqrt 2) := by
  have hre := congr_arg Complex.re hs; have him := congr_arg Complex.im hs
  simp only [dotProduct, Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.add_im,
    Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
  have h1 : ∑ i : Fin 3, (s i).re ^ 2 = ∑ i : Fin 3, (s i).im ^ 2 := by
    simp only [Fin.sum_univ_three]; linarith
  refine ⟨h1, by simp only [Fin.sum_univ_three]; linarith, ?_⟩
  have hsq : spinNormSq s = 2 * spinNormSq (vecReal (vecIm s)) := by
    rw [spinNormSq_eq_sum_re_im, h1, spinNormSq_vecReal]
    simp [dotProduct, Fin.sum_univ_three, sq, two_mul]
  rw [spinNorm_def, spinNorm_def, hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp
theorem spinNorm_crossProduct_conj_of_dotProduct_self_eq_zero {s : Fin 3 → ℂ}
    (hs : dotProduct s s = 0) : spinNorm (crossProduct s (vecConj s)) = spinNormSq s := by
  have h := spinNormSq_crossProduct_add_norm_dotProduct_conj s (vecConj s)
  rw [vecConj_vecConj, hs, norm_zero, zero_pow two_ne_zero, add_zero, spinNormSq_conj] at h
  rw [spinNorm_def, h, ← sq, Real.sqrt_sq (spinNormSq_nonneg s)]
theorem crossProduct_conj_dot_le {s : Fin 3 → ℂ} (m₀ : Fin 3 → ℝ) (hs : dotProduct s s = 0) :
    ‖dotProduct (crossProduct s (vecConj s)) (vecReal m₀)‖ ≤
      spinNormSq s * spinNorm (vecReal m₀) :=
  (norm_dotProduct_le_spinNorm_mul _ _).trans_eq <|
    by rw [spinNorm_crossProduct_conj_of_dotProduct_self_eq_zero hs]
/-- Complexified Pauli linear map $\mathbb{C}^3 \to \mathbb{C}^{2 \times 2}$ on `TauCeti.pauli`. -/
def pauliC : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun s := TauCeti.pauli (vecRe s) + Complex.I • TauCeti.pauli (vecIm s)
  map_add' s t := by ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring
  map_smul' c s := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.smul_apply, TauCeti.pauli_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, vecRe_apply, vecIm_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; apply Complex.ext <;> simp <;> ring)
theorem pauliC_def (s : Fin 3 → ℂ) :
    pauliC s = TauCeti.pauli (vecRe s) + Complex.I • TauCeti.pauli (vecIm s) := rfl
theorem pauliC_apply (s : Fin 3 → ℂ) :
    pauliC s = !![s 2, s 0 - Complex.I * s 1; s 0 + Complex.I * s 1, -s 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [pauliC_def, Matrix.add_apply, Matrix.smul_apply, TauCeti.pauli_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, vecRe_apply, vecIm_apply,
      smul_eq_mul]; apply Complex.ext <;> simp [sub_eq_add_neg, add_comm])
@[simp] theorem pauliC_vecReal (v : Fin 3 → ℝ) : pauliC (vecReal v) = TauCeti.pauli v := by
  simp [pauliC_def]
/-- Explicit inverse of `pauliC` on traceless $2 \times 2$ complex matrices. -/
def pauliCoordC : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun A := ![(A 1 0 + A 0 1) / 2, (A 1 0 - A 0 1) / (2 * Complex.I), (A 0 0 - A 1 1) / 2]
  map_add' A B := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by ext i; fin_cases i <;> simp <;> ring
theorem pauliCoordC_apply (A : Matrix (Fin 2) (Fin 2) ℂ) : pauliCoordC A =
    ![(A 1 0 + A 0 1) / 2, (A 1 0 - A 0 1) / (2 * Complex.I), (A 0 0 - A 1 1) / 2] := rfl
@[simp] theorem pauliCoordC_pauliC (s : Fin 3 → ℂ) : pauliCoordC (pauliC s) = s := by
  ext i; fin_cases i <;> simp [pauliCoordC_apply, pauliC_apply]; field_simp; ring
theorem pauliC_injective : Function.Injective pauliC :=
  Function.LeftInverse.injective pauliCoordC_pauliC
theorem pauliC_pauliCoordC {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    pauliC (pauliCoordC A) = A := by
  have hdiag : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [pauliC_apply, pauliCoordC_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
     first | linear_combination -hdiag / 2 | linear_combination hdiag / 2 | (field_simp; ring))
theorem pauliC_surjective_traceless {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    ∃ s, pauliC s = A := ⟨pauliCoordC A, pauliC_pauliCoordC htr⟩
@[simp] theorem pauliC_conjTranspose (s : Fin 3 → ℂ) : (pauliC s)ᴴ = pauliC (vecConj s) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliC_apply, Matrix.conjTranspose_apply, sub_eq_add_neg]
@[simp] theorem trace_pauliC (s : Fin 3 → ℂ) : (pauliC s).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, pauliC_apply]
theorem pauliC_mul_pauliC (s t : Fin 3 → ℂ) :
    pauliC s * pauliC t = (dotProduct s t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Complex.I • pauliC (crossProduct s t) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [pauliC_apply, dotProduct, cross_apply, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two]; ring_nf; simp only [Complex.I_sq]; ring)
theorem pauliC_mul_self (s : Fin 3 → ℂ) :
    pauliC s * pauliC s = (dotProduct s s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliC_mul_pauliC, cross_self, map_zero, smul_zero, add_zero]
theorem pauliC_sq (s : Fin 3 → ℂ) :
    pauliC s ^ 2 = (dotProduct s s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [sq, pauliC_mul_self]
theorem pauliC_crossProduct (s t : Fin 3 → ℂ) : pauliC (crossProduct s t) =
    (-Complex.I / 2) • (pauliC s * pauliC t - pauliC t * pauliC s) := by
  rw [pauliC_mul_pauliC, pauliC_mul_pauliC, dotProduct_comm t s, ← cross_anticomm s t, map_neg,
    smul_neg]; ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]
theorem trace_pauliC_mul (s t : Fin 3 → ℂ) :
    (pauliC s * pauliC t).trace = 2 * dotProduct s t := by
  rw [pauliC_mul_pauliC, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_pauliC,
    smul_zero, add_zero, Matrix.trace_one, Fintype.card_fin]; simp [mul_comm]
theorem pauliC_sq_eq_zero_iff (s : Fin 3 → ℂ) : pauliC s ^ 2 = 0 ↔ dotProduct s s = 0 := by
  rw [pauliC_sq]; exact ⟨fun h ↦ by simpa using congr_fun (congr_fun h 0) 0,
    fun h ↦ by rw [h, zero_smul]⟩
theorem pauliC_mul_pauliC_conjTranspose_trace (s : Fin 3 → ℂ) :
    (pauliC s * (pauliC s)ᴴ).trace = (2 * spinNormSq s : ℂ) := by
  rw [pauliC_conjTranspose, trace_pauliC_mul, dotProduct_vecConj_self]
private lemma pauliC_anticomm (s t : Fin 3 → ℂ) : pauliC s * pauliC t + pauliC t * pauliC s =
    (2 * dotProduct s t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliC_mul_pauliC, pauliC_mul_pauliC, dotProduct_comm t s, ← cross_anticomm s t, map_neg,
    smul_neg]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
theorem pauliC_mul_mul_pauliC_of_sq_zero {s : Fin 3 → ℂ} (hs : dotProduct s s = 0)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliC s * C * pauliC s = (pauliC s * C).trace • pauliC s := by
  obtain ⟨c, hc⟩ := pauliC_surjective_traceless (A := C - (C.trace / 2) • 1)
    (by simp [Matrix.trace_one, Fintype.card_fin])
  have hsq : pauliC s * pauliC s = 0 := by rw [pauliC_mul_self, hs, zero_smul]
  rw [eq_add_of_sub_eq hc.symm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hsq, smul_zero, add_zero, Matrix.trace_add, Matrix.trace_smul, trace_pauliC,
    smul_zero, add_zero, trace_pauliC_mul, eq_sub_of_add_eq (pauliC_anticomm s c), Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hsq, Matrix.mul_zero, sub_zero]

/-! ### 2. Rational Ansatz, Constraints, and Half-Wave Maps PDE -/

variable {N : ℕ}
section
variable (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
/-- Negative-frequency (upper-half-plane pole) rational spin sum. -/
def ratSolNeg (z : ℂ) : Fin 3 → ℂ := ∑ j : Fin N, ((z - x j)⁻¹) • s j
theorem ratSolNeg_def (z : ℂ) : ratSolNeg s x z = ∑ j : Fin N, ((z - x j)⁻¹) • s j := rfl
/-- Rational ansatz for the spin vector $\mathbf{m}(u) \in \mathbb{C}^3$ at $u \in \mathbb{R}$. -/
def ratSolSpin (u : ℝ) : Fin 3 → ℂ :=
  vecReal m₀ + ratSolNeg s x u + ratSolNeg (fun j ↦ vecConj (s j)) (fun j ↦ conj (x j)) u
theorem ratSolSpin_def (u : ℝ) : ratSolSpin m₀ s x u = vecReal m₀ + ratSolNeg s x u +
    ratSolNeg (fun j ↦ vecConj (s j)) (fun j ↦ conj (x j)) u := rfl
/-- Real-valued form of the rational spin ansatz. -/
def ratSolSpinReal (u : ℝ) : Fin 3 → ℝ := vecRe (ratSolSpin m₀ s x u)
theorem ratSolSpinReal_def (u : ℝ) : ratSolSpinReal m₀ s x u = vecRe (ratSolSpin m₀ s x u) := rfl
theorem vecConj_ratSolNeg (z : ℂ) : vecConj (ratSolNeg s x z) =
    ratSolNeg (fun j ↦ vecConj (s j)) (fun j ↦ conj (x j)) (conj z) := by
  ext i; simp [ratSolNeg_def, Finset.sum_apply, map_sum]
theorem vecConj_ratSolSpin (u : ℝ) : vecConj (ratSolSpin m₀ s x u) = ratSolSpin m₀ s x u := by
  rw [ratSolSpin_def, vecConj_add, vecConj_add, vecConj_vecReal, vecConj_ratSolNeg,
    vecConj_ratSolNeg]
  simp only [Complex.conj_ofReal, vecConj_vecConj, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; abel
theorem ratSolSpin_eq_vecReal (u : ℝ) :
    ratSolSpin m₀ s x u = vecReal (ratSolSpinReal m₀ s x u) :=
  funext fun i ↦ (Complex.conj_eq_iff_re.mp (congr_fun (vecConj_ratSolSpin m₀ s x u) i)).symm
/-- Regular part of the rational spin field at the pole $x_j$. -/
def spinFieldAt (j : Fin N) : Fin 3 → ℂ :=
  vecReal m₀ + ∑ k ∈ univ.erase j, ((x j - x k)⁻¹) • s k +
    ∑ k : Fin N, ((x j - conj (x k))⁻¹) • vecConj (s k)
theorem spinFieldAt_def (j : Fin N) : spinFieldAt m₀ s x j = vecReal m₀ +
    ∑ k ∈ univ.erase j, ((x j - x k)⁻¹) • s k +
    ∑ k : Fin N, ((x j - conj (x k))⁻¹) • vecConj (s k) := rfl
/-- Algebraic constraints for a rational spin configuration to take values in $\mathbb{S}^2$. -/
def SatisfiesConstraints : Prop :=
  dotProduct m₀ m₀ = 1 ∧ (∀ j, 0 < (x j).im) ∧ Function.Injective x ∧
    (∀ j, dotProduct (s j) (s j) = 0) ∧ (∀ j, dotProduct (s j) (spinFieldAt m₀ s x j) = 0)
theorem satisfiesConstraints_def : SatisfiesConstraints m₀ s x ↔ dotProduct m₀ m₀ = 1 ∧
    (∀ j, 0 < (x j).im) ∧ Function.Injective x ∧ (∀ j, dotProduct (s j) (s j) = 0) ∧
    (∀ j, dotProduct (s j) (spinFieldAt m₀ s x j) = 0) := Iff.rfl
end
section
variable (m₀ : Fin 3 → ℝ) (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin N → ℂ)
/-- Negative-frequency (upper-half-plane pole) rational matrix sum. -/
def ratSolMatrixNeg (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ j : Fin N, ((z - x j)⁻¹) • A j
theorem ratSolMatrixNeg_def (z : ℂ) :
    ratSolMatrixNeg A x z = ∑ j : Fin N, ((z - x j)⁻¹) • A j := rfl
/-- Rational ansatz in the $2 \times 2$ matrix formulation. -/
def ratSolMatrix (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli m₀ + ratSolMatrixNeg A x u +
    ratSolMatrixNeg (fun j ↦ (A j)ᴴ) (fun j ↦ conj (x j)) u
theorem ratSolMatrix_def (u : ℝ) : ratSolMatrix m₀ A x u = TauCeti.pauli m₀ +
    ratSolMatrixNeg A x u + ratSolMatrixNeg (fun j ↦ (A j)ᴴ) (fun j ↦ conj (x j)) u := rfl
/-- Regular part of the rational matrix field $B_j$ at the pole $x_j$. -/
def matrixFieldAt (j : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli m₀ + ∑ k ∈ univ.erase j, ((x j - x k)⁻¹) • A k +
    ∑ k : Fin N, ((x j - conj (x k))⁻¹) • (A k)ᴴ
theorem matrixFieldAt_def (j : Fin N) : matrixFieldAt m₀ A x j = TauCeti.pauli m₀ +
    ∑ k ∈ univ.erase j, ((x j - x k)⁻¹) • A k +
    ∑ k : Fin N, ((x j - conj (x k))⁻¹) • (A k)ᴴ := rfl
/-- Matrix-form algebraic constraints for a rational $2 \times 2$ configuration. -/
def SatisfiesMatrixConstraints : Prop :=
  dotProduct m₀ m₀ = 1 ∧ (∀ j, 0 < (x j).im) ∧ Function.Injective x ∧ (∀ j, (A j).trace = 0) ∧
    (∀ j, A j ^ 2 = 0) ∧ (∀ j, A j * matrixFieldAt m₀ A x j + matrixFieldAt m₀ A x j * A j = 0)
theorem satisfiesMatrixConstraints_def : SatisfiesMatrixConstraints m₀ A x ↔
    dotProduct m₀ m₀ = 1 ∧ (∀ j, 0 < (x j).im) ∧ Function.Injective x ∧ (∀ j, (A j).trace = 0) ∧
    (∀ j, A j ^ 2 = 0) ∧
    (∀ j, A j * matrixFieldAt m₀ A x j + matrixFieldAt m₀ A x j * A j = 0) := Iff.rfl
end
section
variable (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
theorem pauliC_ratSolNeg (z : ℂ) :
    pauliC (ratSolNeg s x z) = ratSolMatrixNeg (fun j ↦ pauliC (s j)) x z := by
  simp [ratSolNeg_def, ratSolMatrixNeg_def, map_sum, map_smul]
theorem pauliC_ratSolSpin (u : ℝ) :
    pauliC (ratSolSpin m₀ s x u) = ratSolMatrix m₀ (fun j ↦ pauliC (s j)) x u := by
  simp [ratSolSpin_def, ratSolMatrix_def, pauliC_ratSolNeg]
theorem pauliC_spinFieldAt (j : Fin N) :
    pauliC (spinFieldAt m₀ s x j) = matrixFieldAt m₀ (fun k ↦ pauliC (s k)) x j := by
  simp [spinFieldAt_def, matrixFieldAt_def, map_sum, map_smul]
theorem satisfiesConstraints_iff_matrix :
    SatisfiesConstraints m₀ s x ↔ SatisfiesMatrixConstraints m₀ (fun j ↦ pauliC (s j)) x := by
  simp only [satisfiesConstraints_def, satisfiesMatrixConstraints_def, trace_pauliC, implies_true,
    true_and, pauliC_sq_eq_zero_iff, ← pauliC_spinFieldAt, pauliC_anticomm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun j ↦
      ⟨fun h ↦ by rw [h, mul_zero, zero_smul], fun h ↦ by simpa using congr_fun (congr_fun h 0) 0⟩
end
private abbrev fullPoles (x : Fin N → ℂ) : Fin N ⊕ Fin N → ℂ := Sum.elim x (fun j ↦ conj (x j))
private abbrev fullSpins (s : Fin N → Fin 3 → ℂ) : Fin N ⊕ Fin N → Fin 3 → ℂ :=
  Sum.elim s (fun j ↦ vecConj (s j))
private lemma sum_erase_swap {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (U : Finset ι) (f : ι → ι → M) :
    (∑ a ∈ U, ∑ b ∈ U.erase a, f a b) = ∑ a ∈ U, ∑ b ∈ U.erase a, f b a := by
  have h : ∀ g : ι → ι → M, (∑ a ∈ U, ∑ b ∈ U.erase a, g a b) =
      ∑ a ∈ U, ∑ b ∈ U, if b ≠ a then g a b else 0 := fun g ↦ sum_congr rfl fun a _ ↦ by
    rw [← sum_filter]; exact sum_congr (by ext b; simp [mem_erase, and_comm]) fun _ _ ↦ rfl
  rw [h f, h (fun a b ↦ f b a), sum_comm]; exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
    by by_cases hab : a = b <;> simp [hab, eq_comm]
private lemma pole_ne_conj {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im) (j k : Fin N) :
    x j ≠ conj (x k) :=
  fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith [him j, him k]
private lemma pole_ne_ofReal {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im) (u : ℝ) (j : Fin N) :
    (u : ℂ) ≠ x j := fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith [him j]
private lemma conj_pole_ne_ofReal {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im) (u : ℝ) (j : Fin N) :
    (u : ℂ) ≠ conj (x j) :=
  fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith [him j]
private lemma fullPoles_injective {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im)
    (hinj : Function.Injective x) : Function.Injective (fullPoles x) := by
  rintro (j | j) (k | k) h
  exacts [congr_arg Sum.inl (hinj h), (pole_ne_conj him j k h).elim,
    (pole_ne_conj him k j h.symm).elim, congr_arg Sum.inr (hinj ((starRingEnd ℂ).injective h))]
private lemma fullPoles_im_ne_zero {x : Fin N → ℂ} (him : ∀ j, 0 < (x j).im) :
    ∀ a, (fullPoles x a).im ≠ 0 :=
  Sum.rec (fun j ↦ ne_of_gt (him j)) (fun j ↦ by simp; linarith [him j])
private lemma sum_erase_inl {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommGroup M] (f : α ⊕ β → M) (j : α) : ∑ b ∈ univ.erase (Sum.inl j), f b =
      (∑ k ∈ univ.erase j, f (Sum.inl k)) + ∑ k : β, f (Sum.inr k) := by
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sum_type, add_sub_right_comm,
    ← sum_erase_eq_sub (mem_univ j)]
private lemma sum_erase_inr {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommGroup M] (f : α ⊕ β → M) (j : β) : ∑ b ∈ univ.erase (Sum.inr j), f b =
      (∑ k : α, f (Sum.inl k)) + ∑ k ∈ univ.erase j, f (Sum.inr k) := by
  rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sum_type, add_sub_assoc,
    ← sum_erase_eq_sub (mem_univ j)]
private lemma fullFieldAt_inl (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (j : Fin N) :
    vecReal m₀ + ∑ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N),
      ((fullPoles x (Sum.inl j) - fullPoles x b)⁻¹) • fullSpins s b =
        spinFieldAt m₀ s x j := by
  rw [spinFieldAt_def, sum_erase_inl, add_assoc]; rfl
private lemma fullFieldAt_inr (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (j : Fin N) :
    vecReal m₀ + ∑ b ∈ univ.erase (Sum.inr j : Fin N ⊕ Fin N),
      ((fullPoles x (Sum.inr j) - fullPoles x b)⁻¹) • fullSpins s b =
        vecConj (spinFieldAt m₀ s x j) := by
  rw [sum_erase_inr]; ext r
  simp only [spinFieldAt_def, Pi.add_apply, Finset.sum_apply, vecConj_apply, map_add, map_sum,
    Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, vecReal_apply, Complex.conj_ofReal,
    fullPoles, fullSpins, Sum.elim_inl, Sum.elim_inr, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; abel
private lemma rational_pole_coeffs_eq_zero {ι : Type*} [Fintype ι] {p : ι → ℂ}
    (hp_inj : Function.Injective p) (hp_im : ∀ i, (p i).im ≠ 0) (c₁ c₂ : ι → ℂ)
    (hsum : ∀ u : ℝ, ∑ i : ι, (c₁ i / ((u : ℂ) - p i) + c₂ i / ((u : ℂ) - p i) ^ 2) = 0) :
    ∀ i, c₁ i = 0 ∧ c₂ i = 0 := by
  classical
  let L k : Polynomial ℂ := Polynomial.X - Polynomial.C (p k)
  let P : Polynomial ℂ :=
    ∑ i : ι, (Polynomial.C (c₁ i) * L i + Polynomial.C (c₂ i)) * ∏ k ∈ univ.erase i, L k ^ 2
  have hP_eval : ∀ z : ℂ, P.eval z =
      ∑ i : ι, (c₁ i * (z - p i) + c₂ i) * ∏ k ∈ univ.erase i, (z - p k) ^ 2 := fun z ↦ by
    change (Polynomial.evalRingHom z) P = _
    simp only [P, L, map_sum, map_prod, map_mul, map_add, map_sub, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hP_zero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
    (Set.infinite_univ.image Complex.ofReal_injective.injOn).mono <| by
    rintro _ ⟨u, -, rfl⟩; change P.eval (u : ℂ) = 0; rw [hP_eval]
    rw [sum_congr rfl fun i _ ↦ show (c₁ i * ((u : ℂ) - p i) + c₂ i) *
          ∏ k ∈ univ.erase i, ((u : ℂ) - p k) ^ 2 = (c₁ i / ((u : ℂ) - p i) +
          c₂ i / ((u : ℂ) - p i) ^ 2) * ∏ k : ι, ((u : ℂ) - p k) ^ 2 by
        rw [← mul_prod_erase univ (fun k ↦ ((u : ℂ) - p k) ^ 2) (mem_univ i)]
        have : (u : ℂ) - p i ≠ 0 :=
          fun h ↦ hp_im i <| by simpa using (congr_arg Complex.im h).symm
        field_simp, ← sum_mul, hsum u, zero_mul]
  have hpick : ∀ (f : ι → ℂ) (e : ℕ), e ≠ 0 → ∀ m : ι,
      (∑ i : ι, f i * ∏ k ∈ univ.erase i, (p m - p k) ^ e) = 0 → f m = 0 := fun f e he m h ↦ by
    rw [sum_eq_single m (fun i _ him ↦ by
        rw [prod_eq_zero (mem_erase.mpr ⟨him.symm, mem_univ m⟩) (by simp [he]), mul_zero])
      (fun hm ↦ (hm (mem_univ m)).elim)] at h
    exact (mul_eq_zero.mp h).resolve_right <| prod_ne_zero_iff.mpr fun k hk ↦
      pow_ne_zero e (sub_ne_zero.mpr fun h0 ↦ ne_of_mem_erase hk (hp_inj h0.symm))
  have hc₂ : ∀ m : ι, c₂ m = 0 := fun m ↦ by
    simpa only [sub_self, mul_zero, zero_add] using hpick (fun i ↦ c₁ i * (p m - p i) + c₂ i) 2
      two_ne_zero m (by rw [← hP_eval, hP_zero, Polynomial.eval_zero])
  have hQ_zero : (∑ i : ι, Polynomial.C (c₁ i) * ∏ k ∈ univ.erase i, L k) = 0 :=
    (mul_eq_zero.mp (show (∏ k : ι, L k) *
        ∑ i : ι, Polynomial.C (c₁ i) * ∏ k ∈ univ.erase i, L k = 0 by
      rw [mul_sum, ← hP_zero]; refine sum_congr rfl fun i _ ↦ ?_
      rw [hc₂ i, map_zero, add_zero, prod_pow]
      linear_combination -(Polynomial.C (c₁ i) * ∏ k ∈ univ.erase i, L k) *
        (mul_prod_erase univ L (mem_univ i)))).resolve_left
      (prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (p k))
  exact fun m ↦ ⟨hpick c₁ 1 one_ne_zero m <| by
    simpa only [L, map_sum, map_prod, map_mul, map_sub, map_zero, pow_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] using
      congr_arg (Polynomial.evalRingHom (p m)) hQ_zero, hc₂ m⟩
private lemma partial_frac_simple {z a b : ℂ} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    (z - a)⁻¹ * (z - b)⁻¹ = (a - b)⁻¹ * ((z - a)⁻¹ - (z - b)⁻¹) := by
  have := sub_ne_zero.mpr hab; have := sub_ne_zero.mpr hza; have := sub_ne_zero.mpr hzb
  field_simp; ring
private lemma partial_frac_double {z a b : ℂ} (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    (z - b)⁻¹ * ((z - a) ^ 2)⁻¹ =
      (a - b)⁻¹ * ((z - a) ^ 2)⁻¹ + ((a - b) ^ 2)⁻¹ * ((z - b)⁻¹ - (z - a)⁻¹) := by
  have := sub_ne_zero.mpr hab; have := sub_ne_zero.mpr hza; have := sub_ne_zero.mpr hzb
  field_simp; ring
private lemma ratSolSpin_dot_self_sub (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (him : ∀ j, 0 < (x j).im) (hinj : Function.Injective x) (u : ℝ) :
    dotProduct (ratSolSpin m₀ s x u) (ratSolSpin m₀ s x u) - ((dotProduct m₀ m₀ : ℝ) : ℂ) =
      ∑ j : Fin N, (2 * dotProduct (s j) (spinFieldAt m₀ s x j) / ((u : ℂ) - x j) +
        dotProduct (s j) (s j) / ((u : ℂ) - x j) ^ 2) +
      ∑ j : Fin N, (2 * conj (dotProduct (s j) (spinFieldAt m₀ s x j)) / ((u : ℂ) - conj (x j)) +
        conj (dotProduct (s j) (s j)) / ((u : ℂ) - conj (x j)) ^ 2) := by
  let p := fullPoles x; let w := fullSpins s; let q a := ((u : ℂ) - p a)⁻¹
  let R := ∑ a, q a • w a; have hp_inj := fullPoles_injective him hinj
  have hp_ne : ∀ a, (u : ℂ) ≠ p a := Sum.rec (pole_ne_ofReal him u) (conj_pole_ne_ofReal him u)
  have hcross : dotProduct (vecReal m₀) R + dotProduct R (vecReal m₀) =
      ∑ a, 2 * dotProduct (w a) (vecReal m₀) * q a := by
    rw [dotProduct_comm (vecReal m₀), ← two_mul, sum_dotProduct, mul_sum]
    exact sum_congr rfl fun a _ ↦ by rw [smul_dotProduct, smul_eq_mul]; ring
  have hRR : dotProduct R R = ∑ a, (dotProduct (w a) (w a) * q a ^ 2 +
      2 * dotProduct (w a) (∑ b ∈ univ.erase a, ((p a - p b)⁻¹) • w b) * q a) := by
    rw [sum_dotProduct, sum_congr rfl fun a _ ↦ show dotProduct (q a • w a) R =
        dotProduct (w a) (w a) * q a ^ 2 + ∑ b ∈ univ.erase a,
          ((p a - p b)⁻¹ * dotProduct (w a) (w b) * q a -
           (p a - p b)⁻¹ * dotProduct (w a) (w b) * q b) by
      rw [dotProduct_sum, ← add_sum_erase _ _ (mem_univ a)]; congr 1
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      · exact sum_congr rfl fun b hb ↦ by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            partial_frac_simple (fun h ↦ ne_of_mem_erase hb (hp_inj h).symm) (hp_ne a) (hp_ne b)]
          ring]
    simp_rw [sum_add_distrib, sum_sub_distrib]; congr 1
    rw [sum_erase_swap univ (fun a b ↦ (p a - p b)⁻¹ * dotProduct (w a) (w b) * q b),
      ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ by
      rw [dotProduct_sum, mul_sum, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ ↦ by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (w b) (w a), ← neg_sub (p a) (p b),
          inv_neg]; ring
  rw [show ratSolSpin m₀ s x u = vecReal m₀ + R from by
      dsimp only [ratSolSpin, ratSolNeg, R, p, w, q, fullPoles, fullSpins]
      rw [Fintype.sum_sum_type, add_assoc]; simp only [Sum.elim_inl, Sum.elim_inr],
    add_dotProduct, dotProduct_add, dotProduct_add, vecReal_dotProduct,
    show ∀ A B C D : ℂ, A + B + (C + D) - A = (B + C) + D from fun _ _ _ _ ↦ by ring,
    hcross, hRR, ← sum_add_distrib, sum_congr rfl fun a _ ↦ show
      2 * dotProduct (w a) (vecReal m₀) * q a + (dotProduct (w a) (w a) * q a ^ 2 +
        2 * dotProduct (w a) (∑ b ∈ univ.erase a, ((p a - p b)⁻¹) • w b) * q a) =
      2 * dotProduct (w a) (vecReal m₀ + ∑ b ∈ univ.erase a, ((p a - p b)⁻¹) • w b) /
        ((u : ℂ) - p a) + dotProduct (w a) (w a) / ((u : ℂ) - p a) ^ 2 by
      rw [dotProduct_add, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
      change _ = _ * q a + _ * q a ^ 2; ring, Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun j _ ↦ by dsimp only [p, w]; rw [fullFieldAt_inl]; rfl
  · exact sum_congr rfl fun j _ ↦ by
      dsimp only [p, w]; rw [fullFieldAt_inr]; simp only [fullPoles, fullSpins, Sum.elim_inr,
        ← star_dotProduct]
theorem satisfiesConstraints_iff_sphere {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    (hm₀ : dotProduct m₀ m₀ = 1) (him : ∀ j, 0 < (x j).im) (hinj : Function.Injective x) :
    (∀ j, dotProduct (s j) (s j) = 0 ∧ dotProduct (s j) (spinFieldAt m₀ s x j) = 0) ↔
      (∀ u : ℝ, dotProduct (ratSolSpin m₀ s x u) (ratSolSpin m₀ s x u) = 1) := by
  refine ⟨fun h u ↦ ?_, fun hsphere j ↦ ?_⟩
  · have hsub := ratSolSpin_dot_self_sub m₀ s x him hinj u; rw [hm₀, Complex.ofReal_one] at hsub
    simp only [fun j ↦ (h j).1, fun j ↦ (h j).2, mul_zero, zero_div, map_zero, add_zero,
      sum_const_zero] at hsub; exact sub_eq_zero.mp hsub
  · obtain ⟨h1, h2⟩ := rational_pole_coeffs_eq_zero (fullPoles_injective him hinj)
      (fullPoles_im_ne_zero him)
      (Sum.elim (fun k ↦ 2 * dotProduct (s k) (spinFieldAt m₀ s x k))
        (fun k ↦ 2 * conj (dotProduct (s k) (spinFieldAt m₀ s x k))))
      (Sum.elim (fun k ↦ dotProduct (s k) (s k)) (fun k ↦ conj (dotProduct (s k) (s k))))
      (fun u ↦ by
        rw [Fintype.sum_sum_type]; have hsub := ratSolSpin_dot_self_sub m₀ s x him hinj u
        rw [hsphere u, hm₀, Complex.ofReal_one, sub_self] at hsub
        simpa only [Sum.elim_inl, Sum.elim_inr] using hsub.symm) (Sum.inl j)
    exact ⟨h2, (mul_eq_zero.mp h1).resolve_left two_ne_zero⟩
theorem satisfiesConstraints_iff_ratSolMatrix_sq_eq_one {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ}
    {x : Fin N → ℂ} (hm₀ : dotProduct m₀ m₀ = 1) (him : ∀ j, 0 < (x j).im)
    (hinj : Function.Injective x) :
    (∀ j, dotProduct (s j) (s j) = 0 ∧ dotProduct (s j) (spinFieldAt m₀ s x j) = 0) ↔
      (∀ u : ℝ, ratSolMatrix m₀ (fun j ↦ pauliC (s j)) x u ^ 2 = 1) := by
  rw [satisfiesConstraints_iff_sphere hm₀ him hinj]
  refine forall_congr' fun u ↦ ?_; rw [← pauliC_ratSolSpin, pauliC_sq]
  exact ⟨fun h ↦ by rw [h, one_smul], fun h ↦ by simpa using congr_fun (congr_fun h 0) 0⟩
/-- Canonical pole velocity $\dot{x}_j$ determined by the spins and pole locations. -/
def poleVelocity (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (j : Fin N) : ℂ :=
  (-Complex.I / (spinNormSq (s j) : ℂ)) *
    dotProduct (crossProduct (s j) (vecConj (s j))) (spinFieldAt m₀ s x j)
theorem poleVelocity_def (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (j : Fin N) :
    poleVelocity m₀ s x j = (-Complex.I / (spinNormSq (s j) : ℂ)) *
      dotProduct (crossProduct (s j) (vecConj (s j))) (spinFieldAt m₀ s x j) := rfl
section
variable {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ} {j : Fin N}
theorem poleVelocity_smul_pauliC_eq_mul (hss : dotProduct (s j) (s j) = 0) (hsne : s j ≠ 0)
    (hsb : dotProduct (s j) (spinFieldAt m₀ s x j) = 0) :
    poleVelocity m₀ s x j • pauliC (s j) =
      pauliC (s j) * matrixFieldAt m₀ (fun k ↦ pauliC (s k)) x j := by
  let u := s j; let b := spinFieldAt m₀ s x j
  have hns_ne : (spinNormSq u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt ((spinNormSq_pos_iff u).mpr hsne))
  have hanti : pauliC u * pauliC b = -(pauliC b * pauliC u) :=
    eq_neg_of_add_eq_zero_left <| by rw [pauliC_anticomm, hsb, mul_zero, zero_smul]
  have htr : (pauliC u * ((pauliC u)ᴴ * pauliC b)).trace =
      (2 * Complex.I) * dotProduct (crossProduct u (vecConj u)) b := by
    rw [← Matrix.mul_assoc, pauliC_conjTranspose, pauliC_mul_pauliC, Matrix.add_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, trace_pauliC, smul_zero, zero_add, trace_pauliC_mul, smul_eq_mul]; ring
  rw [← pauliC_spinFieldAt]
  apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (mul_ne_zero two_ne_zero hns_ne)
  calc (2 * (spinNormSq u : ℂ)) • (poleVelocity m₀ s x j • pauliC u)
      = (-((2 * Complex.I) * dotProduct (crossProduct u (vecConj u)) b)) • pauliC u := by
        rw [smul_smul, poleVelocity_def]; congr 1
        change (2 * (spinNormSq u : ℂ)) * ((-Complex.I / (spinNormSq u : ℂ)) * _) = _
        field_simp [hns_ne]; rfl
    _ = -(pauliC u * ((pauliC u)ᴴ * pauliC b) * pauliC u) := by
        rw [pauliC_mul_mul_pauliC_of_sq_zero hss, htr, neg_smul]
    _ = (pauliC u * (pauliC u)ᴴ * pauliC u) * pauliC b := by
        rw [Matrix.mul_assoc (pauliC u * (pauliC u)ᴴ), hanti, Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
    _ = (2 * (spinNormSq u : ℂ)) • (pauliC u * pauliC b) := by
        rw [pauliC_mul_mul_pauliC_of_sq_zero hss, pauliC_mul_pauliC_conjTranspose_trace,
          Matrix.smul_mul]
theorem poleVelocity_smul_spin (hss : dotProduct (s j) (s j) = 0) (hsne : s j ≠ 0)
    (hsb : dotProduct (s j) (spinFieldAt m₀ s x j) = 0) :
    poleVelocity m₀ s x j • s j = Complex.I • crossProduct (s j) (spinFieldAt m₀ s x j) :=
  pauliC_injective <| by
    rw [map_smul, map_smul, poleVelocity_smul_pauliC_eq_mul hss hsne hsb, ← pauliC_spinFieldAt,
      pauliC_mul_pauliC, hsb, zero_smul, zero_add]
theorem poleVelocity_smul_pauliC_eq_comm (hss : dotProduct (s j) (s j) = 0) (hsne : s j ≠ 0)
    (hsb : dotProduct (s j) (spinFieldAt m₀ s x j) = 0) :
    poleVelocity m₀ s x j • pauliC (s j) = (1 / 2 : ℂ) •
      (pauliC (s j) * matrixFieldAt m₀ (fun k ↦ pauliC (s k)) x j -
        matrixFieldAt m₀ (fun k ↦ pauliC (s k)) x j * pauliC (s j)) := by
  have hanti : pauliC (s j) * matrixFieldAt m₀ (fun k ↦ pauliC (s k)) x j +
      matrixFieldAt m₀ (fun k ↦ pauliC (s k)) x j * pauliC (s j) = 0 := by
    rw [← pauliC_spinFieldAt, pauliC_anticomm, hsb, mul_zero, zero_smul]
  rw [poleVelocity_smul_pauliC_eq_mul hss hsne hsb]
  ext r c; have hrc := congr_fun (congr_fun hanti r) c
  simp only [Matrix.add_apply, Matrix.zero_apply] at hrc
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; linear_combination hrc / 2
end
/-- Single-soliton ($N = 1$) velocity reality and strict sub-unit speed bound $|v_0| < 1$. -/
theorem singleSoliton_poleVelocity_real_and_lt_one {m₀ : Fin 3 → ℝ} {s : Fin 1 → Fin 3 → ℂ}
    {x : Fin 1 → ℂ} (hcons : SatisfiesConstraints m₀ s x) (hsne : s 0 ≠ 0) :
    (poleVelocity m₀ s x 0).im = 0 ∧ |(poleVelocity m₀ s x 0).re| < 1 := by
  obtain ⟨hm₀, him, -, hss, hsb⟩ := hcons
  let u := s 0; let a := vecRe u; let b := vecIm u; let y := (x 0).im; have hy : 0 < y := him 0
  have hB : spinFieldAt m₀ s x 0 = vecReal m₀ + ((x 0 - conj (x 0))⁻¹) • vecConj u := by
    simp [spinFieldAt_def, u]
  have hv_real : poleVelocity m₀ s x 0 =
      (((-2 * dotProduct (crossProduct a b) m₀) / spinNormSq u : ℝ) : ℂ) := by
    have hcross : (-Complex.I) • crossProduct u (vecConj u) =
        (-2 : ℂ) • vecReal (crossProduct a b) := funext fun i ↦ by
      fin_cases i <;> (simp only [Pi.smul_apply, smul_eq_mul, cross_apply, vecConj_apply,
        vecReal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; apply Complex.ext <;> simp [a, b] <;> ring)
    rw [show poleVelocity m₀ s x 0 = (spinNormSq u : ℂ)⁻¹ *
        dotProduct ((-Complex.I) • crossProduct u (vecConj u)) (vecReal m₀) by
      rw [poleVelocity_def, hB, dotProduct_add, dotProduct_smul, dotProduct_comm _ (vecConj u),
        dot_cross_self, smul_zero, add_zero, smul_dotProduct, smul_eq_mul]; ring,
      hcross, smul_dotProduct, smul_eq_mul, vecReal_dotProduct]; push_cast; ring
  refine ⟨by rw [hv_real, Complex.ofReal_im], ?_⟩
  obtain ⟨hab_norm, hab_orth, -⟩ := dotProduct_self_eq_zero_re_im (hss 0)
  have hns_pos : 0 < spinNormSq u := (spinNormSq_pos_iff u).mpr hsne
  have hre_im := spinNormSq_eq_sum_re_im u
  have hab2 : dotProduct a a = spinNormSq u / 2 ∧ dotProduct b b = spinNormSq u / 2 ∧
      dotProduct a b = 0 := by
    simp only [a, b, dotProduct, Fin.sum_univ_three, vecRe_apply, vecIm_apply]
    simp only [Fin.sum_univ_three, sq] at hab_norm hab_orth hre_im
    exact ⟨by linarith, by linarith, hab_orth⟩
  have hbm₀ : 2 * y * dotProduct b m₀ = spinNormSq u := by
    have h := congr_arg (fun z ↦ (x 0 - conj (x 0)) * z) (hsb 0)
    rw [hB, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_vecConj_self, mul_add,
      mul_zero, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (pole_ne_conj him 0 0)),
      one_mul] at h
    have hre := congr_arg Complex.re h
    rw [show x 0 - conj (x 0) = ((2 * y : ℝ) : ℂ) * Complex.I from
      Complex.ext (by simp) (by simp [y]; ring)] at hre
    have hum : (dotProduct (s 0) (vecReal m₀)).im = dotProduct b m₀ := by
      simp [b, u, dotProduct, Fin.sum_univ_three]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, zero_mul, sub_zero,
      zero_sub, add_zero, mul_one, hum] at hre; dsimp only [u]; linarith
  have hgram : (dotProduct a a * dotProduct b b - dotProduct a b ^ 2) * dotProduct m₀ m₀ =
      dotProduct b b * dotProduct a m₀ ^ 2 + dotProduct a a * dotProduct b m₀ ^ 2 -
        2 * dotProduct a b * dotProduct a m₀ * dotProduct b m₀ +
        dotProduct (crossProduct a b) m₀ ^ 2 := by
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hm₀, mul_one, hab2.1, hab2.2.1, hab2.2.2] at hgram
  have hsq_lt : (poleVelocity m₀ s x 0).re ^ 2 < 1 := by
    rw [hv_real, Complex.ofReal_re, div_pow, div_lt_one (sq_pos_of_pos hns_pos)]
    nlinarith [sq_nonneg (dotProduct a m₀), sq_pos_of_pos (show 0 < dotProduct b m₀ by nlinarith)]
  nlinarith [sq_abs (poleVelocity m₀ s x 0).re, abs_nonneg (poleVelocity m₀ s x 0).re]
private lemma rankOne_factor_pauliC {s : Fin 3 → ℂ} (hss : dotProduct s s = 0) (hsne : s ≠ 0) :
    ∃ u w : Fin 2 → ℂ, u ≠ 0 ∧ w ≠ 0 ∧ dotProduct w u = 0 ∧
      pauliC s = Matrix.of fun r c ↦ u r * w c := by
  set A := pauliC s
  have htr : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using trace_pauliC s
  have h00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 0 := by
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using
      congr_fun (congr_fun ((pauliC_sq_eq_zero_iff s).mpr hss) 0) 0
  have hA_ne : A ≠ 0 := fun h ↦ hsne (pauliC_injective (h.trans (map_zero pauliC).symm))
  by_cases ha : A 0 0 ≠ 0
  · refine ⟨![A 0 0, A 1 0], ![1, A 0 1 / A 0 0], fun h ↦ ha (by simpa using congr_fun h 0),
      fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0), ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp; linear_combination h00
    · ext r c; fin_cases r <;> fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
      · exact (mul_div_cancel₀ _ ha).symm
      · rw [eq_neg_of_add_eq_zero_right htr, div_eq_mul_inv]; field_simp [ha]
        linear_combination -h00
  · push Not at ha; have h11 : A 1 1 = 0 := by linear_combination htr - ha
    have hbc : A 0 1 * A 1 0 = 0 := by linear_combination h00 - A 0 0 * ha
    by_cases hc : A 1 0 ≠ 0
    · have hb : A 0 1 = 0 := (mul_eq_zero.mp hbc).resolve_right hc
      exact ⟨![0, A 1 0], ![1, 0], fun h ↦ hc (by simpa using congr_fun h 1),
        fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0),
        by simp [dotProduct, Fin.sum_univ_two],
        by ext r c; fin_cases r <;> fin_cases c <;> simp [ha, hb, h11]⟩
    · push Not at hc
      have hb : A 0 1 ≠ 0 := fun hb ↦
        hA_ne <| by ext r c; fin_cases r <;> fin_cases c <;> simp [ha, hb, hc, h11]
      exact ⟨![A 0 1, 0], ![0, 1], fun h ↦ hb (by simpa using congr_fun h 0),
        fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 1),
        by simp [dotProduct, Fin.sum_univ_two],
        by ext r c; fin_cases r <;> fin_cases c <;> simp [ha, hc, h11]⟩
private lemma cauchy_hermitian_pos : ∀ {n : ℕ} {x : Fin n → ℂ}, (∀ j, 0 < (x j).im) →
    Function.Injective x → ∀ d : Fin n → ℂ,
    0 ≤ (∑ j, ∑ k, conj (d j) * (Complex.I / (x k - conj (x j))) * d k).re ∧
    ((∑ j, ∑ k, conj (d j) * (Complex.I / (x k - conj (x j))) * d k).re = 0 → d = 0)
  | 0, _, _, _, d => ⟨by simp, fun _ ↦ Subsingleton.elim d 0⟩
  | n + 1, x, him, hinj, d => by
    let y : ℝ := (x 0).im; have hy : 0 < y := him 0; let b k := (x k - x 0) / (x k - conj (x 0))
    let S := ∑ k, d k * (Complex.I / (x k - conj (x 0)))
    let K := ∑ j, ∑ k, conj (d j) * (Complex.I / (x k - conj (x j))) * d k
    let Q := ∑ j : Fin n, ∑ k : Fin n, conj (b j.succ * d j.succ) *
      (Complex.I / (x k.succ - conj (x j.succ))) * (b k.succ * d k.succ)
    have hsplit : K = ((2 * y * ‖S‖ ^ 2 : ℝ) : ℂ) + Q := by
      rw [Complex.ofReal_mul, show ((2 * y : ℝ) : ℂ) = -Complex.I * (x 0 - conj (x 0)) by
          apply Complex.ext <;> simp [y]; ring, Complex.ofReal_pow, ← Complex.conj_mul',
        show Q = ∑ j, ∑ k, conj (b j * d j) * (Complex.I / (x k - conj (x j))) * (b k * d k) by
          simp only [Q, Fin.sum_univ_succ, b, sub_self, zero_div, zero_mul, map_zero, zero_add,
            mul_zero, sum_const_zero]]
      simp only [S, map_sum, mul_sum, sum_mul]; rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ by
        rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        have := sub_ne_zero.mpr (pole_ne_conj him k j)
        have := sub_ne_zero.mpr (pole_ne_conj him 0 j)
        have := sub_ne_zero.mpr (pole_ne_conj him k 0)
        have := sub_ne_zero.mpr (pole_ne_conj him 0 j).symm
        simp only [b, map_mul, map_div₀, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; field_simp; ring_nf; simp only [Complex.I_sq]; ring
    obtain ⟨hQnn, hQ0⟩ := cauchy_hermitian_pos (fun j ↦ him j.succ)
      (fun _ _ h ↦ Fin.succ_injective _ (hinj h)) (fun j ↦ b j.succ * d j.succ)
    have hre : K.re = 2 * y * ‖S‖ ^ 2 + Q.re := by rw [hsplit, Complex.add_re, Complex.ofReal_re]
    refine ⟨by change 0 ≤ K.re; rw [hre]; nlinarith [sq_nonneg ‖S‖], fun h0 ↦ ?_⟩
    change K.re = 0 at h0; rw [hre] at h0
    have hS0 : S = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖S‖]))
    have hdsucc : ∀ k : Fin n, d k.succ = 0 := fun k ↦ (mul_eq_zero.mp
      (congr_fun (hQ0 (by nlinarith [sq_nonneg ‖S‖])) k)).resolve_left <| div_ne_zero
      (sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero k (hinj h))
      (sub_ne_zero.mpr (pole_ne_conj him k.succ 0))
    refine funext (Fin.cases ?_ hdsucc)
    simp only [S, Fin.sum_univ_succ, hdsucc, zero_mul, sum_const_zero, add_zero] at hS0
    exact (mul_eq_zero.mp hS0).resolve_right
      (div_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (pole_ne_conj him 0 0)))
/-- For every rational spin configuration satisfying the constraints with nonzero spins, the total
pole velocity $\sum_{j=1}^N \dot{x}_j$ is real. -/
theorem sum_poleVelocity_im_eq_zero {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    (hcons : SatisfiesConstraints m₀ s x) (hsne : ∀ j, s j ≠ 0) :
    (∑ j : Fin N, poleVelocity m₀ s x j).im = 0 := by
  classical
  obtain ⟨-, him, hinj, hss, hsb⟩ := hcons
  let A j := pauliC (s j); let B j := matrixFieldAt m₀ A x j; let v j := poleVelocity m₀ s x j
  let κ j k := Complex.I / (x k - conj (x j))
  choose u w hu_ne hw_ne hwu hA_eq using fun j ↦ rankOne_factor_pauliC (hss j) (hsne j)
  have hAmulVec : ∀ (m : Fin N) (z : Fin 2 → ℂ), A m *ᵥ z = (dotProduct (w m) z) • u m :=
    fun m z ↦ funext fun r ↦ by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
      hA_eq m, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hBu : ∀ k, B k *ᵥ u k = -(v k • u k) := fun k ↦ by
    have hBA : B k * A k = -(v k • A k) := by
      rw [poleVelocity_smul_pauliC_eq_mul (hss k) (hsne k) (hsb k)]
      exact eq_neg_of_add_eq_zero_right <| by
        change pauliC (s k) * matrixFieldAt m₀ (fun j ↦ pauliC (s j)) x k +
          matrixFieldAt m₀ (fun j ↦ pauliC (s j)) x k * pauliC (s k) = 0
        rw [← pauliC_spinFieldAt, pauliC_anticomm, hsb k, mul_zero, zero_smul]
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, w k c₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne k (funext h)
    ext r; have hrc := congr_fun (congr_fun hBA r) c₀
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, Fin.sum_univ_two,
      smul_eq_mul, A, hA_eq k, Matrix.of_apply] at hrc
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]; exact mul_right_cancel₀ hc₀ (by linear_combination hrc)
  let G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k ↦ κ j k * dotProduct (star (u j)) (u k)
  let L : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun m k ↦ if m = k then v k else dotProduct (w m) (u k) / (x k - x m)
  have hcoeff : ∀ j k, conj (κ k j) = κ j k := fun j k ↦ by
    simp only [κ, map_div₀, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [show conj (x j) - x k = -(x k - conj (x j)) by ring, div_neg, neg_div, neg_neg]
  have hG_herm : Gᴴ = G := Matrix.ext fun j k ↦ by
    simp only [Matrix.conjTranspose_apply, G, Matrix.of_apply, Complex.star_def, map_mul, hcoeff]
    congr 1; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hGL_herm : (G * L)ᴴ = G * L := by
    have hGL_entry : ∀ j k : Fin N, (G * L) j k = κ j k * dotProduct (star (u j))
        ((-TauCeti.pauli m₀ - ∑ m : Fin N, ((x k - conj (x m))⁻¹) • (A m)ᴴ -
          ∑ m : Fin N, ((conj (x j) - x m)⁻¹) • A m) *ᵥ u k) := fun j k ↦ by
      rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ k),
        show G j k * L k k = κ j k * dotProduct (star (u j)) (-(B k *ᵥ u k)) by
          simp only [G, L, Matrix.of_apply, ↓reduceIte, hBu k, neg_neg, dotProduct_smul,
            smul_eq_mul]; ring,
        show ∑ m ∈ univ.erase k, G j m * L m k = κ j k * dotProduct (star (u j))
            (((∑ m ∈ univ.erase k, ((x k - x m)⁻¹) • A m) -
              ∑ m : Fin N, ((conj (x j) - x m)⁻¹) • A m) *ᵥ u k) by
          rw [Matrix.sub_mulVec, show (∑ m : Fin N, ((conj (x j) - x m)⁻¹) • A m) *ᵥ u k =
              (∑ m ∈ univ.erase k, ((conj (x j) - x m)⁻¹) • A m) *ᵥ u k by
            rw [← add_sum_erase _ _ (mem_univ k), Matrix.add_mulVec, Matrix.smul_mulVec, hAmulVec,
              hwu k, zero_smul, smul_zero, zero_add],
            ← Matrix.sub_mulVec, ← sum_sub_distrib, Matrix.sum_mulVec, dotProduct_sum, mul_sum]
          refine sum_congr rfl fun m hm ↦ ?_; have hmk := ne_of_mem_erase hm
          have := sub_ne_zero.mpr (pole_ne_conj him m j)
          have := sub_ne_zero.mpr (pole_ne_conj him k j)
          have := sub_ne_zero.mpr (pole_ne_conj him m j).symm
          have : x k - x m ≠ 0 := sub_ne_zero.mpr fun h ↦ hmk (hinj h).symm
          simp only [G, L, κ, Matrix.of_apply, hmk, ↓reduceIte, Matrix.sub_mulVec,
            Matrix.smul_mulVec, hAmulVec m (u k), dotProduct_sub, dotProduct_smul, smul_eq_mul]
          field_simp; ring,
        ← mul_add, ← dotProduct_add, ← Matrix.neg_mulVec, ← Matrix.add_mulVec]
      congr 2; congr 1; simp only [B, matrixFieldAt_def]; abel
    ext j k; rw [Matrix.conjTranspose_apply, Complex.star_def, hGL_entry k j, hGL_entry j k,
      map_mul, hcoeff, show ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → ℂ),
        conj (dotProduct (star a) (M *ᵥ b)) = dotProduct (star b) (Mᴴ *ᵥ a) from fun M a b ↦ by
        simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring]
    congr 2; congr 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli m₀).eq,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_inv₀, map_sub,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; abel
  have hG_unit : IsUnit G := (Matrix.mulVec_injective_iff_isUnit (A := G)).mp fun c₁ c₂ heq ↦ by
    set c := c₁ - c₂
    have hre0 : (∑ r : Fin 2, ∑ j, ∑ k, conj (c j * u j r) * κ j k * (c k * u k r)).re = 0 := by
      have h := congr_arg (dotProduct (star c))
        (show G *ᵥ c = 0 by rw [Matrix.mulVec_sub, heq, sub_self])
      rw [dotProduct_zero] at h
      rw [show ∑ r : Fin 2, ∑ j, ∑ k, conj (c j * u j r) * κ j k * (c k * u k r) = 0 by
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Pi.star_apply, Complex.star_def,
          mul_sum, Fin.sum_univ_two, map_mul] at h ⊢
        rw [← h, ← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by
          rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring, Complex.zero_re]
    simp only [Fin.sum_univ_two, Complex.add_re] at hre0
    obtain ⟨h0nn, h0z⟩ := cauchy_hermitian_pos him hinj (fun k ↦ c k * u k 0)
    obtain ⟨h1nn, h1z⟩ := cauchy_hermitian_pos him hinj (fun k ↦ c k * u k 1)
    exact sub_eq_zero.mp <| funext fun k ↦ by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin 2, u k r₀ ≠ 0 := by
        by_contra h; push Not at h; exact hu_ne k (funext h)
      refine (mul_eq_zero.mp ?_).resolve_right hr₀
      fin_cases r₀ <;> first | exact congr_fun (h0z (by linarith)) k
                             | exact congr_fun (h1z (by linarith)) k
  obtain ⟨uG, huG⟩ := hG_unit; have htr : conj L.trace = L.trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, show Lᴴ = uG.val * L * uG⁻¹.val by
        calc Lᴴ = (Lᴴ * uG.val) * uG⁻¹.val := by rw [Matrix.mul_assoc, uG.mul_inv, Matrix.mul_one]
          _ = uG.val * L * uG⁻¹.val := by
            rw [huG, ← hG_herm, ← Matrix.conjTranspose_mul, hG_herm, hGL_herm],
      Matrix.trace_mul_cycle, uG.inv_mul, Matrix.one_mul]
  rw [show L.trace = ∑ j : Fin N, v j by simp [Matrix.trace, L]] at htr
  have := congr_arg Complex.im htr; simp only [Complex.conj_im] at this
  exact (by linarith : (∑ j, v j).im = 0)
/-- Half-Laplacian $|\nabla| \mathbf{m}(u)$ evaluated on the rational spin ansatz. -/
def halfLaplacianRatSpin (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (u : ℝ) : Fin 3 → ℂ :=
  ∑ j : Fin N, (-Complex.I / ((u : ℂ) - x j) ^ 2) • s j +
    ∑ j : Fin N, (Complex.I / ((u : ℂ) - conj (x j)) ^ 2) • vecConj (s j)
theorem halfLaplacianRatSpin_def (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (u : ℝ) :
    halfLaplacianRatSpin s x u = ∑ j : Fin N, (-Complex.I / ((u : ℂ) - x j) ^ 2) • s j +
      ∑ j : Fin N, (Complex.I / ((u : ℂ) - conj (x j)) ^ 2) • vecConj (s j) := rfl
theorem vecConj_halfLaplacianRatSpin (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (u : ℝ) :
    vecConj (halfLaplacianRatSpin s x u) = halfLaplacianRatSpin s x u := funext fun r ↦ by
  simp only [halfLaplacianRatSpin_def, vecConj_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, map_div₀, map_neg, Complex.conj_I,
    map_pow, map_sub, Complex.conj_ofReal, neg_neg, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; abel
/-- Half-Laplacian $|\nabla| M(u)$ evaluated on the rational matrix ansatz. -/
def halfLaplacianRatMatrix (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin N → ℂ) (u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j : Fin N, (-Complex.I / ((u : ℂ) - x j) ^ 2) • A j +
    ∑ j : Fin N, (Complex.I / ((u : ℂ) - conj (x j)) ^ 2) • (A j)ᴴ
theorem halfLaplacianRatMatrix_def (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin N → ℂ) (u : ℝ) :
    halfLaplacianRatMatrix A x u = ∑ j : Fin N, (-Complex.I / ((u : ℂ) - x j) ^ 2) • A j +
      ∑ j : Fin N, (Complex.I / ((u : ℂ) - conj (x j)) ^ 2) • (A j)ᴴ := rfl
theorem pauliC_halfLaplacianRatSpin (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (u : ℝ) :
    pauliC (halfLaplacianRatSpin s x u) =
      halfLaplacianRatMatrix (fun j ↦ pauliC (s j)) x u := by
  simp [halfLaplacianRatSpin_def, halfLaplacianRatMatrix_def, map_sum, map_smul]
/-- Rational solution to the 1D Half-Wave Maps equation on $I \subseteq \mathbb{R}$. -/
structure IsRationalHWMSolutionOn (N : ℕ) (I : Set ℝ)
    (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) : Prop where
  constraints : ∀ t ∈ I, SatisfiesConstraints m₀ (s t) (x t)
  spin_ne_zero : ∀ t ∈ I, ∀ j, s t j ≠ 0
  s_diff : ∀ t ∈ I, ∀ j, DifferentiableWithinAt ℝ (fun τ ↦ s τ j) I t
  x_diff : ∀ t ∈ I, ∀ j, DifferentiableWithinAt ℝ (fun τ ↦ x τ j) I t
  pde : ∀ t ∈ I, ∀ u : ℝ,
    HasDerivWithinAt (fun τ ↦ ratSolSpin m₀ (s τ) (x τ) u)
      (crossProduct (ratSolSpin m₀ (s t) (x t) u) (halfLaplacianRatSpin (s t) (x t) u)) I t
/-- Global rational solution to the Half-Wave Maps equation on $\mathbb{R}$. -/
abbrev IsRationalHWMSolution (N : ℕ) (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) : Prop := IsRationalHWMSolutionOn N Set.univ m₀ s x
/-- Forward-in-time rational solution to the Half-Wave Maps equation on $[0, \infty)$. -/
abbrev IsRationalHWMSolutionNonneg (N : ℕ) (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) : Prop := IsRationalHWMSolutionOn N (Set.Ici 0) m₀ s x
/-! ### 3. First-Order Spin/Pole ODEs and Second-Order Calogero–Moser System -/
/-- Right-hand side of the first-order spin evolution ODE. -/
def spinODERhs (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (j : Fin N) : Fin 3 → ℂ :=
  (-2 * Complex.I) • ∑ k ∈ univ.erase j, ((x j - x k) ^ 2)⁻¹ • crossProduct (s j) (s k)
theorem spinODERhs_def (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (j : Fin N) :
    spinODERhs s x j = (-2 * Complex.I) •
      ∑ k ∈ univ.erase j, ((x j - x k) ^ 2)⁻¹ • crossProduct (s j) (s k) := rfl
theorem pauliC_spinODERhs (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (j : Fin N) :
    pauliC (spinODERhs s x j) = -∑ k ∈ univ.erase j,
      ((x j - x k) ^ 2)⁻¹ • (pauliC (s j) * pauliC (s k) - pauliC (s k) * pauliC (s j)) := by
  rw [spinODERhs_def, map_smul, map_sum, smul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ ↦ by
    rw [map_smul, pauliC_crossProduct, smul_smul, smul_smul, ← neg_smul]
    congr 1; ring_nf; simp [Complex.I_sq]
theorem crossProduct_ratSolSpin_halfLaplacian {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ}
    {x : Fin N → ℂ} (hcons : SatisfiesConstraints m₀ s x) (hsne : ∀ j, s j ≠ 0) (u : ℝ) :
    crossProduct (ratSolSpin m₀ s x u) (halfLaplacianRatSpin s x u) =
      ∑ j : Fin N, (((u : ℂ) - x j)⁻¹ • spinODERhs s x j +
        (poleVelocity m₀ s x j / ((u : ℂ) - x j) ^ 2) • s j) +
      ∑ j : Fin N, (((u : ℂ) - conj (x j))⁻¹ • vecConj (spinODERhs s x j) +
        (conj (poleVelocity m₀ s x j) / ((u : ℂ) - conj (x j)) ^ 2) • vecConj (s j)) := by
  obtain ⟨-, him, hinj, hss, hsb⟩ := hcons
  let p := fullPoles x; let w := fullSpins s; let q a := ((u : ℂ) - p a)⁻¹
  let σ : Fin N ⊕ Fin N → ℂ := Sum.elim (fun _ ↦ -Complex.I) (fun _ ↦ Complex.I)
  let R := ∑ a, q a • w a; let H := ∑ b, (σ b * q b ^ 2) • w b
  have hp_inj := fullPoles_injective him hinj
  have hp_ne : ∀ a, (u : ℂ) ≠ p a := Sum.rec (pole_ne_ofReal him u) (conj_pole_ne_ofReal him u)
  have hRH : crossProduct R H =
      (∑ b, q b ^ 2 • (σ b • crossProduct (∑ a ∈ univ.erase b, ((p b - p a)⁻¹) • w a) (w b))) +
      ∑ a, q a • (∑ b ∈ univ.erase a,
        ((σ b + σ a) / (p a - p b) ^ 2) • crossProduct (w a) (w b)) := by
    rw [show crossProduct R H = ∑ a, ∑ b, crossProduct (q a • w a) ((σ b * q b ^ 2) • w b) by
        simp_rw [R, H, map_sum, LinearMap.sum_apply]; rw [sum_comm],
      sum_congr rfl fun a _ ↦ show ∑ b, crossProduct (q a • w a) ((σ b * q b ^ 2) • w b) =
          ∑ b ∈ univ.erase a, (((p b - p a)⁻¹ * q b ^ 2 * σ b) • crossProduct (w a) (w b) +
            ((((p b - p a) ^ 2)⁻¹ * q a * σ b) • crossProduct (w a) (w b) -
             (((p b - p a) ^ 2)⁻¹ * q b * σ b) • crossProduct (w a) (w b))) by
        rw [← add_sum_erase _ _ (mem_univ a)]
        simp only [map_smul, LinearMap.smul_apply, cross_self, smul_zero, zero_add]
        refine sum_congr rfl fun b hb ↦ ?_
        rw [smul_smul, ← sub_smul, ← add_smul]; congr 1
        have hpf := partial_frac_double (fun h ↦ ne_of_mem_erase hb (hp_inj h)) (hp_ne b) (hp_ne a)
        dsimp only [p, q] at hpf ⊢; simp only [← inv_pow] at hpf ⊢
        rw [show σ b * (↑u - fullPoles x b)⁻¹ ^ 2 * (↑u - fullPoles x a)⁻¹ =
            σ b * ((↑u - fullPoles x a)⁻¹ * (↑u - fullPoles x b)⁻¹ ^ 2) by ring, hpf]; ring]
    simp_rw [sum_add_distrib, sum_sub_distrib]; congr 1
    · rw [sum_erase_swap univ]; refine sum_congr rfl fun b _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply, smul_sum, smul_sum]
      exact sum_congr rfl fun a _ ↦ by
        rw [map_smul, LinearMap.smul_apply, smul_smul, smul_smul]; congr 1; ring
    · rw [sum_erase_swap univ
          (fun a b ↦ (((p b - p a) ^ 2)⁻¹ * q b * σ b) • crossProduct (w a) (w b)),
        ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_; rw [← sum_sub_distrib, smul_sum]
      exact sum_congr rfl fun b _ ↦ by
        rw [← cross_anticomm (w a) (w b), smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
        congr 1; rw [← neg_sub (p a) (p b), neg_sq, div_eq_mul_inv]; ring
  rw [show ratSolSpin m₀ s x u = vecReal m₀ + R from by
      dsimp only [ratSolSpin, ratSolNeg, R, p, w, q, fullPoles, fullSpins]
      rw [Fintype.sum_sum_type, add_assoc]; simp only [Sum.elim_inl, Sum.elim_inr],
    show halfLaplacianRatSpin s x u = H from by
      dsimp only [halfLaplacianRatSpin, H, q, p, w, σ, fullPoles, fullSpins]
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv, inv_pow],
    map_add, LinearMap.add_apply, hRH,
    show crossProduct (vecReal m₀) H = ∑ b, q b ^ 2 • (σ b • crossProduct (vecReal m₀) (w b)) by
      rw [map_sum]; exact sum_congr rfl fun b _ ↦ by rw [map_smul, smul_smul, mul_comm],
    ← add_assoc, add_comm (∑ b, _ + _), ← sum_add_distrib, ← sum_add_distrib, Fintype.sum_sum_type]
  congr 1 <;> (refine sum_congr rfl fun j _ ↦ ?_; rw [← smul_add, ← smul_add,
    ← LinearMap.add_apply, ← map_add, ← cross_anticomm (w _), smul_neg, ← neg_smul])
  · rw [show (∑ b ∈ univ.erase (Sum.inl j : Fin N ⊕ Fin N), ((σ b + σ (Sum.inl j)) /
        (p (Sum.inl j) - p b) ^ 2) • crossProduct (w (Sum.inl j)) (w b)) = spinODERhs s x j by
      rw [sum_erase_inl, show ∑ k : Fin N, ((σ (Sum.inr k) + σ (Sum.inl j)) /
        (p (Sum.inl j) - p (Sum.inr k)) ^ 2) • crossProduct (w (Sum.inl j)) (w (Sum.inr k)) = 0
        by simp [σ], add_zero, spinODERhs_def, smul_sum]
      exact sum_congr rfl fun k _ ↦ by
        simp only [p, w, σ, fullPoles, fullSpins, Sum.elim_inl, smul_smul, div_eq_mul_inv]
        congr 1; ring]
    simp only [p, w, σ, q]; rw [fullFieldAt_inl]; simp only [fullPoles, fullSpins, Sum.elim_inl,
      neg_neg]
    rw [← poleVelocity_smul_spin (hss j) (hsne j) (hsb j), smul_smul, div_eq_mul_inv, inv_pow,
      mul_comm]
  · rw [show (∑ b ∈ univ.erase (Sum.inr j : Fin N ⊕ Fin N), ((σ b + σ (Sum.inr j)) /
        (p (Sum.inr j) - p b) ^ 2) • crossProduct (w (Sum.inr j)) (w b)) =
        vecConj (spinODERhs s x j) by
      rw [sum_erase_inr, show ∑ k : Fin N, ((σ (Sum.inl k) + σ (Sum.inr j)) /
        (p (Sum.inr j) - p (Sum.inl k)) ^ 2) • crossProduct (w (Sum.inr j)) (w (Sum.inl k)) = 0
        by simp [σ], zero_add, spinODERhs_def, vecConj_smul]
      ext r; simp only [p, w, σ, fullPoles, fullSpins, Sum.elim_inr, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, vecConj_apply, map_sum, map_mul, map_neg, Complex.conj_I,
        map_ofNat, map_inv₀, map_pow, map_sub, mul_sum, ← vecConj_crossProduct, div_eq_mul_inv]
      exact sum_congr rfl fun k _ ↦ by ring]
    simp only [p, w, σ, q]; rw [fullFieldAt_inr]; simp only [fullPoles, fullSpins, Sum.elim_inr]
    rw [← vecConj_crossProduct, ← Complex.conj_I, ← vecConj_smul,
      ← poleVelocity_smul_spin (hss j) (hsne j) (hsb j), vecConj_smul, smul_smul, div_eq_mul_inv,
      inv_pow, mul_comm]
section
variable {I : Set ℝ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
private lemma hasDerivWithinAt_ratSolSpin {t : ℝ} {ds : Fin N → Fin 3 → ℂ} {dx : Fin N → ℂ}
    (him : ∀ j, 0 < (x t j).im) (hs : ∀ j, HasDerivWithinAt (fun τ ↦ s τ j) (ds j) I t)
    (hx : ∀ j, HasDerivWithinAt (fun τ ↦ x τ j) (dx j) I t) (u : ℝ) :
    HasDerivWithinAt (fun τ ↦ ratSolSpin m₀ (s τ) (x τ) u)
      (∑ j : Fin N, (((u : ℂ) - x t j)⁻¹ • ds j + (dx j / ((u : ℂ) - x t j) ^ 2) • s t j) +
       ∑ j : Fin N, (((u : ℂ) - conj (x t j))⁻¹ • vecConj (ds j) +
         (conj (dx j) / ((u : ℂ) - conj (x t j)) ^ 2) • vecConj (s t j))) I t := by
  have hneg : ∀ (s' : ℝ → Fin N → Fin 3 → ℂ) (x' : ℝ → Fin N → ℂ) (ds' : Fin N → Fin 3 → ℂ)
      (dx' : Fin N → ℂ), (∀ j, (u : ℂ) - x' t j ≠ 0) →
      (∀ j, HasDerivWithinAt (fun τ ↦ s' τ j) (ds' j) I t) →
      (∀ j, HasDerivWithinAt (fun τ ↦ x' τ j) (dx' j) I t) →
      HasDerivWithinAt (fun τ ↦ ratSolNeg (s' τ) (x' τ) u) (∑ j : Fin N,
        (((u : ℂ) - x' t j)⁻¹ • ds' j + (dx' j / ((u : ℂ) - x' t j) ^ 2) • s' t j)) I t :=
    fun s' x' ds' dx' hne hs' hx' ↦ by
    simp_rw [ratSolNeg_def]
    refine HasDerivWithinAt.fun_sum fun j _ ↦ hasDerivWithinAt_pi.mpr fun r ↦ ?_
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm, Pi.inv_def, neg_neg] using
      (((hx' j).const_sub (u : ℂ)).inv (hne j)).fun_mul ((hasDerivWithinAt_pi.mp (hs' j)) r)
  simpa only [ratSolSpin_def, zero_add] using ((hasDerivWithinAt_const t I (vecReal m₀)).fun_add
    (hneg s x ds dx (fun j ↦ sub_ne_zero.mpr (pole_ne_ofReal him u j)) hs hx)).fun_add
    (hneg (fun τ j ↦ vecConj (s τ j)) (fun τ j ↦ conj (x τ j)) (fun j ↦ vecConj (ds j))
      (fun j ↦ conj (dx j)) (fun j ↦ sub_ne_zero.mpr (conj_pole_ne_ofReal him u j))
      (fun j ↦ by simpa only [vecConj_eq_star] using (hs j).star)
      (fun j ↦ by simpa only [Complex.star_def] using (hx j).star))
/-- Equivalence between the Half-Wave Maps PDE on rational functions and the first-order spin/pole
ODE system on any `UniqueDiffOn` time set $I \subseteq \mathbb{R}$. -/
theorem isRationalHWMSolutionOn_iff_ode (hI : UniqueDiffOn ℝ I)
    (hcons : ∀ t ∈ I, SatisfiesConstraints m₀ (s t) (x t)) (hsne : ∀ t ∈ I, ∀ j, s t j ≠ 0)
    (hsd : ∀ t ∈ I, ∀ j, DifferentiableWithinAt ℝ (fun τ ↦ s τ j) I t)
    (hxd : ∀ t ∈ I, ∀ j, DifferentiableWithinAt ℝ (fun τ ↦ x τ j) I t) :
    IsRationalHWMSolutionOn N I m₀ s x ↔ ∀ t ∈ I, ∀ j : Fin N,
      HasDerivWithinAt (fun τ ↦ s τ j) (spinODERhs (s t) (x t) j) I t ∧
      HasDerivWithinAt (fun τ ↦ x τ j) (poleVelocity m₀ (s t) (x t) j) I t := by
  refine ⟨fun hsol t ht ↦ ?_, fun hode ↦ ⟨hcons, hsne, hsd, hxd, fun t ht u ↦ ?_⟩⟩
  · let ds j := derivWithin (fun τ ↦ s τ j) I t; let dx j := derivWithin (fun τ ↦ x τ j) I t
    let rhs j := spinODERhs (s t) (x t) j; let v j := poleVelocity m₀ (s t) (x t) j
    have hds j := (hsd t ht j).hasDerivWithinAt; have hdx j := (hxd t ht j).hasDerivWithinAt
    obtain ⟨-, him, hinj, -, -⟩ := hcons t ht
    have heq_u : ∀ u : ℝ,
        ∑ j : Fin N, (((u : ℂ) - x t j)⁻¹ • (ds j - rhs j) +
          ((dx j - v j) / ((u : ℂ) - x t j) ^ 2) • s t j) +
        ∑ j : Fin N, (((u : ℂ) - conj (x t j))⁻¹ • vecConj (ds j - rhs j) +
          (conj (dx j - v j) / ((u : ℂ) - conj (x t j)) ^ 2) • vecConj (s t j)) = 0 := fun u ↦ by
      have huniq := (hI t ht).eq_deriv I (hasDerivWithinAt_ratSolSpin (m₀ := m₀) him hds hdx u)
        (hsol.pde t ht u)
      rw [crossProduct_ratSolSpin_halfLaplacian (hcons t ht) (hsne t ht) u] at huniq
      rw [← sub_eq_zero.mpr huniq, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
      congr 1
      · exact sum_congr rfl fun j _ ↦ by rw [add_sub_add_comm, ← smul_sub, sub_div, sub_smul]
      · exact sum_congr rfl fun j _ ↦ by
          rw [add_sub_add_comm, vecConj_sub, ← smul_sub, map_sub, sub_div, sub_smul]
    have hcoeff : ∀ (r : Fin 3) (j : Fin N), (ds j - rhs j) r = 0 ∧ (dx j - v j) * s t j r = 0 :=
      fun r j ↦ rational_pole_coeffs_eq_zero (fullPoles_injective him hinj)
        (fullPoles_im_ne_zero him)
        (Sum.elim (fun k ↦ (ds k - rhs k) r) (fun k ↦ vecConj (ds k - rhs k) r))
        (Sum.elim (fun k ↦ (dx k - v k) * s t k r) (fun k ↦ conj (dx k - v k) * vecConj (s t k) r))
        (fun u ↦ by
          have hr := congr_fun (heq_u u) r; rw [Fintype.sum_sum_type]
          simpa only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.zero_apply, div_eq_mul_inv, mul_comm, mul_assoc,
            mul_left_comm] using hr) (Sum.inl j)
    intro j; refine ⟨(show ds j = spinODERhs (s t) (x t) j from
      funext fun r ↦ sub_eq_zero.mp (hcoeff r j).1) ▸ hds j, ?_⟩
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin 3, s t j r₀ ≠ 0 := by
      by_contra h; push Not at h; exact hsne t ht j (funext h)
    exact (show dx j = poleVelocity m₀ (s t) (x t) j from
      sub_eq_zero.mp ((mul_eq_zero.mp (hcoeff r₀ j).2).resolve_right hr₀)) ▸ hdx j
  · have h1 := hasDerivWithinAt_ratSolSpin (m₀ := m₀) (hcons t ht).2.1
      (fun j ↦ (hode t ht j).1) (fun j ↦ (hode t ht j).2) u
    rwa [← crossProduct_ratSolSpin_halfLaplacian (hcons t ht) (hsne t ht) u] at h1
theorem IsRationalHWMSolutionOn.hasDerivWithinAt_spin (hsol : IsRationalHWMSolutionOn N I m₀ s x)
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (j : Fin N) :
    HasDerivWithinAt (fun τ ↦ s τ j) (spinODERhs (s t) (x t) j) I t :=
  ((isRationalHWMSolutionOn_iff_ode hI hsol.constraints hsol.spin_ne_zero hsol.s_diff
    hsol.x_diff).mp hsol t ht j).1
theorem IsRationalHWMSolutionOn.hasDerivWithinAt_pole (hsol : IsRationalHWMSolutionOn N I m₀ s x)
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (j : Fin N) :
    HasDerivWithinAt (fun τ ↦ x τ j) (poleVelocity m₀ (s t) (x t) j) I t :=
  ((isRationalHWMSolutionOn_iff_ode hI hsol.constraints hsol.spin_ne_zero hsol.s_diff
    hsol.x_diff).mp hsol t ht j).2
theorem IsRationalHWMSolution.hasDerivAt_spin (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (j : Fin N) : HasDerivAt (fun τ ↦ s τ j) (spinODERhs (s t) (x t) j) t :=
  (hsol.hasDerivWithinAt_spin uniqueDiffOn_univ (Set.mem_univ t) j).hasDerivAt Filter.univ_mem
theorem IsRationalHWMSolution.hasDerivAt_pole (hsol : IsRationalHWMSolution N m₀ s x) (t : ℝ)
    (j : Fin N) : HasDerivAt (fun τ ↦ x τ j) (poleVelocity m₀ (s t) (x t) j) t :=
  (hsol.hasDerivWithinAt_pole uniqueDiffOn_univ (Set.mem_univ t) j).hasDerivAt Filter.univ_mem
end
private lemma calogeroMoser_matrix_algebra {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ}
    {x : Fin N → ℂ} (hcons : SatisfiesConstraints m₀ s x) (hsne : ∀ j, s j ≠ 0) (j : Fin N) :
    let A k := pauliC (s k); let B k := matrixFieldAt m₀ A x k; let v k := poleVelocity m₀ s x k
    let dA k := pauliC (spinODERhs s x k)
    let dB :=
      (∑ k ∈ univ.erase j, (((x j - x k)⁻¹) • dA k - ((v j - v k) / (x j - x k) ^ 2) • A k)) +
      ∑ k : Fin N, (((x j - conj (x k))⁻¹) • (dA k)ᴴ -
        ((v j - conj (v k)) / (x j - conj (x k)) ^ 2) • (A k)ᴴ)
    (dA j * B j - v j • dA j) + A j * dB =
      (-4 * ∑ k ∈ univ.erase j, dotProduct (s j) (s k) / (x j - x k) ^ 3) • A j := by
  intro A B v dA dB; obtain ⟨-, him, hinj, hss, hsb⟩ := hcons
  let p := fullPoles x; let w := Sum.elim v (fun k ↦ conj (v k))
  let Q : Fin N ⊕ Fin N → Matrix (Fin 2) (Fin 2) ℂ := Sum.elim A (fun k ↦ (A k)ᴴ)
  let sg : Fin N ⊕ Fin N → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  let δ a b := p a - p b; let α b := (1 + sg b) / 2; let β b := (1 - sg b) / 2
  let γ b c := (sg b + sg c) / 2; let a₀ : Fin N ⊕ Fin N := Sum.inl j; let U := univ.erase a₀
  let T b c := Q a₀ * Q b * Q c; let D b c := δ a₀ b * δ a₀ c * δ b c
  let F a := TauCeti.pauli m₀ + ∑ b ∈ univ.erase a, (δ a b)⁻¹ • Q b
  let dQ a := -∑ b ∈ univ.erase a, (γ a b / δ a b ^ 2) • (Q a * Q b - Q b * Q a)
  have hne : ∀ a b, a ≠ b → δ a b ≠ 0 := fun _ _ h h0 ↦
    h (fullPoles_injective him hinj (sub_eq_zero.mp h0))
  have hD : ∀ b ∈ U, ∀ c ∈ U.erase b, δ a₀ b ≠ 0 ∧ δ a₀ c ≠ 0 ∧ δ b c ≠ 0 := fun b hb c hc ↦
    ⟨hne a₀ b (ne_of_mem_erase hb).symm, hne a₀ c (ne_of_mem_erase (mem_erase.mp hc).2).symm,
      hne b c (ne_of_mem_erase hc).symm⟩
  have hQsq : ∀ a, Q a * Q a = 0 := by
    rintro (k | k) <;> have h : A k * A k = 0 := by
      simpa only [A, sq] using (pauliC_sq_eq_zero_iff (s k)).mpr (hss k)
    exacts [h,
      by simp only [Q, Sum.elim_inr, ← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_zero]]
  have hF_inl : ∀ k, F (Sum.inl k) = B k := fun k ↦ by
    simp only [F, B, matrixFieldAt_def, sum_erase_inl, add_assoc]; rfl
  have hF_inr : ∀ k, F (Sum.inr k) = (B k)ᴴ := fun k ↦ by
    simp only [F, B, matrixFieldAt_def, sum_erase_inr, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli m₀).eq,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_inv₀, map_sub,
      RingHomCompTriple.comp_apply, RingHom.id_apply, δ, p, fullPoles, Q, Sum.elim_inl,
      Sum.elim_inr]; abel
  have hdQ_inl : ∀ k, dQ (Sum.inl k) = dA k := fun k ↦ by
    simp only [dQ, dA, pauliC_spinODERhs, sum_erase_inl]; congr 1
    rw [show ∑ l : Fin N, (γ (Sum.inl k) (Sum.inr l) / δ (Sum.inl k) (Sum.inr l) ^ 2) •
        (Q (Sum.inl k) * Q (Sum.inr l) - Q (Sum.inr l) * Q (Sum.inl k)) = 0 by simp [γ, sg],
      add_zero]; exact sum_congr rfl fun l _ ↦ by
      simp only [γ, δ, sg, p, fullPoles, Q, Sum.elim_inl, A]; norm_num
  have hdQ_inr : ∀ k, dQ (Sum.inr k) = (dA k)ᴴ := fun k ↦ by
    simp only [dQ, dA, pauliC_spinODERhs, sum_erase_inr, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Complex.star_def, map_inv₀, map_pow, map_sub]; congr 1
    rw [show ∑ l : Fin N, (γ (Sum.inr k) (Sum.inl l) / δ (Sum.inr k) (Sum.inl l) ^ 2) •
        (Q (Sum.inr k) * Q (Sum.inl l) - Q (Sum.inl l) * Q (Sum.inr k)) = 0 by simp [γ, sg],
      zero_add]; exact sum_congr rfl fun l _ ↦ by
      simp only [γ, δ, sg, p, fullPoles, Q, Sum.elim_inr, A]
      rw [← neg_sub ((pauliC (s l))ᴴ * (pauliC (s k))ᴴ), smul_neg, ← neg_smul]; congr 1; ring
  have hQF : ∀ a, Q a * F a = (sg a * w a) • Q a ∧ F a * Q a = -(sg a * w a) • Q a := by
    have hAB : ∀ k, A k * B k = v k • A k ∧ A k * B k + B k * A k = 0 := fun k ↦
      ⟨(poleVelocity_smul_pauliC_eq_mul (hss k) (hsne k) (hsb k)).symm, by
        change pauliC (s k) * matrixFieldAt m₀ (fun l ↦ pauliC (s l)) x k +
          matrixFieldAt m₀ (fun l ↦ pauliC (s l)) x k * pauliC (s k) = 0
        rw [← pauliC_spinFieldAt, pauliC_anticomm, hsb k, mul_zero, zero_smul]⟩
    rintro (k | k) <;> obtain ⟨h1, h2⟩ := hAB k
    · simp only [Q, F, sg, w, Sum.elim_inl, hF_inl k, one_mul, h1, true_and]
      rw [neg_smul, ← h1]; exact eq_neg_of_add_eq_zero_right h2
    · have h1' : (B k)ᴴ * (A k)ᴴ = conj (v k) • (A k)ᴴ := by
        rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_smul, Complex.star_def]
      simp only [Q, F, sg, w, Sum.elim_inr, hF_inr k, neg_one_mul, neg_neg]
      refine ⟨?_, h1'⟩; rw [neg_smul, ← h1']; exact eq_neg_of_add_eq_zero_right <| by
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_add,
          h2, Matrix.conjTranspose_zero]
  have hFdiff : ∀ b ∈ U, F a₀ - F b = (δ a₀ b)⁻¹ • (Q b + Q a₀) -
      ∑ c ∈ U.erase b, (δ a₀ b / (δ a₀ c * δ b c)) • Q c := fun b hb ↦ by
    have ha_mem : a₀ ∈ univ.erase b := mem_erase.mpr ⟨(ne_of_mem_erase hb).symm, mem_univ a₀⟩
    simp only [F, add_sub_add_left_eq_sub]
    rw [← add_sum_erase _ _ hb, ← add_sum_erase _ _ ha_mem, erase_right_comm, add_sub_add_comm,
      ← sum_sub_distrib, smul_add, show (δ b a₀)⁻¹ • Q a₀ = -((δ a₀ b)⁻¹ • Q a₀) by
        rw [show δ b a₀ = -δ a₀ b by simp [δ], inv_neg, neg_smul], sub_neg_eq_add, sub_eq_add_neg,
      ← sum_neg_distrib, erase_right_comm]
    congr 1; refine sum_congr rfl fun c hc ↦ ?_; obtain ⟨-, h1, h2⟩ := hD b hb c hc
    rw [← sub_smul, ← neg_smul]; congr 1; simp only [δ] at h1 h2 ⊢; field_simp [h1, h2]; ring
  have h1 : (dA j * B j - v j • dA j) + A j * dB =
      (∑ b ∈ U, -(δ a₀ b ^ 2)⁻¹ • (α b • (Q a₀ * Q b * (F a₀ - F b)) +
         β b • (Q a₀ * (F a₀ - F b) * Q b))) + ∑ b ∈ U, (δ a₀ b)⁻¹ • (Q a₀ * dQ b) := by
    rw [← hdQ_inl j, ← hF_inl j, show dB = ∑ b ∈ U, ((δ a₀ b)⁻¹ • dQ b -
        ((w a₀ - w b) / δ a₀ b ^ 2) • Q b) by simp only [U, a₀, sum_erase_inl, dB, δ, p, fullPoles,
        Q, w, Sum.elim_inl, Sum.elim_inr, hdQ_inl, hdQ_inr], Matrix.mul_sum]
    change (dQ a₀ * F a₀ - w a₀ • dQ a₀) +
        ∑ b ∈ U, Q a₀ * ((δ a₀ b)⁻¹ • dQ b - ((w a₀ - w b) / δ a₀ b ^ 2) • Q b) = _
    rw [show dQ a₀ = -∑ b ∈ U, (α b / δ a₀ b ^ 2) • (Q a₀ * Q b - Q b * Q a₀) from rfl]
    simp only [Matrix.neg_mul, smul_neg, sum_mul, smul_sum, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_smul, sum_sub_distrib]
    rw [sub_eq_add_neg (∑ b ∈ U, (δ a₀ b)⁻¹ • (Q a₀ * dQ b)),
      add_comm (∑ b ∈ U, (δ a₀ b)⁻¹ • (Q a₀ * dQ b)), ← add_assoc]
    congr 1; rw [sub_neg_eq_add, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib,
      ← sum_add_distrib]; refine sum_congr rfl fun b _ ↦ ?_
    have hwb : w b • (Q a₀ * Q b) = α b • (Q a₀ * Q b * F b) + β b • (Q a₀ * F b * Q b) := by
      rcases b with k | k
      · have h := (hQF (Sum.inl k)).1; simp only [α, β, sg, Sum.elim_inl, one_mul] at h ⊢
        rw [Matrix.mul_assoc, h, Matrix.mul_smul]; norm_num
      · have h := (hQF (Sum.inr k)).2
        simp only [α, β, sg, Sum.elim_inr, neg_one_mul, neg_neg] at h ⊢
        norm_num; rw [Matrix.mul_assoc, h, Matrix.mul_smul]
    rw [Matrix.sub_mul, Matrix.mul_assoc (Q b),
      show Q a₀ * F a₀ = w a₀ • Q a₀ by simpa [a₀, sg] using (hQF a₀).1,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    ext r c; have hrc := congr_fun (congr_fun hwb r) c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, α, β] at hrc ⊢; linear_combination (δ a₀ b ^ 2)⁻¹ * hrc
  have h2 : (∑ b ∈ U, -(δ a₀ b ^ 2)⁻¹ • (α b • (Q a₀ * Q b * (F a₀ - F b)) +
       β b • (Q a₀ * (F a₀ - F b) * Q b))) = -(∑ b ∈ U, (α b / δ a₀ b ^ 3) • T b a₀) +
      ∑ b ∈ U, ∑ c ∈ U.erase b, (α b / D b c) • T b c +
      ∑ b ∈ U, ∑ c ∈ U.erase b, (β b / D b c) • T c b := by
    rw [sum_congr rfl fun b hb ↦ show -(δ a₀ b ^ 2)⁻¹ • (α b • (Q a₀ * Q b * (F a₀ - F b)) +
          β b • (Q a₀ * (F a₀ - F b) * Q b)) = -((α b / δ a₀ b ^ 3) • T b a₀) +
          (∑ c ∈ U.erase b, (α b / D b c) • T b c) + ∑ c ∈ U.erase b, (β b / D b c) • T c b by
        have hab0 := hne a₀ b (ne_of_mem_erase hb).symm; rw [hFdiff b hb]
        set E := ∑ c ∈ U.erase b, (δ a₀ b / (δ a₀ c * δ b c)) • Q c
        have hS : ∀ (k : ℂ) (M : Fin N ⊕ Fin N → Matrix (Fin 2) (Fin 2) ℂ), (δ a₀ b ^ 2)⁻¹ •
            (k • ∑ c ∈ U.erase b, (δ a₀ b / (δ a₀ c * δ b c)) • M c) =
            ∑ c ∈ U.erase b, (k / D b c) • M c := fun k M ↦ by
          rw [smul_sum, smul_sum]; exact sum_congr rfl fun c _ ↦ by
            rw [smul_smul, smul_smul]; congr 1; simp only [D]; field_simp [hab0]
        rw [show Q a₀ * Q b * ((δ a₀ b)⁻¹ • (Q b + Q a₀) - E) =
            (δ a₀ b)⁻¹ • T b a₀ - ∑ c ∈ U.erase b, (δ a₀ b / (δ a₀ c * δ b c)) • T b c by
            simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc, hQsq b,
              Matrix.mul_zero, zero_add, E, Matrix.mul_sum, T],
          show Q a₀ * ((δ a₀ b)⁻¹ • (Q b + Q a₀) - E) * Q b =
            -∑ c ∈ U.erase b, (δ a₀ b / (δ a₀ c * δ b c)) • T c b by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hQsq b, Matrix.mul_zero, zero_add,
              hQsq a₀, Matrix.zero_mul, smul_zero, zero_sub, E, Matrix.mul_sum, Matrix.sum_mul, T],
          neg_smul]; simp only [smul_add, smul_sub, smul_neg, hS]
        rw [smul_smul, smul_smul, show (δ a₀ b ^ 2)⁻¹ * α b * (δ a₀ b)⁻¹ = α b / δ a₀ b ^ 3 by
          field_simp [hab0]]; abel,
      sum_add_distrib, sum_add_distrib, sum_neg_distrib]
  have h3 : ∑ b ∈ U, (δ a₀ b)⁻¹ • (Q a₀ * dQ b) = -(∑ b ∈ U, (α b / δ a₀ b ^ 3) • T b a₀) -
      ((∑ b ∈ U, ∑ c ∈ U.erase b, ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T b c) -
       ∑ b ∈ U, ∑ c ∈ U.erase b, ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T c b) := by
    rw [sum_congr rfl fun b hb ↦ show (δ a₀ b)⁻¹ • (Q a₀ * dQ b) = -((α b / δ a₀ b ^ 3) • T b a₀) -
          ((∑ c ∈ U.erase b, ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T b c) -
           ∑ c ∈ U.erase b, ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T c b) by
        have hab0 := hne a₀ b (ne_of_mem_erase hb).symm
        have ha_mem : a₀ ∈ univ.erase b := mem_erase.mpr ⟨(ne_of_mem_erase hb).symm, mem_univ a₀⟩
        simp only [dQ, Matrix.mul_neg, smul_neg, Matrix.mul_sum, Matrix.mul_smul, smul_sum]
        rw [← add_sum_erase _ _ ha_mem, erase_right_comm, neg_add, ← sub_eq_add_neg]; congr 1
        · rw [Matrix.mul_sub, ← Matrix.mul_assoc (Q a₀) (Q a₀), hQsq a₀, Matrix.zero_mul, sub_zero,
            ← Matrix.mul_assoc, smul_smul]; congr 2
          rw [show γ b a₀ = α b by simp [γ, α, a₀, sg]; ring,
            show δ b a₀ = -δ a₀ b by simp [δ], neg_sq]; field_simp [hab0]
        · rw [← sum_sub_distrib]; exact sum_congr rfl fun c _ ↦ by
            rw [smul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, smul_sub],
      sum_sub_distrib, sum_neg_distrib]; simp_rw [sum_sub_distrib]
  have hcancel : (∑ b ∈ U, ∑ c ∈ U.erase b, (α b / D b c) • T b c +
      ∑ b ∈ U, ∑ c ∈ U.erase b, (β b / D b c) • T c b) =
      (∑ b ∈ U, ∑ c ∈ U.erase b, ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T b c) -
      ∑ b ∈ U, ∑ c ∈ U.erase b, ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T c b := by
    rw [sum_erase_swap U (fun b c ↦ (β b / D b c) • T c b),
      sum_erase_swap U (fun b c ↦ ((δ a₀ b)⁻¹ * (γ b c / δ b c ^ 2)) • T c b),
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun b hb ↦ by
      rw [← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun c hc ↦ ?_
      obtain ⟨h1', h2', h3'⟩ := hD b hb c hc; rw [← add_smul, ← sub_smul]; congr 1
      simp only [D, α, β, γ, show δ c b = -δ b c by simp [δ], neg_sq]
      field_simp [h1', h2', h3']; simp only [δ]; ring
  rw [h1, h2, h3, add_assoc (-(∑ b ∈ U, _)), hcancel,
    show ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (-X + Y) + (-X - Y) = (-2 : ℂ) • X from
      fun X Y ↦ by rw [neg_smul, two_smul]; abel,
    show ∑ b ∈ U, (α b / δ a₀ b ^ 3) • T b a₀ =
      ∑ k ∈ univ.erase j, (((x j - x k) ^ 3)⁻¹) • (A j * A k * A j) by
        simp only [U, a₀, sum_erase_inl]
        rw [show ∑ k : Fin N, (α (Sum.inr k) / δ (Sum.inl j) (Sum.inr k) ^ 3) •
          T (Sum.inr k) (Sum.inl j) = 0 by simp [α, sg], add_zero]
        exact sum_congr rfl fun k _ ↦ by
          simp only [T, a₀, α, δ, sg, p, fullPoles, Q, Sum.elim_inl]; norm_num,
    smul_sum, mul_sum, sum_smul]
  exact sum_congr rfl fun k _ ↦ by
    rw [pauliC_mul_mul_pauliC_of_sq_zero (hss j) (A k), trace_pauliC_mul, smul_smul, smul_smul]
    congr 1; ring
section
variable {I : Set ℝ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
/-- Second-order Calogero–Moser pole evolution ODE
$\ddot{x}_j = -4 \sum_{k \neq j} \frac{\mathbf{s}_j \cdot \mathbf{s}_k}{(x_j - x_k)^3}$. -/
theorem hasDerivWithinAt_poleVelocity (hsol : IsRationalHWMSolutionOn N I m₀ s x)
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (j : Fin N) :
    HasDerivWithinAt (fun τ ↦ poleVelocity m₀ (s τ) (x τ) j)
      (-4 * ∑ k ∈ univ.erase j, dotProduct (s t j) (s t k) / (x t j - x t k) ^ 3) I t := by
  obtain ⟨-, him, hinj, hss, hsb⟩ := hsol.constraints t ht
  have hs_hd := hsol.hasDerivWithinAt_spin hI ht; have hx_hd := hsol.hasDerivWithinAt_pole hI ht
  let A τ k := pauliC (s τ k); let B τ k := matrixFieldAt m₀ (A τ) (x τ) k
  let v τ k := poleVelocity m₀ (s τ) (x τ) k; let dA k := pauliC (spinODERhs (s t) (x t) k)
  let dB : Matrix (Fin 2) (Fin 2) ℂ :=
    (∑ k ∈ univ.erase j, (((x t j - x t k)⁻¹) • dA k -
      ((v t j - v t k) / (x t j - x t k) ^ 2) • A t k)) +
    ∑ k : Fin N, (((x t j - conj (x t k))⁻¹) • (dA k)ᴴ -
      ((v t j - conj (v t k)) / (x t j - conj (x t k)) ^ 2) • (A t k)ᴴ)
  have hA_hd : ∀ k r c, HasDerivWithinAt (fun τ ↦ A τ k r c) (dA k r c) I t := fun k r c ↦ by
    have h := hasDerivWithinAt_pi.mp (hs_hd k); fin_cases r <;> fin_cases c <;>
      (simp only [A, dA, pauliC_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
       first | exact h 2 | exact (h 0).fun_sub ((h 1).const_mul Complex.I)
             | exact (h 0).fun_add ((h 1).const_mul Complex.I) | exact (h 2).fun_neg)
  have hB_hd : ∀ r c, HasDerivWithinAt (fun τ ↦ B τ j r c) (dB r c) I t := fun r c ↦ by
    have hfr : ∀ (y f : ℝ → ℂ) (dy df : ℂ), HasDerivWithinAt y dy I t →
        HasDerivWithinAt f df I t → x t j - y t ≠ 0 →
        HasDerivWithinAt (fun τ ↦ (x τ j - y τ)⁻¹ * f τ) ((x t j - y t)⁻¹ * df -
          (v t j - dy) / (x t j - y t) ^ 2 * f t) I t := fun y f dy df hy hf h0 ↦ by
      convert (show HasDerivWithinAt (fun τ ↦ (x τ j - y τ)⁻¹)
          (-(v t j - dy) / (x t j - y t) ^ 2) I t by
        simpa only [Pi.inv_def] using ((hx_hd j).fun_sub hy).inv h0).fun_mul hf using 1; ring
    simp only [B, matrixFieldAt_def, dB, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    simpa only [zero_add] using ((hasDerivWithinAt_const t I _).fun_add
      (HasDerivWithinAt.fun_sum fun k hk ↦ hfr _ _ _ _ (hx_hd k) (hA_hd k r c)
        (sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hk (hinj h).symm))).fun_add
      (HasDerivWithinAt.fun_sum fun k _ ↦ hfr _ _ _ _
        (by simpa only [Complex.star_def] using (hx_hd k).star)
        (by simpa only [Matrix.conjTranspose_apply] using (hA_hd k c r).star)
        (sub_ne_zero.mpr (pole_ne_conj him j k)))
  obtain ⟨r₀, c₀, hrc⟩ : ∃ r₀ c₀, A t j r₀ c₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hsol.spin_ne_zero t ht j (pauliC_injective ((Matrix.ext h).trans (map_zero pauliC).symm))
  have hAB_hd : HasDerivWithinAt (fun τ ↦ (A τ j * B τ j) r₀ c₀)
      ((dA j * B t j + A t j * dB) r₀ c₀) I t := by
    simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
    convert ((hA_hd j r₀ 0).fun_mul (hB_hd 0 c₀)).fun_add
      ((hA_hd j r₀ 1).fun_mul (hB_hd 1 c₀)) using 1; ring
  have heq_on : ∀ τ ∈ I, A τ j r₀ c₀ ≠ 0 → (A τ j * B τ j) r₀ c₀ / A τ j r₀ c₀ = v τ j :=
    fun τ hτ hne ↦ by
    obtain ⟨-, -, -, hssτ, hsbτ⟩ := hsol.constraints τ hτ
    have h := congr_fun (congr_fun
      (poleVelocity_smul_pauliC_eq_mul (hssτ j) (hsol.spin_ne_zero τ hτ j) (hsbτ j)) r₀) c₀
    simp only [Matrix.smul_apply, smul_eq_mul] at h; rw [← h, mul_div_cancel_right₀ _ hne]
  have hdiv := (hAB_hd.fun_div (hA_hd j r₀ c₀) hrc).congr_of_eventuallyEq
    (by filter_upwards [self_mem_nhdsWithin, (hA_hd j r₀ c₀).continuousWithinAt.eventually_ne hrc]
        with τ hτ hne using (heq_on τ hτ hne).symm) (heq_on t ht hrc).symm
  convert hdiv using 1; have hABt := congr_fun (congr_fun
    (poleVelocity_smul_pauliC_eq_mul (hss j) (hsol.spin_ne_zero t ht j) (hsb j)) r₀) c₀
  have hcm := congr_fun (congr_fun
    (calogeroMoser_matrix_algebra (hsol.constraints t ht) (hsol.spin_ne_zero t ht) j) r₀) c₀
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hABt hcm ⊢
  field_simp [hrc]; linear_combination -hcm * A t j r₀ c₀ - hABt * dA j r₀ c₀
theorem hasDerivWithinAt_poleVelocity_matrix (hsol : IsRationalHWMSolutionOn N I m₀ s x)
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (j : Fin N) :
    HasDerivWithinAt (fun τ ↦ poleVelocity m₀ (s τ) (x τ) j)
      (-2 * ∑ k ∈ univ.erase j, (pauliC (s t j) * pauliC (s t k)).trace / (x t j - x t k) ^ 3)
      I t := by
  convert hasDerivWithinAt_poleVelocity hsol hI ht j using 1
  simp_rw [trace_pauliC_mul, mul_div_assoc, ← mul_sum]; ring
theorem IsRationalHWMSolution.hasDerivAt_poleVelocity (hsol : IsRationalHWMSolution N m₀ s x)
    (t : ℝ) (j : Fin N) : HasDerivAt (fun τ ↦ poleVelocity m₀ (s τ) (x τ) j)
      (-4 * ∑ k ∈ univ.erase j, dotProduct (s t j) (s t k) / (x t j - x t k) ^ 3) t :=
  (hasDerivWithinAt_poleVelocity hsol uniqueDiffOn_univ (Set.mem_univ t) j).hasDerivAt
    Filter.univ_mem
/-- The derivative of total pole velocity $\sum_{j=1}^N \dot{x}_j(t)$ vanishes identically. -/
theorem hasDerivWithinAt_sum_poleVelocity_zero (hsol : IsRationalHWMSolutionOn N I m₀ s x)
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun τ ↦ ∑ j : Fin N, poleVelocity m₀ (s τ) (x τ) j) 0 I t := by
  have h := HasDerivWithinAt.fun_sum
    fun j (_ : j ∈ univ) ↦ hasDerivWithinAt_poleVelocity hsol hI ht j
  have hneg : (∑ j : Fin N, ∑ k ∈ univ.erase j, dotProduct (s t j) (s t k) / (x t j - x t k) ^ 3) =
      -(∑ j : Fin N, ∑ k ∈ univ.erase j, dotProduct (s t j) (s t k) / (x t j - x t k) ^ 3) := by
    nth_rw 1 [sum_erase_swap univ (fun j k ↦ dotProduct (s t j) (s t k) / (x t j - x t k) ^ 3)]
    rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ ↦ by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_comm (s t k) (s t j),
        show (x t k - x t j) ^ 3 = -((x t j - x t k) ^ 3) by ring, div_neg]
  rwa [show ∑ j : Fin N, (-4 * ∑ k ∈ univ.erase j,
      dotProduct (s t j) (s t k) / (x t j - x t k) ^ 3) = 0 by
    rw [← mul_sum]; linear_combination (-2 : ℂ) * hneg] at h
private lemma eq_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hconv : Convex ℝ I) (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ :=
  sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
    ((hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
      (fun _ _ ↦ by simp) ht₂ ht₁).trans_eq (zero_mul _)) (norm_nonneg _)
/-- Conservation of total pole velocity $\sum_{j=1}^N \dot{x}_j(t)$ on any convex time domain. -/
theorem sum_poleVelocity_const (hsol : IsRationalHWMSolutionOn N I m₀ s x)
    (hI : UniqueDiffOn ℝ I) (hconv : Convex ℝ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ∑ j : Fin N, poleVelocity m₀ (s t₁) (x t₁) j =
      ∑ j : Fin N, poleVelocity m₀ (s t₂) (x t₂) j :=
  eq_of_hasDerivWithinAt_zero hconv
    (fun _ ht ↦ hasDerivWithinAt_sum_poleVelocity_zero hsol hI ht) ht₁ ht₂
/-- Conservation of total pole imaginary part on any convex time domain. -/
theorem sum_pole_im_const (hsol : IsRationalHWMSolutionOn N I m₀ s x) (hI : UniqueDiffOn ℝ I)
    (hconv : Convex ℝ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ∑ j : Fin N, (x t₁ j).im = ∑ j : Fin N, (x t₂ j).im :=
  eq_of_hasDerivWithinAt_zero hconv (fun t ht ↦ by
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (HasDerivWithinAt.fun_sum fun j (_ : j ∈ univ) ↦ hsol.hasDerivWithinAt_pole hI ht j)
    have h0 := sum_poleVelocity_im_eq_zero (hsol.constraints t ht) (hsol.spin_ne_zero t ht)
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.im_sum, h0] using him) ht₁ ht₂
end
/-! ### 4. Genuine Non-Degenerate Inhabitant: Blaschke $N$-Soliton Traveling Waves -/
/-- Asymptotic spin vector $\mathbf{m}_0 = (\sqrt{1 - v^2}, 0, -v)$ for Blaschke waves. -/
def blaschkeM0 (v : ℝ) : Fin 3 → ℝ := ![Real.sqrt (1 - v ^ 2), 0, -v]
theorem blaschkeM0_def (v : ℝ) : blaschkeM0 v = ![Real.sqrt (1 - v ^ 2), 0, -v] := rfl
/-- Residue of the Blaschke product $\prod_{k=1}^N \frac{z - \bar{a}_k}{z - a_k}$ at $z = a_j$. -/
def blaschkeResidue (a : Fin N → ℂ) (j : Fin N) : ℂ :=
  (a j - conj (a j)) * ∏ k ∈ univ.erase j, ((a j - conj (a k)) / (a j - a k))
theorem blaschkeResidue_def (a : Fin N → ℂ) (j : Fin N) : blaschkeResidue a j =
    (a j - conj (a j)) * ∏ k ∈ univ.erase j, ((a j - conj (a k)) / (a j - a k)) := rfl
/-- Constant spin vector for the $j$-th pole of an $N$-soliton Blaschke traveling wave. -/
def blaschkeSpin (v : ℝ) (a : Fin N → ℂ) (j : Fin N) : Fin 3 → ℂ :=
  ((Real.sqrt (1 - v ^ 2) / 2 : ℝ) : ℂ) • ![blaschkeResidue a j, Complex.I * blaschkeResidue a j, 0]
theorem blaschkeSpin_def (v : ℝ) (a : Fin N → ℂ) (j : Fin N) :
    blaschkeSpin v a j = ((Real.sqrt (1 - v ^ 2) / 2 : ℝ) : ℂ) •
      ![blaschkeResidue a j, Complex.I * blaschkeResidue a j, 0] := rfl
/-- Pole trajectory $x_j(t) = a_j + v t$ for a Blaschke traveling wave. -/
def blaschkePole (v : ℝ) (a : Fin N → ℂ) (t : ℝ) (j : Fin N) : ℂ := a j + ((v * t : ℝ) : ℂ)
theorem blaschkePole_def (v : ℝ) (a : Fin N → ℂ) (t : ℝ) (j : Fin N) :
    blaschkePole v a t j = a j + ((v * t : ℝ) : ℂ) := rfl
theorem blaschkeResidue_ne_zero {a : Fin N → ℂ} (ha_inj : Function.Injective a)
    (ha_im : ∀ j, 0 < (a j).im) (j : Fin N) : blaschkeResidue a j ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (pole_ne_conj ha_im j j)) <| prod_ne_zero_iff.mpr fun k hk ↦
    div_ne_zero (sub_ne_zero.mpr (pole_ne_conj ha_im j k))
      (sub_ne_zero.mpr fun h ↦ ne_of_mem_erase hk (ha_inj h).symm)
theorem blaschkeSpin_ne_zero {v : ℝ} {a : Fin N → ℂ} (hv : |v| < 1)
    (ha_inj : Function.Injective a) (ha_im : ∀ j, 0 < (a j).im) (j : Fin N) :
    blaschkeSpin v a j ≠ 0 := fun h ↦ by
  have h0 := congr_fun h 0; have hsq : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.mp hv]
  simp only [blaschkeSpin_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Pi.zero_apply] at h0
  exact blaschkeResidue_ne_zero ha_inj ha_im j
    ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity)))
theorem blaschkeSpin_dotProduct_eq_zero (v : ℝ) (a : Fin N → ℂ) (j k : Fin N) :
    dotProduct (blaschkeSpin v a j) (blaschkeSpin v a k) = 0 := by
  simp only [blaschkeSpin_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring_nf; simp [Complex.I_sq]
theorem blaschkeSpin_crossProduct_eq_zero (v : ℝ) (a : Fin N → ℂ) (j k : Fin N) :
    crossProduct (blaschkeSpin v a j) (blaschkeSpin v a k) = 0 := by
  ext r; fin_cases r <;> simp [blaschkeSpin_def, cross_apply]; ring
/-- Partial-fraction identity for the finite Blaschke product. -/
theorem blaschkeProd_eq_one_add_sum {a : Fin N → ℂ} (ha_inj : Function.Injective a) {z : ℂ}
    (hz : ∀ j, z ≠ a j) : ∏ k : Fin N, ((z - conj (a k)) / (z - a k)) =
      1 + ∑ j : Fin N, blaschkeResidue a j / (z - a j) := by
  let r (S : Finset (Fin N)) (j : Fin N) :=
    (a j - conj (a j)) * ∏ k ∈ S.erase j, ((a j - conj (a k)) / (a j - a k))
  suffices h : ∀ (S : Finset (Fin N)) (w : ℂ), (∀ j ∈ S, w ≠ a j) →
      ∏ k ∈ S, ((w - conj (a k)) / (w - a k)) = 1 + ∑ j ∈ S, r S j / (w - a j) by
    simpa only [blaschkeResidue_def] using h univ z fun j _ ↦ hz j
  intro S; induction S using Finset.induction_on with
  | empty => intro w _; simp
  | @insert m S hm ih =>
    intro w hw; have hwm : w - a m ≠ 0 := sub_ne_zero.mpr (hw m (mem_insert_self m S))
    have hws : ∀ j ∈ S, w ≠ a j := fun j hj ↦ hw j (mem_insert_of_mem hj)
    have hms : ∀ j ∈ S, a m ≠ a j := fun j hj h ↦ hm (ha_inj h ▸ hj)
    rw [prod_insert hm, ih w hws, mul_add, mul_one, sum_insert hm, mul_sum,
      show r (insert m S) m = (a m - conj (a m)) * ∏ k ∈ S, ((a m - conj (a k)) / (a m - a k)) by
        simp only [r, erase_insert hm],
      show (w - conj (a m)) / (w - a m) = 1 + (a m - conj (a m)) / (w - a m) by
        field_simp [hwm]; ring]
    rw [sum_congr rfl fun j hj ↦ show (1 + (a m - conj (a m)) / (w - a m)) * (r S j / (w - a j)) =
          (a m - conj (a m)) / (w - a m) * (r S j / (a m - a j)) + r (insert m S) j / (w - a j) by
        have hr : r (insert m S) j = ((a j - conj (a m)) / (a j - a m)) * r S j := by
          dsimp only [r]; rw [erase_insert_of_ne (fun h : m = j ↦ hm (h ▸ hj)),
            prod_insert (fun h ↦ hm (mem_of_mem_erase h))]; ring
        rw [hr]; have := sub_ne_zero.mpr (hws j hj); have := sub_ne_zero.mpr (hms j hj)
        have := sub_ne_zero.mpr (hms j hj).symm; field_simp; ring,
      sum_add_distrib, ← mul_sum, ih (a m) hms]; ring
/-- Every pole of a Blaschke $N$-soliton traveling wave has canonical velocity equal to $v$. -/
theorem blaschke_poleVelocity_eq {v : ℝ} {a : Fin N → ℂ} (hv : |v| < 1)
    (ha_inj : Function.Injective a) (ha_im : ∀ j, 0 < (a j).im) (t : ℝ) (j : Fin N) :
    poleVelocity (blaschkeM0 v) (blaschkeSpin v a) (blaschkePole v a t) j = (v : ℂ) := by
  have hns_ne : (spinNormSq (blaschkeSpin v a j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt ((spinNormSq_pos_iff _).mpr (blaschkeSpin_ne_zero hv ha_inj ha_im j)))
  have hcross : crossProduct (blaschkeSpin v a j) (vecConj (blaschkeSpin v a j)) =
      ![0, 0, -Complex.I * (spinNormSq (blaschkeSpin v a j) : ℂ)] := by
    rw [← dotProduct_vecConj_self]; ext r; fin_cases r <;>
      simp [blaschkeSpin_def, cross_apply, dotProduct, Fin.sum_univ_three]
    ring_nf; rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring
  have hB2 : spinFieldAt (blaschkeM0 v) (blaschkeSpin v a) (blaschkePole v a t) j 2 = (-v : ℂ) := by
    rw [spinFieldAt_def, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp [blaschkeM0_def, blaschkeSpin_def]
  rw [poleVelocity_def, hcross]; simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, hB2]
  field_simp [hns_ne]; ring_nf; simp only [Complex.I_sq]; ring
/-- Global Blaschke $N$-soliton traveling-wave solutions to the Half-Wave Maps equation. -/
theorem isRationalHWMSolution_blaschkeTravelingWave {v : ℝ} {a : Fin N → ℂ} (hv : |v| < 1)
    (ha_inj : Function.Injective a) (ha_im : ∀ j, 0 < (a j).im) :
    IsRationalHWMSolution N (blaschkeM0 v) (fun _ ↦ blaschkeSpin v a) (blaschkePole v a) := by
  have h1m : 0 ≤ 1 - v ^ 2 := by nlinarith [abs_lt.mp hv]
  have hm₀ : dotProduct (blaschkeM0 v) (blaschkeM0 v) = 1 := by
    simp [blaschkeM0_def, dotProduct, Fin.sum_univ_three, ← sq, Real.sq_sqrt h1m]
  have hpole_im : ∀ t j, 0 < (blaschkePole v a t j).im :=
    fun t j ↦ by simpa [blaschkePole_def] using ha_im j
  have hpole_inj : ∀ t, Function.Injective (blaschkePole v a t) :=
    fun t j k h ↦ ha_inj (by simpa [blaschkePole_def] using h)
  have hcons : ∀ t ∈ Set.univ, SatisfiesConstraints (blaschkeM0 v) (blaschkeSpin v a)
      (blaschkePole v a t) := fun t _ ↦ ⟨hm₀, hpole_im t, hpole_inj t, by
    have h := (satisfiesConstraints_iff_sphere hm₀ (hpole_im t) (hpole_inj t)).mpr fun u ↦ by
      set w : ℝ := u - v * t; set c : ℂ := ((Real.sqrt (1 - v ^ 2) : ℝ) : ℂ)
      set B := ∏ k : Fin N, (((w : ℂ) - conj (a k)) / ((w : ℂ) - a k))
      have hB := blaschkeProd_eq_one_add_sum ha_inj (fun j ↦ pole_ne_ofReal ha_im w j)
      have hBBc : B * conj B = 1 := by
        simp only [B, map_prod, map_div₀, map_sub, Complex.conj_ofReal,
          RingHomCompTriple.comp_apply, RingHom.id_apply, ← prod_mul_distrib]
        exact prod_eq_one fun k _ ↦ by
          have := sub_ne_zero.mpr (pole_ne_ofReal ha_im w k)
          have := sub_ne_zero.mpr (conj_pole_ne_ofReal ha_im w k); field_simp
      have hneg : ratSolNeg (blaschkeSpin v a) (blaschkePole v a t) u =
          (c / 2 * (B - 1)) • ![1, Complex.I, 0] := by
        rw [ratSolNeg_def, show B - 1 = ∑ j : Fin N, blaschkeResidue a j / ((w : ℂ) - a j) by
          linear_combination hB, mul_sum, sum_smul]; refine sum_congr rfl fun j _ ↦ ?_
        rw [show (u : ℂ) - blaschkePole v a t j = (w : ℂ) - a j by simp [blaschkePole_def, w]; ring]
        ext r; fin_cases r <;> simp [blaschkeSpin_def, c, div_eq_mul_inv] <;> ring
      have hcsq : c ^ 2 = 1 - (v : ℂ) ^ 2 := by simp [c, ← Complex.ofReal_pow, Real.sq_sqrt h1m]
      rw [show ratSolSpin (blaschkeM0 v) (blaschkeSpin v a) (blaschkePole v a t) u =
          vecReal (blaschkeM0 v) + (c / 2 * (B - 1)) • ![1, Complex.I, 0] +
            vecConj ((c / 2 * (B - 1)) • ![1, Complex.I, 0]) by
        rw [ratSolSpin_def, ← hneg, vecConj_ratSolNeg, Complex.conj_ofReal]]
      simp [dotProduct, Fin.sum_univ_three, vecReal_def, vecConj_def, blaschkeM0_def, c,
        map_ofNat, Matrix.vecHead, Matrix.vecTail]
      ring_nf; simp only [Complex.I_sq]; linear_combination c ^ 2 * hBBc + hcsq
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hxd_hd : ∀ t j, HasDerivWithinAt (fun τ ↦ blaschkePole v a τ j) (v : ℂ) Set.univ t := by
    intro t j
    simpa only [blaschkePole_def, zero_add, Function.comp_def, Complex.ofRealCLM_apply] using
      (hasDerivWithinAt_const t Set.univ (a j)).fun_add
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
          (by simpa using (hasDerivWithinAt_id t Set.univ).const_mul v))
  refine (isRationalHWMSolutionOn_iff_ode uniqueDiffOn_univ hcons
    (fun _ _ j ↦ blaschkeSpin_ne_zero hv ha_inj ha_im j)
    (fun t _ j ↦ (hasDerivWithinAt_const t Set.univ (blaschkeSpin v a j)).differentiableWithinAt)
    (fun t _ j ↦ (hxd_hd t j).differentiableWithinAt)).mpr fun t _ j ↦ ⟨?_, ?_⟩
  · rw [show spinODERhs (blaschkeSpin v a) (blaschkePole v a t) j = 0 by
      simp [spinODERhs_def, blaschkeSpin_crossProduct_eq_zero]]
    exact hasDerivWithinAt_const t Set.univ (blaschkeSpin v a j)
  · rw [blaschke_poleVelocity_eq hv ha_inj ha_im t j]; exact hxd_hd t j
end Papers.arxiv_2502_08604
