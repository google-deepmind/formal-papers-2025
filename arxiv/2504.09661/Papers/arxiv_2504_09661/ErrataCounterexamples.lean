module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.CombinatorialApproach
public import Papers.arxiv_2504_09661.KasteleynEvaluation
public import Papers.arxiv_2504_09661.StarTriangle
public import Papers.arxiv_2504_09661.StarTriangleElliptic
public import Papers.arxiv_2504_09661.FermionicFormulation
public import Papers.arxiv_2504_09661.KaufmanSpinor

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Errata Counterexamples for "Ising 100: review of solutions" (`arXiv:2504.09661v1`)

Compiling Lean counterexamples on canonical carriers witnessing each verified compiled-source
discrepancy in Sections 2–6 and Section 8 of `main_ising.tex`
(`arXiv:2504.09661v1`). Every counterexample satisfies the standing physical and mathematical
assumptions of the corresponding section (positive ferromagnetic couplings, fugacities in
$(0, 1)$, roots of unity on the unit circle, non-degenerate $SO(4)$ rotations, and genuine
multi-qubit Clifford operators on `QuantumInformation.QubitSpace`).

## Summary of verified counterexamples
1. **Section 2, L517 & L585**: `erratum_sec2_L517_kwSquareBlock_det`,
   `erratum_sec2_L517_kwSquareBlock_swap` (swapped $x, y$ and signs in the $4 \times 4$
   Kac–Ward determinant), and `erratum_sec2_L585_pottsWard_allPlus` (high-temperature sign
   $-\sqrt{P_1}$ omitted in eq. `eq:Zmn`).
2. **Section 2, L750–759**: `erratum_sec2_L750_kwTriangularBlock_matrix` (missing $y$ at `(2, 4)`
   and missing $\bar{\alpha}$ at `(6, 3)` in the printed $6 \times 6$ matrix) and
   `erratum_sec2_L758_kwTriangularBlock_det` / `erratum_sec2_L758_triangularIntegrandTanh`
   (quadratic $y^2, x^2, z^2$ coefficients instead of linear $x, y, z$).
3. **Section 3.5, L1979**: `erratum_sec3_L1979_antiperiodic_eigenvalue` (printed antiperiodic
   eigenvalue $e^{2\pi i(n+1)/N}$ of $H_N^-$ satisfies $\lambda^N = 1 \ne -1$, hence is never
   an eigenvalue of $H_N^-$ for any $N \ge 1$).
4. **Section 4, L2452**: `erratum_sec4_L2452_starTriangle_cos` (printed $\cos(2 L_3)$ instead of
   $\cosh(2 L_3)$ fails for every triple of positive couplings $L_1, L_2, L_3 > 0$).
5. **Section 4, L2599–2605**: `erratum_sec4_L2601_baxterA_printed_deriv` and
   `erratum_sec4_L2604_baxterB_printed_deriv` (printed $\sinh^2(2x)$ inside $\int_0^{2K}$ yields
   $\sinh^2(4K)$ upon differentiation rather than $\sinh^2(2K)$ of eq. `fprime`, L2591).
6. **Section 4, L2788**: `erratum_sec4_L2788_ode_a_prime` (printed
   $a'(k) = k b'(k) + (1 + k^2) c(k)$ fails for all $k \in (0, 1)$ since $a'(k) < 0 < a(k)$).
7. **Section 5, L3686–3701**: `erratum_sec5_L3686_samuelPrintedMat_det`,
   `erratum_sec5_L3686_samuelPrintedMat_general`, and `erratum_sec5_L3699_samuel_ising_sign`
   (sign discrepancies in entries `(3, 2)` and `(4, 1)` of the printed $4 \times 4$ matrix vs
   L3695 / `det_samuelBipartiteMat` and `fermionicDet`, plus $b_h = b_v = -1$ monomer sign vs
   L3699–3701).
8. **Section 6, L4070–4084**: `erratum_sec6_L4074_spinLift_order_reversal` (forward conjugation
   $S(O)\Gamma_k S(O)^{-1} = \sum_j O_{kj}\Gamma_j$ composes as $O' O$ rather than $O O'$).
9. **Section 8, L6113**: `erratum_sec8_L6113_fermion_commutator` and
   `erratum_sec8_L6113_matrix_commutator_ne_one` (CAR printed as commutator $[c_k, c_{k'}^\dagger]
   = \delta_{kk'}$ fails on `QubitSpace 1` and in every finite-dimensional matrix algebra over
   $\mathbb{C}$ by tracelessness).
10. **Section 8, L6331 & L6353/L6357**: `erratum_sec8_L6331_beta_factorization` (extraneous
    $e^{-iq}$ in $\beta_p$), `erratum_sec8_L6357_sin_two_psi` (factor-of-2 error in
    $\sin 2\psi$), and `erratum_sec8_L6353_eta_add_conj` (factor-of-2 error in
    $\eta_{p,q} + \bar{\eta}_{p,q}$).
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex MeasureTheory QuantumInformation TauCeti.Real
open scoped Matrix

/-! ### 1. Section 2, L517: Square-Lattice 4×4 Kac–Ward Determinant -/

/-- Counterexample to Section 2, L517 (`main_ising.tex`, `arXiv:2504.09661v1`): the determinant
of the $4 \times 4$ Kac–Ward matrix `kwSquareBlock x y χ ζ` at fugacities $x = 1/2, y = 1/3$
and roots of unity $\chi = 1, \zeta = 1$ equals $25/9$, whereas the printed formula at L517
evaluates to $0$. -/
theorem erratum_sec2_L517_kwSquareBlock_det :
    (kwSquareBlock (1 / 2 : ℂ) (1 / 3 : ℂ) 1 1).det ≠
      (1 + (1 / 2 : ℂ) ^ 2) * (1 + (1 / 3 : ℂ) ^ 2) -
        (1 / 3 : ℂ) * (1 - (1 / 2 : ℂ) ^ 2) * (1 + (1 : ℂ)⁻¹) -
        (1 / 2 : ℂ) * (1 - (1 / 3 : ℂ) ^ 2) * (1 + (1 : ℂ)⁻¹) := by
  rw [det_kwSquareBlock _ _ one_ne_zero one_ne_zero]
  norm_num

/-- Counterexample isolating the swapped $x, y$ coefficients at Section 2, L517
(`main_ising.tex`, `arXiv:2504.09661v1`): even after negating couplings to $(-1/2, -1/3)$ so the
sign convention matches L517, evaluating at fourth roots of unity $\chi = i, \zeta = 1$ gives
$8/9 \ne 1/2$. -/
theorem erratum_sec2_L517_kwSquareBlock_swap :
    (kwSquareBlock (-(1 / 2 : ℂ)) (-(1 / 3 : ℂ)) Complex.I 1).det ≠
      (1 + (1 / 2 : ℂ) ^ 2) * (1 + (1 / 3 : ℂ) ^ 2) -
        (1 / 3 : ℂ) * (1 - (1 / 2 : ℂ) ^ 2) * (Complex.I + Complex.I⁻¹) -
        (1 / 2 : ℂ) * (1 - (1 / 3 : ℂ) ^ 2) * (1 + (1 : ℂ)⁻¹) := by
  rw [det_kwSquareBlock _ _ Complex.I_ne_zero one_ne_zero, inv_I]
  norm_num

/-- Counterexample to the all-plus Potts–Ward formula (`eq:Zmn`) at Section 2, L585
(`main_ising.tex`, `arXiv:2504.09661v1`): at positive isotropic high-temperature couplings
$H' = H = 1/4$ on the $1 \times 1$ torus, $H' < H^* = \mathrm{dualCoupling}(H)$ and
$P_1(-H, -H') = 4(1 - \sinh(1/2))^2 > 0$, so the exact partition function
`torusPartition 1 1 (1/4) (1/4)` (whose $\sqrt{P_1}$ term enters with sign $-1$) differs from
the printed all-plus sum $\frac{1}{2}(\sqrt{P_1} + \sqrt{P_2} + \sqrt{P_3} + \sqrt{P_4})$. -/
theorem erratum_sec2_L585_pottsWard_allPlus :
    (1 / 4 : ℝ) < dualCoupling (1 / 4) ∧
    0 < pottsWardP 1 1 (1 / 4) (1 / 4) 1 1 ∧
    torusPartition 1 1 (1 / 4) (1 / 4) ≠
      (1 / 2 : ℝ) *
        (Real.sqrt (pottsWardP 1 1 (1 / 4) (1 / 4) 1 1) +
         Real.sqrt (pottsWardP 1 1 (1 / 4) (1 / 4) 1 (-1)) +
         Real.sqrt (pottsWardP 1 1 (1 / 4) (1 / 4) (-1) 1) +
         Real.sqrt (pottsWardP 1 1 (1 / 4) (1 / 4) (-1) (-1))) := by
  have hsh_lt : Real.sinh (1 / 2 : ℝ) < 1 := by
    have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [hexp_sq]; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hdual : (1 / 4 : ℝ) < dualCoupling (1 / 4) := by
    have hmul := sinh_two_mul_dualCoupling (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    have hsh_pos : 0 < Real.sinh (1 / 2 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    rw [h2] at hmul
    have hlt : Real.sinh (2 * (1 / 4 : ℝ)) < Real.sinh (2 * dualCoupling (1 / 4)) := by
      rw [h2]; nlinarith
    linarith [Real.sinh_strictMono.lt_iff_lt.mp hlt]
  have hP1 : 0 < pottsWardP 1 1 (1 / 4) (1 / 4) 1 1 := by
    rw [pottsWardP_eq_prod (by norm_num) (by norm_num) (1 / 4) (1 / 4) (Or.inl rfl) (Or.inl rfl)]
    simp only [Finset.prod_range_one, sectorAngle_def, ↓reduceIte, Nat.cast_zero, mul_zero,
      zero_div, onsagerIntegrandHyp_def, Real.cos_zero, mul_one,
      show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]
    have hcs := Real.cosh_sq_sub_sinh_sq (1 / 2 : ℝ)
    have hfact : 4 * (Real.cosh (1 / 2 : ℝ) * Real.cosh (1 / 2 : ℝ) -
        Real.sinh (1 / 2 : ℝ) - Real.sinh (1 / 2 : ℝ)) =
        4 * (1 - Real.sinh (1 / 2 : ℝ)) ^ 2 := by
      linear_combination 4 * hcs
    rw [hfact]
    exact mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  refine ⟨hdual, hP1, fun heq ↦ ?_⟩
  rw [torusPartition_eq_pottsWard (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at heq
  simp only [hdual, ↓reduceIte] at heq
  have hsq0 : Real.sqrt (pottsWardP 1 1 (1 / 4) (1 / 4) 1 1) = 0 := by linarith
  exact (Real.sqrt_pos.mpr hP1).ne' hsq0

/-! ### 2. Section 2, L750–759: Triangular-Lattice 6×6 Potts Matrix and Determinant -/

/-- The $6 \times 6$ triangular-lattice matrix literally printed at Section 2, L751–756
(`main_ising.tex`, `arXiv:2504.09661v1`), omitting $y$ in entry $(2, 4)$ and $\bar{\alpha}$ in
entry $(6, 3)$. -/
noncomputable def kwTriangularBlockPrinted (x y z χ ζ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1 + x * χ⁻¹, 0, kwAlpha6 * y * ζ⁻¹, kwAlpha6Conj ^ 2 * y * ζ,
       kwAlpha6Conj * z * ζ * χ⁻¹, kwAlpha6 ^ 2 * z * ζ⁻¹ * χ;
     0, 1 + x * χ, kwAlpha6Conj ^ 2 * y * ζ⁻¹, kwAlpha6 * ζ,
       kwAlpha6 ^ 2 * z * ζ * χ⁻¹, kwAlpha6Conj * z * ζ⁻¹ * χ;
     kwAlpha6Conj * x * χ⁻¹, kwAlpha6 ^ 2 * x * χ, 1 + y * ζ⁻¹, 0,
       kwAlpha6Conj ^ 2 * z * ζ * χ⁻¹, kwAlpha6 * z * ζ⁻¹ * χ;
     kwAlpha6 ^ 2 * x * χ⁻¹, kwAlpha6Conj * x * χ, 0, 1 + y * ζ,
       kwAlpha6 * z * ζ * χ⁻¹, kwAlpha6Conj ^ 2 * z * ζ⁻¹ * χ;
     kwAlpha6 * x * χ⁻¹, kwAlpha6Conj ^ 2 * x * χ, kwAlpha6 ^ 2 * y * ζ⁻¹,
       kwAlpha6Conj * y * ζ, 1 + z * ζ * χ⁻¹, 0;
     kwAlpha6Conj ^ 2 * x * χ⁻¹, kwAlpha6 * x * χ, y * ζ⁻¹, kwAlpha6 ^ 2 * y * ζ,
       0, 1 + z * ζ⁻¹ * χ]

private noncomputable def kwTriPrintedA : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3 / 2, 0, kwAlpha6 / 3, kwAlpha6Conj ^ 2 / 3;
     0, 3 / 2, kwAlpha6Conj ^ 2 / 3, kwAlpha6;
     kwAlpha6Conj / 2, kwAlpha6 ^ 2 / 2, 4 / 3, 0;
     kwAlpha6 ^ 2 / 2, kwAlpha6Conj / 2, 0, 4 / 3]

private noncomputable def kwTriPrintedB : Matrix (Fin 4) (Fin 2) ℂ :=
  !![kwAlpha6Conj / 4, kwAlpha6 ^ 2 / 4;
     kwAlpha6 ^ 2 / 4, kwAlpha6Conj / 4;
     kwAlpha6Conj ^ 2 / 4, kwAlpha6 / 4;
     kwAlpha6 / 4, kwAlpha6Conj ^ 2 / 4]

private noncomputable def kwTriPrintedC : Matrix (Fin 2) (Fin 4) ℂ :=
  !![kwAlpha6 / 2, kwAlpha6Conj ^ 2 / 2, kwAlpha6 ^ 2 / 3, kwAlpha6Conj / 3;
     kwAlpha6Conj ^ 2 / 2, kwAlpha6 / 2, 1 / 3, kwAlpha6 ^ 2 / 3]

private noncomputable def kwTriPrintedD : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(5 / 4 : ℂ), 0; 0, 5 / 4]

private noncomputable def kwTriPrintedM4 (s3 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![13 / 10, 0, -1 / 30 + 2 * s3 / 15 - s3 * Complex.I / 30 + 2 * Complex.I / 15,
       1 / 6 - s3 * Complex.I / 6;
     0, 13 / 10, -s3 / 30 + 1 / 5 - s3 * Complex.I / 5 + Complex.I / 30,
       13 * s3 / 30 + 13 * Complex.I / 30;
     3 * s3 / 20 - 3 * Complex.I / 20, 1 / 4 + s3 * Complex.I / 4,
       -s3 / 30 + 19 / 15 - Complex.I / 30, 0;
     1 / 4 + s3 * Complex.I / 4, 3 * s3 / 20 - 3 * Complex.I / 20,
       -1 / 30 - Complex.I / 15 + s3 * Complex.I / 30, 6 / 5]

private lemma kwTriPrinted_blk_eq :
    kwTriangularBlockPrinted (1 / 2 : ℂ) (1 / 3 : ℂ) (1 / 4 : ℂ) 1 1 =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks kwTriPrintedA kwTriPrintedB kwTriPrintedC kwTriPrintedD) := by
  let A0 : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1 + (1 / 2 : ℂ) * 1⁻¹, 0, kwAlpha6 * (1 / 3) * 1⁻¹, kwAlpha6Conj ^ 2 * (1 / 3) * 1;
       0, 1 + (1 / 2) * 1, kwAlpha6Conj ^ 2 * (1 / 3) * 1⁻¹, kwAlpha6 * 1;
       kwAlpha6Conj * (1 / 2) * 1⁻¹, kwAlpha6 ^ 2 * (1 / 2) * 1, 1 + (1 / 3) * 1⁻¹, 0;
       kwAlpha6 ^ 2 * (1 / 2) * 1⁻¹, kwAlpha6Conj * (1 / 2) * 1, 0, 1 + (1 / 3) * 1]
  let B0 : Matrix (Fin 4) (Fin 2) ℂ :=
    !![kwAlpha6Conj * (1 / 4) * 1 * 1⁻¹, kwAlpha6 ^ 2 * (1 / 4) * 1⁻¹ * 1;
       kwAlpha6 ^ 2 * (1 / 4) * 1 * 1⁻¹, kwAlpha6Conj * (1 / 4) * 1⁻¹ * 1;
       kwAlpha6Conj ^ 2 * (1 / 4) * 1 * 1⁻¹, kwAlpha6 * (1 / 4) * 1⁻¹ * 1;
       kwAlpha6 * (1 / 4) * 1 * 1⁻¹, kwAlpha6Conj ^ 2 * (1 / 4) * 1⁻¹ * 1]
  let C0 : Matrix (Fin 2) (Fin 4) ℂ :=
    !![kwAlpha6 * (1 / 2) * 1⁻¹, kwAlpha6Conj ^ 2 * (1 / 2) * 1,
         kwAlpha6 ^ 2 * (1 / 3) * 1⁻¹, kwAlpha6Conj * (1 / 3) * 1;
       kwAlpha6Conj ^ 2 * (1 / 2) * 1⁻¹, kwAlpha6 * (1 / 2) * 1,
         (1 / 3) * 1⁻¹, kwAlpha6 ^ 2 * (1 / 3) * 1]
  let D0 : Matrix (Fin 2) (Fin 2) ℂ :=
    !![1 + (1 / 4 : ℂ) * 1 * 1⁻¹, 0; 0, 1 + (1 / 4 : ℂ) * 1⁻¹ * 1]
  have hA0 : A0 = kwTriPrintedA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A0, kwTriPrintedA] <;> ring
  have hB0 : B0 = kwTriPrintedB := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B0, kwTriPrintedB] <;> ring
  have hC0 : C0 = kwTriPrintedC := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C0, kwTriPrintedC] <;> ring
  have hD0 : D0 = kwTriPrintedD := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D0, kwTriPrintedD] <;> ring
  rw [← hA0, ← hB0, ← hC0, ← hD0]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma kwTriPrinted_schur_eq :
    kwTriPrintedA -
        kwTriPrintedB * ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * kwTriPrintedC =
      kwTriPrintedM4 ((Real.sqrt 3 : ℝ) : ℂ) := by
  set s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs2 : s3 ^ 2 = 3 := by
    dsimp only [s3]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs2]
  have hs4 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs2
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hα : kwAlpha6 = s3 / 2 + Complex.I / 2 := by
    rw [kwAlpha6_eq_sqrt_three]; dsimp only [s3]; push_cast; ring
  have hαc : kwAlpha6Conj = s3 / 2 - Complex.I / 2 := by
    rw [kwAlpha6Conj_eq_sqrt_three]; dsimp only [s3]; push_cast; ring
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  change kwTriPrintedA - (4 / 5 : ℂ) • (kwTriPrintedB * kwTriPrintedC) = kwTriPrintedM4 s3
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ', Matrix.cons_val_fin_one,
      kwTriPrintedA, kwTriPrintedB, kwTriPrintedC, kwTriPrintedM4, hα, hαc]
     ring_nf; simp only [hs2, hs3, hs4, Complex.I_sq, hI3, hI4]; ring)

private lemma kwTriPrinted_det_M4 :
    (kwTriPrintedM4 ((Real.sqrt 3 : ℝ) : ℂ)).det =
      (356 - 8 * ((Real.sqrt 3 : ℝ) : ℂ) - 8 * Complex.I) / 225 := by
  set s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs2 : s3 ^ 2 = 3 := by
    dsimp only [s3]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 : s3 ^ 3 = 3 * s3 := by rw [pow_succ, hs2]
  have hs4 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs2
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  change (kwTriPrintedM4 s3).det = (356 - 8 * s3 - 8 * Complex.I) / 225
  rw [Matrix.det_fin_four]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    kwTriPrintedM4]
  ring_nf
  simp only [hs2, hs3, hs4, Complex.I_sq, hI3, hI4]
  ring

/-- Counterexample to Section 2, L751–756 (`main_ising.tex`, `arXiv:2504.09661v1`): at
non-degenerate fugacities $x = 1/2, y = 1/3, z = 1/4$ and roots of unity $\chi = \zeta = 1$,
the printed $6 \times 6$ matrix `kwTriangularBlockPrinted` has a strictly different determinant
from the repaired triangular-lattice matrix `kwTriangularBlock` (indeed its imaginary part is
nonzero). -/
theorem erratum_sec2_L750_kwTriangularBlock_matrix :
    (kwTriangularBlockPrinted (1 / 2 : ℂ) (1 / 3 : ℂ) (1 / 4 : ℂ) 1 1).det ≠
      (kwTriangularBlock (1 / 2 : ℂ) (1 / 3 : ℂ) (1 / 4 : ℂ) 1 1).det := by
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ := !![(4 / 5 : ℂ), 0; 0, 4 / 5]
  let _ : Invertible kwTriPrintedD := ⟨Dinv,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [kwTriPrintedD, Dinv, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [kwTriPrintedD, Dinv, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hDinv_eq : Dinv = (4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dinv]
  have hdetP : (kwTriangularBlockPrinted (1 / 2 : ℂ) (1 / 3 : ℂ) (1 / 4 : ℂ) 1 1).det =
      kwTriPrintedD.det * (kwTriPrintedA - kwTriPrintedB * Dinv * kwTriPrintedC).det := by
    rw [kwTriPrinted_blk_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks₂₂]
    rfl
  have hDdet : kwTriPrintedD.det = 25 / 16 := by
    simp [kwTriPrintedD, Matrix.det_fin_two]; norm_num
  have hSchur : (kwTriPrintedA - kwTriPrintedB * Dinv * kwTriPrintedC).det =
      (356 - 8 * ((Real.sqrt 3 : ℝ) : ℂ) - 8 * Complex.I) / 225 := by
    rw [hDinv_eq, kwTriPrinted_schur_eq, kwTriPrinted_det_M4]
  have hTrue : (kwTriangularBlock (1 / 2 : ℂ) (1 / 3 : ℂ) (1 / 4 : ℂ) 1 1).det = 25 / 9 := by
    rw [det_kwTriangularBlock _ _ _ one_ne_zero one_ne_zero]
    norm_num
  rw [hdetP, hDdet, hSchur, hTrue]
  intro heq
  have him := congrArg Complex.im heq
  have hs3_im : (((Real.sqrt 3 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  simp only [Complex.mul_im, Complex.div_ofNat_im, Complex.sub_im, Complex.mul_re,
    Complex.div_ofNat_re, Complex.sub_re, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, hs3_im] at him
  norm_num at him

/-- Counterexample to Section 2, L758–759 (`main_ising.tex`, `arXiv:2504.09661v1`): for the
triangular-lattice $6 \times 6$ block `kwTriangularBlock` at $x = 1/2, y = 1/3, z = 1/4$ and
$\chi = \zeta = 1$, the true determinant equals $25/9$, whereas the printed quadratic-coefficient
expression at L758–759 evaluates to $83/72$. -/
theorem erratum_sec2_L758_kwTriangularBlock_det :
    (kwTriangularBlock (1 / 2 : ℂ) (1 / 3 : ℂ) (1 / 4 : ℂ) 1 1).det ≠
      (1 + (1 / 2 : ℂ) ^ 2) * (1 + (1 / 3 : ℂ) ^ 2) * (1 + (1 / 4 : ℂ) ^ 2) +
        8 * (1 / 2 : ℂ) * (1 / 3 : ℂ) * (1 / 4 : ℂ) -
        (1 / 3 : ℂ) ^ 2 * (1 - (1 / 2 : ℂ) ^ 2) * (1 - (1 / 4 : ℂ) ^ 2) * (1 + (1 : ℂ)⁻¹) -
        (1 / 2 : ℂ) ^ 2 * (1 - (1 / 3 : ℂ) ^ 2) * (1 - (1 / 4 : ℂ) ^ 2) * (1 + (1 : ℂ)⁻¹) -
        (1 / 4 : ℂ) ^ 2 * (1 - (1 / 2 : ℂ) ^ 2) * (1 - (1 / 3 : ℂ) ^ 2) *
          (1 * 1 + (1 : ℂ)⁻¹ * (1 : ℂ)⁻¹) := by
  rw [det_kwTriangularBlock _ _ _ one_ne_zero one_ne_zero]
  norm_num

/-- Counterexample isolating the quadratic $y^2, x^2, z^2$ error at Section 2, L758–759
(`main_ising.tex`, `arXiv:2504.09661v1`): even under the negated-coupling sign convention
`triangularIntegrandTanh` (which agrees with L764–767), evaluating at
$x = 1/2, y = 1/3, z = 1/4, w_1 = w_2 = 0$ gives $25/144 \ne 83/72$. -/
theorem erratum_sec2_L758_triangularIntegrandTanh :
    triangularIntegrandTanh (1 / 2) (1 / 3) (1 / 4) 0 0 ≠
      (1 + (1 / 2 : ℝ) ^ 2) * (1 + (1 / 3 : ℝ) ^ 2) * (1 + (1 / 4 : ℝ) ^ 2) +
        8 * (1 / 2 : ℝ) * (1 / 3 : ℝ) * (1 / 4 : ℝ) -
        (1 / 3 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 4 : ℝ) ^ 2) * 2 -
        (1 / 2 : ℝ) ^ 2 * (1 - (1 / 3 : ℝ) ^ 2) * (1 - (1 / 4 : ℝ) ^ 2) * 2 -
        (1 / 4 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 3 : ℝ) ^ 2) * 2 := by
  rw [triangularIntegrandTanh_def]
  norm_num

/-! ### 3. Section 3.5, L1979: Antiperiodic Eigenvalues of $H_N^-$ -/

private lemma kasteleynShift_neg_one_pow {N : ℕ} (hN : 1 ≤ N) :
    kasteleynShift N (-1) ^ N = -1 := by
  let U := kasteleynDFT N (-1)
  let Uinv := (N : ℂ)⁻¹ • Uᴴ
  have hL : Uinv * U = 1 := kasteleynDFT_inv_mul_self hN (Or.inr rfl)
  have hR : U * Uinv = 1 := mul_eq_one_comm.mp hL
  have hdiag : Uinv * kasteleynShift N (-1) * U =
      Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val) :=
    kasteleynDFT_diag_shift hN (Or.inr rfl)
  have hconj : kasteleynShift N (-1) =
      U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val) * Uinv := by
    calc kasteleynShift N (-1) = (U * Uinv) * kasteleynShift N (-1) * (U * Uinv) := by
          rw [hR, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uinv * kasteleynShift N (-1) * U) * Uinv := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val) * Uinv := by
          rw [hdiag]
  have hpow : ∀ m : ℕ,
      (U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val) * Uinv) ^ m =
        U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val ^ m) * Uinv := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hR]
    | succ m ih =>
      rw [pow_succ, ih]
      calc U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val ^ m) * Uinv *
            (U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val) * Uinv)
          = U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val ^ m) *
              (Uinv * U) *
              Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val) * Uinv := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val ^ m) *
              Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val)) * Uinv := by
            rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val ^ (m + 1)) *
              Uinv := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [← pow_succ]
  rw [hconj, hpow N]
  have hdiagN : Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N (-1) k.val ^ N) = -1 := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.neg_apply, Matrix.one_apply,
      kasteleynSectorEig_pow hN (Or.inr rfl)]
    split_ifs <;> simp
  rw [hdiagN, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hR]

/-- Counterexample to Section 3.5, L1979 (`main_ising.tex`, `arXiv:2504.09661v1`): for every
lattice size $N \ge 1$ and every integer $n$, the printed value
$\lambda_n^- = e^{2\pi i (n + 1)/N}$ is never an eigenvalue of the antiperiodic shift matrix
$H_N^- = \mathrm{kasteleynShift}\; N\; (-1)$, because $(H_N^-)^N = -I_N$ whereas
$(\lambda_n^-)^N = 1 \ne -1$. -/
theorem erratum_sec3_L1979_antiperiodic_eigenvalue {N : ℕ} (hN : 1 ≤ N) (n : ℤ)
    (v : Fin N → ℂ) (hv : (kasteleynShift N (-1)).mulVec v =
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℤ) : ℂ) / (N : ℂ)) • v) :
    v = 0 := by
  set lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℤ) : ℂ) / (N : ℂ))
  have hpowVec : ∀ m : ℕ, (kasteleynShift N (-1) ^ m).mulVec v = lam ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  have hNvec := hpowVec N
  rw [kasteleynShift_neg_one_pow hN, Matrix.neg_mulVec, Matrix.one_mulVec] at hNvec
  have hlamN : lam ^ N = 1 := by
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [lam]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((n + 1 : ℤ) : ℂ) / (N : ℂ)) =
        ((n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNC]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hlamN, one_smul] at hNvec
  ext i
  have hi := congrFun hNvec i
  simp only [Pi.neg_apply] at hi
  have h2 : (2 : ℂ) * v i = 0 := by linear_combination -hi
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### 4. Section 4, L2452: Star-Triangle Identity (`\cos 2L_3` vs `\cosh 2L_3`) -/

/-- Counterexample to Section 4, eq. `identity` at L2452 (`main_ising.tex`,
`arXiv:2504.09661v1`): for every triple of positive ferromagnetic couplings $L_1, L_2, L_3 > 0$,
the printed right-hand side $\sinh(2 K_3) \cos(2 L_3)$ is strictly smaller than the left-hand
side $\sinh(2 K_3) \cosh(2 L_3)$ (since $\cos(2 L_3) \le 1 < \cosh(2 L_3)$ and
$\sinh(2 K_3) > 0$). -/
theorem erratum_sec4_L2452_starTriangle_cos {L₁ L₂ L₃ : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    let K₁ := starTriangleK₁ L₁ L₂ L₃
    let K₂ := starTriangleK₂ L₁ L₂ L₃
    let K₃ := starTriangleK₃ L₁ L₂ L₃
    Real.cosh (2 * K₁) * Real.cosh (2 * K₂) * Real.sinh (2 * K₃) +
        Real.sinh (2 * K₁) * Real.sinh (2 * K₂) * Real.cosh (2 * K₃) ≠
      Real.sinh (2 * K₃) * Real.cos (2 * L₃) := by
  dsimp only
  rw [starTriangle_cosh_sinh_identity L₁ L₂ L₃]
  have hsK3 : 0 < Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) := by
    rw [sinh_two_starTriangleK₃]
    have hc0 : 0 < starCosh₀ L₁ L₂ L₃ := Real.cosh_pos _
    have hc1 : 0 < starCosh₁ L₁ L₂ L₃ := Real.cosh_pos _
    have hc2 : 0 < starCosh₂ L₁ L₂ L₃ := Real.cosh_pos _
    have hc3 : 0 < starCosh₃ L₁ L₂ L₃ := Real.cosh_pos _
    positivity
  have hcos_le : Real.cos (2 * L₃) ≤ 1 := Real.cos_le_one _
  have hcosh_gt : 1 < Real.cosh (2 * L₃) := Real.one_lt_cosh.mpr (by linarith)
  exact ne_of_gt (mul_lt_mul_of_pos_left (lt_of_le_of_lt hcos_le hcosh_gt) hsK3)

/-! ### 5. Section 4, L2599–2605: Baxter–Enting Auxiliary Integrals (`\sinh^2 2x` vs `\sinh^2 x`) -/

/-- Printed Baxter–Enting integral $A_{\mathrm{printed}}(K, k)$ of Section 4, eq. `integrals`
(L2601), containing $\sinh^2(2x)$ instead of $\sinh^2(x)$. -/
noncomputable def baxterAPrinted (K k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * K), 1 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2)

/-- Printed Baxter–Enting integral $B_{\mathrm{printed}}(K, k)$ of Section 4, eq. `integrals`
(L2604), containing $\sinh^2(2x)$ instead of $\sinh^2(x)$. -/
noncomputable def baxterBPrinted (K k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * K), Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2)

private lemma continuous_baxterAPrinted_integrand (k : ℝ) :
    Continuous fun x : ℝ ↦ 1 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2) := by
  refine continuous_const.div ?_ fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  fun_prop

private lemma continuous_baxterBPrinted_integrand (k : ℝ) :
    Continuous fun x : ℝ ↦ Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2) := by
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  refine (htanh.pow 2).div ?_ fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  fun_prop

/-- Counterexample to Section 4, eq. `integrals` at L2601 (`main_ising.tex`,
`arXiv:2504.09661v1`): for every $K > 0$ and $k \ne 0$, the $K$-derivative of the printed
integral `baxterAPrinted K k` equals $2 / \sqrt{1 + k^2 \sinh^2(4 K)}$, which strictly disagrees
with $2 / \sqrt{1 + k^2 \sinh^2(2 K)}$ required by eq. `fprime` (L2591). -/
theorem erratum_sec4_L2601_baxterA_printed_deriv {K k : ℝ} (hK : 0 < K) (hk : k ≠ 0) :
    deriv (fun u ↦ baxterAPrinted u k) K ≠ 2 / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2))
      volume 0 (2 * K) := (continuous_baxterAPrinted_integrand k).intervalIntegrable _ _
  have hF : HasDerivAt
      (fun u ↦ ∫ x in (0 : ℝ)..u, 1 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2))
      (1 / √(1 + k ^ 2 * Real.sinh (2 * (2 * K)) ^ 2)) (2 * K) :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_baxterAPrinted_integrand k).stronglyMeasurableAtFilter _ _)
      (continuous_baxterAPrinted_integrand k).continuousAt
  have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 K := by
    simpa using (hasDerivAt_id' K).const_mul 2
  have hd : HasDerivAt (fun u ↦ baxterAPrinted u k)
      (2 / √(1 + k ^ 2 * Real.sinh (4 * K) ^ 2)) K := by
    have hc := hF.comp K hmul
    refine hc.congr_deriv ?_
    rw [show 2 * (2 * K) = 4 * K by ring]
    ring
  rw [hd.deriv]
  have hs_pos : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  have hs_lt : Real.sinh (2 * K) < Real.sinh (4 * K) :=
    Real.sinh_strictMono (by linarith)
  have hs_sq : Real.sinh (2 * K) ^ 2 < Real.sinh (4 * K) ^ 2 := by nlinarith
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hrad : 1 + k ^ 2 * Real.sinh (2 * K) ^ 2 < 1 + k ^ 2 * Real.sinh (4 * K) ^ 2 := by
    linarith [mul_lt_mul_of_pos_left hs_sq hk2]
  have hsqrt : √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2) < √(1 + k ^ 2 * Real.sinh (4 * K) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hrad
  exact ne_of_lt (div_lt_div_of_pos_left two_pos (Real.sqrt_pos.mpr (by positivity)) hsqrt)

/-- Counterexample to Section 4, eq. `integrals` at L2604 (`main_ising.tex`,
`arXiv:2504.09661v1`): for every $K > 0$ and $k \ne 0$, the $K$-derivative of the printed
integral `baxterBPrinted K k` equals $2 \tanh^2(2K) / \sqrt{1 + k^2 \sinh^2(4 K)}$, which
strictly disagrees with $2 \tanh^2(2K) / \sqrt{1 + k^2 \sinh^2(2 K)}$ required by eq. `fprime`
(L2591). -/
theorem erratum_sec4_L2604_baxterB_printed_deriv {K k : ℝ} (hK : 0 < K) (hk : k ≠ 0) :
    deriv (fun u ↦ baxterBPrinted u k) K ≠
      2 * Real.tanh (2 * K) ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2) := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2))
      volume 0 (2 * K) := (continuous_baxterBPrinted_integrand k).intervalIntegrable _ _
  have hF : HasDerivAt
      (fun u ↦ ∫ x in (0 : ℝ)..u, Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * x) ^ 2))
      (Real.tanh (2 * K) ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * (2 * K)) ^ 2)) (2 * K) :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_baxterBPrinted_integrand k).stronglyMeasurableAtFilter _ _)
      (continuous_baxterBPrinted_integrand k).continuousAt
  have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 K := by
    simpa using (hasDerivAt_id' K).const_mul 2
  have hd : HasDerivAt (fun u ↦ baxterBPrinted u k)
      (2 * Real.tanh (2 * K) ^ 2 / √(1 + k ^ 2 * Real.sinh (4 * K) ^ 2)) K := by
    have hc := hF.comp K hmul
    refine hc.congr_deriv ?_
    rw [show 2 * (2 * K) = 4 * K by ring]
    ring
  rw [hd.deriv]
  have htanh_pos : 0 < Real.tanh (2 * K) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hnum_pos : 0 < 2 * Real.tanh (2 * K) ^ 2 := by positivity
  have hs_pos : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  have hs_lt : Real.sinh (2 * K) < Real.sinh (4 * K) := Real.sinh_strictMono (by linarith)
  have hs_sq : Real.sinh (2 * K) ^ 2 < Real.sinh (4 * K) ^ 2 := by nlinarith
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hrad : 1 + k ^ 2 * Real.sinh (2 * K) ^ 2 < 1 + k ^ 2 * Real.sinh (4 * K) ^ 2 := by
    linarith [mul_lt_mul_of_pos_left hs_sq hk2]
  have hsqrt : √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2) < √(1 + k ^ 2 * Real.sinh (4 * K) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hrad
  exact ne_of_lt (div_lt_div_of_pos_left hnum_pos (Real.sqrt_pos.mpr (by positivity)) hsqrt)

/-! ### 6. Section 4, L2788: Coupled ODE Elimination ($a'(k)$ vs $a(k)$) -/

/-- Counterexample to Section 4, L2788 (`main_ising.tex`, `arXiv:2504.09661v1`): for every
low-temperature modulus $k \in (0, 1)$, the Baxter–Enting solution
$a(k) = \frac{2}{\pi} \mathcal{E}(k)$, $b(k) = \frac{2}{\pi}(1 - k^2)\mathcal{K}(k)$,
$c(k) = \frac{2}{\pi}\mathcal{K}(k)$ satisfies
$k b'(k) + (1 + k^2) c(k) = a(k) > 0 > a'(k)$, refuting the printed line
$a'(k) = k b'(k) + (1 + k^2) c(k)$. -/
theorem erratum_sec4_L2788_ode_a_prime {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    deriv baxterALow k ≠
      k * deriv baxterBLow k + (1 + k ^ 2) * ((2 / Real.pi) * legendreK k) := by
  rw [(hasDerivAt_baxterALow hk₀ hk₁).deriv, (hasDerivAt_baxterBLow hk₀ hk₁).deriv]
  have hsq_pos : (0 : ℝ) ^ 2 < k ^ 2 := by nlinarith
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hE_lt : legendreEc k < legendreK k := by
    have h1 : legendreEc k < legendreEc 0 := legendreEc_lt_of_sq_lt hsq_pos
    have h2 : legendreK 0 < legendreK k := legendreK_lt_of_sq_lt hsq_pos hk2
    rw [legendreEc_zero] at h1
    rw [legendreK_zero] at h2
    linarith
  have hE_pos : 0 < legendreEc k := legendreEc_pos k
  have ha_pos : 0 < baxterALow k := by rw [baxterALow_def]; positivity
  have hda_neg : (baxterALow k - (2 / Real.pi) * legendreK k) / k < 0 := by
    rw [baxterALow_def]
    have hnum : (2 / Real.pi) * legendreEc k - (2 / Real.pi) * legendreK k < 0 := by
      have h2pi : 0 < 2 / Real.pi := by positivity
      nlinarith
    exact div_neg_of_neg_of_pos hnum hk₀
  have hrhs :
      k * ((baxterALow k - (1 + k ^ 2) * ((2 / Real.pi) * legendreK k)) / k) +
        (1 + k ^ 2) * ((2 / Real.pi) * legendreK k) = baxterALow k := by
    field_simp [hk₀.ne']
    ring
  rw [hrhs]
  linarith

/-! ### 7. Section 5, L3686–3701: Samuel 4×4 Matrix, Determinant, and Monomer Sign -/

/-- The $4 \times 4$ momentum-space Samuel matrix literally printed at Section 5, L3686–3691
(`main_ising.tex`, `arXiv:2504.09661v1`), with $-a_4$ at $(3, 2)$ and $+a_2$ at $(4, 1)$. -/
def samuelPrintedMat (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![h_s, -a₃, 0, -a₄;
     -a₁, v_t, a₂, 0;
     0, -a₄, h_ms, -a₃;
     a₂, 0, -a₁, v_mt]

/-- Exact determinant of the printed matrix `samuelPrintedMat` (L3686–3691). -/
theorem det_samuelPrintedMat (h_s h_ms v_t v_mt a₁ a₂ a₃ a₄ : ℂ) :
    (samuelPrintedMat h_s h_ms v_t v_mt a₁ a₂ a₃ a₄).det =
      h_s * v_t * h_ms * v_mt - a₁ * a₃ * (h_s * v_t + h_ms * v_mt) +
        a₂ * a₄ * (h_s * v_mt + h_ms * v_t) + (a₁ ^ 2 - a₂ ^ 2) * (a₃ ^ 2 - a₄ ^ 2) := by
  rw [samuelPrintedMat, Matrix.det_fin_four]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Counterexample to Section 5, L3686–3695 and L3701 (`main_ising.tex`, `arXiv:2504.09661v1`):
at Ising parameters $a_i = -1$, $z_h = 1/2, z_v = 1/3$, $p_x = p_y = 0$ (so
$h_s = h_{-s} = 1/2$, $v_t = v_{-t} = 2/3$), the determinant of the printed matrix
`samuelPrintedMat` equals $1/9$, whereas both the L3695 formula and `fermionicDet` (L3701)
evaluate to $25/9$. -/
theorem erratum_sec5_L3686_samuelPrintedMat_det :
    (samuelPrintedMat (1 / 2 : ℂ) (1 / 2) (2 / 3) (2 / 3) (-1) (-1) (-1) (-1)).det ≠
      (fermionicDet (1 / 2) (1 / 3) 0 0 : ℂ) := by
  rw [det_samuelPrintedMat, fermionicDet_def]
  norm_num

/-- Counterexample to Section 5, L3686–3695 (`main_ising.tex`, `arXiv:2504.09661v1`) for
general corner weights: at $a_1 = 1, a_2 = 2, a_3 = 1, a_4 = 1$ and
$h_s = h_{-s} = v_t = v_{-t} = 1$, the determinant of the printed matrix
`samuelPrintedMat` (L3686–3691) equals $3$, whereas both the L3695 formula and the
Berezin-integral matrix `samuelBipartiteMat` evaluate to $4$. -/
theorem erratum_sec5_L3686_samuelPrintedMat_general :
    (samuelPrintedMat (1 : ℂ) 1 1 1 1 2 1 1).det ≠
      (samuelBipartiteMat (1 : ℂ) 1 1 1 1 2 1 1).det := by
  rw [det_samuelPrintedMat, det_samuelBipartiteMat]
  norm_num

/-- Counterexample to Section 5, L3699–3701 (`main_ising.tex`, `arXiv:2504.09661v1`): substituting
Samuel's monomer values $b_h = b_v = -1$ into the definitions $h_s = b_h - z_h e^{i p_x}$ and
$v_t = b_v - z_v e^{i p_y}$ (L3639) yields $h_s = -1 - z_h e^{i p_x}$ and
$v_t = -1 - z_v e^{i p_y}$ (not $1 - z_h e^{i p_x}$), whose determinant at
$z_h = 1/2, z_v = 1/4, p_x = p_y = 0$ is $1/64$ rather than `fermionicDet (1/2) (1/4) 0 0 = 169/64`.
-/
theorem erratum_sec5_L3699_samuel_ising_sign :
    (samuelMat
        (-1 - (1 / 2 : ℂ) * Complex.exp ((0 : ℝ) * Complex.I))
        (-1 - (1 / 2 : ℂ) * Complex.exp (-(0 : ℝ) * Complex.I))
        (-1 - (1 / 4 : ℂ) * Complex.exp ((0 : ℝ) * Complex.I))
        (-1 - (1 / 4 : ℂ) * Complex.exp (-(0 : ℝ) * Complex.I))
        (-1) (-1) (-1) (-1)).det ≠
      (fermionicDet (1 / 2) (1 / 4) 0 0 : ℂ) := by
  have h := det_samuelMat_ising_neg (1 / 2) (1 / 4) 0 0
  simp only [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at h ⊢
  rw [h, onsagerIntegrandTanh_def, fermionicDet_def]
  norm_num

/-! ### 8. Section 6, L4070–4084: Order Reversal Under Forward Spinor Conjugation -/

/-- Counterexample to Section 6, eq. (`homS`) at L4070–4084 (`main_ising.tex`,
`arXiv:2504.09661v1`): on `QubitSpace 2` ($2n = 4$), the two plane rotations
$O_1, O_2 \in SO(4)$ in the $(0, 1)$ and $(1, 2)$ planes by angle $\pi / 2$ have spinor lifts
$S_1 = \mathrm{kaufmanPlaneRot}\; 2\; 0\; 1\; (\pi/2)$ and
$S_2 = \mathrm{kaufmanPlaneRot}\; 2\; 1\; 2\; (\pi/2)$ satisfying the forward-conjugation
convention $S_r \Gamma_k S_r^{-1} = \sum_j (O_r)_{kj} \Gamma_j$ of L4070, yet composing
$S_1 S_2$ conjugates $\Gamma_0$ by $O_2 O_1$ (yielding $-\Gamma_1$) rather than $O_1 O_2$
(which would yield $+\Gamma_2$). -/
theorem erratum_sec6_L4074_spinLift_order_reversal :
    let O₁ : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    let O₂ : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
    let S₁ := kaufmanPlaneRot 2 0 1 (Real.pi / 2)
    let S₁inv := kaufmanPlaneRot 2 0 1 (-(Real.pi / 2))
    let S₂ := kaufmanPlaneRot 2 1 2 (Real.pi / 2)
    let S₂inv := kaufmanPlaneRot 2 1 2 (-(Real.pi / 2))
    O₁ * O₁ᵀ = 1 ∧ O₁.det = 1 ∧ O₂ * O₂ᵀ = 1 ∧ O₂.det = 1 ∧
      (∀ k : Fin 4, S₁ * kaufmanGamma 2 k * S₁inv = ∑ j : Fin 4, O₁ k j • kaufmanGamma 2 j) ∧
      (∀ k : Fin 4, S₂ * kaufmanGamma 2 k * S₂inv = ∑ j : Fin 4, O₂ k j • kaufmanGamma 2 j) ∧
      (S₁ * S₂) * kaufmanGamma 2 0 * (S₂inv * S₁inv) =
        ∑ j : Fin 4, (O₂ * O₁) 0 j • kaufmanGamma 2 j ∧
      (S₁ * S₂) * kaufmanGamma 2 0 * (S₂inv * S₁inv) ≠
        ∑ j : Fin 4, (O₁ * O₂) 0 j • kaufmanGamma 2 j := by
  dsimp only
  set O₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  set O₂ : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  set S₁ := kaufmanPlaneRot 2 0 1 (Real.pi / 2)
  set S₁inv := kaufmanPlaneRot 2 0 1 (-(Real.pi / 2))
  set S₂ := kaufmanPlaneRot 2 1 2 (Real.pi / 2)
  set S₂inv := kaufmanPlaneRot 2 1 2 (-(Real.pi / 2))
  have hcos : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hO₁T : O₁ * O₁ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [O₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hO₁det : O₁.det = 1 := by
    rw [Matrix.det_fin_four]; simp [O₁]
  have hO₂T : O₂ * O₂ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [O₂, Matrix.mul_apply, Fin.sum_univ_four]
  have hO₂det : O₂.det = 1 := by
    rw [Matrix.det_fin_four]; simp [O₂]
  have hS₁ : ∀ k : Fin 4,
      S₁ * kaufmanGamma 2 k * S₁inv = ∑ j : Fin 4, O₁ k j • kaufmanGamma 2 j := by
    intro k
    fin_cases k
    · change kaufmanPlaneRot 2 0 1 (Real.pi / 2) * kaufmanGamma 2 0 *
        kaufmanPlaneRot 2 0 1 (-(Real.pi / 2)) = ∑ j : Fin 4, O₁ 0 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_first (by decide : (0 : Fin 4) ≠ 1), hcos, hsin]
      simp [O₁, Fin.sum_univ_four]
    · change kaufmanPlaneRot 2 0 1 (Real.pi / 2) * kaufmanGamma 2 1 *
        kaufmanPlaneRot 2 0 1 (-(Real.pi / 2)) = ∑ j : Fin 4, O₁ 1 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_second (by decide : (0 : Fin 4) ≠ 1), hcos, hsin]
      simp [O₁, Fin.sum_univ_four]
    · change kaufmanPlaneRot 2 0 1 (Real.pi / 2) * kaufmanGamma 2 2 *
        kaufmanPlaneRot 2 0 1 (-(Real.pi / 2)) = ∑ j : Fin 4, O₁ 2 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_other (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide)]
      simp [O₁, Fin.sum_univ_four]
    · change kaufmanPlaneRot 2 0 1 (Real.pi / 2) * kaufmanGamma 2 3 *
        kaufmanPlaneRot 2 0 1 (-(Real.pi / 2)) = ∑ j : Fin 4, O₁ 3 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_other (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide)]
      simp [O₁, Fin.sum_univ_four]
  have hS₂ : ∀ k : Fin 4,
      S₂ * kaufmanGamma 2 k * S₂inv = ∑ j : Fin 4, O₂ k j • kaufmanGamma 2 j := by
    intro k
    fin_cases k
    · change kaufmanPlaneRot 2 1 2 (Real.pi / 2) * kaufmanGamma 2 0 *
        kaufmanPlaneRot 2 1 2 (-(Real.pi / 2)) = ∑ j : Fin 4, O₂ 0 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_other (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide)]
      simp [O₂, Fin.sum_univ_four]
    · change kaufmanPlaneRot 2 1 2 (Real.pi / 2) * kaufmanGamma 2 1 *
        kaufmanPlaneRot 2 1 2 (-(Real.pi / 2)) = ∑ j : Fin 4, O₂ 1 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_first (by decide : (1 : Fin 4) ≠ 2), hcos, hsin]
      simp [O₂, Fin.sum_univ_four]
    · change kaufmanPlaneRot 2 1 2 (Real.pi / 2) * kaufmanGamma 2 2 *
        kaufmanPlaneRot 2 1 2 (-(Real.pi / 2)) = ∑ j : Fin 4, O₂ 2 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_second (by decide : (1 : Fin 4) ≠ 2), hcos, hsin]
      simp [O₂, Fin.sum_univ_four]
    · change kaufmanPlaneRot 2 1 2 (Real.pi / 2) * kaufmanGamma 2 3 *
        kaufmanPlaneRot 2 1 2 (-(Real.pi / 2)) = ∑ j : Fin 4, O₂ 3 j • kaufmanGamma 2 j
      rw [kaufmanPlaneRot_conj_other (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide)]
      simp [O₂, Fin.sum_univ_four]
  have hcomp : (S₁ * S₂) * kaufmanGamma 2 0 * (S₂inv * S₁inv) = -kaufmanGamma 2 1 := by
    calc (S₁ * S₂) * kaufmanGamma 2 0 * (S₂inv * S₁inv)
        = S₁ * (S₂ * kaufmanGamma 2 0 * S₂inv) * S₁inv := by simp only [mul_assoc]
      _ = S₁ * kaufmanGamma 2 0 * S₁inv := by
          rw [hS₂ 0]; simp [O₂, Fin.sum_univ_four]
      _ = -kaufmanGamma 2 1 := by
          rw [hS₁ 0]; simp [O₁, Fin.sum_univ_four]
  have hO₂O₁ : ∑ j : Fin 4, (O₂ * O₁) 0 j • kaufmanGamma 2 j = -kaufmanGamma 2 1 := by
    simp [O₁, O₂, Matrix.mul_apply, Fin.sum_univ_four]
  have hO₁O₂ : ∑ j : Fin 4, (O₁ * O₂) 0 j • kaufmanGamma 2 j = kaufmanGamma 2 2 := by
    simp [O₁, O₂, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hO₁T, hO₁det, hO₂T, hO₂det, hS₁, hS₂, by rw [hcomp, hO₂O₁], ?_⟩
  rw [hcomp, hO₁O₂]
  intro heq
  have hsum : kaufmanGamma 2 1 + kaufmanGamma 2 2 = 0 := by
    rw [← heq, add_neg_cancel]
  have hsq : (kaufmanGamma 2 1 + kaufmanGamma 2 2) * (kaufmanGamma 2 1 + kaufmanGamma 2 2) =
      (2 : ℂ) • (1 : QubitSpace 2 →ₗ[ℂ] QubitSpace 2) := by
    rw [add_mul, mul_add, mul_add, kaufmanGamma_mul_self, kaufmanGamma_mul_self]
    have hanti := kaufmanGamma_anticomm 2 (1 : Fin 4) (2 : Fin 4)
    simp only [show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte] at hanti
    calc (1 : QubitSpace 2 →ₗ[ℂ] QubitSpace 2) + kaufmanGamma 2 1 * kaufmanGamma 2 2 +
          (kaufmanGamma 2 2 * kaufmanGamma 2 1 + 1)
        = (1 + 1) + (kaufmanGamma 2 1 * kaufmanGamma 2 2 +
            kaufmanGamma 2 2 * kaufmanGamma 2 1) := by abel
      _ = (2 : ℂ) • 1 := by rw [hanti, add_zero, two_smul]
  rw [hsum, zero_mul] at hsq
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  have hx := congrArg (fun v ↦ v.ofLp x₀) (LinearMap.congr_fun hsq (ket x₀))
  simp [ket_apply] at hx

/-! ### 9. Section 8, L6113: Fermionic CAR Printed as Commutator -/

/-- Counterexample to Section 8, L6113 (`main_ising.tex`, `arXiv:2504.09661v1`): on `QubitSpace 1`,
the canonical fermionic operators $c = \frac{1}{2}(\Gamma_0 + i \Gamma_1)$ and
$c^\dagger = \frac{1}{2}(\Gamma_0 - i \Gamma_1)$ constructed from the Clifford generators
`kaufmanGamma 1` satisfy $c^2 = 0$, $(c^\dagger)^2 = 0$, and the anticommutation relation
$\{c, c^\dagger\} = 1$, yet the printed commutator $[c, c^\dagger] = c c^\dagger - c^\dagger c$
is NOT equal to $1$. -/
theorem erratum_sec8_L6113_fermion_commutator :
    let γ₀ := kaufmanGamma 1 0
    let γ₁ := kaufmanGamma 1 1
    let c : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := (1 / 2 : ℂ) • (γ₀ + Complex.I • γ₁)
    let cDag : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := (1 / 2 : ℂ) • (γ₀ - Complex.I • γ₁)
    c * c = 0 ∧ cDag * cDag = 0 ∧ c * cDag + cDag * c = 1 ∧ c * cDag - cDag * c ≠ 1 := by
  dsimp only
  set γ₀ := kaufmanGamma 1 0
  set γ₁ := kaufmanGamma 1 1
  set c : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := (1 / 2 : ℂ) • (γ₀ + Complex.I • γ₁)
  set cDag : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := (1 / 2 : ℂ) • (γ₀ - Complex.I • γ₁)
  have h00 : γ₀ * γ₀ = 1 := kaufmanGamma_mul_self 1 0
  have h11 : γ₁ * γ₁ = 1 := kaufmanGamma_mul_self 1 1
  have h01 : γ₀ * γ₁ + γ₁ * γ₀ = 0 := by
    have h := kaufmanGamma_anticomm 1 (0 : Fin 2) (1 : Fin 2)
    simpa [show (0 : Fin 2) ≠ 1 by decide] using h
  have h10 : γ₁ * γ₀ = -(γ₀ * γ₁) := eq_neg_of_add_eq_zero_right h01
  have hc2 : c * c = 0 := by
    dsimp only [c]
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_mul_smul_comm, h00, h11, Complex.I_mul_I, neg_one_smul, h10, smul_neg]
    have hzero : (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) + Complex.I • (γ₀ * γ₁) +
        (-(Complex.I • (γ₀ * γ₁)) + -1) = 0 := by abel
    rw [hzero, smul_zero]
  have hcd2 : cDag * cDag = 0 := by
    dsimp only [cDag]
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_mul_smul_comm, h00, h11, Complex.I_mul_I, neg_one_smul, h10, smul_neg]
    have hzero : (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) - Complex.I • (γ₀ * γ₁) -
        (-(Complex.I • (γ₀ * γ₁)) - -1) = 0 := by abel
    rw [hzero, smul_zero]
  have hccDag : c * cDag =
      (1 / 2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) -
        ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁) := by
    dsimp only [c, cDag]
    rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_mul_smul_comm, h00, h11, Complex.I_mul_I, neg_one_smul, h10, smul_neg]
    have hexp : (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) - Complex.I • (γ₀ * γ₁) +
        (-(Complex.I • (γ₀ * γ₁)) - -1) =
        (2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) -
          (2 * Complex.I) • (γ₀ * γ₁) := by
      rw [two_smul, show (2 * Complex.I) • (γ₀ * γ₁) =
        Complex.I • (γ₀ * γ₁) + Complex.I • (γ₀ * γ₁) by rw [two_mul, add_smul]]
      abel
    rw [hexp, smul_sub, smul_smul, smul_smul]
    congr 1 <;> [norm_num; (congr 1; ring)]
  have hcDagc : cDag * c =
      (1 / 2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) +
        ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁) := by
    dsimp only [c, cDag]
    rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_mul_smul_comm, h00, h11, Complex.I_mul_I, neg_one_smul, h10, smul_neg]
    have hexp : (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) + Complex.I • (γ₀ * γ₁) -
        (-(Complex.I • (γ₀ * γ₁)) + -1) =
        (2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) +
          (2 * Complex.I) • (γ₀ * γ₁) := by
      rw [two_smul, show (2 * Complex.I) • (γ₀ * γ₁) =
        Complex.I • (γ₀ * γ₁) + Complex.I • (γ₀ * γ₁) by rw [two_mul, add_smul]]
      abel
    rw [hexp, smul_add, smul_smul, smul_smul]
    congr 1 <;> [norm_num; (congr 1; ring)]
  have hanti : c * cDag + cDag * c = 1 := by
    rw [hccDag, hcDagc]
    have hsum : (1 / 2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) -
          ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁) +
        ((1 / 2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) +
          ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁)) =
        ((1 / 2 : ℂ) + 1 / 2) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) := by
      rw [add_smul]; abel
    rw [hsum]; norm_num
  refine ⟨hc2, hcd2, hanti, ?_⟩
  rw [hccDag, hcDagc]
  intro heq
  have hcomm : -(Complex.I • (γ₀ * γ₁)) = (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) := by
    have hsub : (1 / 2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) -
          ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁) -
        ((1 / 2 : ℂ) • (1 : QubitSpace 1 →ₗ[ℂ] QubitSpace 1) +
          ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁)) = -(Complex.I • (γ₀ * γ₁)) := by
      have h2 : Complex.I • (γ₀ * γ₁) =
          ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁) + ((1 / 2 : ℂ) * Complex.I) • (γ₀ * γ₁) := by
        rw [← add_smul]; ring_nf
      rw [h2]; abel
    rwa [hsub] at heq
  have hX : Complex.I • (γ₀ * γ₁) = pauliXOp (0 : Fin 1) :=
    kaufmanGamma_even_mul_odd 1 (0 : Fin 1)
  rw [hX] at hcomm
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  have hx := congrArg (fun v ↦ v.ofLp x₀) (LinearMap.congr_fun hcomm (ket x₀))
  have hflip_ne : x₀ ≠ bitFlip (0 : Fin 1) x₀ := by
    intro h
    have h0 := congrFun h (0 : Fin 1)
    simp [x₀, bitFlip_same] at h0
  simp [kaufman_pauliXOp_ket, ket_apply, hflip_ne] at hx

/-- Universal finite-dimensional obstruction to Section 8, L6113 (`main_ising.tex`,
`arXiv:2504.09661v1`): in any finite-dimensional matrix algebra `Matrix ι ι ℂ` of positive
dimension (such as the $2^{MN/2} \times 2^{MN/2}$ complex matrices of L6106), no pair of
matrices satisfies $[A, B] = I$, because $\mathrm{Tr}(AB - BA) = 0 \ne |\iota| = \mathrm{Tr}(I)$.
-/
theorem erratum_sec8_L6113_matrix_commutator_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A B : Matrix ι ι ℂ) :
    A * B - B * A ≠ 1 := by
  intro h
  have htr := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_one] at htr
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) htr.symm

/-! ### 10. Section 8, L6331 & L6353/L6357: Factorization and Factor-of-2 Discrepancies -/

/-- Counterexample to Section 8, L6331 (`main_ising.tex`, `arXiv:2504.09661v1`): with the
extraneous factor $e^{-iq}$ in the printed formula
$\beta_p^{\mathrm{printed}} = \frac{\sin(2\psi) e^{-iq}}{2 - \sin(2\psi) e^{-ip}}$, the
claimed factorization $\eta_{p,q} = (1 - \alpha e^{-ip})(1 - \beta_p e^{-iq})$ of L6330 fails
at $p = 0, q = \pi / 2, \psi = \pi / 4$ (giving $1 \ne \frac{1}{2} + \frac{i}{2}$). -/
theorem erratum_sec8_L6331_beta_factorization :
    let p : ℝ := 0
    let q : ℝ := Real.pi / 2
    let ψ : ℝ := Real.pi / 4
    let η : ℂ := 1 - (Complex.exp (-((p : ℂ) * Complex.I)) +
      Complex.exp (-((q : ℂ) * Complex.I))) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
    let α : ℂ := ((Real.sin (2 * ψ) / 2 : ℝ) : ℂ)
    let βPrinted : ℂ := ((Real.sin (2 * ψ) : ℝ) : ℂ) * Complex.exp (-((q : ℂ) * Complex.I)) /
      (2 - ((Real.sin (2 * ψ) : ℝ) : ℂ) * Complex.exp (-((p : ℂ) * Complex.I)))
    (1 - α * Complex.exp (-((p : ℂ) * Complex.I))) *
        (1 - βPrinted * Complex.exp (-((q : ℂ) * Complex.I))) ≠ η := by
  dsimp only
  have hsin2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hexpq : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hsin2, hsc, hexpq]
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- Counterexample to Section 8, L6357 (`main_ising.tex`, `arXiv:2504.09661v1`): for every
positive coupling $\theta > 0$ and angle $\psi$ satisfying the paper's definitions
$\cos(\psi/2) = \frac{\cosh\theta}{\sqrt{\cosh(2\theta)}}$ and
$\sin(\psi/2) = \frac{\sinh\theta}{\sqrt{\cosh(2\theta)}}$ (L5936–5937), one has
$\sin(2\psi) = \frac{2 \sinh(2\theta)}{\cosh^2(2\theta)} \ne
\frac{\sinh(2\theta)}{\cosh^2(2\theta)}$; moreover such an angle $\psi$ exists for every
$\theta > 0$. -/
theorem erratum_sec8_L6357_sin_two_psi {θ : ℝ} (hθ : 0 < θ) :
    ∃ ψ : ℝ,
      Real.cos (ψ / 2) = Real.cosh θ / √(Real.cosh (2 * θ)) ∧
      Real.sin (ψ / 2) = Real.sinh θ / √(Real.cosh (2 * θ)) ∧
      Real.sin (2 * ψ) = 2 * Real.sinh (2 * θ) / Real.cosh (2 * θ) ^ 2 ∧
      Real.sin (2 * ψ) ≠ Real.sinh (2 * θ) / Real.cosh (2 * θ) ^ 2 := by
  have hc2 : 0 < Real.cosh (2 * θ) := Real.cosh_pos _
  have hr : 0 < √(Real.cosh (2 * θ)) := Real.sqrt_pos.mpr hc2
  have hsq : (√(Real.cosh (2 * θ))) ^ 2 = Real.cosh (2 * θ) := Real.sq_sqrt hc2.le
  have hcosh2 : Real.cosh (2 * θ) = Real.cosh θ ^ 2 + Real.sinh θ ^ 2 := by
    rw [two_mul, Real.cosh_add]; ring
  have hsinh2 : Real.sinh (2 * θ) = 2 * Real.sinh θ * Real.cosh θ := by
    rw [two_mul, Real.sinh_add]; ring
  have hcs_sub : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  set s : ℝ := Real.sinh θ / √(Real.cosh (2 * θ))
  have hs_nonneg : 0 ≤ s := div_nonneg (Real.sinh_nonneg_iff.mpr hθ.le) hr.le
  have hs_le_one : s ≤ 1 := by
    rw [div_le_one hr]
    have hle : Real.sinh θ ^ 2 ≤ Real.cosh (2 * θ) := by nlinarith
    calc Real.sinh θ = √(Real.sinh θ ^ 2) := (Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hθ.le)).symm
      _ ≤ √(Real.cosh (2 * θ)) := Real.sqrt_le_sqrt hle
  have hcos_half : Real.cos (Real.arcsin s) = Real.cosh θ / √(Real.cosh (2 * θ)) := by
    rw [Real.cos_arcsin]
    have hrad : 1 - s ^ 2 = (Real.cosh θ / √(Real.cosh (2 * θ))) ^ 2 := by
      dsimp only [s]; rw [div_pow, div_pow, hsq, hcosh2]; field_simp [hc2.ne']; linarith
    rw [hrad, Real.sqrt_sq (div_nonneg (Real.cosh_pos θ).le hr.le)]
  have hsin_half : Real.sin (Real.arcsin s) = Real.sinh θ / √(Real.cosh (2 * θ)) :=
    Real.sin_arcsin (by linarith) hs_le_one
  have hsin_psi : Real.sin (2 * Real.arcsin s) = Real.sinh (2 * θ) / Real.cosh (2 * θ) := by
    rw [Real.sin_two_mul, hsin_half, hcos_half]
    field_simp [hr.ne', hc2.ne']
    rw [hsq, hsinh2]; ring
  have hcos_psi : Real.cos (2 * Real.arcsin s) = 1 / Real.cosh (2 * θ) := by
    rw [Real.cos_two_mul', hcos_half, hsin_half]
    field_simp [hr.ne', hc2.ne']
    rw [hsq, hcs_sub]; ring
  have hsin2psi : Real.sin (2 * (2 * Real.arcsin s)) =
      2 * Real.sinh (2 * θ) / Real.cosh (2 * θ) ^ 2 := by
    rw [Real.sin_two_mul, hsin_psi, hcos_psi]; ring
  refine ⟨2 * Real.arcsin s, ?_, ?_, hsin2psi, ?_⟩
  · rwa [show 2 * Real.arcsin s / 2 = Real.arcsin s by ring]
  · rwa [show 2 * Real.arcsin s / 2 = Real.arcsin s by ring]
  · rw [hsin2psi]
    have hpos : 0 < Real.sinh (2 * θ) / Real.cosh (2 * θ) ^ 2 := by positivity
    intro heq
    rw [mul_div_assoc] at heq
    linarith

/-- Counterexample to Section 8, L6353 (`main_ising.tex`, `arXiv:2504.09661v1`): for every
off-critical angle $\psi \in (0, \pi / 4)$ (for instance $\psi = \pi / 6$) at $p = q = 0$, the
sum $\eta_{0,0} + \bar{\eta}_{0,0} = 2 - 2 \sin\psi \cos\psi (\cos 0 + \cos 0)$ is strictly
positive and strictly unequal to the expression
$2 - 4 \sin\psi \cos\psi (\cos 0 + \cos 0)$ printed at L6353. -/
theorem erratum_sec8_L6353_eta_add_conj :
    let ψ : ℝ := Real.pi / 6
    let η : ℂ := 1 - (Complex.exp (-((0 : ℂ) * Complex.I)) +
      Complex.exp (-((0 : ℂ) * Complex.I))) * ((Real.sin ψ * Real.cos ψ : ℝ) : ℂ)
    η + starRingEnd ℂ η =
      ((2 - 2 * Real.sin ψ * Real.cos ψ * (Real.cos 0 + Real.cos 0) : ℝ) : ℂ) ∧
    η + starRingEnd ℂ η ≠
      ((2 - 4 * Real.sin ψ * Real.cos ψ * (Real.cos 0 + Real.cos 0) : ℝ) : ℂ) := by
  dsimp only
  simp only [zero_mul, neg_zero, Complex.exp_zero, Real.cos_zero, map_sub, map_one, map_mul,
    map_add, Complex.conj_ofReal]
  constructor
  · push_cast; ring
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Real.sin_pi_div_six, Real.cos_pi_div_six] at hre
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith

end Papers.arxiv_2504_09661
