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

public import Papers.arxiv_2501_16415.GroundStateEnergy
public import Papers.arxiv_2501_16415.Thermodynamics

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Genuine-Carrier Counterexamples for Compiled Statement Discrepancies

This module formalizes ten explicit, genuine-carrier counterexamples corresponding 1-to-1 to the
statement discrepancies documented in `README.md#formalization-notes` for Tang–Kattel–Pixley–
Andrei (`arXiv:2501.16415v2`), all evaluated under the paper's standing assumptions $N \ge 1$ and
$J \in \mathbb{R}$:

1. **Hamiltonian sign under Jordan–Wigner mapping (Eqs. (1)–(3))**: on `QubitSpace (1 + 1)`
   ($N = 1$, $J = 1$), `majoranaHamiltonian 1 1 ≠ spinHamiltonian 1 1` (acting with opposite signs
   on `ket (fun _ : Fin 2 ↦ false)`), whereas `majoranaHamiltonian 1 1 = -spinHamiltonian 1 1`
   and `sublatticeFlipUnitary 1 ∘ₗ spinHamiltonian 1 1 ∘ₗ sublatticeFlipUnitary 1 =
   majoranaHamiltonian 1 1`.
2. **Open-boundary momentum denominator $N + 1$ vs $N$ (Eq. (4))**: on `pathAdjacencyMatrix 2`
   ($N = 2$), the raw denominator $N = 2$ at $j = 1$ gives $k = \pi / 2$ with
   `((2 * Real.cos (Real.pi * 1 / 2)) • 1 - pathAdjacencyMatrix 2).det = -1 ≠ 0`, whereas the
   exact open-chain momentum `uncoupledMomentum 2 1 = Real.pi / 3` gives determinant `0`.
3. **Finite-$N$ boundary bound-mode threshold $J^2 > 2 + 2/N$ vs $J > \sqrt{2}$**: for $J = 3/2 >
   \sqrt{2}$ at $N = 1$, `(3/2)^2 = 9/4 ≤ 4 = 2 + 2/1` and `boundaryDefectMatrix 2 (3/2)` has no
   eigenvalue $x > 2$; at $N = 2$, `(3/2)^2 = 9/4 ≤ 3 = 2 + 2/2` and the asymptotic energy
   $2 \cosh(\frac{1}{2} \ln(J^2 - 1))$ is not an eigenvalue of `boundaryDefectMatrix 3 (3/2)`.
4. **Sign of the complex logarithm in $\delta(k) = -\frac{i}{2} \ln A_B(k)$ (Eqs. (5), (8))**: at
   $J = 1$ and $k = \pi / 4$,
   `-Complex.I / 2 * Complex.log (boundaryScatteringAmp 1 (exp (I * (π / 4))))` equals
   `phaseShift 1 (π / 4) = π / 4 > 0` (matching `phaseShiftDeriv 1 (π / 2) = 1 > 0`), whereas
   substituting $e^{-ik}$ produces `-π / 4 < 0`.
5. **High-temperature integrand limit $T f_T'(k) \to \sin k \ne 0$ (`main.tex:276`)**: for every
   $T > 0$ at $k = \pi / 2$, `T * deriv (modeFreeEnergy T) (π / 2) = 1`, and in general
   `T * deriv (modeFreeEnergy T) k → Real.sin k` as $T \to \infty$ (not $0$).
6. **Excitation energy scale factor in Eq. (6) ($2 \cos k$ vs $4 \cos k$)**: on `QubitSpace 2`
   ($N = 1$, $J = 1$), `spinHamiltonian 1 1` has eigenvalues $-1$ and $+1$ (gap $2 = 4\cos(\pi/3)$),
   whereas Eq. (6)'s literal $-2\cos(\pi/3) + 2\cos(\pi/3) = 0$ is not an eigenvalue.
7. **Linear phase-shift expansion sign flip at $k = \pi / 2 + p$ (`main.tex:261`)**: at $J = 1$,
   `phaseShiftDeriv 1 (π / 2) = 1 ≠ -((2 - 1^2) / 1^2)` and
   `phaseShift 1 (π / 2 + 1 / 4) = π / 2 + 1 / 4 ≠ π / 2 - ((2 - 1^2) / 1^2) * (1 / 4)`.
8. **Literal bulk subtraction $F(J, T, N) - F(0, T, N - 1)$ (`main.tex:249`)**: subtracting the
   $(2M - 1)$-site bulk plus decoupled impurity system `literalZeroImpuritySystemFreeEnergy T M`
   differs at $M = 1, T = 1$ from `discreteBulkFreeEnergy 1 1` and shifts the thermodynamic limit
   by $+T \ln 2 - \frac{2T}{\pi} \int_0^{\pi/2} f_T(k)\,dk$ (flipping the $T \to 0^+$ slope from
   $-\ln\sqrt{2}$ to $+\ln\sqrt{2}$).
9. **Omitting the bound-mode term in Eq. (8) for $J > \sqrt{2}$**: at $J = 2 > \sqrt{2}$,
   `scatteringImpurityFreeEnergy 2 T / T → 0 ≠ -Real.log 2` as $T \to \infty$, whereas
   `impurityFreeEnergy 2 T / T → -Real.log 2`.
10. **Fig. 3 caption omitting `/ T_K` (`main.tex:283`)**:
    at $J = 1 / 2$, `kondoTemp (1 / 2) = 1 / 7` and
    `(impurityEntropy (1 / 2) T - (1 / 2 * ln 2 + π / 12 * T)) / T → π / 2 ≠ 0` as $T \to 0^+$.

## Axioms

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Sign Discrepancy Between $H_s$ and $H_m$ (Eqs. (1)–(3)) -/

/-- On `QubitSpace (1 + 1)` ($N = 1$, $J = 1$), the spin Hamiltonian $H_s = \sigma_0^x \sigma_1^x$
maps the all-zero computational basis state $|00\rangle$ to $|11\rangle$. -/
theorem spinHamiltonian_one_ket_false :
    spinHamiltonian 1 1 (ket (fun _ : Fin 2 ↦ false)) = ket (fun _ : Fin 2 ↦ true) := by
  rw [spinHamiltonian_one]
  simp only [Complex.ofReal_one, one_smul, LinearMap.comp_apply, pauliXOp_ket]
  congr 1
  ext i
  fin_cases i <;> simp [bitFlip_apply]

/-- On `QubitSpace (1 + 1)` ($N = 1$, $J = 1$), the Majorana Hamiltonian
$H_m = i \gamma_0 \gamma_1$ maps $|00\rangle$ to $-|11\rangle$. -/
theorem majoranaHamiltonian_one_ket_false :
    majoranaHamiltonian 1 1 (ket (fun _ : Fin 2 ↦ false)) = -ket (fun _ : Fin 2 ↦ true) := by
  rw [majoranaHamiltonian_eq_neg_spinHamiltonian, LinearMap.neg_apply,
    spinHamiltonian_one_ket_false]

/-- Genuine-carrier counterexample to $H_m = H_s$: on `QubitSpace (1 + 1)` ($N = 1$, $J = 1$),
`majoranaHamiltonian 1 1 ≠ spinHamiltonian 1 1`. -/
theorem majoranaHamiltonian_ne_spinHamiltonian_one :
    majoranaHamiltonian 1 1 ≠ spinHamiltonian 1 1 := by
  intro heq
  have hket := DFunLike.congr_fun heq (ket (fun _ : Fin 2 ↦ false))
  rw [majoranaHamiltonian_one_ket_false, spinHamiltonian_one_ket_false] at hket
  have hinner := congr_arg (fun ψ : QubitSpace 2 ↦ ⟪ket (fun _ : Fin 2 ↦ true), ψ⟫_ℂ) hket
  simp only [inner_neg_right, inner_ket_self] at hinner
  norm_num at hinner

/-- Combined witness for Counterexample 1: for $N = 1$, $J = 1$ on `QubitSpace 2`,
$H_m \ne H_s$, whereas $H_m = -H_s$ and $U H_s U = H_m$ under the sublattice spin flip
`sublatticeFlipUnitary 1`. -/
theorem counterexample_sign_spin_vs_majorana :
    majoranaHamiltonian 1 1 ≠ spinHamiltonian 1 1 ∧
      majoranaHamiltonian 1 1 = -spinHamiltonian 1 1 ∧
      sublatticeFlipUnitary 1 ∘ₗ spinHamiltonian 1 1 ∘ₗ sublatticeFlipUnitary 1 =
        majoranaHamiltonian 1 1 :=
  ⟨majoranaHamiltonian_ne_spinHamiltonian_one,
    majoranaHamiltonian_eq_neg_spinHamiltonian 1 1,
    sublatticeFlipUnitary_conj_spinHamiltonian 1 1⟩

/-! ### 2. Open-Boundary Quantization Denominator $N + 1$ vs $N$ (Eq. (4)) -/

/-- For $N = 2$ bulk sites, the raw denominator $N = 2$ at $j = 1$ yields $k = \pi / 2$ and
$2 \cos(\pi / 2) = 0$, which is not an eigenvalue of `pathAdjacencyMatrix 2` because its
characteristic determinant evaluates to $-1 \ne 0$. -/
theorem det_sub_pathAdjacencyMatrix_two_raw_momentum :
    ((2 * Real.cos (Real.pi * 1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      pathAdjacencyMatrix 2).det = -1 := by
  rw [mul_one, Real.cos_pi_div_two, mul_zero, zero_smul, zero_sub, Matrix.det_fin_two]
  simp

/-- By contrast, the exact open-chain momentum `uncoupledMomentum 2 1 = Real.pi / 3` gives
$2 \cos(\pi / 3) = 1$, which is a root of the characteristic determinant of
`pathAdjacencyMatrix 2`. -/
theorem det_sub_pathAdjacencyMatrix_two_uncoupledMomentum :
    ((2 * Real.cos (uncoupledMomentum 2 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      pathAdjacencyMatrix 2).det = 0 := by
  have hk : uncoupledMomentum 2 1 = Real.pi / 3 := by
    rw [uncoupledMomentum_def]; norm_num
  rw [hk, Real.cos_pi_div_three, Matrix.det_fin_two]
  simp [Matrix.sub_apply]

/-- Combined witness for Counterexample 2: on `pathAdjacencyMatrix 2`, $k = \pi / 2$ (denominator
$N = 2$) fails to solve the characteristic equation, whereas `uncoupledMomentum 2 1 = π / 3`
(denominator $N + 1 = 3$) solves it exactly. -/
theorem counterexample_uncoupled_quantization_denominator :
    ((2 * Real.cos (Real.pi * 1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      pathAdjacencyMatrix 2).det ≠ 0 ∧
    uncoupledMomentum 2 1 = Real.pi / 3 ∧
    ((2 * Real.cos (uncoupledMomentum 2 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      pathAdjacencyMatrix 2).det = 0 :=
  ⟨by rw [det_sub_pathAdjacencyMatrix_two_raw_momentum]; norm_num,
    by rw [uncoupledMomentum_def]; norm_num,
    det_sub_pathAdjacencyMatrix_two_uncoupledMomentum⟩

/-! ### 3. Finite-$N$ Threshold $J^2 > 2 + 2/N$ vs $J > \sqrt{2}$ for the Bound Mode -/

/-- Exact characteristic polynomial of the $2 \times 2$ boundary-defect matrix
`boundaryDefectMatrix 2 (3 / 2)` ($N = 1$, $J = 3 / 2$). -/
theorem det_sub_boundaryDefectMatrix_two_three_halves (x : ℝ) :
    (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - boundaryDefectMatrix 2 (3 / 2)).det =
      x ^ 2 - 9 / 4 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- For $N = 1$ and $J = 3 / 2 > \sqrt{2}$, we have $J^2 = 9 / 4 \le 4 = 2 + 2 / 1$, so no bound
mode with energy $x > 2$ exists: $\det(x I_2 - B_2(3/2)) > 0$ for all $x > 2$. -/
theorem no_boundMode_one_three_halves {x : ℝ} (hx : 2 < x) :
    0 < (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - boundaryDefectMatrix 2 (3 / 2)).det :=
  no_boundMode_of_le_threshold (le_refl 1) (by norm_num) hx

/-- For $N = 2$ and $J = 3 / 2$, we still have $J^2 = 9 / 4 \le 3 = 2 + 2 / 2$, so the asymptotic
thermodynamic bound-mode energy $2 \cosh(\frac{1}{2} \ln(J^2 - 1))$ is not a root of
$\det(x I_3 - B_3(3/2)) = 0$. -/
theorem asymptotic_boundMode_not_exact_two_three_halves :
    ((2 * Real.cosh ((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1))) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ) - boundaryDefectMatrix 3 (3 / 2)).det ≠ 0 := by
  have harg : (1 : ℝ) < (3 / 2 : ℝ) ^ 2 - 1 := by norm_num
  have ht : 0 < (1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1) :=
    mul_pos (by norm_num) (Real.log_pos harg)
  have hexp1 : 1 < Real.exp ((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1)) :=
    Real.one_lt_exp_iff.mpr ht
  have hcosh : 1 < Real.cosh ((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1)) := by
    rw [Real.cosh_eq]
    have hprod : Real.exp ((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1)) *
        Real.exp (-((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hexp1)]
  have hdet := no_boundMode_of_le_threshold (by decide : 1 ≤ 2)
    (by norm_num : ((3 / 2 : ℝ)) ^ 2 ≤ 2 + 2 / (2 : ℝ))
    (x := 2 * Real.cosh ((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1))) (by linarith)
  exact hdet.ne'

/-- Combined witness for Counterexample 3: $J = 3 / 2$ exceeds the thermodynamic threshold
$\sqrt{2}$, yet satisfies $J^2 \le 2 + 2 / N$ for $N = 1, 2$, so no bound mode with $x > 2$
exists at $N = 1$ and the asymptotic energy $2 \cosh(\frac{1}{2} \ln(J^2 - 1))$ is not an
eigenvalue at $N = 2$. -/
theorem counterexample_finite_size_boundMode_threshold :
    Real.sqrt 2 < (3 / 2 : ℝ) ∧
      (∀ x : ℝ, 2 < x →
        0 < (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - boundaryDefectMatrix 2 (3 / 2)).det) ∧
      ((2 * Real.cosh ((1 / 2 : ℝ) * Real.log ((3 / 2 : ℝ) ^ 2 - 1))) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) - boundaryDefectMatrix 3 (3 / 2)).det ≠ 0 := by
  refine ⟨?_, fun _ hx ↦ no_boundMode_one_three_halves hx,
    asymptotic_boundMode_not_exact_two_three_halves⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### 4. Sign of the Complex Logarithm in $\delta(k) = -\frac{i}{2} \ln A_B(k)$ -/

/-- At $J = 1$ and $k = \pi / 4$, the boundary scattering amplitude evaluated at $z = e^{ik}$
equals $A_B(e^{i \pi / 4}) = i$. -/
theorem boundaryScatteringAmp_one_exp_pi_div_four :
    boundaryScatteringAmp 1 (Complex.exp (Complex.I * (Real.pi / 4))) = Complex.I := by
  have he2 : (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) ^ 2 = Complex.I := by
    rw [sq, ← Complex.exp_add,
      show Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
        (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [boundaryScatteringAmp_def]
  simp only [Complex.ofReal_one, one_pow, sub_self, zero_add, zero_mul, add_zero, div_one]
  exact he2

/-- At $J = 1$ and $k = \pi / 4$, evaluating $A_B$ at $z = e^{-ik}$ instead yields
$A_B(e^{-i \pi / 4}) = -i$. -/
theorem boundaryScatteringAmp_one_exp_neg_pi_div_four :
    boundaryScatteringAmp 1 (Complex.exp (-Complex.I * (Real.pi / 4))) = -Complex.I := by
  have he2 : (Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4))) ^ 2 = -Complex.I := by
    rw [sq, ← Complex.exp_add,
      show -Complex.I * ((Real.pi : ℂ) / 4) + -Complex.I * ((Real.pi : ℂ) / 4) =
        -(Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_neg_pi_div_two_mul_I]
  rw [boundaryScatteringAmp_def]
  simp only [Complex.ofReal_one, one_pow, sub_self, zero_add, zero_mul, add_zero, div_one]
  exact he2

/-- At $J = 1$ and $k = \pi / 4$, the continuous phase shift evaluates to
$\delta_1(\pi / 4) = \pi / 4$. -/
theorem phaseShift_one_pi_div_four : phaseShift 1 (Real.pi / 4) = Real.pi / 4 := by
  have hpi4 : Real.pi / 4 ≠ 0 := by positivity [Real.pi_pos]
  simp only [phaseShift_def, one_ne_zero, ↓reduceIte, one_pow, hpi4]
  norm_num [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.arctan_one]
  ring

/-- Combined witness for Counterexample 4: at $J = 1$ and $k = \pi / 4$, taking
$-\frac{i}{2} \ln A_B(e^{ik})$ reproduces $\delta_1(\pi / 4) = \pi / 4 > 0$ (consistent with
$\delta_1'(\pi / 2) = 1 > 0$), whereas using $e^{-ik}$ produces $-\pi / 4 < 0$. -/
theorem counterexample_phaseShift_log_sign :
    -Complex.I / 2 *
        Complex.log (boundaryScatteringAmp 1 (Complex.exp (Complex.I * (Real.pi / 4)))) =
      (phaseShift 1 (Real.pi / 4) : ℂ) ∧
    -Complex.I / 2 *
        Complex.log (boundaryScatteringAmp 1 (Complex.exp (-Complex.I * (Real.pi / 4)))) =
      -(phaseShift 1 (Real.pi / 4) : ℂ) ∧
    0 < phaseShift 1 (Real.pi / 4) ∧
    phaseShiftDeriv 1 (Real.pi / 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [boundaryScatteringAmp_one_exp_pi_div_four, Complex.log_I, phaseShift_one_pi_div_four]
    push_cast
    linear_combination -(Real.pi / 4 : ℂ) * Complex.I_sq
  · rw [boundaryScatteringAmp_one_exp_neg_pi_div_four, Complex.log_neg_I,
      phaseShift_one_pi_div_four]
    push_cast
    linear_combination (Real.pi / 4 : ℂ) * Complex.I_sq
  · rw [phaseShift_one_pi_div_four]
    positivity [Real.pi_pos]
  · rw [phaseShiftDeriv_pi_div_two one_ne_zero]
    norm_num

/-! ### 5. High-Temperature Limit of $T f_T'(k)$ -/

/-- For every temperature $T > 0$ at the Fermi point $k = \pi / 2$,
$T f_T'(\pi / 2) = 1$, so $T f_T'(\pi / 2)$ does not converge to $0$ as $T \to \infty$. -/
theorem mul_deriv_modeFreeEnergy_pi_div_two {T : ℝ} (hT : 0 < T) :
    T * deriv (modeFreeEnergy T) (Real.pi / 2) = 1 := by
  rw [(hasDerivAt_modeFreeEnergy_k T (Real.pi / 2)).deriv, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  have hTne : T ≠ 0 := hT.ne'
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [hTne]; norm_num

/-- Exact high-temperature limit of the integrand factor $T f_T'(k)$: for every $k \in \mathbb{R}$,
$T f_T'(k) \to \sin k$ as $T \to \infty$ (not $0$, though $\frac{1}{T}(T f_T'(k)) \to 0$). -/
theorem tendsto_mul_deriv_modeFreeEnergy_atTop (k : ℝ) :
    Filter.Tendsto (fun T : ℝ ↦ T * deriv (modeFreeEnergy T) k)
      Filter.atTop (nhds (Real.sin k)) := by
  have hexp : Filter.Tendsto (fun T : ℝ ↦ 1 + Real.exp (2 * Real.cos k / T))
      Filter.atTop (nhds 2) := by
    have h0 : Filter.Tendsto (fun T : ℝ ↦ 2 * Real.cos k / T) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa [Real.exp_zero, one_add_one_eq_two] using
      Filter.Tendsto.add (tendsto_const_nhds (x := (1 : ℝ)))
        ((Real.continuous_exp.tendsto 0).comp h0)
  have hlim : Filter.Tendsto (fun T : ℝ ↦ 2 * Real.sin k / (1 + Real.exp (2 * Real.cos k / T)))
      Filter.atTop (nhds (Real.sin k)) := by
    have hinv := Filter.Tendsto.inv₀ hexp (by norm_num)
    simpa [div_eq_mul_inv, show 2 * Real.sin k * (2 : ℝ)⁻¹ = Real.sin k by ring] using
      hinv.const_mul (2 * Real.sin k)
  refine hlim.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  dsimp only
  rw [(hasDerivAt_modeFreeEnergy_k T k).deriv]
  field_simp [hT.ne', (show 1 + Real.exp (2 * Real.cos k / T) ≠ 0 by positivity)]

/-- Combined witness for Counterexample 5: at $k = \pi / 2$, $T f_T'(\pi / 2) = 1$ for all $T > 0$
and $T f_T'(\pi / 2) \to 1 \ne 0$ as $T \to \infty$. -/
theorem counterexample_highTemp_integrand_limit :
    (∀ T : ℝ, 0 < T → T * deriv (modeFreeEnergy T) (Real.pi / 2) = 1) ∧
      Filter.Tendsto (fun T : ℝ ↦ T * deriv (modeFreeEnergy T) (Real.pi / 2))
        Filter.atTop (nhds 1) :=
  ⟨fun _ hT ↦ mul_deriv_modeFreeEnergy_pi_div_two hT,
    by simpa only [Real.sin_pi_div_two] using
      tendsto_mul_deriv_modeFreeEnergy_atTop (Real.pi / 2)⟩

/-! ### 6. Eq. (6) Excitation Energy Scale Factor ($2 \cos k$ vs $4 \cos k$) -/

private lemma ket_false_vec_eq :
    ket ![false, false] = ket (fun _ : Fin 2 ↦ false) := by
  congr 1; ext i; fin_cases i <;> rfl

private lemma spinHamiltonian_one_ket_true :
    spinHamiltonian 1 1 (ket ![true, true]) = ket ![false, false] := by
  rw [spinHamiltonian_one]
  simp only [Complex.ofReal_one, one_smul, LinearMap.comp_apply, pauliXOp_ket]
  congr 1; ext i; fin_cases i <;> simp [bitFlip_apply]

/-- Involution property `spinHamiltonian 1 1 ∘ₗ spinHamiltonian 1 1 = LinearMap.id` on
`QubitSpace (1 + 1)`. -/
theorem spinHamiltonian_one_one_comp_self :
    spinHamiltonian 1 1 ∘ₗ spinHamiltonian 1 1 = LinearMap.id := by
  rw [spinHamiltonian_one, Complex.ofReal_one, one_smul]
  have hcomm : pauliXOp (1 : Fin 2) ∘ₗ pauliXOp (0 : Fin 2) =
      pauliXOp (0 : Fin 2) ∘ₗ pauliXOp (1 : Fin 2) :=
    (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp 1 0)
  calc (pauliXOp (0 : Fin 2) ∘ₗ pauliXOp (1 : Fin 2)) ∘ₗ
        (pauliXOp (0 : Fin 2) ∘ₗ pauliXOp (1 : Fin 2))
    _ = pauliXOp 0 ∘ₗ (pauliXOp 1 ∘ₗ pauliXOp 0) ∘ₗ pauliXOp 1 := by
        simp only [LinearMap.comp_assoc]
    _ = pauliXOp 0 ∘ₗ (pauliXOp 0 ∘ₗ pauliXOp 1) ∘ₗ pauliXOp 1 := by rw [hcomm]
    _ = (pauliXOp 0 ∘ₗ pauliXOp 0) ∘ₗ (pauliXOp 1 ∘ₗ pauliXOp 1) := by
        simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by simp [pauliXOp_comp_self]

/-- Combined witness for Counterexample 6: on `QubitSpace (1 + 1)` ($N = 1, J = 1$),
`spinHamiltonian 1 1` is an involution with non-zero ground state `|00⟩ - |11⟩` (energy
`-1 = -2 cos(π/3)`) and excited state `|00⟩ + |11⟩` (energy `+1 = -2 cos(π/3) + 4 cos(π/3)`),
so the excitation gap is `4 cos(π/3) = 2` whereas Eq. (6)'s literal
`-2 cos(π/3) + 2 cos(π/3) = 0` is not an eigenvalue. -/
theorem counterexample_eq6_excitation_scale :
    spinHamiltonian 1 1 ∘ₗ spinHamiltonian 1 1 = LinearMap.id ∧
      (ket ![false, false] - ket ![true, true] ≠ 0) ∧
      spinHamiltonian 1 1 (ket ![false, false] - ket ![true, true]) =
        ((-(2 * Real.cos (Real.pi / 3)) : ℝ) : ℂ) •
          (ket ![false, false] - ket ![true, true]) ∧
      (ket ![false, false] + ket ![true, true] ≠ 0) ∧
      spinHamiltonian 1 1 (ket ![false, false] + ket ![true, true]) =
        ((-(2 * Real.cos (Real.pi / 3)) + 4 * Real.cos (Real.pi / 3) : ℝ) : ℂ) •
          (ket ![false, false] + ket ![true, true]) ∧
      -(2 * Real.cos (Real.pi / 3)) + 2 * Real.cos (Real.pi / 3) = 0 ∧
      (∀ ψ : QubitSpace 2, spinHamiltonian 1 1 ψ = 0 → ψ = 0) ∧
      2 * Real.cos (Real.pi / 3) ≠ 4 * Real.cos (Real.pi / 3) := by
  have hfalse : spinHamiltonian 1 1 (ket ![false, false]) = ket ![true, true] := by
    rw [ket_false_vec_eq, spinHamiltonian_one_ket_false]
    congr 1; ext i; fin_cases i <;> rfl
  have hne : ket ![false, false] ≠ ket ![true, true] := fun h ↦ by
    have hin := congr_arg (fun ψ : QubitSpace 2 ↦ ⟪ket ![false, false], ψ⟫_ℂ) h
    rw [inner_ket_self, inner_ket_of_ne (by decide)] at hin
    norm_num at hin
  have hne_neg : ket ![false, false] ≠ -ket ![true, true] := fun h ↦ by
    have hin := congr_arg (fun ψ : QubitSpace 2 ↦ ⟪ket ![false, false], ψ⟫_ℂ) h
    rw [inner_ket_self, inner_neg_right, inner_ket_of_ne (by decide)] at hin
    norm_num at hin
  have hcos : 2 * Real.cos (Real.pi / 3) = 1 := by
    rw [Real.cos_pi_div_three]; norm_num
  refine ⟨spinHamiltonian_one_one_comp_self, sub_ne_zero.mpr hne, ?_,
    fun h ↦ hne_neg (eq_neg_of_add_eq_zero_left h), ?_, by ring, fun ψ hψ ↦ ?_, ?_⟩
  · rw [map_sub, hfalse, spinHamiltonian_one_ket_true, hcos]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    abel
  · rw [map_add, hfalse, spinHamiltonian_one_ket_true, hcos]
    norm_num; abel
  · have hcomp := congr_arg (spinHamiltonian 1 1) hψ
    rw [← LinearMap.comp_apply, spinHamiltonian_one_one_comp_self, LinearMap.id_apply,
      map_zero] at hcomp
    exact hcomp
  · rw [show 4 * Real.cos (Real.pi / 3) = 2 * (2 * Real.cos (Real.pi / 3)) by ring, hcos]
    norm_num

/-! ### 7. Linear Phase-Shift Expansion Sign Flip (`main.tex:261`) -/

/-- At $J = 1$, the continuous phase shift is exact identity $\delta_1(k) = k$ on $(0, \pi)$. -/
theorem phaseShift_one_eq_id {k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi) :
    phaseShift 1 k = k := by
  have hkne : k ≠ 0 := hk0.ne'
  simp only [phaseShift_def, one_ne_zero, ↓reduceIte, one_pow, hkne]
  norm_num
  have hcot : Real.cos k / Real.sin k = Real.tan (Real.pi / 2 - k) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [hcot, Real.arctan_tan (by linarith) (by linarith)]
  ring

/-- Witness for Counterexample 7: at $J = 1$, `kondoTemp 1 = 1` and the Fermi-point derivative is
`phaseShiftDeriv 1 (π / 2) = +1`, so at $p = 1/4$ we obtain
`phaseShift 1 (π / 2 + 1 / 4) = π / 2 + 1 / 4 ≠ π / 2 - ((2 - 1^2) / 1^2) * (1 / 4)`. -/
theorem counterexample_phaseShift_linear_expansion_sign :
    kondoTemp 1 = 1 ∧
      phaseShiftDeriv 1 (Real.pi / 2) = 1 ∧
      phaseShiftDeriv 1 (Real.pi / 2) ≠ -((2 - (1 : ℝ) ^ 2) / (1 : ℝ) ^ 2) ∧
      phaseShift 1 (Real.pi / 2 + 1 / 4) = Real.pi / 2 + 1 / 4 ∧
      phaseShift 1 (Real.pi / 2 + 1 / 4) ≠
        Real.pi / 2 - ((2 - (1 : ℝ) ^ 2) / (1 : ℝ) ^ 2) * (1 / 4) := by
  have hmem : Real.pi / 2 + 1 / 4 < Real.pi := by linarith [Real.two_le_pi]
  have hval : phaseShift 1 (Real.pi / 2 + 1 / 4) = Real.pi / 2 + 1 / 4 :=
    phaseShift_one_eq_id (by positivity [Real.pi_pos]) hmem
  refine ⟨by norm_num [kondoTemp_def], by norm_num [phaseShiftDeriv_pi_div_two one_ne_zero],
    by norm_num [phaseShiftDeriv_pi_div_two one_ne_zero], hval, ?_⟩
  rw [hval]
  intro h; linarith

/-! ### 8. Literal Bulk Subtraction $F(J, T, N) - F(0, T, N - 1)$ (`main.tex:249`) -/

/-- Literal $F(0, T, N - 1)$ free energy for an $(N' = 2M - 1)$-site bulk chain with a decoupled
$J = 0$ impurity spin (`main.tex:249`): two zero-mode Majoranas from the decoupled impurity and two
from the odd $(2M - 1)$-site open bulk chain contribute $-2 T \ln 2$, alongside the $M - 1$ pairs
of positive bulk modes `uncoupledMomentum (2 * M - 1) j`. -/
noncomputable def literalZeroImpuritySystemFreeEnergy (T : ℝ) (M : ℕ) : ℝ :=
  -T * (2 * Real.log 2 +
    2 * ∑ j ∈ Finset.Icc 1 (M - 1), modeFreeEnergy T (uncoupledMomentum (2 * M - 1) j))

/-- Definitional expansion of `literalZeroImpuritySystemFreeEnergy`. -/
lemma literalZeroImpuritySystemFreeEnergy_def (T : ℝ) (M : ℕ) :
    literalZeroImpuritySystemFreeEnergy T M =
      -T * (2 * Real.log 2 +
        2 * ∑ j ∈ Finset.Icc 1 (M - 1), modeFreeEnergy T (uncoupledMomentum (2 * M - 1) j)) := by
  rfl

/-- For $N = 1$ bulk site and $J = 0$, the decoupled two-qubit Hamiltonian vanishes identically,
so its partition function gives free energy $-2 T \ln 2$; at $M = 1, T = 1$,
`literalZeroImpuritySystemFreeEnergy 1 1 = -2 ln 2 ≠ discreteBulkFreeEnergy 1 1`. -/
theorem literalZeroImpuritySystemFreeEnergy_one_one :
    spinHamiltonian 1 0 = 0 ∧
      literalZeroImpuritySystemFreeEnergy 1 1 = -2 * Real.log 2 ∧
      literalZeroImpuritySystemFreeEnergy 1 1 ≠ discreteBulkFreeEnergy 1 1 := by
  have hham : spinHamiltonian 1 0 = 0 := by rw [spinHamiltonian_one]; simp
  have hlit : literalZeroImpuritySystemFreeEnergy 1 1 = -2 * Real.log 2 := by
    simp [literalZeroImpuritySystemFreeEnergy_def]
  have hbulk : discreteBulkFreeEnergy 1 1 = -2 * Real.log (1 + Real.exp (-1)) := by
    rw [discreteBulkFreeEnergy_def, Finset.Icc_self, Finset.sum_singleton, modeFreeEnergy_def,
      show uncoupledMomentum (2 * 1) 1 = Real.pi / 3 by rw [uncoupledMomentum_def]; norm_num,
      Real.cos_pi_div_three]
    ring_nf
  refine ⟨hham, hlit, ?_⟩
  rw [hlit, hbulk]
  have hlt : Real.log (1 + Real.exp (-1)) < Real.log 2 :=
    Real.log_lt_log (by positivity)
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
  linarith

private lemma sum_Icc_modeFreeEnergy_shift_tendsto (T : ℝ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        (∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j)) -
        (∑ j ∈ Finset.Icc 1 (M - 1), modeFreeEnergy T (uncoupledMomentum (2 * M - 1) j)))
      Filter.atTop
      (nhds ((1 / 2) * Real.log 2 +
        (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k)) := by
  let f : ℝ → ℝ := modeFreeEnergy T
  let f' (k : ℝ) : ℝ := (2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))
  have hf_cont : Continuous f := by
    rw [show f = fun k ↦ Real.log (1 + Real.exp (-2 * Real.cos k / T)) from
      funext (modeFreeEnergy_def T)]
    exact (by fun_prop : Continuous fun k : ℝ ↦ 1 + Real.exp (-2 * Real.cos k / T)).log
      fun _ ↦ by positivity
  have hf'_cont : Continuous f' :=
    (by fun_prop : Continuous fun k : ℝ ↦ (2 / T) * Real.sin k).div (by fun_prop)
      fun _ ↦ by positivity
  have hg_cont : ContinuousOn (fun k : ℝ ↦ -(k * f' k)) (Set.Icc 0 (Real.pi / 2)) :=
    (Continuous.continuousOn (by fun_prop)).neg
  have hriem := tendsto_riemannSum_uncoupledMomentum hg_cont (m := fun M ↦ M - 1)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun _ ↦ Nat.sub_le _ _)
  have hdiff_zero : Filter.Tendsto
      (fun M : ℕ ↦
        (∑ j ∈ Finset.Icc 1 (M - 1),
          (f (uncoupledMomentum (2 * M) j) - f (uncoupledMomentum (2 * M - 1) j))) -
        (1 / (2 * (M : ℝ) + 1)) *
          ∑ j ∈ Finset.Icc 1 (M - 1), -(uncoupledMomentum (2 * M) j *
            f' (uncoupledMomentum (2 * M) j)))
      Filter.atTop (nhds 0) := by
    have hIcc : IsCompact (Set.Icc (0 : ℝ) (Real.pi / 2)) := isCompact_Icc
    have huc := Metric.uniformContinuousOn_iff.mp
      (hIcc.uniformContinuousOn_of_continuous hf'_cont.continuousOn)
    obtain ⟨B₀, hB₀⟩ := hIcc.exists_bound_of_continuousOn hf'_cont.continuousOn
    let B : ℝ := max B₀ 1
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hB_bd : ∀ k ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f' k| ≤ B := fun k hk ↦
      ((Real.norm_eq_abs _ ▸ hB₀ k hk) : |f' k| ≤ B₀).trans (le_max_left B₀ 1)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / Real.pi) (div_pos hε Real.pi_pos)
    have hden_ev : ∀ᶠ M : ℕ in Filter.atTop,
        1 ≤ M ∧ (Real.pi / 2) / (2 * (M : ℝ) + 1) < δ ∧
          B * (Real.pi / 2) / (2 * (M : ℝ) + 1) < ε / 2 := by
      have ht1 : Filter.Tendsto (fun M : ℕ ↦ (Real.pi / 2) / (2 * (M : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
      have ht2 : Filter.Tendsto (fun M : ℕ ↦ B * (Real.pi / 2) / (2 * (M : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
      exact (Filter.eventually_ge_atTop 1).and
        ((ht1.eventually (gt_mem_nhds hδ_pos)).and (ht2.eventually (gt_mem_nhds (half_pos hε))))
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hden_ev
    refine ⟨M₀, fun M hM ↦ ?_⟩
    obtain ⟨hM1, hstep_lt, hbd_lt⟩ := hM₀ M hM
    have hd_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    rw [Real.dist_eq, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let errM : ℝ := ((Real.pi / 2) * (ε / Real.pi) + B * ((Real.pi / 2) / (2 * (M : ℝ) + 1))) /
      (2 * (M : ℝ) + 1)
    have hterm : ∀ j ∈ Finset.Icc 1 (M - 1),
        |(f (uncoupledMomentum (2 * M) j) - f (uncoupledMomentum (2 * M - 1) j)) -
          (1 / (2 * (M : ℝ) + 1)) * -(uncoupledMomentum (2 * M) j *
            f' (uncoupledMomentum (2 * M) j))| ≤ errM := fun j hj ↦ by
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_le : j ≤ M - 1 := (Finset.mem_Icc.mp hj).2
      let y : ℝ := uncoupledMomentum (2 * M) j
      let x : ℝ := uncoupledMomentum (2 * M - 1) j
      have hx_eq : x = Real.pi * (j : ℝ) / (2 * (M : ℝ)) := by
        dsimp only [x]; rw [uncoupledMomentum_def]
        have hcast : ((2 * M - 1 : ℕ) : ℝ) + 1 = 2 * (M : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring
        rw [hcast]
      have hy_eq : y = Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1) := by
        dsimp only [y]; rw [uncoupledMomentum_def]; push_cast; ring
      have hy_lt_x : y < x := by
        rw [hy_eq, hx_eq]
        exact div_lt_div_of_pos_left (mul_pos Real.pi_pos (Nat.cast_pos.mpr hj_pos))
          (by positivity) (by linarith)
      have hx_mem : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
        rw [hx_eq]; refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
        have hjM : (j : ℝ) ≤ M := by exact_mod_cast (by omega : j ≤ M)
        nlinarith [Real.pi_pos]
      have hy_mem : y ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨by rw [hy_eq]; positivity [Real.pi_pos], hy_lt_x.le.trans hx_mem.2⟩
      have hyx_eq : y - x = -(x / (2 * (M : ℝ) + 1)) := by
        rw [hy_eq, hx_eq]; field_simp [hd_pos.ne', hM_pos.ne']; ring
      have hdist_xy : x - y ≤ (Real.pi / 2) / (2 * (M : ℝ) + 1) := by
        have hx_le : x ≤ Real.pi / 2 := hx_mem.2
        have : x - y = x / (2 * (M : ℝ) + 1) := by linarith [hyx_eq]
        rw [this]; exact div_le_div_of_nonneg_right hx_le hd_pos.le
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hy_lt_x
        (fun t _ ↦ hf_cont.continuousAt.continuousWithinAt)
        fun t _ ↦ hasDerivAt_modeFreeEnergy_k T t
      have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨hy_mem.1.trans hξ.1.le, hξ.2.le.trans hx_mem.2⟩
      have hξ_dist : dist y ξ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hξ.1.le), neg_sub]
        exact lt_of_le_of_lt (by linarith [hξ.2]) hstep_lt
      have hf'_err : |f' y - f' ξ| ≤ ε / Real.pi := (hδ y hy_mem ξ hξ_mem hξ_dist).le
      have hf_eq : f y - f x = f' ξ * (y - x) := by
        have hs := (div_eq_iff (sub_ne_zero.mpr hy_lt_x.ne')).mp hslope.symm
        linarith
      have hcomb : (f y - f x) - (1 / (2 * (M : ℝ) + 1)) * -(y * f' y) =
          (y * (f' y - f' ξ) + (y - x) * f' ξ) / (2 * (M : ℝ) + 1) := by
        have hnum : y * f' y - x * f' ξ = y * (f' y - f' ξ) + (y - x) * f' ξ := by ring
        conv_lhs => rw [hf_eq, hyx_eq]
        rw [show f' ξ * -(x / (2 * (M : ℝ) + 1)) -
            1 / (2 * (M : ℝ) + 1) * -(y * f' y) =
            (y * f' y - x * f' ξ) / (2 * (M : ℝ) + 1) by ring, hnum]
      rw [show (f (uncoupledMomentum (2 * M) j) - f (uncoupledMomentum (2 * M - 1) j)) -
          1 / (2 * (M : ℝ) + 1) *
            -(uncoupledMomentum (2 * M) j * f' (uncoupledMomentum (2 * M) j)) =
          (f y - f x) - (1 / (2 * (M : ℝ) + 1)) * -(y * f' y) from rfl,
        hcomb, abs_div, abs_of_pos hd_pos]
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hy_mem.1]
        exact mul_le_mul hy_mem.2 hf'_err (abs_nonneg _) (by positivity [Real.pi_pos])
      · rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy_lt_x.le), mul_comm]
        exact mul_le_mul (hB_bd ξ hξ_mem) hdist_xy (sub_nonneg.mpr hy_lt_x.le) hB_pos.le
    have hcard : ((Finset.Icc 1 (M - 1)).card : ℝ) ≤ (M : ℝ) := by
      have : (Finset.Icc 1 (M - 1)).card ≤ M := by simp only [Nat.card_Icc]; omega
      exact_mod_cast this
    have hM_div : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ j ∈ Finset.Icc 1 (M - 1),
          |(f (uncoupledMomentum (2 * M) j) - f (uncoupledMomentum (2 * M - 1) j)) -
            1 / (2 * (M : ℝ) + 1) *
              -(uncoupledMomentum (2 * M) j * f' (uncoupledMomentum (2 * M) j))|
      _ ≤ ∑ _j ∈ Finset.Icc 1 (M - 1), errM := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (M - 1)).card : ℝ) * errM := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * errM := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((M : ℝ) / (2 * (M : ℝ) + 1)) *
          (ε / 2 + B * (Real.pi / 2) / (2 * (M : ℝ) + 1)) := by
          dsimp only [errM]; field_simp [Real.pi_ne_zero]
      _ < (1 / 2) * (ε / 2 + ε / 2) := by
          have : (M : ℝ) / (2 * (M : ℝ) + 1) * (ε / 2 + B * (Real.pi / 2) / (2 * (M : ℝ) + 1)) <
              (M : ℝ) / (2 * (M : ℝ) + 1) * (ε / 2 + ε / 2) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hM_pos hd_pos)
          exact this.trans_le (mul_le_mul_of_nonneg_right hM_div (by linarith))
      _ = ε / 2 := by ring
      _ < ε := by linarith
  have hsplit_lim := hdiff_zero.add hriem
  rw [zero_add] at hsplit_lim
  have hibp : (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), -(k * f' k) =
      -(1 / 2) * Real.log 2 + (1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), f k := by
    have hm := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0)
      (b := Real.pi / 2) (u := id) (v := f) (u' := fun _ ↦ 1) (v' := f')
      (fun _ _ ↦ continuous_id.continuousWithinAt) (fun _ _ ↦ hf_cont.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hasDerivAt_modeFreeEnergy_k T x)
      intervalIntegrable_const (hf'_cont.intervalIntegrable 0 _)
    simp only [id_eq, one_mul, zero_mul, sub_zero] at hm
    have hfpi : f (Real.pi / 2) = Real.log 2 := modeFreeEnergy_pi_div_two T
    rw [intervalIntegral.integral_neg, hm, hfpi]
    field_simp [Real.pi_ne_zero]; ring
  rw [hibp] at hsplit_lim
  have htop_lim : Filter.Tendsto (fun M : ℕ ↦ f (uncoupledMomentum (2 * M) M)) Filter.atTop
      (nhds (Real.log 2)) := by
    have hkM : Filter.Tendsto (fun M : ℕ ↦ uncoupledMomentum (2 * M) M) Filter.atTop
        (nhds (Real.pi / 2)) := by
      have hdiv : Filter.Tendsto (fun M : ℕ ↦ Real.pi / 2 - Real.pi / (2 * (2 * (M : ℝ) + 1)))
          Filter.atTop (nhds (Real.pi / 2 - 0)) := tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
            tendsto_const_nhds).const_mul_atTop two_pos))
      rw [sub_zero] at hdiv
      refine hdiv.congr fun M ↦ ?_
      rw [uncoupledMomentum_def]; push_cast; field_simp; ring
    have hlim := (hf_cont.tendsto (Real.pi / 2)).comp hkM
    change Filter.Tendsto (fun M : ℕ ↦ f (uncoupledMomentum (2 * M) M))
      Filter.atTop (nhds (f (Real.pi / 2))) at hlim
    rwa [show f (Real.pi / 2) = Real.log 2 from modeFreeEnergy_pi_div_two T] at hlim
  have htot := htop_lim.add hsplit_lim
  refine (htot.congr' ((Filter.eventually_ge_atTop 1).mono fun M hM ↦ ?_)).trans_eq ?_
  · have hsplit : ∑ j ∈ Finset.Icc 1 M, f (uncoupledMomentum (2 * M) j) =
        f (uncoupledMomentum (2 * M) M) +
          ∑ j ∈ Finset.Icc 1 (M - 1), f (uncoupledMomentum (2 * M) j) := by
      conv_lhs => rw [← Nat.sub_add_cancel hM]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos _), Nat.sub_add_cancel hM, add_comm]
    dsimp only [f] at hsplit ⊢
    rw [hsplit, Finset.sum_sub_distrib]; ring
  · congr 1; ring

/-- Combined witness for Counterexample 8: subtracting the literal $F(0, T, N - 1)$ system free
energy (`literalZeroImpuritySystemFreeEnergy`) fails at $M = 1, T = 1$ and shifts the
thermodynamic limit by $+T \ln 2 - \frac{2T}{\pi} \int_0^{\pi/2} f_T(k)\,dk$ (for
$0 < J < \sqrt{2}, T > 0$), flipping the $T \to 0^+$ slope from $-\ln\sqrt{2}$ to $+\ln\sqrt{2}$
(i.e. $S(0^+) = -\ln\sqrt{2}$). -/
theorem counterexample_literal_bulk_subtraction {J T : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) (hT : 0 < T) :
    (literalZeroImpuritySystemFreeEnergy 1 1 ≠ discreteBulkFreeEnergy 1 1) ∧
      Filter.Tendsto
        (fun M : ℕ ↦ discreteUncoupledFreeEnergy T M + discreteCoupledFreeEnergy J T M -
          literalZeroImpuritySystemFreeEnergy T M)
        Filter.atTop
        (nhds (impurityFreeEnergy J T + T * Real.log 2 -
          (2 * T / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k)) ∧
      Filter.Tendsto
        (fun T' : ℝ ↦ (impurityFreeEnergy J T' + T' * Real.log 2 -
          (2 * T' / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T' k) / T')
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (Real.sqrt 2))) ∧
      Real.log (Real.sqrt 2) ≠ -Real.log (Real.sqrt 2) := by
  refine ⟨literalZeroImpuritySystemFreeEnergy_one_one.2.2, ?_, ?_, ?_⟩
  · have hbulk_diff : Filter.Tendsto
        (fun M : ℕ ↦ discreteBulkFreeEnergy T M - literalZeroImpuritySystemFreeEnergy T M)
        Filter.atTop
        (nhds (T * Real.log 2 -
          (2 * T / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k)) := by
      have hlim := ((tendsto_const_nhds (x := 2 * T * Real.log 2)).sub
        ((sum_Icc_modeFreeEnergy_shift_tendsto T).const_mul (2 * T)))
      refine (hlim.congr fun M ↦ ?_).trans_eq (congrArg nhds (by ring))
      rw [discreteBulkFreeEnergy_def, literalZeroImpuritySystemFreeEnergy_def]; ring
    have hsum := (tendsto_discreteImpurityFreeEnergy hJ0 hJ2 hT).add hbulk_diff
    refine (hsum.congr fun M ↦ ?_).trans_eq (congrArg nhds (by ring))
    rw [discreteImpurityFreeEnergy_def]; ring
  · have hIR := tendsto_impurityFreeEnergy_div_T_nhdsGT_zero hJ0 hJ2.ne
    have hint_lim : Filter.Tendsto
        (fun T' : ℝ ↦ ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T' k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity [Real.pi_pos]
      have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi / 2)
        (l := nhdsWithin 0 (Set.Ioi 0)) (F := fun T' k ↦ modeFreeEnergy T' k)
        (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ Real.log 2)
        (Filter.Eventually.of_forall fun T' ↦ by
          rw [show modeFreeEnergy T' = fun k ↦ Real.log (1 + Real.exp (-2 * Real.cos k / T')) from
            funext (modeFreeEnergy_def T')]
          exact ((by fun_prop : Continuous fun k : ℝ ↦
            1 + Real.exp (-2 * Real.cos k / T')).log fun _ ↦ by positivity).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with T' (hT' : 0 < T')
          filter_upwards with k hk
          rw [Set.uIoc_of_le hpi] at hk
          rw [Real.norm_of_nonneg (modeFreeEnergy_pos T' k).le, modeFreeEnergy_def]
          exact Real.log_le_log (by positivity) (by
            have hcos : 0 ≤ 2 * Real.cos k := mul_nonneg zero_le_two
              (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hk.1], hk.2⟩)
            have hexp : Real.exp (-2 * Real.cos k / T') ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hT'.le)
            linarith))
        intervalIntegrable_const
        (by
          filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
            (MeasureTheory.measure_singleton (Real.pi / 2))] with k hne hk
          rw [Set.uIoc_of_le hpi] at hk
          exact tendsto_modeFreeEnergy_nhdsGT_zero hk.1.le
            (lt_of_le_of_ne hk.2 (Set.mem_compl_singleton_iff.mp hne)))
      simpa only [intervalIntegral.integral_zero] using hdct
    have hlog2 : Filter.Tendsto (fun _ : ℝ ↦ Real.log 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.log 2)) := tendsto_const_nhds
    have htot := (hIR.add hlog2).sub (hint_lim.const_mul (2 / Real.pi))
    have hlim_val : -Real.log (Real.sqrt 2) + Real.log 2 - 2 / Real.pi * 0 =
        Real.log (Real.sqrt 2) := by
      rw [Real.log_sqrt (by norm_num)]; ring
    refine (htot.congr' (by
      filter_upwards [self_mem_nhdsWithin] with T' (hT' : 0 < T')
      field_simp [hT'.ne', Real.pi_ne_zero])).trans_eq (congrArg nhds hlim_val)
  · have hpos : 0 < Real.log (Real.sqrt 2) :=
      Real.log_pos (Real.lt_sqrt_of_sq_lt (by norm_num))
    linarith

/-! ### 9. Eq. (8) Omitting Bound-Mode Term for $J > \sqrt{2}$ -/

/-- Combined witness for Counterexample 9: at $J = 2 > \sqrt{2}$, the scattering-only formula
`scatteringImpurityFreeEnergy 2 T / T` converges to $0 \ne -\ln 2$ as $T \to \infty$, whereas the
full `impurityFreeEnergy 2 T / T` converges to $-\ln 2$. -/
theorem counterexample_eq8_missing_boundMode :
    Real.sqrt 2 < (2 : ℝ) ∧
      Filter.Tendsto (fun T : ℝ ↦ scatteringImpurityFreeEnergy 2 T / T)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun T : ℝ ↦ impurityFreeEnergy 2 T / T)
        Filter.atTop (nhds (-Real.log 2)) ∧
      (0 : ℝ) ≠ -Real.log 2 := by
  have hJ2 : Real.sqrt 2 < (2 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hfull := tendsto_impurityFreeEnergy_div_T_atTop (J := 2) (by norm_num) hJ2.ne'
  have hbnd : Filter.Tendsto (fun T : ℝ ↦ boundModeFreeEnergy 2 T / T)
      Filter.atTop (nhds (-Real.log 2)) := by
    have h0 : Filter.Tendsto (fun T : ℝ ↦ -boundModeEnergy 2 / T) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hlog : Filter.Tendsto
        (fun T : ℝ ↦ -Real.log (1 + Real.exp (-boundModeEnergy 2 / T)))
        Filter.atTop (nhds (-Real.log 2)) :=
      (((Real.continuousAt_log (by norm_num)).tendsto.comp <| by
        simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((Real.continuous_exp.tendsto 0).comp h0))).neg
    refine hlog.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    dsimp only; rw [boundModeFreeEnergy_def]; field_simp [hT.ne']
  have hscatt : Filter.Tendsto (fun T : ℝ ↦ scatteringImpurityFreeEnergy 2 T / T)
      Filter.atTop (nhds 0) := by
    have hsub := hfull.sub hbnd
    rw [sub_self] at hsub
    refine hsub.congr fun T ↦ ?_
    rw [impurityFreeEnergy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h), add_div]; ring
  exact ⟨hJ2, hscatt, hfull, by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

/-! ### 10. Fig. 3 Caption Omitting `/ T_K` (`main.tex:283`) -/

/-- Witness for Counterexample 10: at $J = 1 / 2$, `kondoTemp (1 / 2) = 1 / 7 ≠ 1`, so
subtracting the caption formula $\frac{1}{2}\ln 2 + \frac{\pi}{12} T$ leaves an $\mathcal{O}(T)$
error with normalized limit $\frac{\pi}{12 T_K} - \frac{\pi}{12} = \frac{\pi}{2} \ne 0$ as
$T \to 0^+$. -/
theorem counterexample_entropy_caption_missing_kondoTemp :
    kondoTemp (1 / 2) = 1 / 7 ∧
      kondoTemp (1 / 2) ≠ 1 ∧
      Filter.Tendsto
        (fun T : ℝ ↦ (impurityEntropy (1 / 2) T -
          ((1 / 2) * Real.log 2 + (Real.pi / 12) * T)) / T)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) ∧
      (Real.pi / 2 : ℝ) ≠ 0 := by
  have hk : kondoTemp (1 / 2) = 1 / 7 := by rw [kondoTemp_def]; norm_num
  have hne : (1 / 2 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congr_arg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  obtain ⟨C, hC⟩ := (isBigO_impurityEntropy_lowTemp (by norm_num : (0 : ℝ) < 1 / 2) hne).bound
  have ho1 : Filter.Tendsto
      (fun T : ℝ ↦ (impurityEntropy (1 / 2) T -
        ((1 / 2) * Real.log 2 + (Real.pi / (12 * kondoTemp (1 / 2))) * T)) / T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ C * T) ?_
      (by simpa using ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C)
    filter_upwards [hC, self_mem_nhdsWithin] with T hT_bd (hT : 0 < T)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    exact (by rwa [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg T)] at hT_bd :
      |_| ≤ C * T ^ 2).trans_eq (by ring)
  have htot := ho1.add_const (Real.pi / 2)
  rw [zero_add] at htot
  refine ⟨hk, by rw [hk]; norm_num, htot.congr' ?_, by positivity [Real.pi_pos]⟩
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [hk]; field_simp [hT.ne']; ring

end Papers.arxiv_2501_16415
