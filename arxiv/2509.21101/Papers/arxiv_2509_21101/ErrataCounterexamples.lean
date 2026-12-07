
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21101.HermitianStructures
public import Papers.arxiv_2509_21101.TAlternating
public import Papers.arxiv_2509_21101.StarPalindromic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Machine-Checked Counterexamples to Source Discrepancies

This module constructs concrete, small-dimensional rational matrix functions on canonical
`RationalMatrixFunction` and `EuclideanSpace ℂ (Fin n)` carriers satisfying all standing paper
assumptions (`SatisfiesAssumption`, `IsEigenTriplet`, and the respective Table 1 symmetry
structures) that disproves each of the four stated discrepancies in Kalita, Prajapati, and Sharma
(*On structured condition number of rational matrix functions*, `arXiv:2509.21101`, Section 3):

1. **Theorem 3.5 (Eq. `(3.8)`)** (`counterexample_theorem35_herm_lower`): The $1 \times 1$
   Hermitian RMF $G(z) = \left[\frac{2}{3} + z + z^2 + \frac{1}{z^2 + z + 4}\right]$ at the
   simple eigenvalue $\lambda = -\frac{1}{2} + \frac{\sqrt{3}}{2}i \in \mathbb{C} \setminus
   \mathbb{R}$ satisfies
   $\kappa^{\mathrm{Herm}}(\lambda, G) \le \frac{7}{10}\kappa(\lambda, G) <
   \frac{1}{\sqrt{2}}\kappa(\lambda, G)$.
2. **Corollary 3.7 at $\lambda = 0$** (`counterexample_corollary37_sherm_zero`): The $1 \times 1$
   skew-Hermitian RMF $G(z) = \left[-i + iz + \frac{i}{z^2 + 1}\right]$ at $\lambda = 0$ has
   $x^* y = 1 \neq 0$ and $w_1(0) = 1 \notin i\mathbb{R}$, yet
   $\kappa^{\mathrm{SHerm}}(0, G) = \kappa(0, G)$.
3. **Theorem 3.9 at $\lambda = 0$** (`counterexample_theorem39_tOdd_zero`): The $3 \times 3$
   $T$-odd RMF $G(z) = \begin{bmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & z \end{bmatrix}$ at
   $\lambda = 0$ with $x = y = e_3$ and $X_e = \emptyset$ has $x^T y = 1 \neq 0$ and
   $\kappa^{\mathrm{odd}_T}(0, G) = 0 \neq 1 = \kappa(0, G)$.
4. **Theorems 3.10 & 3.11 (Eqs. `(3.28)` & `(3.35)`)**
   (`counterexample_theorem311_starPal_lower`, `counterexample_theorem310_tPal_lower`): The
   $2 \times 2$ $*$-palindromic RMF
   $G(z) = \begin{bmatrix} 0 & 1 + 2iz \\ -2i + z & 0 \end{bmatrix}$ at $\lambda = 2i$ (and its
   $T$-palindromic twin at $\lambda = -2i$) satisfies
   $\kappa^{\mathrm{pal}_*}(2i, G) \le 3 < \sqrt{10} =
   \frac{1}{\sqrt{2}} \frac{B_2(2i)}{|y^* G'(2i) x|}$.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial
open Complex

section CounterexampleHelpers

/-- Standard basis vector $e_i \in \mathbb{C}^n$. -/
noncomputable def basisVec (n : ℕ) (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (Pi.single i 1)

private theorem norm_basisVec (n : ℕ) (i : Fin n) : ‖basisVec n i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin n, ‖(basisVec n i) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [basisVec]
    · intro j _ hji
      simp [basisVec, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_one]

private theorem inner_toEuclideanLin_basisVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    ⟪basisVec n i, M.toEuclideanLin (basisVec n j)⟫_ℂ = M i j := by
  simp [basisVec, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.single_apply]

private theorem abs_entry_le_l2OpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  rw [← inner_toEuclideanLin_basisVec M i j]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (basisVec n i) (M.toEuclideanLin (basisVec n j))
  have hop := Matrix.l2_opNorm_mulVec M (basisVec n j)
  change ‖M.toEuclideanLin (basisVec n j)‖ ≤ ‖M‖ * ‖basisVec n j‖ at hop
  rw [norm_basisVec, one_mul] at hcs
  rw [norm_basisVec, mul_one] at hop
  exact hcs.trans hop

private theorem isHermitian_one_by_one_iff (A : Matrix (Fin 1) (Fin 1) ℂ) :
    A.IsHermitian ↔ (A 0 0).im = 0 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at h00
    exact h00
  · intro him
    ext r c
    fin_cases r; fin_cases c
    simp [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im.mpr him]

private theorem analyticAt_eval_entry {d m n : ℕ} (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hpole : ¬ G.IsPole lam) (r c : Fin n) :
    AnalyticAt ℂ (fun z ↦ G.eval z r c) lam := by
  have hopen : IsOpen {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} := by
    have heq : {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} =
        ⋂ j : Fin m, {z : ℂ | Polynomial.eval z (G.denPoly j) ≠ 0} := by
      ext z; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous fun z : ℂ ↦ Polynomial.eval z (G.denPoly j) :=
      continuous_iff_continuousAt.mpr fun z ↦ ((G.denPoly j).hasDerivAt z).continuousAt
    exact hcont.isOpen_preimage _ isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun z ↦ G.eval z r c)
      {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} := by
    intro z hz
    have hnotpole : ¬ G.IsPole z := fun ⟨j, hj⟩ ↦ hz j hj
    exact (G.hasDerivAt_eval_apply hnotpole r c).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds fun j hj ↦ hpole ⟨j, hj⟩)

private theorem analyticOrderAt_eq_one_of_deriv_ne_zero' {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hf0 : f z = 0) (hderiv : deriv f z ≠ 0) :
    analyticOrderAt f z = 1 := by
  have hle1 : (1 : ℕ∞) ≤ analyticOrderAt f z :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hf0)
  have hnot2 : ¬ (2 : ℕ∞) ≤ analyticOrderAt f z := by
    intro hge2
    have h1le : (1 : ℕ∞) ≤ analyticOrderAt (deriv f) z :=
      (analyticOrderAt_deriv_ge_iff hf hf0 (n := 1)).mpr hge2
    have h0 : analyticOrderAt (deriv f) z = 0 := hf.deriv.analyticOrderAt_eq_zero.mpr hderiv
    rw [h0] at h1le
    exact absurd h1le (by decide)
  have hlt2 : analyticOrderAt f z < 2 := lt_of_not_ge hnot2
  exact le_antisymm (Order.le_of_lt_add_one hlt2) hle1

end CounterexampleHelpers

/-! ### 1. Counterexample to Theorem 3.5 (Eq. `(3.8)`) -/

section CounterexampleTheorem35

/-- Primitive cube root of unity $\omega_3 = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$. -/
noncomputable def cubeRootOmega : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem cubeRootOmega_sq_add_add_one :
    cubeRootOmega ^ 2 + cubeRootOmega + 1 = 0 := by
  apply Complex.ext
  · simp [cubeRootOmega, sq]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [cubeRootOmega, sq]
    ring

private theorem norm_cubeRootOmega : ‖cubeRootOmega‖ = 1 := by
  have hsq : ‖cubeRootOmega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [cubeRootOmega]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  nlinarith [norm_nonneg cubeRootOmega]

/-- $1 \times 1$ Hermitian RMF $G(z) = \left[\frac{2}{3} + z + z^2 + \frac{1}{z^2 + z + 4}\right]$
disproving the $\frac{1}{\sqrt{2}}$ lower bound in Theorem 3.5 (Eq. `(3.8)`). -/
noncomputable def hermCounterexG : RationalMatrixFunction 2 1 1 where
  polyCoeff k := match k.1 with
    | 0 => !![(2 / 3 : ℂ)]
    | 1 => !![(1 : ℂ)]
    | _ => !![(1 : ℂ)]
  ratCoeff _ := !![(1 : ℂ)]
  numPoly _ := Polynomial.C 1
  denPoly _ := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 4
  denPoly_ne_zero _ := by
    intro h
    have hev := congrArg (Polynomial.eval 0) h
    simp at hev

private theorem hermCounterexG_weight_omega :
    hermCounterexG.weight 0 cubeRootOmega = 1 / 3 := by
  rw [RationalMatrixFunction.weight_def]
  simp only [hermCounterexG, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hden : cubeRootOmega ^ 2 + cubeRootOmega + 4 = 3 := by
    linear_combination cubeRootOmega_sq_add_add_one
  rw [hden]

private theorem hermCounterexG_isHermitian : hermCounterexG.IsHermitianRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ ⟨fun z ↦ ?_, ?_⟩⟩
  · fin_cases k <;> rw [isHermitian_one_by_one_iff] <;> simp [hermCounterexG]
  · rw [RationalMatrixFunction.weight_def, RationalMatrixFunction.weight_def]
    simp [hermCounterexG]
  · rw [isHermitian_one_by_one_iff]
    simp [hermCounterexG]

private theorem hermCounterexG_not_isPole_omega : ¬ hermCounterexG.IsPole cubeRootOmega := by
  rintro ⟨j, hj⟩
  fin_cases j
  simp only [hermCounterexG, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hj
  have hden : cubeRootOmega ^ 2 + cubeRootOmega + 4 = 3 := by
    linear_combination cubeRootOmega_sq_add_add_one
  rw [hden] at hj
  norm_num at hj

private theorem hermCounterexG_eval_omega :
    hermCounterexG.eval cubeRootOmega = 0 := by
  ext r c
  fin_cases r; fin_cases c
  simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
    Fin.sum_univ_three, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hermCounterexG_weight_omega, Matrix.zero_apply]
  simp only [hermCounterexG, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  linear_combination cubeRootOmega_sq_add_add_one

private theorem hermCounterexG_derivEval_omega :
    hermCounterexG.derivEval cubeRootOmega = !![(8 / 9 : ℂ) * (2 * cubeRootOmega + 1)] := by
  ext r c
  fin_cases r; fin_cases c
  simp only [RationalMatrixFunction.derivEval_def, RationalMatrixFunction.weightDeriv_def,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [hermCounterexG, Polynomial.derivative_C, Polynomial.derivative_add,
    Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.eval_zero,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, pow_zero, pow_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  have hden : cubeRootOmega ^ 2 + cubeRootOmega + 4 = 3 := by
    linear_combination cubeRootOmega_sq_add_add_one
  rw [hden]
  ring

private theorem hermCounterexG_satisfiesAssumption :
    hermCounterexG.SatisfiesAssumption cubeRootOmega := by
  refine ⟨⟨⟨0, ?_, ?_⟩, hermCounterexG_not_isPole_omega, ?_⟩, fun j ↦ ?_,
    hermCounterexG_not_isPole_omega⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    simp [hermCounterexG] at hj
  · have hev0 : hermCounterexG.eval 0 = !![(11 / 12 : ℂ)] := by
      ext r c; fin_cases r; fin_cases c
      simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def,
        RationalMatrixFunction.weight_def, Fin.sum_univ_three, hermCounterexG]
      norm_num
    rw [hev0, Matrix.det_fin_one]
    simp
  · have hdet_eq : (fun z ↦ (hermCounterexG.eval z).det) =
        fun z ↦ hermCounterexG.eval z 0 0 := by
      ext z; exact Matrix.det_fin_one _
    rw [hdet_eq]
    have hana : AnalyticAt ℂ (fun z ↦ hermCounterexG.eval z 0 0) cubeRootOmega :=
      analyticAt_eval_entry hermCounterexG hermCounterexG_not_isPole_omega 0 0
    have hf0 : hermCounterexG.eval cubeRootOmega 0 0 = 0 :=
      congrFun (congrFun hermCounterexG_eval_omega 0) 0
    have hd_val : deriv (fun z ↦ hermCounterexG.eval z 0 0) cubeRootOmega =
        (8 / 9 : ℂ) * (2 * cubeRootOmega + 1) := by
      rw [(hermCounterexG.hasDerivAt_eval_apply hermCounterexG_not_isPole_omega 0 0).deriv,
        hermCounterexG_derivEval_omega]
      simp
    have hderiv_ne : deriv (fun z ↦ hermCounterexG.eval z 0 0) cubeRootOmega ≠ 0 := by
      rw [hd_val]
      intro h0
      have him := congrArg Complex.im h0
      simp [cubeRootOmega] at him
    exact analyticOrderAt_eq_one_of_deriv_ne_zero' hana hf0 hderiv_ne
  · fin_cases j
    have hw0 : hermCounterexG.weight 0 cubeRootOmega = 1 / 3 := hermCounterexG_weight_omega
    change hermCounterexG.weight 0 cubeRootOmega ≠ 0
    rw [hw0]
    norm_num

/-- **Disproof of Theorem 3.5 (Eq. `(3.8)`)**: For `hermCounterexG` and
$\lambda = \omega_3 \in \mathbb{C} \setminus \mathbb{R}$, all hypotheses of Theorem 3.5 hold,
yet $\kappa^{\mathrm{Herm}}(\lambda, G) < \frac{1}{\sqrt{2}} \kappa(\lambda, G)$. -/
theorem counterexample_theorem35_herm_lower :
    let lam := cubeRootOmega
    let x := basisVec 1 0
    let y := basisVec 1 0
    hermCounterexG.IsHermitianRMF ∧
    lam.im ≠ 0 ∧
    hermCounterexG.SatisfiesAssumption lam ∧
    hermCounterexG.IsEigenTriplet lam x y ∧
    scond (hermSet 2 1 1) hermCounterexG lam x y <
      (1 / Real.sqrt 2) * ucond hermCounterexG lam x y := by
  intro lam x y
  have htrip : hermCounterexG.IsEigenTriplet lam x y := by
    refine ⟨hermCounterexG_not_isPole_omega, norm_basisVec 1 0, norm_basisVec 1 0, ?_, ?_⟩
    · simp [lam, hermCounterexG_eval_omega]
    · simp [lam, hermCounterexG_eval_omega]
  refine ⟨hermCounterexG_isHermitian, ?_, hermCounterexG_satisfiesAssumption, htrip, ?_⟩
  · simp [lam, cubeRootOmega]
  · rw [ucond_eq hermCounterexG hermCounterexG_satisfiesAssumption.1 htrip,
      scond_eq_scondVar hermSet_isRealSubspace.toIsRealCone hermCounterexG
        hermCounterexG_satisfiesAssumption.1 htrip, scondVar_def]
    have hdenom : 0 < ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
      norm_pos_iff.mpr
        (hermCounterexG.inner_derivEval_ne_zero_of_isSimpleEigenvalue
          hermCounterexG_satisfiesAssumption.1 htrip)
    have hunstr : unstrWeightSum hermCounterexG lam = 10 / 3 := by
      rw [unstrWeightSum_def, Fin.sum_univ_three, Fin.sum_univ_one]
      simp only [lam, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        norm_cubeRootOmega, one_pow, hermCounterexG_weight_omega]
      norm_num
    have hsup_le : sSup {r : ℝ | ∃ dG ∈ hermSet 2 1 1, dG.InUnitBall ∧
        r = ‖⟪y, (dG.evalAt hermCounterexG lam).toEuclideanLin x⟫_ℂ‖} ≤ 7 / 3 := by
      refine csSup_le ⟨0, 0, hermSet_isRealSubspace.zero_mem, PerturbationTuple.zero_inUnitBall,
        by simp [PerturbationTuple.evalAt_zero]⟩ ?_
      rintro r ⟨dG, hdGHerm, hdGball, rfl⟩
      let r0 : ℝ := (dG.dPoly 0 0 0).re
      let r1 : ℝ := (dG.dPoly 1 0 0).re
      let r2 : ℝ := (dG.dPoly 2 0 0).re
      let r3 : ℝ := (dG.dRat 0 0 0).re
      have hr0_eq : dG.dPoly 0 0 0 = (r0 : ℂ) :=
        Complex.ext rfl ((isHermitian_one_by_one_iff _).mp (hdGHerm.1 0))
      have hr1_eq : dG.dPoly 1 0 0 = (r1 : ℂ) :=
        Complex.ext rfl ((isHermitian_one_by_one_iff _).mp (hdGHerm.1 1))
      have hr2_eq : dG.dPoly 2 0 0 = (r2 : ℂ) :=
        Complex.ext rfl ((isHermitian_one_by_one_iff _).mp (hdGHerm.1 2))
      have hr3_eq : dG.dRat 0 0 0 = (r3 : ℂ) :=
        Complex.ext rfl ((isHermitian_one_by_one_iff _).mp (hdGHerm.2 0))
      have hr0_abs : |r0| ≤ 1 := by
        have h := abs_entry_le_l2OpNorm (dG.dPoly 0) 0 0
        rw [hr0_eq, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans (hdGball.1 0)
      have hr1_abs : |r1| ≤ 1 := by
        have h := abs_entry_le_l2OpNorm (dG.dPoly 1) 0 0
        rw [hr1_eq, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans (hdGball.1 1)
      have hr2_abs : |r2| ≤ 1 := by
        have h := abs_entry_le_l2OpNorm (dG.dPoly 2) 0 0
        rw [hr2_eq, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans (hdGball.1 2)
      have hr3_abs : |r3| ≤ 1 := by
        have h := abs_entry_le_l2OpNorm (dG.dRat 0) 0 0
        rw [hr3_eq, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans (hdGball.2 0)
      have heval_entry : ⟪y, (dG.evalAt hermCounterexG lam).toEuclideanLin x⟫_ℂ =
          ((r0 : ℂ) + (r1 : ℂ) * cubeRootOmega + (r2 : ℂ) * cubeRootOmega ^ 2) +
            (1 / 3 : ℂ) * (r3 : ℂ) := by
        dsimp only [x, y]
        rw [inner_toEuclideanLin_basisVec]
        simp only [lam, PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
          Fin.sum_univ_three, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hermCounterexG_weight_omega,
          hr0_eq, hr1_eq, hr2_eq, hr3_eq]
        ring
      have hpoly_norm :
          ‖(r0 : ℂ) + (r1 : ℂ) * cubeRootOmega + (r2 : ℂ) * cubeRootOmega ^ 2‖ ≤ 2 := by
        have hnsq : ‖(r0 : ℂ) + (r1 : ℂ) * cubeRootOmega + (r2 : ℂ) * cubeRootOmega ^ 2‖ ^ 2 =
            (1 / 2 : ℝ) * ((r0 - r1) ^ 2 + (r1 - r2) ^ 2 + (r2 - r0) ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [cubeRootOmega, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
          ring_nf
          rw [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
          have h4 : Real.sqrt 3 ^ 4 = 9 := by
            calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
              _ = 9 := by rw [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num
          rw [h4]
          ring
        have hb0 := abs_le.mp hr0_abs
        have hb1 := abs_le.mp hr1_abs
        have hb2 := abs_le.mp hr2_abs
        have hdiff_le : (r0 - r1) ^ 2 + (r1 - r2) ^ 2 + (r2 - r0) ^ 2 ≤ 8 := by
          rcases le_total r0 r1 with h01 | h10 <;>
            rcases le_total r1 r2 with h12 | h21 <;>
            rcases le_total r0 r2 with h02 | h20 <;>
            nlinarith
        nlinarith [norm_nonneg
          ((r0 : ℂ) + (r1 : ℂ) * cubeRootOmega + (r2 : ℂ) * cubeRootOmega ^ 2)]
      rw [heval_entry]
      calc ‖((r0 : ℂ) + (r1 : ℂ) * cubeRootOmega + (r2 : ℂ) * cubeRootOmega ^ 2) +
              (1 / 3 : ℂ) * (r3 : ℂ)‖
          ≤ ‖(r0 : ℂ) + (r1 : ℂ) * cubeRootOmega + (r2 : ℂ) * cubeRootOmega ^ 2‖ +
              ‖(1 / 3 : ℂ) * (r3 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 + (1 / 3 : ℝ) * |r3| := by
              rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs]
              linarith
        _ ≤ 7 / 3 := by linarith
    rw [hunstr]
    have h1 : sSup {r : ℝ | ∃ dG ∈ hermSet 2 1 1, dG.InUnitBall ∧
        r = ‖⟪y, (dG.evalAt hermCounterexG lam).toEuclideanLin x⟫_ℂ‖} /
        ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ ≤
        (7 / 3 : ℝ) / ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
      div_le_div_of_nonneg_right hsup_le hdenom.le
    have h2 : (7 / 3 : ℝ) < (1 / Real.sqrt 2) * (10 / 3 : ℝ) := by
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hsq2]
      have hsq_lt : ((7 / 3 : ℝ) * Real.sqrt 2) ^ 2 < (10 / 3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    calc sSup {r : ℝ | ∃ dG ∈ hermSet 2 1 1, dG.InUnitBall ∧
            r = ‖⟪y, (dG.evalAt hermCounterexG lam).toEuclideanLin x⟫_ℂ‖} /
            ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖
        ≤ (7 / 3 : ℝ) / ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ := h1
      _ < ((1 / Real.sqrt 2) * (10 / 3 : ℝ)) /
            ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
          div_lt_div_of_pos_right h2 hdenom
      _ = (1 / Real.sqrt 2) * ((10 / 3 : ℝ) /
            ‖⟪y, (hermCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖) := by ring

end CounterexampleTheorem35

/-! ### 2. Counterexample to Corollary 3.7 at $\lambda = 0$ -/

section CounterexampleCorollary37

/-- $1 \times 1$ skew-Hermitian RMF $G(z) = \left[-i + iz + \frac{i}{z^2 + 1}\right]$
disproving the $\lambda = 0$ condition $w_j(0) \in i\mathbb{R}$ in Corollary 3.7. -/
noncomputable def shermZeroCounterexG : RationalMatrixFunction 1 1 1 where
  polyCoeff k := match k.1 with
    | 0 => !![(-Complex.I)]
    | _ => !![Complex.I]
  ratCoeff _ := !![Complex.I]
  numPoly _ := Polynomial.C 1
  denPoly _ := Polynomial.X ^ 2 + Polynomial.C 1
  denPoly_ne_zero _ := by
    intro h
    have hev := congrArg (Polynomial.eval 0) h
    simp at hev

private theorem shermZeroCounterexG_isSkewHermitian :
    shermZeroCounterexG.IsSkewHermitianRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ ⟨fun z ↦ ?_, ?_⟩⟩
  · fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [shermZeroCounterexG]
  · rw [RationalMatrixFunction.weight_def, RationalMatrixFunction.weight_def]
    simp [shermZeroCounterexG]
  · ext r c; fin_cases r; fin_cases c
    simp [shermZeroCounterexG]

private theorem shermZeroCounterexG_not_isPole_zero :
    ¬ shermZeroCounterexG.IsPole 0 := by
  rintro ⟨j, hj⟩
  fin_cases j
  simp [shermZeroCounterexG] at hj

private theorem shermZeroCounterexG_eval_zero :
    shermZeroCounterexG.eval 0 = 0 := by
  ext r c; fin_cases r; fin_cases c
  simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def,
    RationalMatrixFunction.weight_def, Fin.sum_univ_two, shermZeroCounterexG]

private theorem shermZeroCounterexG_satisfiesAssumption :
    shermZeroCounterexG.SatisfiesAssumption 0 := by
  refine ⟨⟨⟨1, ?_, ?_⟩, shermZeroCounterexG_not_isPole_zero, ?_⟩, fun j ↦ ?_,
    shermZeroCounterexG_not_isPole_zero⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    simp [shermZeroCounterexG] at hj
  · have hev1 : shermZeroCounterexG.eval 1 = !![(1 / 2 : ℂ) * Complex.I] := by
      ext r c; fin_cases r; fin_cases c
      simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def,
        RationalMatrixFunction.weight_def, Fin.sum_univ_two, shermZeroCounterexG]
      ring
    rw [hev1, Matrix.det_fin_one]
    simp [Complex.I_ne_zero]
  · have hdet_eq : (fun z ↦ (shermZeroCounterexG.eval z).det) =
        fun z ↦ shermZeroCounterexG.eval z 0 0 := by
      ext z; exact Matrix.det_fin_one _
    rw [hdet_eq]
    have hana : AnalyticAt ℂ (fun z ↦ shermZeroCounterexG.eval z 0 0) 0 :=
      analyticAt_eval_entry shermZeroCounterexG shermZeroCounterexG_not_isPole_zero 0 0
    have hf0 : shermZeroCounterexG.eval 0 0 0 = 0 :=
      congrFun (congrFun shermZeroCounterexG_eval_zero 0) 0
    have hd_val : deriv (fun z ↦ shermZeroCounterexG.eval z 0 0) 0 = Complex.I := by
      rw [(shermZeroCounterexG.hasDerivAt_eval_apply shermZeroCounterexG_not_isPole_zero 0 0).deriv]
      simp [RationalMatrixFunction.derivEval_def, RationalMatrixFunction.weightDeriv_def,
        shermZeroCounterexG]
    exact analyticOrderAt_eq_one_of_deriv_ne_zero' hana hf0 (hd_val ▸ Complex.I_ne_zero)
  · fin_cases j
    simp [RationalMatrixFunction.weight_def, shermZeroCounterexG]

/-- **Disproof of Corollary 3.7 at $\lambda = 0$**: `shermZeroCounterexG` is skew-Hermitian with
$x^* y = 1 \neq 0$ and $w_1(0) = 1 \notin i\mathbb{R}$, yet
$\kappa^{\mathrm{SHerm}}(0, G) = \kappa(0, G)$. -/
theorem counterexample_corollary37_sherm_zero :
    let x := basisVec 1 0
    let y := basisVec 1 0
    shermZeroCounterexG.IsSkewHermitianRMF ∧
    shermZeroCounterexG.SatisfiesAssumption 0 ∧
    shermZeroCounterexG.IsEigenTriplet 0 x y ∧
    ⟪x, y⟫_ℂ ≠ 0 ∧
    (shermZeroCounterexG.weight 0 0).re ≠ 0 ∧
    scond (shermSet 1 1 1) shermZeroCounterexG 0 x y = ucond shermZeroCounterexG 0 x y := by
  intro x y
  have htrip : shermZeroCounterexG.IsEigenTriplet 0 x y := by
    refine ⟨shermZeroCounterexG_not_isPole_zero, norm_basisVec 1 0, norm_basisVec 1 0, ?_, ?_⟩
    · simp [shermZeroCounterexG_eval_zero]
    · simp [shermZeroCounterexG_eval_zero]
  refine ⟨shermZeroCounterexG_isSkewHermitian, shermZeroCounterexG_satisfiesAssumption,
    htrip, ?_, ?_, ?_⟩
  · dsimp only [x, y]
    simp [basisVec]
  · simp [RationalMatrixFunction.weight_def, shermZeroCounterexG]
  · rw [scond_sherm_zero_eq_ucond_iff shermZeroCounterexG
      shermZeroCounterexG_satisfiesAssumption htrip]
    right
    intro j
    fin_cases j
    simp [RationalMatrixFunction.weight_def, shermZeroCounterexG]

/-- $1 \times 1$ skew-Hermitian matrix pencil $G(z) = [i + iz]$ disproving the
$\lambda \in i\mathbb{R}$ criterion for $\lambda \neq 0$ in Corollary 3.7
(`RitPS25.tex:731-735`). -/
noncomputable def shermNonzeroCounterexG : RationalMatrixFunction 1 0 1 where
  polyCoeff _ := !![Complex.I]
  ratCoeff := Fin.elim0
  numPoly := Fin.elim0
  denPoly := Fin.elim0
  denPoly_ne_zero j := Fin.elim0 j

private theorem shermNonzeroCounterexG_isSkewHermitian :
    shermNonzeroCounterexG.IsSkewHermitianRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ Fin.elim0 j⟩
  ext r c; fin_cases r; fin_cases c
  simp [shermNonzeroCounterexG]

private theorem shermNonzeroCounterexG_eval_negOne :
    shermNonzeroCounterexG.eval (-1) = 0 := by
  ext r c; fin_cases r; fin_cases c
  simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
    shermNonzeroCounterexG]

private theorem shermNonzeroCounterexG_satisfiesAssumption :
    shermNonzeroCounterexG.SatisfiesAssumption (-1) := by
  have hnotpole : ∀ z : ℂ, ¬ shermNonzeroCounterexG.IsPole z := fun _ ⟨j, _⟩ ↦ Fin.elim0 j
  refine ⟨⟨⟨0, hnotpole 0, ?_⟩, hnotpole _, ?_⟩, fun j ↦ Fin.elim0 j, hnotpole _⟩
  · have hev0 : shermNonzeroCounterexG.eval 0 = !![Complex.I] := by
      ext r c; fin_cases r; fin_cases c
      simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
        shermNonzeroCounterexG]
    rw [hev0, Matrix.det_fin_one]
    simp [Complex.I_ne_zero]
  · have hdet_eq : (fun z ↦ (shermNonzeroCounterexG.eval z).det) =
        fun z : ℂ ↦ Complex.I * (1 + z) := by
      ext z
      have hevz : shermNonzeroCounterexG.eval z = !![Complex.I + Complex.I * z] := by
        ext r c; fin_cases r; fin_cases c
        simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
          shermNonzeroCounterexG]
        ring
      rw [hevz, Matrix.det_fin_one]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      ring
    rw [hdet_eq]
    have hana : AnalyticAt ℂ (fun z : ℂ ↦ Complex.I * (1 + z)) (-1) := by
      have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.I * (1 + z)) Set.univ := fun z _ ↦
        ((differentiableAt_id.const_add 1).const_mul Complex.I).differentiableWithinAt
      exact hdiff.analyticAt (isOpen_univ.mem_nhds trivial)
    have hd_val : HasDerivAt (fun z : ℂ ↦ Complex.I * (1 + z)) Complex.I (-1) := by
      convert ((hasDerivAt_id (-1 : ℂ)).const_add 1).const_mul Complex.I using 1
      · ext z; simp
      · ring
    have hderiv_ne : deriv (fun z ↦ Complex.I * (1 + z)) (-1) ≠ 0 := by
      rw [hd_val.deriv]
      exact Complex.I_ne_zero
    exact analyticOrderAt_eq_one_of_deriv_ne_zero' hana (by simp) hderiv_ne

/-- **Disproof of Corollary 3.7 at $\lambda \neq 0$**: `shermNonzeroCounterexG` is skew-Hermitian
with simple eigenvalue $\lambda = -1 \in \mathbb{R} \setminus i\mathbb{R}$ and $x^* y = 1 \neq 0$,
yet $\kappa^{\mathrm{SHerm}}(-1, G) = \kappa(-1, G)$. -/
theorem counterexample_corollary37_sherm_nonzero :
    let lam : ℂ := -1
    let x := basisVec 1 0
    let y := basisVec 1 0
    shermNonzeroCounterexG.IsSkewHermitianRMF ∧
    lam ≠ 0 ∧
    shermNonzeroCounterexG.SatisfiesAssumption lam ∧
    shermNonzeroCounterexG.IsEigenTriplet lam x y ∧
    ⟪x, y⟫_ℂ ≠ 0 ∧
    lam.re ≠ 0 ∧
    scond (shermSet 1 0 1) shermNonzeroCounterexG lam x y =
      ucond shermNonzeroCounterexG lam x y := by
  intro lam x y
  have htrip : shermNonzeroCounterexG.IsEigenTriplet lam x y := by
    refine ⟨fun ⟨j, _⟩ ↦ Fin.elim0 j, norm_basisVec 1 0, norm_basisVec 1 0, ?_, ?_⟩
    · simp [lam, shermNonzeroCounterexG_eval_negOne]
    · simp [lam, shermNonzeroCounterexG_eval_negOne]
  refine ⟨shermNonzeroCounterexG_isSkewHermitian, by simp [lam],
    shermNonzeroCounterexG_satisfiesAssumption, htrip, ?_, ?_, ?_⟩
  · dsimp only [x, y]
    simp [basisVec]
  · simp [lam]
  · rw [scond_sherm_eq_ucond_iff shermNonzeroCounterexG shermNonzeroCounterexG_isSkewHermitian
      le_rfl (by simp) shermNonzeroCounterexG_satisfiesAssumption htrip]
    right
    simp

end CounterexampleCorollary37

/-! ### 3. Counterexample to Theorem 3.9 at $\lambda = 0$ -/

section CounterexampleTheorem39

/-- $3 \times 3$ $T$-odd matrix polynomial $G(z) = \begin{bmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\
0 & 0 & z \end{bmatrix}$ disproving the $X_e = \emptyset$ disjunct at $\lambda = 0$ in
Theorem 3.9. -/
noncomputable def tOddZeroCounterexG : RationalMatrixFunction 1 0 3 where
  polyCoeff k := match k.1 with
    | 0 => !![0, 1, 0; -1, 0, 0; 0, 0, 0]
    | _ => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  ratCoeff := Fin.elim0
  numPoly := Fin.elim0
  denPoly := Fin.elim0
  denPoly_ne_zero j := Fin.elim0 j

private theorem tOddZeroCounterexG_isTOdd : tOddZeroCounterexG.IsTOddRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ Fin.elim0 j⟩
  fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [tOddZeroCounterexG]

private theorem tOddZeroCounterexG_eval_zero :
    tOddZeroCounterexG.eval 0 = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
      tOddZeroCounterexG]

private theorem tOddZeroCounterexG_satisfiesAssumption :
    tOddZeroCounterexG.SatisfiesAssumption 0 := by
  have hnotpole : ∀ z : ℂ, ¬ tOddZeroCounterexG.IsPole z := by
    rintro z ⟨j, _⟩; exact Fin.elim0 j
  refine ⟨⟨⟨1, hnotpole 1, ?_⟩, hnotpole 0, ?_⟩, fun j ↦ Fin.elim0 j, hnotpole 0⟩
  · have hev1 : tOddZeroCounterexG.eval 1 = !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
          tOddZeroCounterexG]
    rw [hev1, Matrix.det_fin_three]
    norm_num
  · have hdet_eq : (fun z ↦ (tOddZeroCounterexG.eval z).det) = fun z : ℂ ↦ z := by
      ext z
      have hevz : tOddZeroCounterexG.eval z = !![0, 1, 0; -1, 0, 0; 0, 0, z] := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
            tOddZeroCounterexG]
      rw [hevz, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply]
      ring
    rw [hdet_eq]
    exact analyticOrderAt_eq_one_of_deriv_ne_zero' analyticAt_id rfl (by simp)

/-- **Disproof of Theorem 3.9 at $\lambda = 0$**: `tOddZeroCounterexG` is $T$-odd with
$X_e = \emptyset$ and $x^T y = 1 \neq 0$ at $\lambda = 0$, yet
$\kappa^{\mathrm{odd}_T}(0, G) = 0 \neq \kappa(0, G)$. -/
theorem counterexample_theorem39_tOdd_zero :
    let x := basisVec 3 2
    let y := basisVec 3 2
    tOddZeroCounterexG.IsTOddRMF ∧
    tOddZeroCounterexG.SatisfiesAssumption 0 ∧
    tOddZeroCounterexG.IsEigenTriplet 0 x y ∧
    ⟪conjVec x, y⟫_ℂ ≠ 0 ∧
    scond (tOddSet 1 0 3 Fin.elim0) tOddZeroCounterexG 0 x y ≠
      ucond tOddZeroCounterexG 0 x y := by
  intro x y
  have htrip : tOddZeroCounterexG.IsEigenTriplet 0 x y := by
    refine ⟨by rintro ⟨j, _⟩; exact Fin.elim0 j, norm_basisVec 3 2, norm_basisVec 3 2, ?_, ?_⟩
    · dsimp only [x]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [basisVec, tOddZeroCounterexG_eval_zero, Matrix.toLpLin_apply]
    · dsimp only [y]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [basisVec, tOddZeroCounterexG_eval_zero, Matrix.toLpLin_apply]
  refine ⟨tOddZeroCounterexG_isTOdd, tOddZeroCounterexG_satisfiesAssumption, htrip, ?_, ?_⟩
  · dsimp only [x, y]
    simp [basisVec, inner_conjVec_left, dotProduct]
  · rw [ne_eq, scond_tOdd_eq_ucond_iff tOddZeroCounterexG Fin.elim0
      tOddZeroCounterexG_satisfiesAssumption htrip]
    dsimp only [x, y]
    simp [basisVec, inner_conjVec_left, dotProduct]

end CounterexampleTheorem39

/-! ### 4. Counterexamples to Theorems 3.10 & 3.11 (Eqs. `(3.28)` & `(3.35)`) -/

section CounterexamplesPalindromic

/-- $2 \times 2$ $*$-palindromic matrix polynomial
$G(z) = \begin{bmatrix} 0 & 1 + 2iz \\ -2i + z & 0 \end{bmatrix}$ disproving the
$\frac{1}{\sqrt{2}}$ lower bound in Theorem 3.11 (Eq. `(3.35)`). -/
noncomputable def starPalCounterexG : RationalMatrixFunction 1 0 2 where
  polyCoeff k := match k.1 with
    | 0 => !![0, 1; -2 * Complex.I, 0]
    | _ => !![0, 2 * Complex.I; 1, 0]
  ratCoeff := Fin.elim0
  numPoly := Fin.elim0
  denPoly := Fin.elim0
  denPoly_ne_zero j := Fin.elim0 j

private theorem starPalCounterexG_isStarPal : starPalCounterexG.IsStarPalindromicRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ Fin.elim0 j⟩
  fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [starPalCounterexG]

private theorem starPalCounterexG_eval_twoI :
    starPalCounterexG.eval (2 * Complex.I) = !![0, -3; 0, 0] := by
  ext r c; fin_cases r <;> fin_cases c
  · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
      starPalCounterexG]
  · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
      Fin.sum_univ_two, starPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply,
      add_zero]
    calc 1 * 1 + 2 * Complex.I * (2 * Complex.I)
        = 1 + 4 * (Complex.I * Complex.I) := by ring
      _ = -3 := by rw [Complex.I_mul_I]; ring
  · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
      Fin.sum_univ_two, starPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply,
      add_zero]
    ring
  · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
      starPalCounterexG]

private theorem starPalCounterexG_satisfiesAssumption :
    starPalCounterexG.SatisfiesAssumption (2 * Complex.I) := by
  have hnotpole : ∀ z : ℂ, ¬ starPalCounterexG.IsPole z := by
    rintro z ⟨j, _⟩; exact Fin.elim0 j
  refine ⟨⟨⟨0, hnotpole 0, ?_⟩, hnotpole _, ?_⟩, fun j ↦ Fin.elim0 j, hnotpole _⟩
  · have hev0 : starPalCounterexG.eval 0 = !![0, 1; -2 * Complex.I, 0] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
          starPalCounterexG]
    rw [hev0, Matrix.det_fin_two]
    simp [Complex.I_ne_zero]
  · have hdet_eq : (fun z ↦ (starPalCounterexG.eval z).det) =
        fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z - 2 * Complex.I) := by
      ext z
      have hevz : starPalCounterexG.eval z =
          !![0, 1 + 2 * Complex.I * z; -2 * Complex.I + z, 0] := by
        ext r c; fin_cases r <;> fin_cases c
        · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
            starPalCounterexG]
        · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
            Fin.sum_univ_two, starPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty,
            Matrix.zero_apply, add_zero]
          ring
        · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
            Fin.sum_univ_two, starPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty,
            Matrix.zero_apply, add_zero]
          ring
        · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
            starPalCounterexG]
      rw [hevz, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hdet_eq]
    have hana : AnalyticAt ℂ (fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z - 2 * Complex.I))
        (2 * Complex.I) := by
      have hdiff : DifferentiableOn ℂ
          (fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z - 2 * Complex.I)) Set.univ := fun z _ ↦
        ((((differentiableAt_id.const_mul (2 * Complex.I)).const_add 1).neg).mul
          (differentiableAt_id.sub_const (2 * Complex.I))).differentiableWithinAt
      exact hdiff.analyticAt (isOpen_univ.mem_nhds trivial)
    have hd_val : HasDerivAt (fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z - 2 * Complex.I))
        3 (2 * Complex.I) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -(1 + 2 * Complex.I * z)) (-(2 * Complex.I))
          (2 * Complex.I) := by
        convert (((hasDerivAt_id (2 * Complex.I)).const_mul (2 * Complex.I)).const_add 1).neg
          using 1
        · ext z; simp
        · ring
      have h2 : HasDerivAt (fun z : ℂ ↦ z - 2 * Complex.I) 1 (2 * Complex.I) :=
        (hasDerivAt_id (2 * Complex.I)).sub_const (2 * Complex.I)
      convert HasDerivAt.mul h1 h2 using 1
      symm
      calc -(2 * Complex.I) * (2 * Complex.I - 2 * Complex.I) +
            -(1 + 2 * Complex.I * (2 * Complex.I)) * 1
          = -(1 + 4 * (Complex.I * Complex.I)) := by ring
        _ = 3 := by rw [Complex.I_mul_I]; ring
    exact analyticOrderAt_eq_one_of_deriv_ne_zero' hana (by simp) (hd_val.deriv ▸ by norm_num)

/-- **Disproof of Theorem 3.11 (Eq. `(3.35)`)**: For `starPalCounterexG` at
$\lambda = 2i$, $\kappa^{\mathrm{pal}_*}(2i, G) \le 3 < \sqrt{10} =
\frac{1}{\sqrt{2}} \frac{B_2(2i)}{|y^* G'(2i) x|}$. -/
theorem counterexample_theorem311_starPal_lower :
    let lam := 2 * Complex.I
    let x := basisVec 2 0
    let y := basisVec 2 1
    starPalCounterexG.IsStarPalindromicRMF ∧
    starPalCounterexG.SatisfiesAssumption lam ∧
    starPalCounterexG.IsEigenTriplet lam x y ∧
    scond (starPalSet 1 0 2) starPalCounterexG lam x y <
      (1 / Real.sqrt 2) *
        (palB2 1 0 starPalCounterexG lam /
          ‖⟪y, (starPalCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖) := by
  intro lam x y
  have htrip : starPalCounterexG.IsEigenTriplet lam x y := by
    refine ⟨by rintro ⟨j, _⟩; exact Fin.elim0 j, norm_basisVec 2 0, norm_basisVec 2 1, ?_, ?_⟩
    · dsimp only [x]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [lam, basisVec, starPalCounterexG_eval_twoI, Matrix.toLpLin_apply]
    · dsimp only [y]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [lam, basisVec, starPalCounterexG_eval_twoI, Matrix.toLpLin_apply]
  refine ⟨starPalCounterexG_isStarPal, starPalCounterexG_satisfiesAssumption, htrip, ?_⟩
  have hdenom_eq : ‖⟪y, (starPalCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ = 1 := by
    dsimp only [x, y]
    rw [inner_toEuclideanLin_basisVec]
    simp [lam, RationalMatrixFunction.derivEval_def, starPalCounterexG]
  have hB2_eq : palB2 1 0 starPalCounterexG lam = 2 * Real.sqrt 5 := by
    rw [palB2_def, Fin.sum_univ_two]
    simp only [lam, Fin.val_zero, Fin.val_one, Fin.val_rev, pow_zero, pow_one,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.add_sub_cancel, Nat.sub_self]
    have hn1 : ‖(1 : ℂ) + 2 * Complex.I‖ = Real.sqrt 5 := by
      have hsq : ‖(1 : ℂ) + 2 * Complex.I‖ ^ 2 = 5 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
        (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
    have hn2 : ‖(1 : ℂ) - 2 * Complex.I‖ = Real.sqrt 5 := by
      have hsq : ‖(1 : ℂ) - 2 * Complex.I‖ ^ 2 = 5 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
        (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
    have hn3 : ‖2 * Complex.I + (1 : ℂ)‖ = Real.sqrt 5 := by rw [add_comm]; exact hn1
    have hn4 : ‖2 * Complex.I - (1 : ℂ)‖ = Real.sqrt 5 := by rw [← norm_neg, neg_sub]; exact hn2
    rw [hn1, hn2, hn3, hn4]
    ring
  have hscond_le : scond (starPalSet 1 0 2) starPalCounterexG lam x y ≤ 3 := by
    rw [scond_eq_scondVar starPalSet_isRealSubspace.toIsRealCone starPalCounterexG
      starPalCounterexG_satisfiesAssumption.1 htrip, scondVar_def, hdenom_eq, div_one]
    refine csSup_le ⟨0, 0, starPalSet_isRealSubspace.zero_mem, PerturbationTuple.zero_inUnitBall,
      by simp [PerturbationTuple.evalAt_zero]⟩ ?_
    rintro r ⟨dG, hdGPal, hdGball, rfl⟩
    have hA1 : dG.dPoly 1 = (dG.dPoly 0)ᴴ :=
      (congrArg dG.dPoly (by decide : (1 : Fin 2) = Fin.rev 0)).trans (hdGPal.1 0).symm
    have heval_entry : ⟪y, (dG.evalAt starPalCounterexG lam).toEuclideanLin x⟫_ℂ =
        dG.dPoly 0 1 0 + 2 * Complex.I * star (dG.dPoly 0 0 1) := by
      dsimp only [x, y]
      rw [inner_toEuclideanLin_basisVec]
      simp [lam, PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Fin.sum_univ_two, hA1]
    rw [heval_entry]
    calc ‖dG.dPoly 0 1 0 + 2 * Complex.I * star (dG.dPoly 0 0 1)‖
        ≤ ‖dG.dPoly 0 1 0‖ + ‖2 * Complex.I * star (dG.dPoly 0 0 1)‖ := norm_add_le _ _
      _ ≤ 1 + 2 * 1 := by
          have hb10 := (abs_entry_le_l2OpNorm (dG.dPoly 0) 1 0).trans (hdGball.1 0)
          have hb01 := (abs_entry_le_l2OpNorm (dG.dPoly 0) 0 1).trans (hdGball.1 0)
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_star]
          linarith
      _ = 3 := by norm_num
  rw [hdenom_eq, hB2_eq, div_one]
  have h3_lt : (3 : ℝ) < (1 / Real.sqrt 2) * (2 * Real.sqrt 5) := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hsq2]
    have hsq_lt : (3 * Real.sqrt 2) ^ 2 < (2 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- $2 \times 2$ $T$-palindromic matrix polynomial
$G(z) = \begin{bmatrix} 0 & 1 + 2iz \\ 2i + z & 0 \end{bmatrix}$ disproving the
$\frac{1}{\sqrt{2}}$ lower bound in Theorem 3.10 (Eq. `(3.28)`). -/
noncomputable def tPalCounterexG : RationalMatrixFunction 1 0 2 where
  polyCoeff k := match k.1 with
    | 0 => !![0, 1; 2 * Complex.I, 0]
    | _ => !![0, 2 * Complex.I; 1, 0]
  ratCoeff := Fin.elim0
  numPoly := Fin.elim0
  denPoly := Fin.elim0
  denPoly_ne_zero j := Fin.elim0 j

private theorem tPalCounterexG_isTPal : tPalCounterexG.IsTPalindromicRMF := by
  refine ⟨fun k ↦ ?_, fun j ↦ Fin.elim0 j⟩
  fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [tPalCounterexG]

private theorem tPalCounterexG_eval_negTwoI :
    tPalCounterexG.eval (-2 * Complex.I) = !![0, 5; 0, 0] := by
  ext r c; fin_cases r <;> fin_cases c
  · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
      tPalCounterexG]
  · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
      Fin.sum_univ_two, tPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply,
      add_zero]
    calc 1 * 1 + (-2 * Complex.I) * (2 * Complex.I)
        = 1 - 4 * (Complex.I * Complex.I) := by ring
      _ = 5 := by rw [Complex.I_mul_I]; ring
  · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
      Fin.sum_univ_two, tPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply,
      add_zero]
    ring
  · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
      tPalCounterexG]

private theorem tPalCounterexG_satisfiesAssumption :
    tPalCounterexG.SatisfiesAssumption (-2 * Complex.I) := by
  have hnotpole : ∀ z : ℂ, ¬ tPalCounterexG.IsPole z := by
    rintro z ⟨j, _⟩; exact Fin.elim0 j
  refine ⟨⟨⟨0, hnotpole 0, ?_⟩, hnotpole _, ?_⟩, fun j ↦ Fin.elim0 j, hnotpole _⟩
  · have hev0 : tPalCounterexG.eval 0 = !![0, 1; 2 * Complex.I, 0] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
          tPalCounterexG]
    rw [hev0, Matrix.det_fin_two]
    simp [Complex.I_ne_zero]
  · have hdet_eq : (fun z ↦ (tPalCounterexG.eval z).det) =
        fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z + 2 * Complex.I) := by
      ext z
      have hevz : tPalCounterexG.eval z = !![0, 1 + 2 * Complex.I * z; 2 * Complex.I + z, 0] := by
        ext r c; fin_cases r <;> fin_cases c
        · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
            tPalCounterexG]
        · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
            Fin.sum_univ_two, tPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty,
            Matrix.zero_apply, add_zero]
          ring
        · simp only [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Nat.reduceAdd,
            Fin.sum_univ_two, tPalCounterexG, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.univ_eq_empty, Finset.sum_empty,
            Matrix.zero_apply, add_zero]
          ring
        · simp [RationalMatrixFunction.eval_def, MatrixPolynomial.eval_def, Fin.sum_univ_two,
            tPalCounterexG]
      rw [hevz, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hdet_eq]
    have hana : AnalyticAt ℂ (fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z + 2 * Complex.I))
        (-2 * Complex.I) := by
      have hdiff : DifferentiableOn ℂ
          (fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z + 2 * Complex.I)) Set.univ := fun z _ ↦
        ((((differentiableAt_id.const_mul (2 * Complex.I)).const_add 1).neg).mul
          (differentiableAt_id.add_const (2 * Complex.I))).differentiableWithinAt
      exact hdiff.analyticAt (isOpen_univ.mem_nhds trivial)
    have hd_val : HasDerivAt (fun z : ℂ ↦ -(1 + 2 * Complex.I * z) * (z + 2 * Complex.I))
        (-5) (-2 * Complex.I) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -(1 + 2 * Complex.I * z)) (-(2 * Complex.I))
          (-2 * Complex.I) := by
        convert (((hasDerivAt_id (-2 * Complex.I)).const_mul (2 * Complex.I)).const_add 1).neg
          using 1
        · ext z; simp
        · ring
      have h2 : HasDerivAt (fun z : ℂ ↦ z + 2 * Complex.I) 1 (-2 * Complex.I) :=
        (hasDerivAt_id (-2 * Complex.I)).add_const (2 * Complex.I)
      convert HasDerivAt.mul h1 h2 using 1
      symm
      calc -(2 * Complex.I) * (-2 * Complex.I + 2 * Complex.I) +
            -(1 + 2 * Complex.I * (-2 * Complex.I)) * 1
          = -(1 - 4 * (Complex.I * Complex.I)) := by ring
        _ = -5 := by rw [Complex.I_mul_I]; ring
    exact analyticOrderAt_eq_one_of_deriv_ne_zero' hana (by simp) (hd_val.deriv ▸ by norm_num)

/-- **Disproof of Theorem 3.10 (Eq. `(3.28)`)**: For `tPalCounterexG` at
$\lambda = -2i$, $\kappa^{\mathrm{pal}_T}(-2i, G) \le 3 < \sqrt{10} =
\frac{1}{\sqrt{2}} \frac{B_1(-2i)}{|y^* G'(-2i) x|}$. -/
theorem counterexample_theorem310_tPal_lower :
    let lam := -2 * Complex.I
    let x := basisVec 2 0
    let y := basisVec 2 1
    let c := Real.sqrt (1 - ‖⟪conjVec x, y⟫_ℂ‖ ^ 2)
    tPalCounterexG.IsTPalindromicRMF ∧
    tPalCounterexG.SatisfiesAssumption lam ∧
    tPalCounterexG.IsEigenTriplet lam x y ∧
    scond (tPalSet 1 0 2) tPalCounterexG lam x y <
      (1 / Real.sqrt 2) *
        (palB1 1 0 tPalCounterexG lam c /
          ‖⟪y, (tPalCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖) := by
  intro lam x y c
  have htrip : tPalCounterexG.IsEigenTriplet lam x y := by
    refine ⟨by rintro ⟨j, _⟩; exact Fin.elim0 j, norm_basisVec 2 0, norm_basisVec 2 1, ?_, ?_⟩
    · dsimp only [x]
      have hev : tPalCounterexG.eval lam = !![0, 5; 0, 0] := tPalCounterexG_eval_negTwoI
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [basisVec, hev, Matrix.toLpLin_apply]
    · dsimp only [y]
      have hev : tPalCounterexG.eval lam = !![0, 5; 0, 0] := tPalCounterexG_eval_negTwoI
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [basisVec, hev, Matrix.toLpLin_apply]
  refine ⟨tPalCounterexG_isTPal, tPalCounterexG_satisfiesAssumption, htrip, ?_⟩
  have hc_eq : c = 1 := by
    dsimp only [c, x, y]
    simp [basisVec, inner_conjVec_left, dotProduct]
  have hdenom_eq : ‖⟪y, (tPalCounterexG.derivEval lam).toEuclideanLin x⟫_ℂ‖ = 1 := by
    dsimp only [x, y]
    rw [inner_toEuclideanLin_basisVec]
    simp [lam, RationalMatrixFunction.derivEval_def, tPalCounterexG]
  have hB1_eq : palB1 1 0 tPalCounterexG lam c = 2 * Real.sqrt 5 := by
    rw [palB1_def, hc_eq, Fin.sum_univ_two]
    simp only [lam, Fin.val_zero, Fin.val_one, Fin.val_rev, pow_zero, pow_one, one_mul,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.add_sub_cancel, Nat.sub_self]
    have hn1 : ‖(1 : ℂ) + -2 * Complex.I‖ = Real.sqrt 5 := by
      have hsq : ‖(1 : ℂ) + -2 * Complex.I‖ ^ 2 = 5 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
        (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
    have hn2 : ‖(1 : ℂ) - -2 * Complex.I‖ = Real.sqrt 5 := by
      have hsq : ‖(1 : ℂ) - -2 * Complex.I‖ ^ 2 = 5 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 5)).mp
        (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
    have hn3 : ‖-2 * Complex.I + (1 : ℂ)‖ = Real.sqrt 5 := by rw [add_comm]; exact hn1
    have hn4 : ‖-2 * Complex.I - (1 : ℂ)‖ = Real.sqrt 5 := by rw [← norm_neg, neg_sub]; exact hn2
    rw [hn1, hn2, hn3, hn4]
    ring
  have hscond_le : scond (tPalSet 1 0 2) tPalCounterexG lam x y ≤ 3 := by
    rw [scond_eq_scondVar tPalSet_isRealSubspace.toIsRealCone tPalCounterexG
      tPalCounterexG_satisfiesAssumption.1 htrip, scondVar_def, hdenom_eq, div_one]
    refine csSup_le ⟨0, 0, tPalSet_isRealSubspace.zero_mem, PerturbationTuple.zero_inUnitBall,
      by simp [PerturbationTuple.evalAt_zero]⟩ ?_
    rintro r ⟨dG, hdGPal, hdGball, rfl⟩
    have hA1 : dG.dPoly 1 = (dG.dPoly 0)ᵀ :=
      (congrArg dG.dPoly (by decide : (1 : Fin 2) = Fin.rev 0)).trans (hdGPal.1 0).symm
    have heval_entry : ⟪y, (dG.evalAt tPalCounterexG lam).toEuclideanLin x⟫_ℂ =
        dG.dPoly 0 1 0 + (-2 * Complex.I) * dG.dPoly 0 0 1 := by
      dsimp only [x, y]
      rw [inner_toEuclideanLin_basisVec]
      simp [lam, PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, Fin.sum_univ_two, hA1]
    rw [heval_entry]
    calc ‖dG.dPoly 0 1 0 + (-2 * Complex.I) * dG.dPoly 0 0 1‖
        ≤ ‖dG.dPoly 0 1 0‖ + ‖(-2 * Complex.I) * dG.dPoly 0 0 1‖ := norm_add_le _ _
      _ ≤ 1 + 2 * 1 := by
          have hb10 := (abs_entry_le_l2OpNorm (dG.dPoly 0) 1 0).trans (hdGball.1 0)
          have hb01 := (abs_entry_le_l2OpNorm (dG.dPoly 0) 0 1).trans (hdGball.1 0)
          have h2I : ‖(-2 * Complex.I : ℂ)‖ = 2 := by
            have heq : (-2 * Complex.I : ℂ) = -(2 * Complex.I) := by ring
            rw [heq, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
          rw [norm_mul, h2I]
          linarith
      _ = 3 := by norm_num
  rw [hdenom_eq, hB1_eq, div_one]
  have h3_lt : (3 : ℝ) < (1 / Real.sqrt 2) * (2 * Real.sqrt 5) := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hsq2]
    have hsq_lt : (3 * Real.sqrt 2) ^ 2 < (2 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

end CounterexamplesPalindromic

end Papers.arxiv_2509_21101
