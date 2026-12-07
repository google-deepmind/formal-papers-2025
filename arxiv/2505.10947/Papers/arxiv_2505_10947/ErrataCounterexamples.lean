module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kehan Long, Jorge Cortés, Nikolay Atanasov,
   "Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov
   Functions", arXiv:2505.10947 (v4), https://arxiv.org/abs/2505.10947. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10947.GeneralizedLyapunov
public import Papers.arxiv_2505_10947.RegionOfAttraction
public import Papers.arxiv_2505_10947.ScalarLQR
public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Counterexamples to Compiled Source Discrepancies and Joint Non-Vacuity Witnesses

Compiling genuine-carrier counterexamples for all mathematical discrepancies identified in
`main.tex` (`arXiv:2505.10947v4`), together with joint non-vacuity
witnesses for the generalized stability and classical-construction theorems:

1. **Discounted ARE and feedback gain (`main.tex:282, 285`)**: at $\gamma = 1/2$ on the scalar LQR
   benchmark, the printed gain and ARE omit factors of $\gamma$, failing Bellman optimality and the
   printed gain formula of Example 3.3.
2. **Appendix A global attractivity and norm monotonicity (`main.tex:885-923, 941`)**: a smooth
   locally Lipschitz planar system on $\mathbb{R}^2$ admits a classical (1-step) Lyapunov function
   $V$ while escaping to infinity from $(10, 1)$, and the non-radial Lyapunov function
   $V(x, y) = x^2 + 8 y^2$ on `nonMonotonicTwoStepMap` satisfies $V(g(z)) < V(z)$ everywhere on
   $\mathbb{R}^2 \setminus \{0\}$ while increasing the Euclidean norm at $(0, 1)$.
3. **Remark A.1 (`main.tex:972-987`)**: class-$\mathcal{K}$ generalized decay without a linear
   rate fails exponential stability even for a smooth globally Lipschitz closed-loop map
   $g(x) = x / (1 + |x|)$.
4. **Theorem 4.4 decoupled multi-step LMIs (`main.tex:394-425`)**: the printed decoupled LMIs
   are satisfied at unstable $\gamma = 1/5 < 1/3$ on the scalar LQR benchmark, while reversing the
   sign error on $S_{i+1}$ renders the decoupled future LMI infeasible for singular $Q = 0$.
5. **Theorem 6.2 and verifier boundary (`main.tex:689-692, 758`)**: an unbounded sublevel set
   $\mathcal{S} = \{x \mid V(x) \le \rho\}$ violates $\mathcal{S} \subseteq \mathcal{R}$ under
   uniformly positive weights, and the non-strict verifier disjunction $V(x) \ge \rho$ permits
   unstable boundary plateaus.

## Main declarations

- `Papers.arxiv_2505_10947.errata_printedDiscountedARE_and_gain_counterexample`
- `Papers.arxiv_2505_10947.errata_globalAttractivity_without_coercivity_counterexample`
- `Papers.arxiv_2505_10947.errata_normMonotonicity_counterexample`
- `Papers.arxiv_2505_10947.errata_remarkExponential_classK_counterexample`
- `Papers.arxiv_2505_10947.errata_printedMultiStepLMI_unstable_counterexample`
- `Papers.arxiv_2505_10947.errata_signFixedDecoupledLMI_infeasible`
- `Papers.arxiv_2505_10947.errata_unboundedSublevel_counterexample`
- `Papers.arxiv_2505_10947.errata_verifierClosedSublevel_counterexample`
- `Papers.arxiv_2505_10947.nonMonotonicTwoStepMap_generalizedStability_witness`
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology PaperLib
open scoped Matrix

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_quad_pos {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv

private lemma fin1_posDef_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one)
    fun x hx ↦ by
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simpa [Matrix.one_mulVec, dotProduct] using mul_self_pos.mpr hx0

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma nonMonotonicPlant_locallyLipschitzOn :
    LocallyLipschitzOn (Set.univ ×ˢ Set.univ)
      (Function.uncurry
        (fun x u : EuclideanSpace ℝ (Fin 2) ↦ nonMonotonicTwoStepMap x + u)) := by
  have hL : LipschitzWith 3
      (Function.uncurry
        (fun x u : EuclideanSpace ℝ (Fin 2) ↦ nonMonotonicTwoStepMap x + u)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩
    have h1 : ‖nonMonotonicTwoStepMap (x₁ - x₂)‖ ≤ 2 * ‖x₁ - x₂‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖x₁ - x₂‖)]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [nonMonotonicTwoStepMap_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x₁.ofLp 0 - x₂.ofLp 0), sq_nonneg (x₁.ofLp 1 - x₂.ofLp 1)]
    have hlin : nonMonotonicTwoStepMap x₁ - nonMonotonicTwoStepMap x₂ =
        nonMonotonicTwoStepMap (x₁ - x₂) := by
      ext i; fin_cases i <;> simp [nonMonotonicTwoStepMap_apply] <;> ring
    calc
      dist (nonMonotonicTwoStepMap x₁ + u₁) (nonMonotonicTwoStepMap x₂ + u₂) =
          ‖(nonMonotonicTwoStepMap x₁ - nonMonotonicTwoStepMap x₂) + (u₁ - u₂)‖ := by
        rw [dist_eq_norm]; congr 1; ext i; simp; ring
      _ ≤ ‖nonMonotonicTwoStepMap (x₁ - x₂)‖ + ‖u₁ - u₂‖ := by
        rw [hlin]; exact norm_add_le _ _
      _ ≤ 2 * ‖x₁ - x₂‖ + ‖u₁ - u₂‖ := add_le_add h1 le_rfl
      _ ≤ 2 * dist (x₁, u₁) (x₂, u₂) + dist (x₁, u₁) (x₂, u₂) := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = ((3 : NNReal) : ℝ) * dist (x₁, u₁) (x₂, u₂) := by norm_num; ring
  exact hL.locallyLipschitz.locallyLipschitzOn

/-! ### Erratum 1: Discounted ARE and optimal gain missing discount factors -/

section Erratum1DiscountedARE

/-- Literal printed discounted ARE right-hand side (`main.tex:282`), missing outer $\gamma$
factors. -/
noncomputable def printedDiscountedARE {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Aᵀ * (P - P * B * (γ • (Bᵀ * P * B) + R)⁻¹ * Bᵀ * P) * A + Q

/-- Literal printed discounted feedback gain (`main.tex:285`), missing the factor $\gamma$ in
the numerator. -/
noncomputable def printedDiscountedLqrGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Matrix m n ℝ :=
  -(γ • (Bᵀ * P * B) + R)⁻¹ * (Bᵀ * P * A)

/-- Counterexample to the printed discounted ARE (`main.tex:282`) and feedback gain
(`main.tex:285`) at $\gamma = 1/2$ on the scalar LQR benchmark: `scalarDiscountedP (1/2)` solves the
true discounted ARE and Bellman equation, whereas the printed gain and ARE fail both. -/
theorem errata_printedDiscountedARE_and_gain_counterexample :
    let γ : ℝ := 1 / 2
    let Q : Matrix (Fin 1) (Fin 1) ℝ := scalarCᵀ * scalarC
    let P := scalarDiscountedP γ
    let Ktrue := discountedLqrGain γ scalarA scalarB scalarR P
    let Kprint := printedDiscountedLqrGain γ scalarA scalarB scalarR P
    let x : Fin 1 → ℝ := fun _ ↦ 1
    IsStabilizingDiscountedDARE γ scalarA scalarB Q scalarR P ∧
      Kprint ≠ Ktrue ∧
      x ⬝ᵥ (P *ᵥ x) <
        x ⬝ᵥ (Q *ᵥ x) + (Kprint *ᵥ x) ⬝ᵥ (scalarR *ᵥ (Kprint *ᵥ x)) +
          γ * ((scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)) ⬝ᵥ
            (P *ᵥ (scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)))) ∧
      printedDiscountedARE γ scalarA scalarB Q scalarR P ≠ P := by
  intro γ Q P Ktrue Kprint x
  have hdare : IsStabilizingDiscountedDARE γ scalarA scalarB Q scalarR P :=
    scalar_lqr_discounted_dare (γ := γ) ⟨by norm_num [γ], by norm_num [γ]⟩
  have hQ_eq : Q = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [Q]; exact scalarC_sq_eq
  let d : ℝ := (5 * γ - 1) ^ 2 + 4 * γ
  let s : ℝ := 5 * γ - 1 + Real.sqrt d
  let p : ℝ := s / (2 * γ)
  have hd_eq : d = 17 / 4 := by norm_num [d, γ]
  have hs_eq : s = 3 / 2 + Real.sqrt (17 / 4) := by dsimp only [s, γ]; rw [hd_eq]; ring
  have hp_eq : p = 3 / 2 + Real.sqrt (17 / 4) := by
    dsimp only [p, γ]
    rw [hs_eq]
    ring
  have hP_eq : P = p • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [P]; rw [scalarDiscountedP_def]
  have hp_gt : 3 < p := by
    have hsq : (3 / 2 : ℝ) < Real.sqrt (17 / 4) := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((3 / 2 : ℝ) ^ 2) < 17 / 4)
      rwa [Real.sqrt_sq (by norm_num)] at h
    linarith
  have hp_quad : p ^ 2 - 3 * p - 2 = 0 := by
    have h : Real.sqrt (17 / 4) ^ 2 = 17 / 4 := Real.sq_sqrt (by norm_num)
    rw [hp_eq]
    linarith [show (3 / 2 + Real.sqrt (17 / 4)) ^ 2 =
      9 / 4 + 3 * Real.sqrt (17 / 4) + Real.sqrt (17 / 4) ^ 2 by ring]
  have hp_pos : 0 < p := by linarith
  have hden_pos : 0 < (1 / 2 : ℝ) * p + 1 := by linarith
  have hden_ne : (1 / 2 : ℝ) * p + 1 ≠ 0 := hden_pos.ne'
  have hinv_arg : γ • (scalarBᵀ * P * scalarB) + scalarR =
      ((1 / 2 : ℝ) * p + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [scalarB_eq, hP_eq, scalarR_eq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    dsimp only [γ]
    nth_rw 2 [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    rw [← add_smul]
  have hinv : (γ • (scalarBᵀ * P * scalarB) + scalarR)⁻¹ =
      ((1 / 2 : ℝ) * p + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hinv_arg]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hden_ne,
      one_smul]
  have hKprint_00 : Kprint 0 0 = -2 * p / ((1 / 2 : ℝ) * p + 1) := by
    dsimp only [Kprint, printedDiscountedLqrGain]
    rw [hinv, hP_eq, scalarA_eq, scalarB_eq]
    simp only [Matrix.neg_apply, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  have hKtrue_00 : Ktrue 0 0 = -p / ((1 / 2 : ℝ) * p + 1) := by
    dsimp only [Ktrue]
    rw [discountedLqrGain_eq (by norm_num [γ]), add_comm scalarR _, hinv, hP_eq, scalarA_eq,
      scalarB_eq]
    simp only [γ, Matrix.neg_apply, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  have hK_ne : Kprint ≠ Ktrue := by
    intro heq
    have h00 : Kprint 0 0 = Ktrue 0 0 := congrFun (congrFun heq 0) 0
    rw [hKprint_00, hKtrue_00] at h00
    have hmul := congrArg (fun t ↦ t * ((1 / 2 : ℝ) * p + 1)) h00
    field_simp at hmul
    linarith
  have hbell_fail : x ⬝ᵥ (P *ᵥ x) <
      x ⬝ᵥ (Q *ᵥ x) + (Kprint *ᵥ x) ⬝ᵥ (scalarR *ᵥ (Kprint *ᵥ x)) +
        γ * ((scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)) ⬝ᵥ
          (P *ᵥ (scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)))) := by
    have hKdiff : Kprint *ᵥ x ≠ Ktrue *ᵥ x := by
      intro heq
      have h0 := congrFun heq 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, x, mul_one] at h0
      rw [hKprint_00, hKtrue_00] at h0
      have hmul := congrArg (fun t ↦ t * ((1 / 2 : ℝ) * p + 1)) h0
      field_simp at hmul
      linarith
    have hR : scalarR.PosDef := by
      rw [scalarR_eq]; exact fin1_posDef_one
    have hP_psd : P.PosSemidef := (isStabilizingDiscountedDARE_iff.mp hdare).1
    have hopt := (Matrix.lqr_step_cost_eq_iff (Real.sqrt γ • scalarA) (Real.sqrt γ • scalarB)
      Q hR hP_psd x (Kprint *ᵥ x)).not.mpr (by
      intro hneg
      apply hKdiff
      rw [hneg]
      dsimp only [Ktrue]
      rw [discountedLqrGain_def, Matrix.neg_mulVec])
    have hle := le_discountedBellman hR hdare (by norm_num [γ]) x (Kprint *ᵥ x)
    have hdare_eq : Matrix.riccatiStep (Real.sqrt γ • scalarA) (Real.sqrt γ • scalarB) Q
        scalarR P = P := by
      rw [← discountedRiccatiStep_def]; exact (isStabilizingDiscountedDARE_iff.mp hdare).2.1
    have hstep_ne : x ⬝ᵥ (P *ᵥ x) ≠
        x ⬝ᵥ (Q *ᵥ x) + (Kprint *ᵥ x) ⬝ᵥ (scalarR *ᵥ (Kprint *ᵥ x)) +
          γ * ((scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)) ⬝ᵥ
            (P *ᵥ (scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)))) := by
      intro heq
      apply hopt
      rw [hdare_eq]
      have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt (by norm_num [γ])
      have hnext : ((Real.sqrt γ • scalarA) *ᵥ x + (Real.sqrt γ • scalarB) *ᵥ (Kprint *ᵥ x)) ⬝ᵥ
            (P *ᵥ ((Real.sqrt γ • scalarA) *ᵥ x + (Real.sqrt γ • scalarB) *ᵥ (Kprint *ᵥ x))) =
          γ * ((scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)) ⬝ᵥ
            (P *ᵥ (scalarA *ᵥ x + scalarB *ᵥ (Kprint *ᵥ x)))) := by
        rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← smul_add, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq]
      linarith
    exact lt_of_le_of_ne hle hstep_ne
  have hARE_ne : printedDiscountedARE γ scalarA scalarB Q scalarR P ≠ P := by
    intro heq
    have h00 : printedDiscountedARE γ scalarA scalarB Q scalarR P 0 0 = P 0 0 :=
      congrFun (congrFun heq 0) 0
    dsimp only [printedDiscountedARE] at h00
    rw [hinv, hQ_eq, hP_eq, scalarA_eq, scalarB_eq] at h00
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    have hmul : (2 * 2 * (p * 1 - p * (((1 / 2 : ℝ) * p + 1)⁻¹ * p) * 1) + 1 - p * 1) *
        ((1 / 2 : ℝ) * p + 1) = 0 := by
      rw [sub_eq_zero.mpr h00, zero_mul]
    have h2 : p * (((1 / 2 : ℝ) * p + 1)⁻¹ * p) * ((1 / 2 : ℝ) * p + 1) = p ^ 2 := by
      calc
        p * (((1 / 2 : ℝ) * p + 1)⁻¹ * p) * ((1 / 2 : ℝ) * p + 1)
            = (p * p) * (((1 / 2 : ℝ) * p + 1)⁻¹ * ((1 / 2 : ℝ) * p + 1)) := by ring
        _ = (p * p) * 1 := by rw [inv_mul_cancel₀ hden_ne]
        _ = p ^ 2 := by ring
    have hpoly : 5 * p ^ 2 - 7 * p - 2 = 0 := by
      have hexp :
          (2 * 2 * (p * 1 - p * (((1 / 2 : ℝ) * p + 1)⁻¹ * p) * 1) + 1 - p * 1) *
              ((1 / 2 : ℝ) * p + 1) =
            (3 * p + 1) * ((1 / 2 : ℝ) * p + 1) -
              4 * (p * (((1 / 2 : ℝ) * p + 1)⁻¹ * p) * ((1 / 2 : ℝ) * p + 1)) := by ring
      rw [hexp, h2] at hmul
      linarith [show (3 * p + 1) * ((1 / 2 : ℝ) * p + 1) - 4 * p ^ 2 =
        -(1 / 2 : ℝ) * (5 * p ^ 2 - 7 * p - 2) by ring]
    nlinarith [hp_quad, hp_gt]
  exact ⟨hdare, hK_ne, hbell_fail, hARE_ne⟩

end Erratum1DiscountedARE

/-! ### Erratum 2: Appendix A global attractivity and norm monotonicity -/

section Erratum2AppendixA

/-- Smooth planar map on `EuclideanSpace ℝ (Fin 2)` given by
$(x, y) \mapsto \bigl((1/2 + 2 x^2 y^2 / (30 + x^2 y^2)) x, y / 2\bigr)$. -/
noncomputable def errataAttractivityMap (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![((1 / 2 : ℝ) + 2 * (z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2) /
          (30 + z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2)) * z.ofLp 0,
      (1 / 2 : ℝ) * z.ofLp 1]

/-- Smooth bounded positive-definite candidate $V(x, y) = x^2 / (1 + x^2) + y^2$. -/
noncomputable def errataAttractivityV (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z.ofLp 0) ^ 2 / (1 + (z.ofLp 0) ^ 2) + (z.ofLp 1) ^ 2

private lemma contDiff_errataAttractivityMap : ContDiff ℝ 1 errataAttractivityMap := by
  have hx : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap |>.contDiff
  have hy : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap |>.contDiff
  have ht : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2) :=
    (hx.pow 2).mul (hy.pow 2)
  have hden : ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ 30 + z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2) :=
    contDiff_const.add ht
  have hden_ne : ∀ z : EuclideanSpace ℝ (Fin 2), 30 + z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2 ≠ 0 :=
    fun z ↦ by positivity
  have hc0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 2 : ℝ) + 2 * (z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2) /
          (30 + z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2)) * z.ofLp 0) :=
    (contDiff_const.add ((contDiff_const.mul ht).div hden hden_ne)).mul hx
  have hc1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * z.ofLp 1) :=
    contDiff_const.mul hy
  have hpi : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ![((1 / 2 : ℝ) + 2 * (z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2) /
            (30 + z.ofLp 0 ^ 2 * z.ofLp 1 ^ 2)) * z.ofLp 0,
        (1 / 2 : ℝ) * z.ofLp 1]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi

/-- **Counterexample to Appendix A Global Attractivity (`main.tex:885-923, 965`)**: on the open
forward-invariant domain $X = \mathbb{R}^2$ with locally Lipschitz plant and Lipschitz policy
$\pi = 0$, `errataAttractivityV` is a classical (and hence 1-step generalized) Lyapunov function,
yet the trajectory from $(10, 1)$ diverges to infinity. -/
theorem errata_globalAttractivity_without_coercivity_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z _ ↦ errataAttractivityMap z
    let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g := closedLoopMap f π
    LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) ∧
      LipschitzOnWith 0 π Set.univ ∧
      π 0 = 0 ∧ f 0 0 = 0 ∧
      IsLyapunovFunction g Set.univ errataAttractivityV ∧
      IsGeneralizedLyapunovFunction g Set.univ 1 (fun _ _ ↦ 1) errataAttractivityV ∧
      ∃ z₀ : EuclideanSpace ℝ (Fin 2),
        ¬ Tendsto (fun k : ℕ ↦ g^[k] z₀) atTop (𝓝 0) := by
  intro f π g
  have hfl : LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) := by
    have hcomp : ContDiff ℝ 1 (Function.uncurry f) :=
      contDiff_errataAttractivityMap.comp contDiff_fst
    exact hcomp.locallyLipschitz.locallyLipschitzOn
  have hπ_lip : LipschitzOnWith 0 π Set.univ := by
    intro x _ y _
    simp [π]
  have hf0 : f 0 0 = 0 := by
    ext i; fin_cases i <;> simp [f, errataAttractivityMap]
  have hV_cont : Continuous errataAttractivityV := by
    have hx : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hy : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact ((hx.pow 2).div (continuous_const.add (hx.pow 2))
      fun z ↦ (by positivity : 0 < 1 + z.ofLp 0 ^ 2).ne').add (hy.pow 2)
  have hV_pos : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → 0 < errataAttractivityV z := by
    intro z hz
    have hne : z.ofLp 0 ≠ 0 ∨ z.ofLp 1 ≠ 0 := by
      by_contra! h
      exact hz (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    dsimp only [errataAttractivityV]
    rcases hne with hx0 | hy0
    · have h1 : 0 < z.ofLp 0 ^ 2 / (1 + z.ofLp 0 ^ 2) :=
        div_pos (sq_pos_of_ne_zero hx0) (by positivity)
      linarith [sq_nonneg (z.ofLp 1)]
    · have h1 : 0 ≤ z.ofLp 0 ^ 2 / (1 + z.ofLp 0 ^ 2) := by positivity
      linarith [sq_pos_of_ne_zero hy0]
  have hdec : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
      errataAttractivityV (g z) < errataAttractivityV z := by
    intro z hz
    set x := z.ofLp 0
    set y := z.ofLp 1
    set t := x ^ 2 * y ^ 2
    set α := (1 / 2 : ℝ) + 2 * t / (30 + t)
    have hden_pos : 0 < 30 + t := by positivity
    have hα_pos : 0 < α := by positivity
    have hα_lt : α < 5 / 2 := by
      have ht_lt : t / (30 + t) < 1 := (div_lt_one hden_pos).mpr (by linarith)
      dsimp only [α]; rw [mul_div_assoc]; linarith
    have hgz0 : (g z).ofLp 0 = α * x := by
      dsimp only [g]; rw [closedLoopMap_apply]; simp [f, errataAttractivityMap, α, t, x, y]
    have hgz1 : (g z).ofLp 1 = (1 / 2 : ℝ) * y := by
      dsimp only [g]; rw [closedLoopMap_apply]; simp [f, errataAttractivityMap, y]
    have hV_diff : errataAttractivityV (g z) - errataAttractivityV z =
        (α ^ 2 - 1) * x ^ 2 / ((1 + α ^ 2 * x ^ 2) * (1 + x ^ 2)) - (3 / 4 : ℝ) * y ^ 2 := by
      dsimp only [errataAttractivityV]
      rw [hgz0, hgz1]
      have h1 : 0 < 1 + (α * x) ^ 2 := by positivity
      have h2 : 0 < 1 + x ^ 2 := by positivity
      have h3 : (α * x) ^ 2 = α ^ 2 * x ^ 2 := by ring
      rw [h3]
      field_simp
      ring
    suffices hlt :
        (α ^ 2 - 1) * x ^ 2 / ((1 + α ^ 2 * x ^ 2) * (1 + x ^ 2)) < (3 / 4 : ℝ) * y ^ 2 by
      linarith
    by_cases ht_le : t ≤ 10
    · have hα_le : α ≤ 1 := by
        dsimp only [α]
        rw [← sub_nonpos]
        have h : 2 * t / (30 + t) ≤ 1 / 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
        linarith
      have hnum_nonpos : (α ^ 2 - 1) * x ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hα_pos, hα_le]) (sq_nonneg x)
      have hlhs_nonpos : (α ^ 2 - 1) * x ^ 2 / ((1 + α ^ 2 * x ^ 2) * (1 + x ^ 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum_nonpos (by positivity)
      by_cases hy0 : y = 0
      · have hx0 : x ≠ 0 := fun hx ↦ hz (by ext i; fin_cases i <;> [exact hx; exact hy0])
        have ht0 : t = 0 := by simp [t, hy0]
        have hα_half : α = 1 / 2 := by simp [α, ht0]
        rw [hα_half, hy0]
        norm_num
        exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hx0]) (by positivity)
      · exact lt_of_le_of_lt hlhs_nonpos (mul_pos (by norm_num) (sq_pos_of_ne_zero hy0))
    · push Not at ht_le
      have hx2_pos : 0 < x ^ 2 := by
        by_contra hle
        have hx0 : x ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg x)
        simp [t, hx0] at ht_le
        linarith
      have hy2_gt : 10 / x ^ 2 < y ^ 2 :=
        (div_lt_iff₀ hx2_pos).mpr (by linarith [show x ^ 2 * y ^ 2 = t from rfl])
      have hα_gt1 : 1 < α := by
        dsimp only [α]
        have h : 1 / 2 < 2 * t / (30 + t) := (lt_div_iff₀ hden_pos).mpr (by linarith)
        linarith
      have hprod_gt : x ^ 4 < (1 + α ^ 2 * x ^ 2) * (1 + x ^ 2) := by
        have hα2_gt1 : 1 < α ^ 2 := by nlinarith
        have ha1 : x ^ 2 < 1 + α ^ 2 * x ^ 2 := by nlinarith [hα2_gt1, hx2_pos]
        have ha2 : x ^ 2 < 1 + x ^ 2 := by linarith
        calc
          x ^ 4 = x ^ 2 * x ^ 2 := by ring
          _ < (1 + α ^ 2 * x ^ 2) * (1 + x ^ 2) :=
            mul_lt_mul' ha1.le ha2 hx2_pos.le (by positivity)
      have hnum_lt : (α ^ 2 - 1) * x ^ 2 < (21 / 4 : ℝ) * x ^ 2 :=
        mul_lt_mul_of_pos_right (by nlinarith [hα_pos, hα_lt]) hx2_pos
      have hlhs_lt : (α ^ 2 - 1) * x ^ 2 / ((1 + α ^ 2 * x ^ 2) * (1 + x ^ 2)) <
          (21 / 4 : ℝ) / x ^ 2 := by
        calc
          (α ^ 2 - 1) * x ^ 2 / ((1 + α ^ 2 * x ^ 2) * (1 + x ^ 2))
              < ((21 / 4 : ℝ) * x ^ 2) / x ^ 4 := by
                refine div_lt_div_of_pos_right hnum_lt (by positivity) |>.trans_le ?_
                have hnn : 0 ≤ (21 / 4 : ℝ) * x ^ 2 := by positivity
                have hx4_pos : 0 < x ^ 4 := by
                  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact pow_pos hx2_pos 2
                exact div_le_div_of_nonneg_left hnn hx4_pos hprod_gt.le
          _ = (21 / 4 : ℝ) / x ^ 2 := by field_simp
      have hrhs_gt : (30 / 4 : ℝ) / x ^ 2 < (3 / 4 : ℝ) * y ^ 2 := by
        calc
          (30 / 4 : ℝ) / x ^ 2 = (3 / 4 : ℝ) * (10 / x ^ 2) := by ring
          _ < (3 / 4 : ℝ) * y ^ 2 := mul_lt_mul_of_pos_left hy2_gt (by norm_num)
      have hcmp : (21 / 4 : ℝ) / x ^ 2 < (30 / 4 : ℝ) / x ^ 2 :=
        div_lt_div_of_pos_right (by norm_num) hx2_pos
      linarith
  have hlyap : IsLyapunovFunction g Set.univ errataAttractivityV := by
    rw [isLyapunovFunction_iff]
    exact ⟨hV_cont.continuousOn, by simp [errataAttractivityV],
      fun z _ hz ↦ hV_pos z hz, fun z _ hz ↦ hdec z hz⟩
  have hglf : IsGeneralizedLyapunovFunction g Set.univ 1 (fun _ _ ↦ 1) errataAttractivityV :=
    (isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one g Set.univ errataAttractivityV).mp
      hlyap
  refine ⟨hfl, hπ_lip, rfl, hf0, hlyap, hglf, WithLp.toLp 2 ![10, 1], ?_⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 1]
  have hinv : ∀ k : ℕ, 10 * (2 : ℝ) ^ k ≤ (g^[k] z₀).ofLp 0 ∧
      0 < (g^[k] z₀).ofLp 1 ∧ 10 ≤ (g^[k] z₀).ofLp 0 * (g^[k] z₀).ofLp 1 := by
    intro k
    induction k with
    | zero =>
      norm_num [z₀]
    | succ k ih =>
      obtain ⟨hxk, hyk_pos, hprod⟩ := ih
      rw [Function.iterate_succ_apply']
      set yk := g^[k] z₀
      set t := yk.ofLp 0 ^ 2 * yk.ofLp 1 ^ 2
      have ht_ge : (100 : ℝ) ≤ t := by
        have h1 : (10 : ℝ) ^ 2 ≤ (yk.ofLp 0 * yk.ofLp 1) ^ 2 := by nlinarith
        nlinarith [show (yk.ofLp 0 * yk.ofLp 1) ^ 2 = t by ring]
      have hα_ge : (2 : ℝ) ≤ (1 / 2 : ℝ) + 2 * t / (30 + t) := by
        rw [← sub_nonneg]
        have h : (3 / 2 : ℝ) ≤ 2 * t / (30 + t) := (le_div_iff₀ (by linarith)).mpr (by linarith)
        linarith
      have hgx0 : (g yk).ofLp 0 = ((1 / 2 : ℝ) + 2 * t / (30 + t)) * yk.ofLp 0 := by
        dsimp only [g]; rw [closedLoopMap_apply]; simp [f, errataAttractivityMap, t]
      have hgx1 : (g yk).ofLp 1 = (1 / 2 : ℝ) * yk.ofLp 1 := by
        dsimp only [g]; rw [closedLoopMap_apply]; simp [f, errataAttractivityMap]
      have hxk_pos : 0 < yk.ofLp 0 := lt_of_lt_of_le (by positivity) hxk
      refine ⟨?_, ?_, ?_⟩
      · rw [hgx0, pow_succ]
        nlinarith
      · rw [hgx1]; positivity
      · rw [hgx0, hgx1]
        nlinarith
  intro hlim
  have h0 : Tendsto (fun k : ℕ ↦ (g^[k] z₀).ofLp 0) atTop (𝓝 0) := by
    have hcomp := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hlim
    exact (continuous_apply 0).continuousAt.tendsto.comp hcomp
  have hle : (10 : ℝ) ≤ 0 := ge_of_tendsto h0 (Filter.Eventually.of_forall fun k ↦ by
    have h1 := (hinv k).1
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith)
  linarith

/-- **Counterexample to Appendix A norm monotonicity (`main.tex:941`)**: for the locally Lipschitz
closed-loop system `nonMonotonicTwoStepMap` on $\mathbb{R}^2$, the non-radial quadratic function
$V(x, y) = x^2 + 8 y^2$ satisfies $V(g(w)) = \frac{1}{2} V(w)$ for all $w \in \mathbb{R}^2$ and is
therefore a genuine classical (and 1-step generalized) Lyapunov function, yet at $z = (0, 1)$,
$V(g(z)) = 4 < 8 = V(z)$ while $\|z\| = 1 < 2 = \|g(z)\|$. -/
theorem errata_normMonotonicity_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ nonMonotonicTwoStepMap x + u
    let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let g := closedLoopMap f π
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w.ofLp 0 ^ 2 + 8 * w.ofLp 1 ^ 2
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) ∧
      LipschitzOnWith 0 π Set.univ ∧
      π 0 = 0 ∧ f 0 0 = 0 ∧
      IsLyapunovFunction g Set.univ V ∧
      IsGeneralizedLyapunovFunction g Set.univ 1 (fun _ _ ↦ 1) V ∧
      V (g z) < V z ∧ ‖z‖ < ‖g z‖ := by
  intro f π g V z
  have hf_lip : LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) :=
    nonMonotonicPlant_locallyLipschitzOn
  have hπ_lip : LipschitzOnWith 0 π Set.univ := fun _ _ _ _ ↦ by simp [π]
  have hf0 : f 0 0 = 0 := by
    ext i; fin_cases i <;> simp [f, nonMonotonicTwoStepMap_apply]
  have hcl_eq : g = nonMonotonicTwoStepMap := by
    ext x i
    dsimp only [g]
    rw [closedLoopMap_apply]
    simp [f, π]
  have hV_cont : Continuous V := by
    have hx : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hy : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact (hx.pow 2).add (continuous_const.mul (hy.pow 2))
  have hV_pos : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → 0 < V w := by
    intro w hw
    have hne : w.ofLp 0 ≠ 0 ∨ w.ofLp 1 ≠ 0 := by
      by_contra! h
      exact hw (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    dsimp only [V]
    rcases hne with hx0 | hy0
    · linarith [sq_pos_of_ne_zero hx0, sq_nonneg (w.ofLp 1)]
    · linarith [sq_nonneg (w.ofLp 0), sq_pos_of_ne_zero hy0]
  have hV_half : ∀ w : EuclideanSpace ℝ (Fin 2), V (g w) = (1 / 2 : ℝ) * V w := by
    intro w
    rw [hcl_eq]
    dsimp only [V]
    rw [nonMonotonicTwoStepMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hlyap : IsLyapunovFunction g Set.univ V := by
    rw [isLyapunovFunction_iff]
    refine ⟨hV_cont.continuousOn, by simp [V], fun w _ hw ↦ hV_pos w hw, fun w _ hw ↦ ?_⟩
    rw [hV_half w]
    linarith [hV_pos w hw]
  have hglf : IsGeneralizedLyapunovFunction g Set.univ 1 (fun _ _ ↦ 1) V :=
    (isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one g Set.univ V).mp hlyap
  have hV : V (g z) < V z := by
    rw [hcl_eq, nonMonotonicTwoStepMap_apply]
    simp [V, z]
    norm_num
  have hnorm : ‖z‖ ^ 2 < ‖g z‖ ^ 2 := by
    rw [hcl_eq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
      nonMonotonicTwoStepMap_apply]
    simp [z]
  refine ⟨hf_lip, hπ_lip, rfl, hf0, hlyap, hglf, hV, ?_⟩
  by_contra hle
  have hle' : ‖g z‖ ≤ ‖z‖ := not_lt.mp hle
  have hsq : ‖g z‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle' 2
  linarith

end Erratum2AppendixA

/-! ### Erratum 3: Remark A.1 exponential stability conditions -/

section Erratum3RemarkExponential

/-- **Counterexample to Remark A.1 (`main.tex:972-987`)**: even for a globally Lipschitz
closed-loop map $g(x) = x / (1 + |x|)$ satisfying all standing closed-loop hypotheses and
$IsGeneralizedLyapunovFunction$, sublinear class-$\mathcal{K}$ generalized decay without a linear
decay rate yields only polynomial ($1 / (N + 1 + k)$) rather than exponential convergence. -/
theorem errata_remarkExponential_classK_counterexample :
    let f : ℝ → ℝ → ℝ := fun x u ↦ x / (1 + |x|) + u
    let π : ℝ → ℝ := fun _ ↦ 0
    let g := closedLoopMap f π
    let V : ℝ → ℝ := fun x ↦ x ^ 2
    let α : ℝ → ℝ := fun r ↦ r * (2 * Real.sqrt r + r) / (1 + Real.sqrt r) ^ 2
    LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) ∧
      LipschitzWith 0 π ∧
      π 0 = 0 ∧ f 0 0 = 0 ∧
      ODE.IsClassK α ∧
      IsGeneralizedLyapunovFunction g Set.univ 1 (fun _ _ ↦ 1) V ∧
      (∀ x : ℝ, (1 : ℝ) * ‖x‖ ^ (2 : ℝ) ≤ V x ∧ V x ≤ (1 : ℝ) * ‖x‖ ^ (2 : ℝ)) ∧
      (∀ x : ℝ,
        (∑ i : Fin 1, (1 : ℝ) * V (g^[i.1 + 1] x)) / ((1 : ℕ) : ℝ) - V x ≤ -α (V x)) ∧
      ¬ IsDiscreteExponentiallyStableIn g Set.univ 0 := by
  intro f π g V α
  have hφ_lip : LipschitzWith 1 (fun x : ℝ ↦ x / (1 + |x|)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hdiv_le : ∀ a b c : ℝ, 1 ≤ c → |a - b| / c ≤ |a - b| := fun a b c hc ↦
      div_le_self (abs_nonneg _) hc
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · have hdx : 1 + x ≠ 0 := by linarith
      have hdy : 1 + y ≠ 0 := by linarith
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      have hdiff : x / (1 + x) - y / (1 + y) = (x - y) / ((1 + x) * (1 + y)) := by
        field_simp; ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (1 + x) * (1 + y))]
      exact hdiv_le x y ((1 + x) * (1 + y)) (by nlinarith)
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]
      have hnonneg : 0 ≤ x / (1 + x) - y / (1 + -y) := by
        have h1 : 0 ≤ x / (1 + x) := div_nonneg hx (by linarith)
        have h2 : y / (1 + -y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy (by linarith)
        linarith
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith : 0 ≤ x - y)]
      have h1 : x / (1 + x) ≤ x := div_le_self hx (by linarith)
      have h2 : (-y) / (1 - y) ≤ -y := div_le_self (by linarith) (by linarith)
      linarith [show y / (1 + -y) = -((-y) / (1 - y)) by ring]
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      have hnonpos : x / (1 + -x) - y / (1 + y) ≤ 0 := by
        have h1 : x / (1 + -x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (by linarith)
        have h2 : 0 ≤ y / (1 + y) := div_nonneg hy (by linarith)
        linarith
      rw [abs_of_nonpos hnonpos, abs_of_nonpos (by linarith : x - y ≤ 0)]
      have h1 : (-x) / (1 - x) ≤ -x := div_le_self (by linarith) (by linarith)
      have h2 : y / (1 + y) ≤ y := div_le_self hy (by linarith)
      linarith [show x / (1 + -x) = -((-x) / (1 - x)) by ring]
    · have hdx : 1 - x ≠ 0 := by linarith
      have hdy : 1 - y ≠ 0 := by linarith
      rw [abs_of_nonpos hx, abs_of_nonpos hy, ← sub_eq_add_neg 1 x, ← sub_eq_add_neg 1 y]
      have hdiff : x / (1 - x) - y / (1 - y) = (x - y) / ((1 - x) * (1 - y)) := by
        field_simp; ring
      have hden_pos : 0 < (1 - x) * (1 - y) := mul_pos (by linarith) (by linarith)
      rw [hdiff, abs_div, abs_of_pos hden_pos]
      exact hdiv_le x y ((1 - x) * (1 - y)) (by nlinarith)
  have hf_lip : LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) := by
    have hL : LipschitzWith 2 (Function.uncurry f) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩
      have h1 : dist (x₁ / (1 + |x₁|)) (x₂ / (1 + |x₂|)) ≤ dist x₁ x₂ := by
        simpa using hφ_lip.dist_le_mul x₁ x₂
      calc
        dist (f x₁ u₁) (f x₂ u₂) = dist (x₁ / (1 + |x₁|) + u₁) (x₂ / (1 + |x₂|) + u₂) := rfl
        _ ≤ dist (x₁ / (1 + |x₁|)) (x₂ / (1 + |x₂|)) + dist u₁ u₂ := dist_add_add_le _ _ _ _
        _ ≤ dist x₁ x₂ + dist u₁ u₂ := add_le_add h1 le_rfl
        _ ≤ dist (x₁, u₁) (x₂, u₂) + dist (x₁, u₁) (x₂, u₂) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = ((2 : NNReal) : ℝ) * dist (x₁, u₁) (x₂, u₂) := by norm_num; ring
    exact hL.locallyLipschitz.locallyLipschitzOn
  have hπ_lip : LipschitzWith 0 π := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp [π]
  have hf0 : f 0 0 = 0 := by norm_num [f]
  have hg_eq : ∀ x : ℝ, g x = x / (1 + |x|) := fun x ↦ by simp [g, f, π]
  have hα_classK : ODE.IsClassK α := by
    rw [ODE.isClassK_iff]
    refine ⟨?_, by simp [α], ?_⟩
    · refine ((continuousOn_id.mul ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).add
          continuousOn_id))).div ?_ (fun r hr ↦ by positivity)
      exact (continuousOn_const.add Real.continuous_sqrt.continuousOn).pow 2
    · intro r₁ hr₁ r₂ hr₂ hlt
      dsimp only [α]
      have hsq1 : Real.sqrt r₁ ^ 2 = r₁ := Real.sq_sqrt hr₁
      have hsq2 : Real.sqrt r₂ ^ 2 = r₂ := Real.sq_sqrt hr₂
      have hrewrite : ∀ r, 0 ≤ r →
          r * (2 * Real.sqrt r + r) / (1 + Real.sqrt r) ^ 2 =
            r * (1 - 1 / (1 + Real.sqrt r) ^ 2) := fun r hr ↦ by
        have hden : 1 + Real.sqrt r ≠ 0 := by positivity
        have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
        field_simp
        nlinarith
      rw [hrewrite r₁ hr₁, hrewrite r₂ hr₂]
      have hsqrt_lt : Real.sqrt r₁ < Real.sqrt r₂ := Real.sqrt_lt_sqrt hr₁ hlt
      have hfrac_lt : 1 / (1 + Real.sqrt r₂) ^ 2 < 1 / (1 + Real.sqrt r₁) ^ 2 := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        nlinarith [Real.sqrt_nonneg r₁, Real.sqrt_nonneg r₂]
      have hfac_lt : 1 - 1 / (1 + Real.sqrt r₁) ^ 2 < 1 - 1 / (1 + Real.sqrt r₂) ^ 2 := by linarith
      have hfac_nn : 0 ≤ 1 - 1 / (1 + Real.sqrt r₁) ^ 2 := by
        rw [sub_nonneg]
        exact div_le_one_of_le₀ (by nlinarith [Real.sqrt_nonneg r₁]) (by positivity)
      have hfac2_pos : 0 < 1 - 1 / (1 + Real.sqrt r₂) ^ 2 := lt_of_le_of_lt hfac_nn hfac_lt
      calc
        r₁ * (1 - 1 / (1 + Real.sqrt r₁) ^ 2)
            ≤ r₁ * (1 - 1 / (1 + Real.sqrt r₂) ^ 2) :=
              mul_le_mul_of_nonneg_left hfac_lt.le hr₁
        _ < r₂ * (1 - 1 / (1 + Real.sqrt r₂) ^ 2) :=
              mul_lt_mul_of_pos_right hlt hfac2_pos
  have hbounds : ∀ x : ℝ, (1 : ℝ) * ‖x‖ ^ (2 : ℝ) ≤ V x ∧ V x ≤ (1 : ℝ) * ‖x‖ ^ (2 : ℝ) := by
    intro x
    simp [V, Real.norm_eq_abs, sq_abs]
  have hdec : ∀ x : ℝ,
      (∑ i : Fin 1, (1 : ℝ) * V (g^[i.1 + 1] x)) / ((1 : ℕ) : ℝ) - V x ≤ -α (V x) := by
    intro x
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, zero_add,
      Finset.sum_singleton, one_mul, Nat.cast_one, div_one, Function.iterate_one, hg_eq]
    dsimp only [V, α]
    rw [Real.sqrt_sq_eq_abs]
    have hden : 1 + |x| ≠ 0 := by positivity
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    have hid : (x / (1 + |x|)) ^ 2 - x ^ 2 =
        -(x ^ 2 * (2 * |x| + x ^ 2) / (1 + |x|) ^ 2) := by
      field_simp
      nlinarith
    exact hid.le
  have hglf : IsGeneralizedLyapunovFunction g Set.univ 1 (fun _ _ ↦ 1) V := by
    rw [← isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one, isLyapunovFunction_iff]
    refine ⟨(continuous_pow 2).continuousOn, by norm_num [V], fun x _ hx ↦ sq_pos_of_ne_zero hx,
      fun x _ hx ↦ ?_⟩
    have hVx_pos : 0 < V x := sq_pos_of_ne_zero hx
    have hα_pos : 0 < α (V x) := by
      have hK := ODE.isClassK_iff.mp hα_classK
      rw [← hK.2.1]
      exact hK.2.2 le_rfl hVx_pos.le hVx_pos
    have hd := hdec x
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, zero_add,
      Finset.sum_singleton, one_mul, Nat.cast_one, div_one, Function.iterate_one] at hd
    linarith
  refine ⟨hf_lip, hπ_lip, rfl, hf0, hα_classK, hglf, hbounds, hdec, ?_⟩
  rw [isDiscreteExponentiallyStableIn_iff]
  rintro ⟨δ, hδ, C, hC, ρ, hρ, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let x₀ : ℝ := 1 / (N + 1 : ℝ)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_norm : ‖x₀ - 0‖ < δ := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hx₀_pos]
    simpa [x₀] using hN
  have hiter : ∀ k : ℕ, g^[k] x₀ = 1 / ((N + 1 : ℝ) + k) := by
    intro k
    induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hg_eq]
      have hpos : 0 < (N + 1 : ℝ) + k := by positivity
      rw [abs_of_pos (one_div_pos.mpr hpos)]
      push_cast
      field_simp
      ring
  have hlim_zero : Tendsto (fun k : ℕ ↦ ((N + 1 : ℝ) + k) * (C * ρ ^ k * x₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((N + 1 : ℝ) + k) * ρ ^ k) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k : ℕ ↦ (N + 1 : ℝ) * ρ ^ k + (k : ℝ) * ρ ^ k)
          atTop (𝓝 ((N + 1 : ℝ) * 0 + 0)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul _).add
          (tendsto_self_mul_const_pow_of_lt_one hρ.1.le hρ.2)
      simpa [add_mul] using hsum
    have h2 :
        Tendsto (fun k : ℕ ↦ (C * x₀) * (((N + 1 : ℝ) + k) * ρ ^ k)) atTop (𝓝 ((C * x₀) * 0)) :=
      h1.const_mul (C * x₀)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h2
  have h1_le : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim_zero (Filter.Eventually.of_forall fun k ↦ by
    have hk := hbound x₀ (Set.mem_univ _) hx₀_norm k
    simp only [sub_zero] at hk
    rw [hiter k, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / ((N + 1 : ℝ) + k)), abs_of_pos hx₀_pos] at hk
    have hpos : 0 < (N + 1 : ℝ) + k := by positivity
    calc
      (1 : ℝ) = ((N + 1 : ℝ) + k) * (1 / ((N + 1 : ℝ) + k)) := by field_simp
      _ ≤ ((N + 1 : ℝ) + k) * (C * ρ ^ k * x₀) := mul_le_mul_of_nonneg_left hk hpos.le)
  linarith

end Erratum3RemarkExponential

/-! ### Erratum 4: Theorem 4.4 printed decoupled LMIs and Appendix C -/

section Erratum4PrintedLMI

/-- Initial-step decoupled LMI matrix from `main.tex:401-404` (Eq. (10a)). -/
noncomputable def printedMultiStepInitialLMI {n m : Type*} [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S₀ S₁ : Matrix n n ℝ) (ϖ : ℝ) (M : ℕ) (σ₁ : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks
    ((σ₁ / M) • (Aᵀ * S₀ * A) - S₀ + S₁ - ϖ • Q) ((σ₁ / M) • (Aᵀ * S₀ * B))
    ((σ₁ / M) • (Bᵀ * S₀ * A)) ((σ₁ / M) • (Bᵀ * S₀ * B) - ϖ • R)

/-- Future-step decoupled LMI matrix from `main.tex:406-408` (Eq. (10b)),
with `- S_{i+1}` in the `(1,1)` block. -/
noncomputable def printedMultiStepFutureLMI {n m : Type*} [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S₀ Snext : Matrix n n ℝ) (ϖ : ℝ) (M : ℕ) (σnext : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks
    ((σnext / M) • (Aᵀ * S₀ * A) - Snext - ϖ • Q) ((σnext / M) • (Aᵀ * S₀ * B))
    ((σnext / M) • (Bᵀ * S₀ * A)) ((σnext / M) • (Bᵀ * S₀ * B) - ϖ • R)

/-- Sign-corrected decoupled future-step LMI matrix (replacing `- S_{i+1}` with `+ S_{i+1}`). -/
noncomputable def signFixedDecoupledFutureLMI {n m : Type*} [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S₀ Snext : Matrix n n ℝ) (ϖ : ℝ) (M : ℕ) (σnext : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks
    ((σnext / M) • (Aᵀ * S₀ * A) + Snext - ϖ • Q) ((σnext / M) • (Aᵀ * S₀ * B))
    ((σnext / M) • (Bᵀ * S₀ * A)) ((σnext / M) • (Bᵀ * S₀ * B) - ϖ • R)

/-- **Counterexample to printed Theorem 4.4 (`main.tex:394-425`)**: at $\gamma = 1/5 < 1/3$ on the
scalar LQR benchmark, all printed hypotheses (Eqs. (10a)–(10c) and Eq. (12))
hold for $M = 2$, $\sigma = (1/10, 19/10)$, $S_0 = \frac{1}{10} I_1$, $S_1 = I_1$,
$S_2 = 100 I_1$, $\varpi = 1$, yet the closed-loop system $F_{1/5}^\star$ is **not** Schur
stable and $V(x) = x^\top P_{1/5} x + x^\top S_0 x$ is **not** a generalized Lyapunov
function. -/
theorem errata_printedMultiStepLMI_unstable_counterexample :
    let γ : ℝ := 1 / 5
    let σ₁ : ℝ := 1 / 10
    let σ₂ : ℝ := 19 / 10
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
    let ϖ : ℝ := 1
    let α₁ : ℝ := 1 / (2 + Real.sqrt 5)
    let α₂ : ℝ := 100 / (2 + Real.sqrt 5)
    let Q := scalarCᵀ * scalarC
    let F := discountedClosedLoop γ scalarA scalarB scalarR (scalarDiscountedP γ)
    let V : (Fin 1 → ℝ) → ℝ :=
      fun x ↦ x ⬝ᵥ (scalarDiscountedP γ *ᵥ x) + (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x))
    (-(printedMultiStepInitialLMI scalarA scalarB Q scalarR S₀ S₁ ϖ 2 σ₁)).PosSemidef ∧
      (-(printedMultiStepFutureLMI scalarA scalarB Q scalarR S₀ S₂ ϖ 2 σ₂)).PosSemidef ∧
      (S₁ - α₁ • scalarUndiscountedP).PosSemidef ∧
      (S₂ - α₂ • scalarUndiscountedP).PosSemidef ∧
      max (σ₂ * ϖ / (2 * α₂)) (σ₁ * ϖ / (2 * (ϖ + α₁))) < γ ∧
      ¬ F.IsSchurStable ∧
      ¬ IsGeneralizedLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ 2 (fun _ ↦ ![σ₁, σ₂]) V := by
  intro γ σ₁ σ₂ S₀ S₁ S₂ ϖ α₁ α₂ Q F V
  have hQ_eq : Q = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [Q]; exact scalarC_sq_eq
  have hlmi1 :
      (-(printedMultiStepInitialLMI scalarA scalarB Q scalarR S₀ S₁ ϖ 2 σ₁)).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_neg, printedMultiStepInitialLMI,
        Matrix.fromBlocks_transpose, scalarA_eq, scalarB_eq, hQ_eq, scalarR_eq]
      congr 1; congr 1
      all_goals (ext i j; fin_cases i; fin_cases j; simp [S₀, S₁, σ₁, ϖ])
      all_goals norm_num
    · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hz, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, printedMultiStepInitialLMI,
        Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        scalarA_eq, scalarB_eq, hQ_eq, scalarR_eq]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fin.sum_univ_one, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one,
        Matrix.mul_smul, smul_smul, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Function.comp_apply, smul_eq_mul, Nat.cast_ofNat, S₀, S₁, ϖ, σ₁]
      nlinarith [sq_nonneg (z (Sum.inl 0) - z (Sum.inr 0)),
        sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr 0))]
  have hlmi2 :
      (-(printedMultiStepFutureLMI scalarA scalarB Q scalarR S₀ S₂ ϖ 2 σ₂)).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_neg, printedMultiStepFutureLMI,
        Matrix.fromBlocks_transpose, scalarA_eq, scalarB_eq, hQ_eq, scalarR_eq]
      congr 1; congr 1
      all_goals (ext i j; fin_cases i; fin_cases j; simp [S₀, S₂, σ₂, ϖ])
      all_goals norm_num
    · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hz, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, printedMultiStepFutureLMI,
        Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        scalarA_eq, scalarB_eq, hQ_eq, scalarR_eq]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fin.sum_univ_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one,
        Matrix.mul_smul, smul_smul, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Function.comp_apply, smul_eq_mul, Nat.cast_ofNat, S₀, S₂, ϖ, σ₂]
      nlinarith [sq_nonneg (z (Sum.inl 0) - z (Sum.inr 0)),
        sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr 0))]
  have hp₁_pos : 0 < 2 + Real.sqrt 5 := by positivity
  have hcomp1 : (S₁ - α₁ • scalarUndiscountedP).PosSemidef := by
    have hzero : S₁ - α₁ • scalarUndiscountedP = 0 := by
      dsimp only [S₁, α₁]
      rw [scalarUndiscountedP_def, smul_smul, one_div_mul_cancel hp₁_pos.ne', one_smul, sub_self]
    rw [hzero]; exact Matrix.PosSemidef.zero
  have hcomp2 : (S₂ - α₂ • scalarUndiscountedP).PosSemidef := by
    have hzero : S₂ - α₂ • scalarUndiscountedP = 0 := by
      dsimp only [S₂, α₂]
      rw [scalarUndiscountedP_def, smul_smul, div_mul_cancel₀ _ hp₁_pos.ne', sub_self]
    rw [hzero]; exact Matrix.PosSemidef.zero
  have hγ_cond : max (σ₂ * ϖ / (2 * α₂)) (σ₁ * ϖ / (2 * (ϖ + α₁))) < γ := by
    have hsq5 : 2 < Real.sqrt 5 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hlt5 : Real.sqrt 5 < 3 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 3 ^ 2)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have h1 : σ₂ * ϖ / (2 * α₂) < γ := by
      have h1eq : σ₂ * ϖ / (2 * α₂) = (19 / 2000 : ℝ) * (2 + Real.sqrt 5) := by
        dsimp only [σ₂, ϖ, α₂]; field_simp; ring
      rw [h1eq]; dsimp only [γ]; nlinarith
    have h2 : σ₁ * ϖ / (2 * (ϖ + α₁)) < γ := by
      have h2eq : σ₁ * ϖ / (2 * (ϖ + α₁)) = (2 + Real.sqrt 5) / (20 * (3 + Real.sqrt 5)) := by
        dsimp only [σ₁, ϖ, α₁]; field_simp; ring
      rw [h2eq, div_lt_iff₀ (by positivity)]; dsimp only [γ]; nlinarith
    exact max_lt h1 h2
  have hF_not : ¬ F.IsSchurStable := by
    rw [scalar_lqr_schurStable_iff (γ := γ) ⟨by norm_num [γ], by norm_num [γ]⟩]
    norm_num [γ]
  have hglf_not :
      ¬ IsGeneralizedLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ 2 (fun _ ↦ ![σ₁, σ₂]) V := by
    intro hglf
    have hcl := isLyapunovFunction_constructedLyapunov_normalized (g := fun x ↦ F *ᵥ x)
      (X := Set.univ) (M := 2) (σ := ![σ₁, σ₂]) (V := V) (by simp) (Set.mapsTo_univ _ _)
      (continuous_const.matrix_mulVec continuous_id).continuousOn hglf
    have hW_rad : Tendsto
        (constructedLyapunov (fun x ↦ F *ᵥ x) 2 (normalizedWeights 2 ![σ₁, σ₂]) V)
        (cocompact (Fin 1 → ℝ)) atTop := by
      have hV_rad : Tendsto V (cocompact (Fin 1 → ℝ)) atTop := by
        have hPγ_psd : (scalarDiscountedP γ).PosSemidef :=
          (isStabilizingDiscountedDARE_iff.mp
            (scalar_lqr_discounted_dare ⟨by norm_num [γ], by norm_num [γ]⟩)).1
        have hV_ge' : ∀ x : Fin 1 → ℝ, (1 / 10 : ℝ) * ‖x‖ ^ 2 ≤ V x := fun x ↦ by
          have hn : ‖x‖ = |x 0| := by simp [Pi.norm_def]
          have h1 : 0 ≤ x ⬝ᵥ (scalarDiscountedP γ *ᵥ x) := by
            simpa only [star_trivial] using hPγ_psd.dotProduct_mulVec_nonneg x
          have h2 : (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x)) = (1 / 10 : ℝ) * (x 0) ^ 2 := by
            simp [ϖ, S₀, Matrix.smul_mulVec, dotProduct, smul_eq_mul]; ring
          rw [hn, sq_abs]
          dsimp only [V]
          linarith
        refine tendsto_atTop_mono hV_ge' ?_
        exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          tendsto_norm_cocompact_atTop).const_mul_atTop (by norm_num)
      refine tendsto_constructedLyapunov_cocompact (by decide)
        (normalizedWeights_nonneg (by decide) (fun i ↦ by fin_cases i <;> norm_num [σ₁, σ₂])
          (by rw [Fin.sum_univ_two]; norm_num [σ₁, σ₂]))
        (sum_normalizedWeights (by decide) (by rw [Fin.sum_univ_two]; norm_num [σ₁, σ₂]))
        (fun y ↦ hglf.nonneg (Set.mem_univ y)) hV_rad
    have hgas := isDiscreteGloballyAsymptoticallyStable_of_isLyapunovFunction_radiallyUnbounded
      (by simp) (continuous_const.matrix_mulVec continuous_id) hcl hW_rad
    have hlim : Tendsto (fun k : ℕ ↦ (F ^ k) 0 0) atTop (𝓝 0) := by
      let e : Fin 1 → ℝ := fun _ ↦ 1
      have hconv := (Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff_norm.mp hgas).2 e
        (Set.mem_univ e)
      have hcomp : Tendsto (fun k : ℕ ↦ (F ^ k) *ᵥ e) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [sub_zero, show ∀ k, (fun x ↦ F *ᵥ x)^[k] e = (F ^ k) *ᵥ e from fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.mulVec_mulVec]]
          using hconv
      have hpi : Tendsto (fun k : ℕ ↦ ((F ^ k) *ᵥ e) 0) atTop (𝓝 0) :=
        (continuous_apply 0).continuousAt.tendsto.comp hcomp
      simpa [e, Matrix.mulVec, dotProduct] using hpi
    apply hF_not
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      fin_cases i; fin_cases j; exact hlim
  exact ⟨hlmi1, hlmi2, hcomp1, hcomp2, hγ_cond, hF_not, hglf_not⟩

/-- Even if the sign error on $S_{i+1}$ in Eq. (10b) is flipped to
$+S_{i+1}$, the decoupled future LMI remains impossible for stabilizable/detectable systems with
$Q = 0$ (such as $A = 0, B = 1, C = 0, R = 1$). -/
theorem errata_signFixedDecoupledLMI_infeasible
    {S₀ S₂ : Matrix (Fin 1) (Fin 1) ℝ} {ϖ : ℝ} {M : ℕ} {σ₂ : ℝ}
    (hS₂ : S₂.PosDef) :
    ¬ (-(signFixedDecoupledFutureLMI (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) S₀ S₂ ϖ M σ₂)).PosSemidef := by
  intro hpsd
  let z : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hnn : 0 ≤ z ⬝ᵥ ((-(signFixedDecoupledFutureLMI 0 1 0 1 S₀ S₂ ϖ M σ₂)) *ᵥ z) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
  have heval : z ⬝ᵥ (signFixedDecoupledFutureLMI 0 1 0 1 S₀ S₂ ϖ M σ₂ *ᵥ z) = S₂ 0 0 := by
    simp [z, signFixedDecoupledFutureLMI, Matrix.mulVec, dotProduct]
  have hs₂_pos : 0 < S₂ 0 0 := by
    let e : Fin 1 → ℝ := fun _ ↦ 1
    have he_ne : e ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [e] using congrFun h0 (0 : Fin 1))
    simpa [e, Matrix.mulVec, dotProduct] using posDef_quad_pos hS₂ he_ne
  rw [Matrix.neg_mulVec, dotProduct_neg, heval, neg_nonneg] at hnn
  linarith

end Erratum4PrintedLMI

/-! ### Erratum 5: Theorem 6.2 unbounded sublevel set and verifier boundary -/

section Erratum5SublevelAndVerifier

/-- **Counterexample to Theorem 6.2 without sublevel-set boundedness (`main.tex:689-692`)**:
for $V(x) = x^2 / (1 + x^4)$, $\rho = 1/10$, $M = 2$, constant uniform weights
$\sigma = (1, 1)$, and smooth dynamics $g(x) = (1/2 + \frac{3}{2} \frac{x^4}{10 + x^4}) x$,
all generalized sublevel residual hypotheses hold on $\mathcal{S} = \{x \mid V(x) \le 1/10\}$, yet
$4 \in \mathcal{S}$ diverges exponentially to $+\infty$. -/
theorem errata_unboundedSublevel_counterexample :
    let g : ℝ → ℝ := fun x ↦ ((1 / 2 : ℝ) + (3 / 2 : ℝ) * x ^ 4 / (10 + x ^ 4)) * x
    let V : ℝ → ℝ := fun x ↦ x ^ 2 / (1 + x ^ 4)
    let σ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
    Continuous g ∧ g 0 = 0 ∧
      Continuous V ∧ V 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → 0 < V x) ∧
      (∀ x ∈ sublevelSet V (1 / 10), (∀ i : Fin 2, (1 : ℝ) ≤ σ x i) ∧
        ((2 : ℕ) : ℝ) ≤ ∑ i : Fin 2, σ x i) ∧
      (∀ x ∈ sublevelSet V (1 / 10), generalizedResidual g 2 σ V (1 / 2) x ≤ 0) ∧
      ¬ (sublevelSet V (1 / 10) ⊆ Dynamics.discreteBasin g 0) := by
  intro g V σ
  have hg_cont : Continuous g :=
    (continuous_const.add ((continuous_const.mul (continuous_pow 4)).div
      ((continuous_const : Continuous fun _ : ℝ ↦ (10 : ℝ)).add (continuous_pow 4))
      fun x : ℝ ↦ (by positivity : (0 : ℝ) < 10 + x ^ 4).ne')).mul continuous_id
  have hV_cont : Continuous V :=
    (continuous_pow 2).div
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).add (continuous_pow 4))
      fun x : ℝ ↦ (by positivity : (0 : ℝ) < 1 + x ^ 4).ne'
  have hV_pos : ∀ x : ℝ, x ≠ 0 → 0 < V x := fun x hx ↦
    div_pos (sq_pos_of_ne_zero hx) (by positivity)
  have hstep : ∀ x ∈ sublevelSet V (1 / 10), V (g x) ≤ (1 / 2 : ℝ) * V x := by
    intro x hx
    rw [mem_sublevelSet_iff] at hx
    dsimp only [V] at hx
    have hx_div : x ^ 2 ≤ (1 / 10 : ℝ) * (1 + x ^ 4) :=
      (div_le_iff₀ (by positivity : 0 < 1 + x ^ 4)).mp hx
    have hx_quad : 10 * x ^ 2 ≤ 1 + x ^ 4 := by linarith
    have hsplit : x ^ 2 ≤ 1 / 9 ∨ 9 ≤ x ^ 2 := by
      have hfac : (9 * x ^ 2 - 1) * (x ^ 2 - 9) ≥ 0 := by nlinarith [sq_nonneg x]
      by_contra! h
      nlinarith
    set α := (1 / 2 : ℝ) + (3 / 2 : ℝ) * x ^ 4 / (10 + x ^ 4)
    have hden_pos : 0 < 10 + x ^ 4 := by positivity
    have hα_nn : 0 ≤ α := by positivity
    have hV_gx : V (g x) = (α ^ 2 * x ^ 2) / (1 + α ^ 4 * x ^ 4) := by
      dsimp only [V, g, α]
      ring
    have hV_x : (1 / 2 : ℝ) * V x = x ^ 2 / (2 * (1 + x ^ 4)) := by
      dsimp only [V]
      field_simp
    rw [hV_gx, hV_x, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases hsplit with hx_small | hx_large
    · have hx4_le : x ^ 4 ≤ 1 / 81 := by nlinarith [sq_nonneg x]
      have hα_le : α ≤ 3 / 5 := by
        dsimp only [α]
        have h : (3 / 2 : ℝ) * x ^ 4 / (10 + x ^ 4) ≤ 1 / 10 :=
          (div_le_iff₀ hden_pos).mpr (by linarith)
        linarith
      have hα2_le : α ^ 2 ≤ 9 / 25 := by nlinarith
      calc
        (α ^ 2 * x ^ 2) * (2 * (1 + x ^ 4))
            ≤ (9 / 25 * x ^ 2) * (2 * (1 + 1 / 81)) := by gcongr
        _ ≤ x ^ 2 := by nlinarith [sq_nonneg x]
        _ ≤ x ^ 2 * (1 + α ^ 4 * x ^ 4) :=
            le_mul_of_one_le_right (sq_nonneg x) (le_add_of_nonneg_right (by positivity))
    · have hx4_ge : 81 ≤ x ^ 4 := by nlinarith
      have hα_ge : 9 / 5 ≤ α := by
        dsimp only [α]
        have h : (13 / 10 : ℝ) ≤ (3 / 2 : ℝ) * x ^ 4 / (10 + x ^ 4) :=
          (le_div_iff₀ hden_pos).mpr (by linarith)
        linarith
      have hα_le2 : α ≤ 2 := by
        dsimp only [α]
        have h : (3 / 2 : ℝ) * x ^ 4 / (10 + x ^ 4) ≤ 3 / 2 :=
          (div_le_iff₀ hden_pos).mpr (by linarith)
        linarith
      have hα2_ge : 81 / 25 ≤ α ^ 2 := by nlinarith
      have hpoly : 2 * α ^ 2 - 1 ≤ α ^ 2 * (α ^ 2 - 2) * x ^ 4 := by
        have h1 : (81 / 25 : ℝ) * (31 / 25) ≤ α ^ 2 * (α ^ 2 - 2) := by nlinarith
        have h2 : (81 / 25 : ℝ) * (31 / 25) * 81 ≤ α ^ 2 * (α ^ 2 - 2) * x ^ 4 := by nlinarith
        nlinarith
      have hdiff : (α ^ 2 * x ^ 2) * (2 * (1 + x ^ 4)) - x ^ 2 * (1 + α ^ 4 * x ^ 4) =
          x ^ 2 * ((2 * α ^ 2 - 1) - α ^ 2 * (α ^ 2 - 2) * x ^ 4) := by ring
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr hpoly)]
  have hres : ∀ x ∈ sublevelSet V (1 / 10), generalizedResidual g 2 σ V (1 / 2) x ≤ 0 := by
    intro x hx
    have hV_nn : 0 ≤ V x := div_nonneg (sq_nonneg x) (by positivity)
    have h1 : V (g x) ≤ (1 / 2 : ℝ) * V x := hstep x hx
    have hgx_mem : g x ∈ sublevelSet V (1 / 10) := by
      rw [mem_sublevelSet_iff] at hx ⊢
      linarith
    have h2 : V (g (g x)) ≤ (1 / 2 : ℝ) * V (g x) := hstep (g x) hgx_mem
    rw [generalizedResidual_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Function.iterate_succ_apply',
      Function.iterate_zero_apply, σ, one_mul, Nat.cast_ofNat]
    linarith
  refine ⟨hg_cont, by simp [g], hV_cont, by simp [V], hV_pos,
    fun _ _ ↦ ⟨fun _ ↦ le_rfl, by simp [σ]⟩, hres, ?_⟩
  intro hsub
  have h4_mem : (4 : ℝ) ∈ sublevelSet V (1 / 10) := by
    rw [mem_sublevelSet_iff]
    norm_num [V]
  have hlim : Tendsto (fun k : ℕ ↦ g^[k] 4) atTop (𝓝 0) := by
    have h := hsub h4_mem
    rwa [Dynamics.discreteBasin_def] at h
  have hgrow : ∀ k : ℕ, 4 ≤ g^[k] 4 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk2 : 16 ≤ (g^[k] 4) ^ 2 := by nlinarith
      have hk4 : 256 ≤ (g^[k] 4) ^ 4 := by nlinarith
      have hden : 0 < 10 + (g^[k] 4) ^ 4 := by positivity
      have hfrac : (1 : ℝ) ≤ (1 / 2 : ℝ) + (3 / 2 : ℝ) * (g^[k] 4) ^ 4 / (10 + (g^[k] 4) ^ 4) := by
        have h : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * (g^[k] 4) ^ 4 / (10 + (g^[k] 4) ^ 4) :=
          (le_div_iff₀ hden).mpr (by linarith)
        linarith
      calc
        (4 : ℝ) ≤ 1 * g^[k] 4 := by linarith
        _ ≤ ((1 / 2 : ℝ) + (3 / 2 : ℝ) * (g^[k] 4) ^ 4 / (10 + (g^[k] 4) ^ 4)) * g^[k] 4 :=
          mul_le_mul_of_nonneg_right hfrac (by linarith)
  have hle0 : (4 : ℝ) ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hgrow)
  linarith

/-- **Closed vs. strict sublevel boundary in the formal verifier condition (`main.tex:758, 766`)**:
under the non-strict disjunction $V(x) \ge \rho$ in Eq. (20), a continuous
positive-definite Lyapunov candidate with a plateau at height $\rho$ inside $X$ can satisfy
`verifierCondition` everywhere on $X$ while $X \cap \mathcal{S}$ contains fixed points outside the
region of attraction (unlike the strict sublevel $\{x \in X \mid V(x) < \rho\}$). -/
theorem errata_verifierClosedSublevel_counterexample :
    let X : Set ℝ := Set.Icc (-3) 3
    let V : ℝ → ℝ := fun x ↦ min (x ^ 2) 1 + max (|x| - 2) 0
    let g : ℝ → ℝ :=
      fun x ↦ if 1 ≤ x then (3 * x - 2) / 2 else if x ≤ -1 then (3 * x + 2) / 2 else x / 2
    Continuous g ∧ g 0 = 0 ∧ Continuous V ∧ V 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → 0 < V x) ∧
      verifierCondition g X 1 (fun _ _ ↦ 1) V (1 / 2) 1 ∧
      ¬ (X ∩ sublevelSet V 1 ⊆ Dynamics.discreteBasin g 0) := by
  intro X V g
  have hg_cont : Continuous g := by
    have hg_eq : g = fun x : ℝ ↦ x / 2 + max (x - 1) 0 - max (-1 - x) 0 := by
      ext x
      by_cases h1 : 1 ≤ x
      · have h2 : ¬ x ≤ -1 := by linarith
        simp [g, h1, max_eq_right (by linarith : -1 - x ≤ 0)]
        ring
      · by_cases h2 : x ≤ -1
        · simp [g, h1, h2, max_eq_right (by linarith : x - 1 ≤ 0)]
          ring
        · simp [g, h1, h2, max_eq_right (by linarith : x - 1 ≤ 0),
            max_eq_right (by linarith : -1 - x ≤ 0)]
    rw [hg_eq]
    exact ((continuous_id.div_const 2).add ((continuous_id.sub continuous_const).max
      continuous_const)).sub ((continuous_const.sub continuous_id).max continuous_const)
  have hV_cont : Continuous V :=
    ((continuous_pow 2).min continuous_const).add
      ((continuous_abs.sub continuous_const).max continuous_const)
  have hV_pos : ∀ x : ℝ, x ≠ 0 → 0 < V x := fun x hx ↦ by
    have hmin : 0 < min (x ^ 2) 1 := lt_min (sq_pos_of_ne_zero hx) zero_lt_one
    have hmax : 0 ≤ max (|x| - 2) 0 := le_max_right _ _
    dsimp only [V]; linarith
  have hver : verifierCondition g X 1 (fun _ _ ↦ 1) V (1 / 2) 1 := by
    rw [verifierCondition_iff]
    intro x hx
    by_cases hx1 : |x| < 1
    · left
      have hnot1 : ¬ 1 ≤ x := by linarith [(abs_lt.mp hx1).2]
      have hnot2 : ¬ x ≤ -1 := by linarith [(abs_lt.mp hx1).1]
      have hgx : g x = x / 2 := by simp [g, hnot1, hnot2]
      have hgx_mem : g x ∈ X := by
        rw [hgx, Set.mem_Icc]; constructor <;> linarith [(abs_lt.mp hx1).1, (abs_lt.mp hx1).2]
      have hgx_sq : (x / 2) ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hx1).1, (abs_lt.mp hx1).2]
      have hx_sq : x ^ 2 ≤ 1 := by nlinarith [(abs_lt.mp hx1).1, (abs_lt.mp hx1).2]
      have hgx_abs : |x / 2| ≤ 2 := by rw [abs_div, abs_two]; linarith
      have hx_abs : |x| ≤ 2 := by linarith
      have hV_gx : V (g x) = x ^ 2 / 4 := by
        dsimp only [V]; rw [hgx, min_eq_left hgx_sq, max_eq_right (by linarith)]; ring
      have hV_x : V x = x ^ 2 := by
        dsimp only [V]; rw [min_eq_left hx_sq, max_eq_right (by linarith)]; ring
      refine ⟨?_, fun i ↦ by fin_cases i; simpa using hgx_mem⟩
      rw [generalizedResidual_apply, Fin.sum_univ_one, Fin.val_zero, zero_add,
        Function.iterate_one, one_mul, Nat.cast_one, div_one, hV_gx, hV_x]
      nlinarith [sq_nonneg x]
    · right
      have hge1 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, not_lt.mp hx1]
      have hmin : min (x ^ 2) 1 = 1 := min_eq_right hge1
      have hmax : 0 ≤ max (|x| - 2) 0 := le_max_right _ _
      dsimp only [V]; linarith
  refine ⟨hg_cont, by norm_num [g], hV_cont, by norm_num [V], hV_pos, hver, ?_⟩
  intro hsub
  have h2_mem : (2 : ℝ) ∈ X ∩ sublevelSet V 1 := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_sublevelSet_iff]
    norm_num [V]
  have hlim : Tendsto (fun k : ℕ ↦ g^[k] 2) atTop (𝓝 0) := by
    have h := hsub h2_mem
    rwa [Dynamics.discreteBasin_def] at h
  have hfix : ∀ k : ℕ, g^[k] 2 = 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; norm_num [g]
  have heq : (2 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) (hlim.congr fun k ↦ hfix k)
  norm_num at heq

/-! ### Joint non-vacuity witness for GeneralizedLyapunov theorems -/

/-- Joint non-vacuity witness on `nonMonotonicTwoStepMap`: instantiates global asymptotic stability,
global exponential stability, closed-loop locally Lipschitz policy stability (asymptotic and local
exponential via Remark A.1), and explicit classical Lyapunov construction (`constructedLyapunov`)
simultaneously on a genuinely non-monotonic 2D system. -/
theorem nonMonotonicTwoStepMap_generalizedStability_witness :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let σ : Fin 2 → ℝ := ![(1 / 5 : ℝ), 9 / 5]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ nonMonotonicTwoStepMap x + u
    let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (closedLoopMap f π) 0 ∧
      IsDiscreteExponentiallyStableIn (closedLoopMap f π) Set.univ 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn nonMonotonicTwoStepMap Set.univ 0 ∧
      IsDiscreteGloballyExponentiallyStable nonMonotonicTwoStepMap 0 ∧
      IsLyapunovFunction nonMonotonicTwoStepMap Set.univ
        (constructedLyapunov nonMonotonicTwoStepMap 2 (normalizedWeights 2 σ) V) := by
  intro V σ f π
  have hg_cont : Continuous nonMonotonicTwoStepMap := by
    rw [nonMonotonicTwoStepMap_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
    · exact continuous_const.mul ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
  have hg0 : nonMonotonicTwoStepMap 0 = 0 := by
    ext i; fin_cases i <;> simp [nonMonotonicTwoStepMap_apply]
  have hcl_eq : closedLoopMap f π = nonMonotonicTwoStepMap := by
    ext x i
    rw [closedLoopMap_apply]
    simp [f, π]
  have hf_lip : LocallyLipschitzOn (Set.univ ×ˢ Set.univ) (Function.uncurry f) :=
    nonMonotonicPlant_locallyLipschitzOn
  have hπ_lip : LipschitzOnWith 0 π Set.univ := fun _ _ _ _ ↦ by simp [π]
  have hglf := isGeneralizedLyapunovFunction_nonMonotonicTwoStepMap
  have hloc := isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction
    isOpen_univ (Set.mem_univ 0) hf_lip (Set.mapsTo_univ _ _) hπ_lip (Set.mapsTo_univ _ _)
    rfl (by simp [f]) (by rwa [hcl_eq])
  have hdec_lin : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∑ i : Fin 2, σ i * V (nonMonotonicTwoStepMap^[i.1 + 1] x)) / ((2 : ℕ) : ℝ) -
        V x ≤ -(3 / 8 : ℝ) * V x := by
    intro x
    have h := show generalizedResidual nonMonotonicTwoStepMap 2 (fun _ ↦ σ) V (3 / 8) x ≤ 0 by
      rw [generalizedResidual_apply, Fin.sum_univ_two]
      have h1 : V (nonMonotonicTwoStepMap^[(0 : Fin 2).1 + 1] x) =
          4 * x.ofLp 1 ^ 2 + (1 / 16 : ℝ) * x.ofLp 0 ^ 2 := by
        rw [Fin.val_zero, zero_add, Function.iterate_one]
        simp [V, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, nonMonotonicTwoStepMap_apply,
          Real.norm_eq_abs, sq_abs]
        ring
      have h2 : V (nonMonotonicTwoStepMap^[(1 : Fin 2).1 + 1] x) =
          (1 / 4 : ℝ) * x.ofLp 0 ^ 2 + (1 / 4 : ℝ) * x.ofLp 1 ^ 2 := by
        rw [Fin.val_one, Function.iterate_succ_apply', Function.iterate_one]
        simp [V, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, nonMonotonicTwoStepMap_apply,
          Real.norm_eq_abs, sq_abs]
        ring
      rw [h1, h2]
      simp only [V, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, σ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, Nat.cast_ofNat]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    rw [generalizedResidual_apply] at h
    linarith
  have hloc_exp := isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay
    (M := 2) (σ := fun _ ↦ σ) (V := V) (β₁ := 1) (β₂ := 1) (p := 2)
    isOpen_univ (Set.mem_univ 0) hf_lip (Set.mapsTo_univ _ _) hπ_lip (Set.mapsTo_univ _ _)
    rfl (by simp [f]) (by decide : 0 < 2) zero_lt_one zero_lt_one (by norm_num)
    (fun x _ ↦ ⟨by simp [V], by simp [V]⟩)
    (fun _ _ ↦ ⟨fun i ↦ by fin_cases i <;> norm_num [σ],
      by rw [Fin.sum_univ_two]; norm_num [σ]⟩)
    ⟨3 / 8, by norm_num, fun x _ ↦ by rw [hcl_eq]; exact hdec_lin x⟩
  have hrad : Tendsto V (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
  have hgas :=
    isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded
      hg0 hg_cont hglf hrad
  have hL_glob :
      ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖nonMonotonicTwoStepMap x‖ ≤ L * ‖x‖ := by
    refine ⟨2, fun x ↦ ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖x‖)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [nonMonotonicTwoStepMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hexp := isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay
    (g := nonMonotonicTwoStepMap) (M := 2) (σ := fun _ ↦ σ) (V := V)
    (β₁ := 1) (β₂ := 1) (p := 2) hL_glob (by decide) zero_lt_one zero_lt_one (by norm_num)
    (fun x ↦ ⟨by simp [V], by simp [V]⟩)
    (fun _ ↦ ⟨fun i ↦ by fin_cases i <;> norm_num [σ],
      by rw [Fin.sum_univ_two]; norm_num [σ]⟩)
    ⟨3 / 8, by norm_num, hdec_lin⟩
  have hW := isLyapunovFunction_constructedLyapunov_normalized hg0 (Set.mapsTo_univ _ _)
    hg_cont.continuousOn hglf
  exact ⟨hloc, hloc_exp, hgas, hexp, hW⟩

end Erratum5SublevelAndVerifier

end Papers.arxiv_2505_10947
