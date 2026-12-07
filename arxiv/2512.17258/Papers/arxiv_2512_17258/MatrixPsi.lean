module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Nobuaki Obata,
   Aditya Purwa Santika, "Quadratic Embedding Constants of Corona Graphs", arXiv:2512.17258,
   https://arxiv.org/abs/2512.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2512_17258.MatrixOmega

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Polynomial Clearing, Interlaced Zeros of $\omega_A$, $\psi_A$, and its Branch Inverse

This module develops the polynomial denominator clearing $p(\lambda) = p_0(\lambda)
\omega_A(\lambda)$, the interlacing of the $k_A$ real zeros of $\omega_A$ with the shifted main
eigenvalues $-\alpha - 2$, the sign dichotomy for the largest zero $\lambda_*$, and the analytic
and order-theoretic properties of $\psi_A(\lambda) = q(\lambda) / p(\lambda)$ and its rightmost
branch inverse $\psi_{A*}^{-1} : \mathbb{R} \to \mathrm{matrixCoronaRightBranch}(A)$ (covering
both $k_A \ge 1$ with $(\lambda_*, +\infty)$ and $k_A = 0$ with $\lambda_* = -\infty$ and domain
$\mathbb{R}$) for a real symmetric matrix $A \in M_\iota(\mathbb{R})$.

## Main declarations

- **Polynomial clearing of denominators**:
  `Papers.arxiv_2512_17258.matrixCoronaP0Poly`,
  `Papers.arxiv_2512_17258.matrixCoronaNumPoly`,
  `Papers.arxiv_2512_17258.matrixCoronaDenPoly`,
  `Papers.arxiv_2512_17258.eval_matrixCoronaDenPoly_eq_mul_matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.matrixCoronaDenPoly_natDegree`,
  `Papers.arxiv_2512_17258.matrixCoronaDenPoly_leadingCoeff`,
  `Papers.arxiv_2512_17258.matrixCoronaOmegaZeroSet_eq_eval_matrixCoronaDenPoly_zero`.
- **Interlacing of zeros & largest zero $\lambda_*$**:
  `Papers.arxiv_2512_17258.matrixCoronaOmegaZero`,
  `Papers.arxiv_2512_17258.strictAnti_matrixCoronaOmegaZero`,
  `Papers.arxiv_2512_17258.existsUnique_mem_Ioo_matrixCoronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.ncard_matrixCoronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStar`,
  `Papers.arxiv_2512_17258.isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStarEReal`.
- **$\psi_A$ & rightmost branch inverse $\psi_{A*}^{-1}$**:
  `Papers.arxiv_2512_17258.matrixCoronaPsi`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_eq_div_matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaPsi`,
  `Papers.arxiv_2512_17258.deriv_matrixCoronaPsi_pos`,
  `Papers.arxiv_2512_17258.matrixCoronaRightBranch`,
  `Papers.arxiv_2512_17258.bijOn_matrixCoronaPsi_Ioi`,
  `Papers.arxiv_2512_17258.bijOn_matrixCoronaPsi_matrixCoronaRightBranch`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv`,
`Papers.arxiv_2512_17258.matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.strictMono_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.tendsto_coe_matrixCoronaPsiInv_atBot`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsiInv_atTop_all`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_zero_of_nonempty`,
  `Papers.arxiv_2512_17258.isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_eq_sSup_all`.
- **Domain benchmark witnesses**:
  `Papers.arxiv_2512_17258.one_le_matrixMainOtherCount_pathGraph_three`,
  `Papers.arxiv_2512_17258.negAllOnesFinTwo`,
  `Papers.arxiv_2512_17258.matrixMainOtherCount_negAllOnesFinTwo`.

## Source correspondence

Corresponds to Section 3 (Subsection 3.2 lines 918–1150 and Subsection 3.3 lines 1153–1318) of
`FBOS_QEC_CoronaGraph_20251219.tex`:
- `\label{03eqn:omega(lambda) as rational function}`:
  `Papers.arxiv_2512_17258.matrixCoronaP0Poly`,
  `Papers.arxiv_2512_17258.matrixCoronaDenPoly`,
  `Papers.arxiv_2512_17258.matrixCoronaDenPoly_natDegree`,
  `Papers.arxiv_2512_17258.matrixCoronaDenPoly_leadingCoeff`,
  `Papers.arxiv_2512_17258.eval_matrixCoronaDenPoly_eq_mul_matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.matrixCoronaOmegaZeroSet_eq_eval_matrixCoronaDenPoly_zero`.
- `\label{03lem:zeroes of omega(lambda) (1)}`, and
  `\label{03eqn:max zero lambda*}`:
  `Papers.arxiv_2512_17258.existsUnique_matrixCoronaOmegaZeroSet_of_neg_two_notMem`,
  `Papers.arxiv_2512_17258.existsUnique_matrixCoronaOmegaZeroSet_of_neg_two_mem`,
  `Papers.arxiv_2512_17258.existsUnique_mem_Ioo_matrixCoronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero`,
  `Papers.arxiv_2512_17258.ncard_matrixCoronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStar`,
  `Papers.arxiv_2512_17258.isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStar_mem_Ioo`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStar_lt_zero_of_neg_two_le_sInf`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStar_pos_of_sInf_lt_neg_two`.
- `\label{03eqn:def of psi(lambda) original}`, and
  Remark 3.8 (`lines 1312–1317`):
  `Papers.arxiv_2512_17258.matrixCoronaPsi`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_eq_div_matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_zero`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_neg_sub_two`,
  `Papers.arxiv_2512_17258.tendsto_div_matrixCoronaOmega_nhdsNE_neg_sub_two`,
  `Papers.arxiv_2512_17258.continuousOn_matrixCoronaPsi`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaPsi`,
  `Papers.arxiv_2512_17258.deriv_matrixCoronaPsi_pos`,
  `Papers.arxiv_2512_17258.strictMonoOn_matrixCoronaPsi_of_convex`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsi_atTop`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsi_atBot`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsi_nhdsGT_atBot`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsi_nhdsLT_atTop`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStarEReal`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStarEReal_eq_bot_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStarEReal_eq_coe_of_one_le`,
  `Papers.arxiv_2512_17258.matrixCoronaRightBranch`,
  `Papers.arxiv_2512_17258.matrixCoronaOmegaZeroSet_eq_empty_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.matrixCoronaRightBranch_eq_univ_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.matrixCoronaRightBranch_eq_Ioi`,
  `Papers.arxiv_2512_17258.bijOn_matrixCoronaPsi_Ioi`,
  `Papers.arxiv_2512_17258.bijOn_matrixCoronaPsi_matrixCoronaRightBranch`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_eq_invFunOn_Ioi`,
`Papers.arxiv_2512_17258.matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsiInv_atBot_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.mem_matrixCoronaRightBranch_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.matrixCoronaLambdaStar_lt_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.matrixCoronaPsi_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_matrixCoronaPsi`,
  `Papers.arxiv_2512_17258.strictMono_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.strictMono_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsiInv_atBot`,
  `Papers.arxiv_2512_17258.tendsto_coe_matrixCoronaPsiInv_atBot`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsiInv_atTop`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaPsiInv_atTop_all`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_zero`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_zero_of_nonempty`,
  `Papers.arxiv_2512_17258.isGreatest_notMem_and_matrixCoronaPsi_eq_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv`,
  `Papers.arxiv_2512_17258.isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv_all`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_eq_sSup`,
  `Papers.arxiv_2512_17258.matrixCoronaPsiInv_eq_sSup_all`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_17258

open Filter Polynomial Set Matrix SimpleGraph
open scoped Matrix Topology

/-! ### 1. Polynomial Clearing of Denominators -/

section BasePolys

variable {ι : Type*} [Fintype ι]

/-- The monic denominator product $p_0(\lambda) =
\prod_{\alpha \in \mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}} (\lambda + \alpha + 2)$. -/
noncomputable def matrixCoronaP0Poly (A : Matrix ι ι ℝ) : ℝ[X] :=
  ∏ α ∈ matrixMainOtherFinset A, (X + C (α + 2))

theorem matrixCoronaP0Poly_def (A : Matrix ι ι ℝ) :
    matrixCoronaP0Poly A = ∏ α ∈ matrixMainOtherFinset A, (X + C (α + 2)) := by rfl

theorem matrixCoronaP0Poly_monic (A : Matrix ι ι ℝ) : (matrixCoronaP0Poly A).Monic :=
  monic_prod_of_monic _ _ fun α _ ↦ monic_X_add_C (α + 2)

theorem matrixCoronaP0Poly_ne_zero (A : Matrix ι ι ℝ) : matrixCoronaP0Poly A ≠ 0 :=
  (matrixCoronaP0Poly_monic A).ne_zero

@[simp]
theorem matrixCoronaP0Poly_natDegree (A : Matrix ι ι ℝ) :
    (matrixCoronaP0Poly A).natDegree = matrixMainOtherCount A := by
  rw [matrixCoronaP0Poly_def,
    natDegree_prod_of_monic _ _ fun α _ ↦ monic_X_add_C (α + 2)]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
    card_matrixMainOtherFinset]

@[simp]
theorem eval_matrixCoronaP0Poly (A : Matrix ι ι ℝ) (lam : ℝ) :
    (matrixCoronaP0Poly A).eval lam = ∏ α ∈ matrixMainOtherFinset A, (α + 2 + lam) := by
  rw [matrixCoronaP0Poly_def, eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp [add_comm]

theorem eval_matrixCoronaP0Poly_eq_zero_iff (A : Matrix ι ι ℝ) (lam : ℝ) :
    (matrixCoronaP0Poly A).eval lam = 0 ↔ lam ∈ matrixCoronaOmegaPoles A := by
  rw [eval_matrixCoronaP0Poly, Finset.prod_eq_zero_iff, matrixCoronaOmegaPoles_def, mem_image]
  refine exists_congr fun α ↦ ?_
  rw [mem_matrixMainOtherFinset_iff, Set.mem_sdiff, mem_singleton_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The cleared numerator polynomial $q(\lambda) = \lambda p_0(\lambda)$ of $\psi_A$. -/
noncomputable def matrixCoronaNumPoly (A : Matrix ι ι ℝ) : ℝ[X] :=
  X * matrixCoronaP0Poly A

theorem matrixCoronaNumPoly_def (A : Matrix ι ι ℝ) :
    matrixCoronaNumPoly A = X * matrixCoronaP0Poly A := by rfl

@[simp]
theorem eval_matrixCoronaNumPoly (A : Matrix ι ι ℝ) (lam : ℝ) :
    (matrixCoronaNumPoly A).eval lam = lam * (matrixCoronaP0Poly A).eval lam := by
  simp [matrixCoronaNumPoly_def]

theorem eval_matrixCoronaNumPoly_zero (A : Matrix ι ι ℝ) :
    (matrixCoronaNumPoly A).eval 0 = 0 := by simp

theorem eval_matrixCoronaNumPoly_neg_sub_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A \ {-2}) :
    (matrixCoronaNumPoly A).eval (-α - 2) = 0 := by
  rw [eval_matrixCoronaNumPoly,
    (eval_matrixCoronaP0Poly_eq_zero_iff A (-α - 2)).mpr
      ((neg_sub_two_mem_matrixCoronaOmegaPoles_iff A α).mpr ⟨hα.1, hα.2⟩),
    mul_zero]

/-- Derivative of `matrixCoronaNumPoly A` evaluated at a pole $-\alpha - 2$ of $\omega_A$. -/
theorem eval_derivative_matrixCoronaNumPoly_neg_sub_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A \ {-2}) :
    (matrixCoronaNumPoly A).derivative.eval (-α - 2) =
      (-α - 2) * ∏ β ∈ (matrixMainOtherFinset A).erase α, (β - α) := by
  have hmem : α ∈ matrixMainOtherFinset A := (mem_matrixMainOtherFinset_iff A α).mpr ⟨hα.1, hα.2⟩
  let Q : ℝ[X] := X * ∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2))
  have hfac : matrixCoronaNumPoly A = (X + C (α + 2)) * Q := by
    rw [matrixCoronaNumPoly_def, matrixCoronaP0Poly_def, ← Finset.mul_prod_erase _ _ hmem]
    ring
  rw [hfac, derivative_mul, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  simp only [Q, eval_add, eval_mul, eval_X, eval_C, eval_prod,
    show (-α - 2) + (α + 2) = 0 by ring, zero_mul, add_zero]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by ring)

private lemma monic_and_natDegree_X_mul_erase (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainOtherFinset A) :
    (X * ∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2))).Monic ∧
      (X * ∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2))).natDegree =
        matrixMainOtherCount A := by
  have hmon : (∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2))).Monic :=
    monic_prod_of_monic _ _ fun β _ ↦ monic_X_add_C (β + 2)
  refine ⟨monic_X.mul hmon, ?_⟩
  rw [natDegree_mul X_ne_zero hmon.ne_zero, natDegree_X,
    natDegree_prod_of_monic _ _ fun β _ ↦ monic_X_add_C (β + 2)]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard := Finset.card_erase_of_mem hα
  rw [card_matrixMainOtherFinset] at hcard
  have hpos := card_matrixMainOtherFinset A ▸ Finset.card_pos.mpr ⟨α, hα⟩
  omega

private lemma disjoint_Ioo_matrixCoronaOmegaPoles (A : Matrix ι ι ℝ)
    (i : Fin (matrixMainOtherCount A)) :
    Disjoint (Set.Ioo (-matrixMainAugOrderEmb A i.succ - 2)
      (-matrixMainAugOrderEmb A i.castSucc - 2)) (matrixCoronaOmegaPoles A) := by
  refine disjoint_left.mpr fun lam hI hp ↦ ?_
  rw [matrixCoronaOmegaPoles_def] at hp
  rcases hp with ⟨β, hβ, rfl⟩
  rcases (range_matrixMainAugOrderEmb A ▸ Or.inl hβ.1 :
      β ∈ range (matrixMainAugOrderEmb A)) with ⟨j, rfl⟩
  have hj1 : i.castSucc < j := (matrixMainAugOrderEmb A).lt_iff_lt.mp (by linarith [hI.2])
  have hj2 : j < i.succ := (matrixMainAugOrderEmb A).lt_iff_lt.mp (by linarith [hI.1])
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj1 hj2
  omega

private lemma nonempty_of_one_le_matrixMainOtherCount {A : Matrix ι ι ℝ}
    (hk : 1 ≤ matrixMainOtherCount A) : Nonempty ι := by
  obtain ⟨α, hα, _⟩ := (one_le_matrixMainOtherCount_iff_nonempty A).mp hk
  obtain ⟨v, _, _, hsum⟩ :=
    (isMatrixMainEigenvalue_def A α).mp ((mem_matrixMainEigenvalues_iff A α).mp hα)
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  exact hsum (by simp)

private lemma finite_matrixCoronaOmegaPoles (A : Matrix ι ι ℝ) :
    (matrixCoronaOmegaPoles A).Finite := by
  rw [matrixCoronaOmegaPoles_def]
  exact (finite_matrixMainEigenvalues A).sdiff.image _

end BasePolys

section DenPolyAndPsi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cleared-denominator polynomial $p(\lambda)$ satisfying
$p(\lambda) = p_0(\lambda) \omega_A(\lambda)$ away from `matrixCoronaOmegaPoles A`. -/
noncomputable def matrixCoronaDenPoly (A : Matrix ι ι ℝ) : ℝ[X] :=
  C (1 + projAllOnesSq A (-2)) * matrixCoronaP0Poly A +
    ∑ α ∈ matrixMainOtherFinset A,
      C (projAllOnesSq A α) * (X * ∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2)))

theorem matrixCoronaDenPoly_def (A : Matrix ι ι ℝ) :
    matrixCoronaDenPoly A =
      C (1 + projAllOnesSq A (-2)) * matrixCoronaP0Poly A +
        ∑ α ∈ matrixMainOtherFinset A,
          C (projAllOnesSq A α) *
            (X * ∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2))) := by rfl

/-- Exact value of `matrixCoronaDenPoly A` at a pole $-\alpha - 2$ of $\omega_A$. -/
theorem eval_matrixCoronaDenPoly_neg_sub_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A \ {-2}) :
    (matrixCoronaDenPoly A).eval (-α - 2) =
      projAllOnesSq A α * (-α - 2) * ∏ β ∈ (matrixMainOtherFinset A).erase α, (β - α) := by
  have hmem : α ∈ matrixMainOtherFinset A := (mem_matrixMainOtherFinset_iff A α).mpr ⟨hα.1, hα.2⟩
  have hp0 : (matrixCoronaP0Poly A).eval (-α - 2) = 0 :=
    (eval_matrixCoronaP0Poly_eq_zero_iff A (-α - 2)).mpr
      ((neg_sub_two_mem_matrixCoronaOmegaPoles_iff A α).mpr ⟨hα.1, hα.2⟩)
  rw [matrixCoronaDenPoly_def, eval_add, eval_mul, eval_C, hp0, mul_zero, zero_add,
    ← coe_evalRingHom, map_sum, Finset.sum_eq_single α]
  · simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, eval_prod, mul_assoc]
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by simp; ring))
  · intro α' _ hne
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hmem⟩) (by simp)]
    simp
  · exact fun hnot ↦ absurd hmem hnot

/-- The polynomial $p(\lambda)$ never vanishes on `matrixCoronaOmegaPoles A`. -/
theorem eval_matrixCoronaDenPoly_ne_zero_of_mem_matrixCoronaOmegaPoles (A : Matrix ι ι ℝ)
    {lam : ℝ} (hlam : lam ∈ matrixCoronaOmegaPoles A) :
    (matrixCoronaDenPoly A).eval lam ≠ 0 := by
  rw [matrixCoronaOmegaPoles_def] at hlam
  rcases hlam with ⟨α, hα, rfl⟩
  rw [eval_matrixCoronaDenPoly_neg_sub_two A hα]
  have hw := (mem_matrixMainEigenvalues_iff_projAllOnesSq_pos A α).mp hα.1
  have h1 : -α - 2 ≠ 0 := fun h0 ↦ hα.2 (by simp; linarith)
  have hprod : ∏ β ∈ (matrixMainOtherFinset A).erase α, (β - α) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hβ ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hβ).1
  exact mul_ne_zero (mul_ne_zero hw.ne' h1) hprod

/-- Rational identity $p(\lambda) = p_0(\lambda) \omega_A(\lambda)$ outside
`matrixCoronaOmegaPoles A`. -/
theorem eval_matrixCoronaDenPoly_eq_mul_matrixCoronaOmega (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    (matrixCoronaDenPoly A).eval lam =
      (matrixCoronaP0Poly A).eval lam * matrixCoronaOmega A lam := by
  rw [matrixCoronaDenPoly_def, matrixCoronaOmega_def, mul_add, eval_add, eval_mul, eval_C,
    mul_comm ((matrixCoronaP0Poly A).eval lam), ← coe_evalRingHom, map_sum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun α hα ↦ ?_)
  have hne := add_two_add_ne_zero_of_notMem_matrixCoronaOmegaPoles A hlam hα
  have hp0 : (matrixCoronaP0Poly A).eval lam =
      (α + 2 + lam) * ∏ β ∈ (matrixMainOtherFinset A).erase α, (β + 2 + lam) := by
    rw [eval_matrixCoronaP0Poly, ← Finset.mul_prod_erase _ _ hα]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, eval_prod, eval_add]
  rw [Finset.prod_congr rfl (fun β (_ : β ∈ (matrixMainOtherFinset A).erase α) ↦
    show lam + (β + 2) = β + 2 + lam by ring), hp0]
  field_simp [hne]

/-- For symmetric $A$, the coefficient of $\lambda^{k_A}$ in `matrixCoronaDenPoly A` is
$|\iota| + 1$. -/
theorem coeff_matrixCoronaDenPoly_matrixMainOtherCount {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matrixCoronaDenPoly A).coeff (matrixMainOtherCount A) = (Fintype.card ι : ℝ) + 1 := by
  rw [matrixCoronaDenPoly_def, coeff_add, coeff_C_mul, ← matrixCoronaP0Poly_natDegree A,
    (matrixCoronaP0Poly_monic A).coeff_natDegree, mul_one, matrixCoronaP0Poly_natDegree A,
    ← lcoeff_apply, map_sum]
  have hsum : ∑ α ∈ matrixMainOtherFinset A, (lcoeff ℝ (matrixMainOtherCount A))
      (C (projAllOnesSq A α) *
        (X * ∏ β ∈ (matrixMainOtherFinset A).erase α, (X + C (β + 2)))) =
      ∑ α ∈ matrixMainOtherFinset A, projAllOnesSq A α := Finset.sum_congr rfl fun α hα ↦ by
    obtain ⟨hm, hd⟩ := monic_and_natDegree_X_mul_erase A hα
    rw [lcoeff_apply, coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one]
  rw [hsum, one_add_projAllOnesSq_add_sum_other hA]

/-- For a real symmetric matrix $A$, `matrixCoronaDenPoly A` has degree $k_A$. -/
theorem matrixCoronaDenPoly_natDegree {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matrixCoronaDenPoly A).natDegree = matrixMainOtherCount A := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [matrixCoronaDenPoly_def]
    refine natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (matrixCoronaP0Poly_natDegree A).le)
      (natDegree_sum_le_of_forall_le _ _ fun α hα ↦
        (natDegree_C_mul_le _ _).trans (monic_and_natDegree_X_mul_erase A hα).2.le)
  · rw [coeff_matrixCoronaDenPoly_matrixMainOtherCount hA]
    positivity

/-- For a real symmetric matrix $A$, `matrixCoronaDenPoly A` has leading coefficient
$|\iota| + 1$. -/
theorem matrixCoronaDenPoly_leadingCoeff {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matrixCoronaDenPoly A).leadingCoeff = (Fintype.card ι : ℝ) + 1 := by
  rw [leadingCoeff, matrixCoronaDenPoly_natDegree hA,
    coeff_matrixCoronaDenPoly_matrixMainOtherCount hA]

theorem matrixCoronaDenPoly_leadingCoeff_pos {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    0 < (matrixCoronaDenPoly A).leadingCoeff := by
  rw [matrixCoronaDenPoly_leadingCoeff hA]
  positivity

theorem matrixCoronaDenPoly_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    matrixCoronaDenPoly A ≠ 0 :=
  leadingCoeff_ne_zero.mp (matrixCoronaDenPoly_leadingCoeff_pos hA).ne'

/-- Zero-set characterization
`matrixCoronaOmegaZeroSet A = {lam | (matrixCoronaDenPoly A).eval lam = 0}`. -/
theorem mem_matrixCoronaOmegaZeroSet_iff_eval_matrixCoronaDenPoly_eq_zero (A : Matrix ι ι ℝ)
    (lam : ℝ) : lam ∈ matrixCoronaOmegaZeroSet A ↔ (matrixCoronaDenPoly A).eval lam = 0 := by
  refine ⟨fun h ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨hnp, h0⟩ := (mem_matrixCoronaOmegaZeroSet_iff A lam).mp h
    rw [eval_matrixCoronaDenPoly_eq_mul_matrixCoronaOmega A hnp, h0, mul_zero]
  · have hnp : lam ∉ matrixCoronaOmegaPoles A := fun hmem ↦
      eval_matrixCoronaDenPoly_ne_zero_of_mem_matrixCoronaOmegaPoles A hmem hp
    rw [eval_matrixCoronaDenPoly_eq_mul_matrixCoronaOmega A hnp] at hp
    exact (mem_matrixCoronaOmegaZeroSet_iff A lam).mpr ⟨hnp,
      (mul_eq_zero.mp hp).resolve_left (mt (eval_matrixCoronaP0Poly_eq_zero_iff A lam).mp hnp)⟩

theorem matrixCoronaOmegaZeroSet_eq_eval_matrixCoronaDenPoly_zero (A : Matrix ι ι ℝ) :
    matrixCoronaOmegaZeroSet A = {lam : ℝ | (matrixCoronaDenPoly A).eval lam = 0} :=
  Set.ext (mem_matrixCoronaOmegaZeroSet_iff_eval_matrixCoronaDenPoly_eq_zero A)

theorem mem_matrixCoronaOmegaZeroSet_iff_mem_roots_matrixCoronaDenPoly {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (lam : ℝ) :
    lam ∈ matrixCoronaOmegaZeroSet A ↔ lam ∈ (matrixCoronaDenPoly A).roots.toFinset := by
  rw [mem_matrixCoronaOmegaZeroSet_iff_eval_matrixCoronaDenPoly_eq_zero, Multiset.mem_toFinset,
    mem_roots (matrixCoronaDenPoly_ne_zero hA), IsRoot.def]

theorem finite_matrixCoronaOmegaZeroSet {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matrixCoronaOmegaZeroSet A).Finite :=
  (matrixCoronaDenPoly A).roots.toFinset.finite_toSet.subset fun lam h ↦ by
    simpa using (mem_matrixCoronaOmegaZeroSet_iff_mem_roots_matrixCoronaDenPoly hA lam).mp h

/-! ### 2. Interlacing of Real Zeros of $\omega_A$ and the Largest Zero $\lambda_*$ -/

private lemma exists_zero_in_Ioo_of_neg_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (ha : ∀ᶠ x in 𝓝[>] a, f x < 0)
    (hb : ∀ᶠ x in 𝓝[<] b, 0 < f x) : ∃ z ∈ Set.Ioo a b, f z = 0 := by
  obtain ⟨x₁, hx₁I, hx₁⟩ := (ha.and (Ioo_mem_nhdsGT (show a < (a + b) / 2 by linarith))).exists
  obtain ⟨x₂, hx₂I, hx₂⟩ := (hb.and (Ioo_mem_nhdsLT (show (a + b) / 2 < b by linarith))).exists
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := fun _ hx ↦ ⟨hx₁.1.trans_le hx.1, hx.2.trans_lt hx₂.2⟩
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (by linarith [hx₁.2, hx₂.1])
    (hcont.mono hsub) ⟨hx₁I.le, hx₂I.le⟩
  exact ⟨z, hsub hz, hfz⟩

private lemma exists_mem_Ioo_matrixCoronaOmegaZeroSet (A : Matrix ι ι ℝ)
    (i : Fin (matrixMainOtherCount A)) :
    ∃ lam ∈ Set.Ioo (-matrixMainAugOrderEmb A i.succ - 2)
      (-matrixMainAugOrderEmb A i.castSucc - 2), lam ∈ matrixCoronaOmegaZeroSet A := by
  let α₁ := matrixMainAugOrderEmb A i.castSucc
  let α₂ := matrixMainAugOrderEmb A i.succ
  have hα_lt : α₁ < α₂ := (matrixMainAugOrderEmb A).strictMono Fin.castSucc_lt_succ
  have hdisj := disjoint_Ioo_matrixCoronaOmegaPoles A i
  have hcont := (continuousOn_matrixCoronaOmega A).mono (subset_compl_iff_disjoint_right.mpr hdisj)
  have h_no_between : ¬ (α₁ < -2 ∧ -2 < α₂) := fun ⟨h1, h2⟩ ↦ by
    rcases (range_matrixMainAugOrderEmb A ▸ Or.inr rfl :
        (-2 : ℝ) ∈ range (matrixMainAugOrderEmb A)) with ⟨l, hl⟩
    have hl1 : i.castSucc < l :=
      (matrixMainAugOrderEmb A).lt_iff_lt.mp (by dsimp [α₁] at h1; linarith)
    have hl2 : l < i.succ :=
      (matrixMainAugOrderEmb A).lt_iff_lt.mp (by dsimp [α₂] at h2; linarith)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hl1 hl2
    omega
  have hzero_pos : 0 < matrixCoronaOmega A 0 := by
    rw [matrixCoronaOmega_zero]
    linarith [projAllOnesSq_nonneg A (-2)]
  have hc0 := continuousAt_matrixCoronaOmega A (zero_notMem_matrixCoronaOmegaPoles A)
  obtain ⟨z, hzI, hfz⟩ : ∃ z ∈ Ioo (-α₂ - 2) (-α₁ - 2), matrixCoronaOmega A z = 0 := by
    by_cases hle : -2 ≤ α₁
    · have hα₂_gt : -2 < α₂ := lt_of_le_of_lt hle hα_lt
      have hα₂_m := (matrixMainAugOrderEmb_mem A i.succ).resolve_right (by simp; linarith)
      refine exists_zero_in_Ioo_of_neg_pos (by linarith) hcont
        ((tendsto_matrixCoronaOmega_nhdsGT_atBot_of_gt_neg_two A hα₂_m hα₂_gt).eventually
          (eventually_lt_atBot 0)) ?_
      rcases hle.eq_or_lt with hEq | hlt
      · rw [show -α₁ - 2 = 0 by linarith]
        exact hc0.continuousWithinAt.eventually (Ioi_mem_nhds hzero_pos)
      · have hα₁_m := (matrixMainAugOrderEmb_mem A i.castSucc).resolve_right (by simp; linarith)
        exact (tendsto_matrixCoronaOmega_nhdsLT_atTop_of_gt_neg_two A hα₁_m hlt).eventually
          (eventually_gt_atTop 0)
    · push Not at hle
      have hα₂_le : α₂ ≤ -2 := le_of_not_gt fun hgt ↦ h_no_between ⟨hle, hgt⟩
      have hα₁_m := (matrixMainAugOrderEmb_mem A i.castSucc).resolve_right (by simp; linarith)
      have ha : ∀ᶠ x in 𝓝[>] (-α₂ - 2), 0 < matrixCoronaOmega A x := by
        rcases hα₂_le.eq_or_lt with hEq | hlt
        · rw [show -α₂ - 2 = 0 by linarith]
          exact hc0.continuousWithinAt.eventually (Ioi_mem_nhds hzero_pos)
        · have hα₂_m := (matrixMainAugOrderEmb_mem A i.succ).resolve_right (by simp; linarith)
          exact (tendsto_matrixCoronaOmega_nhdsGT_atTop_of_lt_neg_two A hα₂_m hlt).eventually
            (eventually_gt_atTop 0)
      have hb := (tendsto_matrixCoronaOmega_nhdsLT_atBot_of_lt_neg_two A hα₁_m hle).eventually
        (eventually_lt_atBot 0)
      obtain ⟨z, hzI, hfz⟩ := exists_zero_in_Ioo_of_neg_pos (f := fun x ↦ -matrixCoronaOmega A x)
        (by linarith) hcont.neg (ha.mono fun _ ↦ neg_lt_zero.mpr) (hb.mono fun _ ↦ neg_pos.mpr)
      exact ⟨z, hzI, neg_eq_zero.mp hfz⟩
  exact ⟨z, hzI, (mem_matrixCoronaOmegaZeroSet_iff A z).mpr ⟨disjoint_left.mp hdisj hzI, hfz⟩⟩

/-- The $i$-th real zero $\lambda_{i+1}$ of $\omega_A$ in descending order, lying strictly inside
$(-\alpha_{i+2} - 2, -\alpha_{i+1} - 2)$. -/
noncomputable def matrixCoronaOmegaZero (A : Matrix ι ι ℝ)
    (i : Fin (matrixMainOtherCount A)) : ℝ :=
  Classical.choose (exists_mem_Ioo_matrixCoronaOmegaZeroSet A i)

/-- `matrixCoronaOmegaZero A i` lies in the open interval
$(-\alpha_{i+2} - 2, -\alpha_{i+1} - 2)$. -/
theorem matrixCoronaOmegaZero_mem_Ioo (A : Matrix ι ι ℝ) (i : Fin (matrixMainOtherCount A)) :
    matrixCoronaOmegaZero A i ∈ Set.Ioo (-matrixMainAugOrderEmb A i.succ - 2)
      (-matrixMainAugOrderEmb A i.castSucc - 2) :=
  (Classical.choose_spec (exists_mem_Ioo_matrixCoronaOmegaZeroSet A i)).1

/-- `matrixCoronaOmegaZero A i` belongs to `matrixCoronaOmegaZeroSet A`. -/
theorem matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet (A : Matrix ι ι ℝ)
    (i : Fin (matrixMainOtherCount A)) :
    matrixCoronaOmegaZero A i ∈ matrixCoronaOmegaZeroSet A :=
  (Classical.choose_spec (exists_mem_Ioo_matrixCoronaOmegaZeroSet A i)).2

/-- The zeros `matrixCoronaOmegaZero A` are strictly decreasing:
$\lambda_1 > \dots > \lambda_{k_A}$. -/
theorem strictAnti_matrixCoronaOmegaZero (A : Matrix ι ι ℝ) :
    StrictAnti (matrixCoronaOmegaZero A) := by
  intro i j hij
  have hi := matrixCoronaOmegaZero_mem_Ioo A i
  have hj := matrixCoronaOmegaZero_mem_Ioo A j
  linarith [hi.1, hj.2, (matrixMainAugOrderEmb A).monotone (show i.succ ≤ j.castSucc from hij)]

private lemma image_matrixCoronaOmegaZero_eq_roots {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Finset.univ.image (matrixCoronaOmegaZero A) = (matrixCoronaDenPoly A).roots.toFinset := by
  refine Finset.eq_of_subset_of_card_le (fun lam hlam ↦ ?_) ?_
  · rcases Finset.mem_image.mp hlam with ⟨i, _, rfl⟩
    exact (mem_matrixCoronaOmegaZeroSet_iff_mem_roots_matrixCoronaDenPoly hA _).mp
      (matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet A i)
  · rw [Finset.card_image_of_injective _ (strictAnti_matrixCoronaOmegaZero A).injective,
      Finset.card_fin]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (matrixCoronaDenPoly_natDegree hA).le)

/-- The $k_A$ interlaced zeros `matrixCoronaOmegaZero A i` exhaust `matrixCoronaOmegaZeroSet A`. -/
theorem matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    matrixCoronaOmegaZeroSet A = Set.range (matrixCoronaOmegaZero A) := by
  ext lam
  rw [mem_matrixCoronaOmegaZeroSet_iff_mem_roots_matrixCoronaDenPoly hA,
    ← image_matrixCoronaOmegaZero_eq_roots hA, Finset.mem_image]
  simp

/-- Each open interval $(-\alpha_{i+2} - 2, -\alpha_{i+1} - 2)$ contains a unique zero of
$\omega_A$, namely `matrixCoronaOmegaZero A i`. -/
theorem existsUnique_mem_Ioo_matrixCoronaOmegaZeroSet {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (i : Fin (matrixMainOtherCount A)) :
    ∃! lam, lam ∈ Set.Ioo (-matrixMainAugOrderEmb A i.succ - 2)
      (-matrixMainAugOrderEmb A i.castSucc - 2) ∧ lam ∈ matrixCoronaOmegaZeroSet A := by
  refine ⟨matrixCoronaOmegaZero A i,
    ⟨matrixCoronaOmegaZero_mem_Ioo A i, matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet A i⟩,
    fun _ ⟨hI, hz⟩ ↦ ?_⟩
  rw [matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA] at hz
  rcases hz with ⟨j, rfl⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · linarith [(matrixCoronaOmegaZero_mem_Ioo A j).1, hI.2,
      (matrixMainAugOrderEmb A).monotone (show j.succ ≤ i.castSucc from hji)]
  · rfl
  · linarith [hI.1, (matrixCoronaOmegaZero_mem_Ioo A j).2,
      (matrixMainAugOrderEmb A).monotone (show i.succ ≤ j.castSucc from hij)]

/-- For a real symmetric matrix $A$, $\omega_A$ has exactly $k_A$ distinct real zeros. -/
theorem ncard_matrixCoronaOmegaZeroSet {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matrixCoronaOmegaZeroSet A).ncard = matrixMainOtherCount A := by
  rw [matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA,
    ncard_range_of_injective (strictAnti_matrixCoronaOmegaZero A).injective, Nat.card_fin]

/-- Interlacing and exhaustion of zeros of $\omega_A$ when $k_A \ge 1$ and
$-2 \notin \mathrm{ev}_{\mathrm{M}}(A)$. -/
theorem existsUnique_matrixCoronaOmegaZeroSet_of_neg_two_notMem {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : 1 ≤ matrixMainOtherCount A) (hneg : -2 ∉ matrixMainEigenvalues A) :
    (matrixCoronaOmegaZeroSet A).Nonempty ∧
      (∀ i : Fin (matrixMainOtherCount A), ∃! lam,
        lam ∈ Set.Ioo (-matrixMainAugOrderEmb A i.succ - 2)
          (-matrixMainAugOrderEmb A i.castSucc - 2) ∧ lam ∈ matrixCoronaOmegaZeroSet A) ∧
      matrixCoronaOmegaZeroSet A = Set.range (matrixCoronaOmegaZero A) ∧
      (matrixCoronaOmegaZeroSet A).ncard = matrixMainOtherCount A ∧
      (matrixMainEigenvalues A).ncard = matrixMainOtherCount A :=
  ⟨⟨matrixCoronaOmegaZero A ⟨0, hk⟩, matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet A ⟨0, hk⟩⟩,
    existsUnique_mem_Ioo_matrixCoronaOmegaZeroSet hA,
    matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA,
    ncard_matrixCoronaOmegaZeroSet hA,
    ncard_matrixMainEigenvalues_of_neg_two_notMem A hneg⟩

/-- Interlacing and exhaustion of zeros of $\omega_A$ when $k_A \ge 1$ and
$-2 \in \mathrm{ev}_{\mathrm{M}}(A)$, where `matrixMainAugOrderEmb A` enumerates
$\mathrm{ev}_{\mathrm{M}}(A)$ directly. -/
theorem existsUnique_matrixCoronaOmegaZeroSet_of_neg_two_mem {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : 1 ≤ matrixMainOtherCount A) (hmem : -2 ∈ matrixMainEigenvalues A) :
    (matrixCoronaOmegaZeroSet A).Nonempty ∧
      Set.range (matrixMainAugOrderEmb A) = matrixMainEigenvalues A ∧
      (∀ i : Fin (matrixMainOtherCount A), ∃! lam,
        lam ∈ Set.Ioo (-matrixMainAugOrderEmb A i.succ - 2)
          (-matrixMainAugOrderEmb A i.castSucc - 2) ∧ lam ∈ matrixCoronaOmegaZeroSet A) ∧
      matrixCoronaOmegaZeroSet A = Set.range (matrixCoronaOmegaZero A) ∧
      (matrixCoronaOmegaZeroSet A).ncard = matrixMainOtherCount A := by
  refine ⟨⟨matrixCoronaOmegaZero A ⟨0, hk⟩,
    matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet A ⟨0, hk⟩⟩, ?_,
    existsUnique_mem_Ioo_matrixCoronaOmegaZeroSet hA,
    matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA,
    ncard_matrixCoronaOmegaZeroSet hA⟩
  rw [range_matrixMainAugOrderEmb, union_eq_left.mpr (singleton_subset_iff.mpr hmem)]

/-- Real supremum $\lambda_* = \sup \mathrm{matrixCoronaOmegaZeroSet}(A)$, representing the largest
real zero of $\omega_A$ when `1 ≤ matrixMainOtherCount A`
(`(matrixCoronaOmegaZeroSet A).Nonempty`). -/
noncomputable def matrixCoronaLambdaStar (A : Matrix ι ι ℝ) : ℝ :=
  sSup (matrixCoronaOmegaZeroSet A)

theorem matrixCoronaLambdaStar_def (A : Matrix ι ι ℝ) :
    matrixCoronaLambdaStar A = sSup (matrixCoronaOmegaZeroSet A) := by rfl

private lemma isGreatest_matrixCoronaOmegaZero_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    IsGreatest (matrixCoronaOmegaZeroSet A) (matrixCoronaOmegaZero A ⟨0, hk⟩) := by
  refine ⟨matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet A ⟨0, hk⟩, fun x hx ↦ ?_⟩
  rw [matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA] at hx
  rcases hx with ⟨j, rfl⟩
  exact (strictAnti_matrixCoronaOmegaZero A).antitone
    (show (⟨0, hk⟩ : Fin (matrixMainOtherCount A)) ≤ j from Nat.zero_le j.1)

/-- When $k_A \ge 1$, `matrixCoronaLambdaStar A = matrixCoronaOmegaZero A ⟨0, hk⟩`. -/
theorem matrixCoronaLambdaStar_eq_matrixCoronaOmegaZero_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    matrixCoronaLambdaStar A = matrixCoronaOmegaZero A ⟨0, hk⟩ :=
  matrixCoronaLambdaStar_def A ▸ (isGreatest_matrixCoronaOmegaZero_zero hA hk).csSup_eq

/-- When $k_A \ge 1$, $\lambda_*$ is the greatest element of `matrixCoronaOmegaZeroSet A`. -/
theorem isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : 1 ≤ matrixMainOtherCount A) :
    IsGreatest (matrixCoronaOmegaZeroSet A) (matrixCoronaLambdaStar A) :=
  (matrixCoronaLambdaStar_eq_matrixCoronaOmegaZero_zero hA hk).symm ▸
    isGreatest_matrixCoronaOmegaZero_zero hA hk

/-- Extended-real supremum $\lambda_* \in \mathbb{R} \cup \{-\infty, +\infty\}$ of
`matrixCoronaOmegaZeroSet A`, equal to $\bot = -\infty$ when $k_A = 0$ and
`(matrixCoronaLambdaStar A : EReal)` when $1 \le k_A$. -/
noncomputable def matrixCoronaLambdaStarEReal (A : Matrix ι ι ℝ) : EReal :=
  sSup ((fun z : ℝ ↦ (z : EReal)) '' matrixCoronaOmegaZeroSet A)

theorem matrixCoronaLambdaStarEReal_def (A : Matrix ι ι ℝ) :
    matrixCoronaLambdaStarEReal A =
      sSup ((fun z : ℝ ↦ (z : EReal)) '' matrixCoronaOmegaZeroSet A) := by rfl

/-- For symmetric $A$ with $k_A = 0$, `matrixCoronaLambdaStarEReal A = ⊥`. -/
theorem matrixCoronaLambdaStarEReal_eq_bot_of_matrixMainOtherCount_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : matrixMainOtherCount A = 0) :
    matrixCoronaLambdaStarEReal A = ⊥ := by
  have hempty : matrixCoronaOmegaZeroSet A = ∅ := by
    rw [← ncard_eq_zero (hs := finite_matrixCoronaOmegaZeroSet hA),
      ncard_matrixCoronaOmegaZeroSet hA, hk]
  simp [matrixCoronaLambdaStarEReal_def, hempty]

/-- For symmetric $A$ with $1 \le k_A$,
`matrixCoronaLambdaStarEReal A = (matrixCoronaLambdaStar A : EReal)`. -/
theorem matrixCoronaLambdaStarEReal_eq_coe_of_one_le {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    matrixCoronaLambdaStarEReal A = (matrixCoronaLambdaStar A : EReal) := by
  have hmax := isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar hA hk
  rw [matrixCoronaLambdaStarEReal_def]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨matrixCoronaLambdaStar A, hmax.1, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hmax.2 hz)

/-- Strict enclosure $-\alpha_2 - 2 < \lambda_* < -\alpha_1 - 2$ for $\lambda_*$. -/
theorem matrixCoronaLambdaStar_mem_Ioo {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    -matrixMainAugOrderEmb A ⟨1, by omega⟩ - 2 < matrixCoronaLambdaStar A ∧
      matrixCoronaLambdaStar A < -matrixMainAugOrderEmb A 0 - 2 := by
  rw [matrixCoronaLambdaStar_eq_matrixCoronaOmegaZero_zero hA hk]
  simpa using matrixCoronaOmegaZero_mem_Ioo A ⟨0, hk⟩

/-- If $\min \mathrm{ev}_{\mathrm{M}}(A) \ge -2$ and $k_A \ge 1$, then $\lambda_* < 0$. -/
theorem matrixCoronaLambdaStar_lt_zero_of_neg_two_le_sInf {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (hmin : -2 ≤ sInf (matrixMainEigenvalues A)) :
    matrixCoronaLambdaStar A < 0 := by
  have : Nonempty ι := nonempty_of_one_le_matrixMainOtherCount hk
  have hleast := isLeast_sInf_matrixMainEigenvalues hA
  have hα₁ : matrixMainAugOrderEmb A 0 = -2 := le_antisymm
    (matrixMainAugOrderEmb_zero_eq_sInf A ▸ csInf_le ⟨-2, fun x hx ↦ hx.elim
      (fun h ↦ hmin.trans (hleast.2 h)) (fun h ↦ (mem_singleton_iff.mp h).ge)⟩ (Or.inr rfl))
    ((matrixMainAugOrderEmb_mem A 0).elim (fun h ↦ hmin.trans (hleast.2 h)) fun h ↦ h.ge)
  linarith [(matrixCoronaLambdaStar_mem_Ioo hA hk).2]

/-- If $\min \mathrm{ev}_{\mathrm{M}}(A) < -2$ and $k_A \ge 1$, then $0 < \lambda_*$. -/
theorem matrixCoronaLambdaStar_pos_of_sInf_lt_neg_two {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (hmin : sInf (matrixMainEigenvalues A) < -2) :
    0 < matrixCoronaLambdaStar A := by
  have : Nonempty ι := nonempty_of_one_le_matrixMainOtherCount hk
  have hleast := isLeast_sInf_matrixMainEigenvalues hA
  have hα₁_lt : matrixMainAugOrderEmb A 0 < -2 :=
    lt_of_le_of_lt (matrixMainAugOrderEmb_zero_eq_sInf A ▸
      csInf_le ⟨min (sInf (matrixMainEigenvalues A)) (-2), fun x hx ↦ hx.elim
        (fun h ↦ (min_le_left _ _).trans (hleast.2 h)) (fun h ↦ h ▸ min_le_right _ _)⟩
        (Or.inl hleast.1)) hmin
  rcases (range_matrixMainAugOrderEmb A ▸ Or.inr rfl :
      (-2 : ℝ) ∈ range (matrixMainAugOrderEmb A)) with ⟨l, hl⟩
  have hl_pos : (0 : Fin (matrixMainOtherCount A + 1)) < l :=
    (matrixMainAugOrderEmb A).lt_iff_lt.mp (by linarith)
  have hα₂_le : matrixMainAugOrderEmb A ⟨1, by omega⟩ ≤ -2 :=
    hl ▸ (matrixMainAugOrderEmb A).monotone (show (⟨1, by omega⟩ : Fin _) ≤ l from hl_pos)
  linarith [(matrixCoronaLambdaStar_mem_Ioo hA hk).1]

/-! ### 3. The $\psi$-Function, Analyticity, Positive Derivative, and Limits -/

/-- The rational $\psi$-function $\psi_A(\lambda) = q(\lambda) / p(\lambda)$ extending
$\lambda / \omega_A(\lambda)$ analytically across the poles of $\omega_A$. -/
noncomputable def matrixCoronaPsi (A : Matrix ι ι ℝ) (lam : ℝ) : ℝ :=
  (matrixCoronaNumPoly A).eval lam / (matrixCoronaDenPoly A).eval lam

theorem matrixCoronaPsi_def (A : Matrix ι ι ℝ) (lam : ℝ) :
    matrixCoronaPsi A lam =
      (matrixCoronaNumPoly A).eval lam / (matrixCoronaDenPoly A).eval lam := by
  rfl

/-- Away from `matrixCoronaOmegaPoles A`, $\psi_A(\lambda) = \lambda / \omega_A(\lambda)$. -/
theorem matrixCoronaPsi_eq_div_matrixCoronaOmega (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    matrixCoronaPsi A lam = lam / matrixCoronaOmega A lam := by
  have hp0_ne := mt (eval_matrixCoronaP0Poly_eq_zero_iff A lam).mp hlam
  rw [matrixCoronaPsi_def, eval_matrixCoronaNumPoly,
    eval_matrixCoronaDenPoly_eq_mul_matrixCoronaOmega A hlam, mul_comm lam,
    mul_div_mul_left _ _ hp0_ne]

/-- When $k_A = 0$, $\psi_A(\lambda) = \lambda / (|\iota| + 1)$ for all $\lambda \in \mathbb{R}$. -/
theorem matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : matrixMainOtherCount A = 0) (lam : ℝ) :
    matrixCoronaPsi A lam = lam / ((Fintype.card ι : ℝ) + 1) := by
  have hempty : matrixCoronaOmegaPoles A = ∅ := by
    rw [matrixCoronaOmegaPoles_def, image_eq_empty,
      ← ncard_eq_zero (hs := (finite_matrixMainEigenvalues A).sdiff),
      ← matrixMainOtherCount_def, hk]
  rw [matrixCoronaPsi_eq_div_matrixCoronaOmega A (by simp [hempty]),
    matrixCoronaOmega_eq_card_add_one_of_matrixMainOtherCount_eq_zero hA hk lam]

/-- At $\lambda = 0$, $\psi_A(0) = 0$. -/
@[simp]
theorem matrixCoronaPsi_zero (A : Matrix ι ι ℝ) : matrixCoronaPsi A 0 = 0 := by
  rw [matrixCoronaPsi_def, eval_matrixCoronaNumPoly_zero, zero_div]

/-- At every pole $-\alpha - 2$ of $\omega_A$, $\psi_A(-\alpha - 2) = 0$. -/
theorem matrixCoronaPsi_neg_sub_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A \ {-2}) : matrixCoronaPsi A (-α - 2) = 0 := by
  rw [matrixCoronaPsi_def, eval_matrixCoronaNumPoly_neg_sub_two A hα, zero_div]

/-- Outside `matrixCoronaOmegaZeroSet A`, `matrixCoronaDenPoly A` never vanishes. -/
theorem eval_matrixCoronaDenPoly_ne_zero_of_notMem_matrixCoronaOmegaZeroSet (A : Matrix ι ι ℝ)
    {lam : ℝ} (hlam : lam ∉ matrixCoronaOmegaZeroSet A) :
    (matrixCoronaDenPoly A).eval lam ≠ 0 :=
  mt (mem_matrixCoronaOmegaZeroSet_iff_eval_matrixCoronaDenPoly_eq_zero A lam).mpr hlam

private lemma analyticAt_poly_eval (P : ℝ[X]) (x : ℝ) : AnalyticAt ℝ (fun t ↦ P.eval t) x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp_rw [eval_add]; exact ihp.add ihq
  | monomial n a => simp_rw [eval_monomial]; exact analyticAt_const.mul (analyticAt_id.pow n)

/-- Outside `matrixCoronaOmegaZeroSet A`, $\psi_A$ is real-analytic. -/
theorem analyticAt_matrixCoronaPsi (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaZeroSet A) : AnalyticAt ℝ (matrixCoronaPsi A) lam := by
  have hfun : matrixCoronaPsi A =
      fun t ↦ (matrixCoronaNumPoly A).eval t / (matrixCoronaDenPoly A).eval t :=
    funext (matrixCoronaPsi_def A)
  rw [hfun]
  exact (analyticAt_poly_eval (matrixCoronaNumPoly A) lam).div
    (analyticAt_poly_eval (matrixCoronaDenPoly A) lam)
    (eval_matrixCoronaDenPoly_ne_zero_of_notMem_matrixCoronaOmegaZeroSet A hlam)

theorem differentiableAt_matrixCoronaPsi (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaZeroSet A) : DifferentiableAt ℝ (matrixCoronaPsi A) lam :=
  (analyticAt_matrixCoronaPsi A hlam).differentiableAt

theorem continuousAt_matrixCoronaPsi (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaZeroSet A) : ContinuousAt (matrixCoronaPsi A) lam :=
  (analyticAt_matrixCoronaPsi A hlam).continuousAt

/-- $\psi_A$ is continuous on `(matrixCoronaOmegaZeroSet A)ᶜ`. -/
theorem continuousOn_matrixCoronaPsi (A : Matrix ι ι ℝ) :
    ContinuousOn (matrixCoronaPsi A) (matrixCoronaOmegaZeroSet A)ᶜ :=
  fun _ hlam ↦ (continuousAt_matrixCoronaPsi A hlam).continuousWithinAt

/-- Removable singularity limit $\lim_{\lambda \to -\alpha - 2} \lambda / \omega_A(\lambda) = 0$
for every $\alpha \in \mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}$. -/
theorem tendsto_div_matrixCoronaOmega_nhdsNE_neg_sub_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A \ {-2}) :
    Tendsto (fun lam ↦ lam / matrixCoronaOmega A lam) (𝓝[≠] (-α - 2)) (𝓝 0) := by
  have hpole := (neg_sub_two_mem_matrixCoronaOmegaPoles_iff A α).mpr ⟨hα.1, hα.2⟩
  have hnot_zero := disjoint_left.mp (disjoint_matrixCoronaOmegaPoles_zeroSet A) hpole
  have hcont : Tendsto (matrixCoronaPsi A) (𝓝[≠] (-α - 2)) (𝓝 0) := by
    rw [← matrixCoronaPsi_neg_sub_two A hα]
    exact (continuousAt_matrixCoronaPsi A hnot_zero).continuousWithinAt
  have hopen : IsOpen (matrixCoronaOmegaPoles A \ {-α - 2})ᶜ :=
    (finite_matrixCoronaOmegaPoles A).sdiff.isClosed.isOpen_compl
  refine hcont.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with x hU hne
  exact matrixCoronaPsi_eq_div_matrixCoronaOmega A fun hp ↦ hU ⟨hp, hne⟩

/-- Outside `matrixCoronaOmegaZeroSet A`, $\psi_A$ has strictly positive derivative. -/
theorem deriv_matrixCoronaPsi_pos (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaZeroSet A) : 0 < deriv (matrixCoronaPsi A) lam := by
  by_cases hpole : lam ∈ matrixCoronaOmegaPoles A
  · rw [matrixCoronaOmegaPoles_def] at hpole
    rcases hpole with ⟨α, hα, rfl⟩
    have hden_ne := eval_matrixCoronaDenPoly_ne_zero_of_notMem_matrixCoronaOmegaZeroSet A hlam
    have hfun : matrixCoronaPsi A =
        fun t ↦ (matrixCoronaNumPoly A).eval t / (matrixCoronaDenPoly A).eval t :=
      funext (matrixCoronaPsi_def A)
    have hd_div : HasDerivAt (matrixCoronaPsi A)
        (((matrixCoronaNumPoly A).derivative.eval (-α - 2) *
            (matrixCoronaDenPoly A).eval (-α - 2) -
          (matrixCoronaNumPoly A).eval (-α - 2) *
            (matrixCoronaDenPoly A).derivative.eval (-α - 2)) /
          ((matrixCoronaDenPoly A).eval (-α - 2)) ^ 2) (-α - 2) := by
      rw [hfun]
      exact ((matrixCoronaNumPoly A).hasDerivAt (-α - 2)).div
        ((matrixCoronaDenPoly A).hasDerivAt (-α - 2)) hden_ne
    rw [hd_div.deriv, eval_matrixCoronaNumPoly_neg_sub_two A hα, zero_mul, sub_zero]
    have hhw := (mem_matrixMainEigenvalues_iff_projAllOnesSq_pos A α).mp hα.1
    have hC_eq : (matrixCoronaDenPoly A).eval (-α - 2) =
        projAllOnesSq A α * (matrixCoronaNumPoly A).derivative.eval (-α - 2) := by
      rw [eval_matrixCoronaDenPoly_neg_sub_two A hα,
        eval_derivative_matrixCoronaNumPoly_neg_sub_two A hα, mul_assoc]
    have hC_ne := right_ne_zero_of_mul (hC_eq ▸ hden_ne)
    have hval : ((matrixCoronaNumPoly A).derivative.eval (-α - 2) *
          (matrixCoronaDenPoly A).eval (-α - 2)) /
        ((matrixCoronaDenPoly A).eval (-α - 2)) ^ 2 = (projAllOnesSq A α)⁻¹ := by
      rw [hC_eq]
      field_simp [hhw.ne', hC_ne]
    rw [hval]
    exact inv_pos.mpr hhw
  · have hopen : IsOpen (matrixCoronaOmegaPoles A)ᶜ :=
      (finite_matrixCoronaOmegaPoles A).isClosed.isOpen_compl
    have hev : matrixCoronaPsi A =ᶠ[𝓝 lam] ((fun x ↦ x) / matrixCoronaOmega A) := by
      filter_upwards [hopen.mem_nhds hpole] with x hx
      exact matrixCoronaPsi_eq_div_matrixCoronaOmega A hx
    have hom_ne : matrixCoronaOmega A lam ≠ 0 :=
      fun h0 ↦ hlam ((mem_matrixCoronaOmegaZeroSet_iff A lam).mpr ⟨hpole, h0⟩)
    have hd_div :=
      (hasDerivAt_id' lam).div (differentiableAt_matrixCoronaOmega A hpole).hasDerivAt hom_ne
    rw [hev.deriv_eq, hd_div.deriv, one_mul]
    exact div_pos (lt_of_lt_of_le zero_lt_one
      (one_le_matrixCoronaOmega_sub_mul_deriv A hpole)) (sq_pos_of_ne_zero hom_ne)

/-- Combined analyticity and positive-derivative statement on `(matrixCoronaOmegaZeroSet A)ᶜ`. -/
theorem analyticAt_and_deriv_matrixCoronaPsi_pos (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaZeroSet A) :
    AnalyticAt ℝ (matrixCoronaPsi A) lam ∧ 0 < deriv (matrixCoronaPsi A) lam :=
  ⟨analyticAt_matrixCoronaPsi A hlam, deriv_matrixCoronaPsi_pos A hlam⟩

/-- $\psi_A$ is strictly increasing on every convex subset of `(matrixCoronaOmegaZeroSet A)ᶜ`. -/
theorem strictMonoOn_matrixCoronaPsi_of_convex (A : Matrix ι ι ℝ) {I : Set ℝ} (hconv : Convex ℝ I)
    (hsub : I ⊆ (matrixCoronaOmegaZeroSet A)ᶜ) : StrictMonoOn (matrixCoronaPsi A) I :=
  strictMonoOn_of_deriv_pos hconv ((continuousOn_matrixCoronaPsi A).mono hsub)
    fun _ hx ↦ deriv_matrixCoronaPsi_pos A (hsub (interior_subset hx))

/-- When $k_A \ge 1$, $(\lambda_*, +\infty)$ contains no zero of $\omega_A$. -/
theorem Ioi_matrixCoronaLambdaStar_subset_compl_matrixCoronaOmegaZeroSet {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : 1 ≤ matrixMainOtherCount A) :
    Set.Ioi (matrixCoronaLambdaStar A) ⊆ (matrixCoronaOmegaZeroSet A)ᶜ :=
  fun _ hlam hz ↦
    not_le_of_gt hlam ((isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar hA hk).2 hz)

/-- $\psi_A$ is strictly increasing on $(\lambda_*, +\infty)$. -/
theorem strictMonoOn_matrixCoronaPsi_Ioi {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    StrictMonoOn (matrixCoronaPsi A) (Set.Ioi (matrixCoronaLambdaStar A)) :=
  strictMonoOn_matrixCoronaPsi_of_convex A (convex_Ioi _)
    (Ioi_matrixCoronaLambdaStar_subset_compl_matrixCoronaOmegaZeroSet hA hk)

/-- When $k_A \ge 1$, `sInf (matrixCoronaOmegaZeroSet A)` is the least element of
`matrixCoronaOmegaZeroSet A`. -/
theorem isLeast_matrixCoronaOmegaZeroSet_sInf {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    IsLeast (matrixCoronaOmegaZeroSet A) (sInf (matrixCoronaOmegaZeroSet A)) := by
  let last : Fin (matrixMainOtherCount A) := ⟨matrixMainOtherCount A - 1, by omega⟩
  have hleast : IsLeast (matrixCoronaOmegaZeroSet A) (matrixCoronaOmegaZero A last) := by
    refine ⟨matrixCoronaOmegaZero_mem_matrixCoronaOmegaZeroSet A last, fun x hx ↦ ?_⟩
    rw [matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA] at hx
    rcases hx with ⟨j, rfl⟩
    exact (strictAnti_matrixCoronaOmegaZero A).antitone
      (show j ≤ last by simp [last, Fin.le_def]; omega)
  rwa [← hleast.csInf_eq] at hleast

/-- $\psi_A$ is strictly increasing on $(-\infty, \inf \mathrm{matrixCoronaOmegaZeroSet}(A))$. -/
theorem strictMonoOn_matrixCoronaPsi_Iio_sInf {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    StrictMonoOn (matrixCoronaPsi A) (Set.Iio (sInf (matrixCoronaOmegaZeroSet A))) :=
  strictMonoOn_matrixCoronaPsi_of_convex A (convex_Iio _) fun _ hlam hz ↦
    not_le_of_gt hlam ((isLeast_matrixCoronaOmegaZeroSet_sInf hA hk).2 hz)

/-- $\psi_A$ is strictly increasing on each open interval $(\lambda_{m+2}, \lambda_{m+1})$ between
adjacent zeros of $\omega_A$. -/
theorem strictMonoOn_matrixCoronaPsi_Ioo_matrixCoronaOmegaZero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {m : ℕ} (hm : m + 1 < matrixMainOtherCount A) :
    StrictMonoOn (matrixCoronaPsi A)
      (Set.Ioo (matrixCoronaOmegaZero A ⟨m + 1, hm⟩) (matrixCoronaOmegaZero A ⟨m, by omega⟩)) := by
  refine strictMonoOn_matrixCoronaPsi_of_convex A (convex_Ioo _ _) fun lam hlam hz ↦ ?_
  rw [matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero hA] at hz
  rcases hz with ⟨j, rfl⟩
  have hj1 : (⟨m, by omega⟩ : Fin _) < j :=
    (strictAnti_matrixCoronaOmegaZero A).lt_iff_gt.mp hlam.2
  have hj2 : j < (⟨m + 1, hm⟩ : Fin _) :=
    (strictAnti_matrixCoronaOmegaZero A).lt_iff_gt.mp hlam.1
  simp only [Fin.lt_def] at hj1 hj2
  omega

/-- As $\lambda \to +\infty$, $\psi_A(\lambda) \to +\infty$. -/
theorem tendsto_matrixCoronaPsi_atTop {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Tendsto (matrixCoronaPsi A) atTop atTop := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hmul := ((tendsto_matrixCoronaOmega_atTop hA).inv₀ hc_pos.ne').pos_mul_atTop
    (inv_pos.mpr hc_pos) tendsto_id
  obtain ⟨B, hB⟩ := (finite_matrixCoronaOmegaPoles A).bddAbove
  refine hmul.congr' ((eventually_gt_atTop B).mono fun x hx ↦ ?_)
  dsimp
  rw [matrixCoronaPsi_eq_div_matrixCoronaOmega A (fun hp ↦ not_le_of_gt hx (hB hp)),
    div_eq_mul_inv, mul_comm]

/-- As $\lambda \to -\infty$, $\psi_A(\lambda) \to -\infty$. -/
theorem tendsto_matrixCoronaPsi_atBot {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Tendsto (matrixCoronaPsi A) atBot atBot := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hmul := tendsto_neg_atTop_atBot.comp <|
    ((tendsto_matrixCoronaOmega_atBot hA).inv₀ hc_pos.ne').pos_mul_atTop
      (inv_pos.mpr hc_pos) tendsto_neg_atBot_atTop
  obtain ⟨B, hB⟩ := (finite_matrixCoronaOmegaPoles A).bddBelow
  refine hmul.congr' ((eventually_lt_atBot B).mono fun x hx ↦ ?_)
  rw [matrixCoronaPsi_eq_div_matrixCoronaOmega A (fun hp ↦ hx.not_ge (hB hp)), div_eq_mul_inv]
  dsimp
  ring

private lemma tendsto_quot_slope_matrixCoronaOmega {A : Matrix ι ι ℝ} {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ matrixCoronaOmegaZeroSet A) :
    lam₀ ∉ matrixCoronaOmegaPoles A ∧ matrixCoronaOmega A lam₀ = 0 ∧
      lam₀ / deriv (matrixCoronaOmega A) lam₀ < 0 ∧
      Tendsto (fun x ↦ x / slope (matrixCoronaOmega A) lam₀ x) (𝓝[≠] lam₀)
        (𝓝 (lam₀ / deriv (matrixCoronaOmega A) lam₀)) := by
  obtain ⟨hnp, hom0⟩ := (mem_matrixCoronaOmegaZeroSet_iff A lam₀).mp hlam₀
  have hw := one_le_matrixCoronaOmega_sub_mul_deriv A hnp
  rw [hom0, zero_sub] at hw
  have hprod_neg : lam₀ * deriv (matrixCoronaOmega A) lam₀ < 0 := by linarith
  have hd_ne : deriv (matrixCoronaOmega A) lam₀ ≠ 0 := fun h0 ↦ by simp [h0] at hprod_neg
  have hratio_neg : lam₀ / deriv (matrixCoronaOmega A) lam₀ < 0 := by
    rw [show lam₀ / deriv (matrixCoronaOmega A) lam₀ =
      (lam₀ * deriv (matrixCoronaOmega A) lam₀) / (deriv (matrixCoronaOmega A) lam₀) ^ 2 by
      field_simp [hd_ne]]
    exact div_neg_of_neg_of_pos hprod_neg (sq_pos_of_ne_zero hd_ne)
  have hslope := (differentiableAt_matrixCoronaOmega A hnp).hasDerivAt.tendsto_slope
  exact ⟨hnp, hom0, hratio_neg, (tendsto_id.mono_left nhdsWithin_le_nhds).div hslope hd_ne⟩

/-- Right-hand polar limit $\lim_{\lambda \downarrow \lambda_0} \psi_A(\lambda) = -\infty$ at every
zero $\lambda_0 \in \mathrm{matrixCoronaOmegaZeroSet}(A)$. -/
theorem tendsto_matrixCoronaPsi_nhdsGT_atBot (A : Matrix ι ι ℝ) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ matrixCoronaOmegaZeroSet A) :
    Tendsto (matrixCoronaPsi A) (𝓝[>] lam₀) atBot := by
  obtain ⟨hnp₀, hom0, hratio_neg, hquot⟩ := tendsto_quot_slope_matrixCoronaOmega hlam₀
  have hquot_gt := (hquot.mono_left
    (nhdsWithin_mono lam₀ fun _ (hx : _ ∈ Ioi lam₀) ↦ ne_of_gt hx)).neg
  have h0 : Tendsto (fun x : ℝ ↦ x - lam₀) (𝓝 lam₀) (𝓝 0) := by
    simpa using (continuous_sub_right lam₀).tendsto lam₀
  have hinv_gt : Tendsto (fun x : ℝ ↦ (x - lam₀)⁻¹) (𝓝[>] lam₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h0.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin fun _ ↦ sub_pos.mpr⟩)
  have hbot := tendsto_neg_atTop_atBot.comp
    (hquot_gt.pos_mul_atTop (neg_pos.mpr hratio_neg) hinv_gt)
  have hopen : IsOpen (matrixCoronaOmegaPoles A)ᶜ :=
    (finite_matrixCoronaOmegaPoles A).isClosed.isOpen_compl
  refine hbot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnp₀), self_mem_nhdsWithin] with x hnp hx
  have hne : x - lam₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  dsimp only [Function.comp_apply]
  rw [matrixCoronaPsi_eq_div_matrixCoronaOmega A hnp, slope_def_field, hom0, sub_zero]
  field_simp [hne]

/-- Left-hand polar limit $\lim_{\lambda \uparrow \lambda_0} \psi_A(\lambda) = +\infty$ at every
zero $\lambda_0 \in \mathrm{matrixCoronaOmegaZeroSet}(A)$. -/
theorem tendsto_matrixCoronaPsi_nhdsLT_atTop (A : Matrix ι ι ℝ) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ matrixCoronaOmegaZeroSet A) :
    Tendsto (matrixCoronaPsi A) (𝓝[<] lam₀) atTop := by
  obtain ⟨hnp₀, hom0, hratio_neg, hquot⟩ := tendsto_quot_slope_matrixCoronaOmega hlam₀
  have hquot_lt := (hquot.mono_left
    (nhdsWithin_mono lam₀ fun _ (hx : _ ∈ Iio lam₀) ↦ ne_of_lt hx)).neg
  have h0 : Tendsto (fun x : ℝ ↦ lam₀ - x) (𝓝 lam₀) (𝓝 0) := by
    simpa using (continuous_sub_left lam₀).tendsto lam₀
  have hinv_lt : Tendsto (fun x : ℝ ↦ -((x - lam₀)⁻¹)) (𝓝[<] lam₀) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun _ ↦ sub_pos.mpr⟩)).congr fun _ ↦ by
      dsimp; rw [← inv_neg, neg_sub]
  have htop := hquot_lt.pos_mul_atTop (neg_pos.mpr hratio_neg) hinv_lt
  have hopen : IsOpen (matrixCoronaOmegaPoles A)ᶜ :=
    (finite_matrixCoronaOmegaPoles A).isClosed.isOpen_compl
  refine htop.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnp₀), self_mem_nhdsWithin] with x hnp hx
  have hne : x - lam₀ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx)
  rw [matrixCoronaPsi_eq_div_matrixCoronaOmega A hnp, slope_def_field, hom0, sub_zero]
  field_simp [hne]

/-! ### 4. Rightmost Branch Bijection and Inverse $\psi_{A*}^{-1}$ -/

/-- Rightmost branch domain $\{\lambda \in \mathbb{R} \mid \forall z \in
\mathrm{matrixCoronaOmegaZeroSet}(A), z < \lambda\}$ ($= \mathbb{R}$ if $k_A = 0$,
$(\lambda_*, +\infty)$ if $1 \le k_A$). -/
def matrixCoronaRightBranch (A : Matrix ι ι ℝ) : Set ℝ :=
  {lam : ℝ | ∀ z ∈ matrixCoronaOmegaZeroSet A, z < lam}

theorem matrixCoronaRightBranch_def (A : Matrix ι ι ℝ) :
    matrixCoronaRightBranch A = {lam : ℝ | ∀ z ∈ matrixCoronaOmegaZeroSet A, z < lam} := by rfl

@[simp, grind =]
theorem mem_matrixCoronaRightBranch_iff (A : Matrix ι ι ℝ) (lam : ℝ) :
    lam ∈ matrixCoronaRightBranch A ↔ ∀ z ∈ matrixCoronaOmegaZeroSet A, z < lam := by rfl

/-- When $k_A = 0$, $\omega_A$ has no real zeros (`matrixCoronaOmegaZeroSet A = ∅`). -/
theorem matrixCoronaOmegaZeroSet_eq_empty_of_matrixMainOtherCount_eq_zero (A : Matrix ι ι ℝ)
    (hk : matrixMainOtherCount A = 0) : matrixCoronaOmegaZeroSet A = ∅ := by
  ext lam
  have hempty := Finset.card_eq_zero.mp ((card_matrixMainOtherFinset A).trans hk)
  simp only [mem_matrixCoronaOmegaZeroSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro _
  rw [matrixCoronaOmega_def, hempty, Finset.sum_empty, add_zero]
  linarith [projAllOnesSq_nonneg A (-2)]

/-- When $k_A = 0$, `matrixCoronaRightBranch A = Set.univ`. -/
theorem matrixCoronaRightBranch_eq_univ_of_matrixMainOtherCount_eq_zero (A : Matrix ι ι ℝ)
    (hk : matrixMainOtherCount A = 0) : matrixCoronaRightBranch A = Set.univ := by
  ext lam
  simp [matrixCoronaOmegaZeroSet_eq_empty_of_matrixMainOtherCount_eq_zero A hk]

/-- For symmetric $A$ with $1 \le k_A$,
`matrixCoronaRightBranch A = Set.Ioi (matrixCoronaLambdaStar A)`. -/
theorem matrixCoronaRightBranch_eq_Ioi {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    matrixCoronaRightBranch A = Set.Ioi (matrixCoronaLambdaStar A) := by
  have hmax := isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar hA hk
  ext lam
  exact ⟨fun h ↦ h _ hmax.1, fun h _ hz ↦ (hmax.2 hz).trans_lt h⟩

/-- When $k_A \ge 1$, $\psi_A$ maps $(\lambda_*, +\infty)$ bijectively onto $\mathbb{R}$. -/
theorem bijOn_matrixCoronaPsi_Ioi {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    Set.BijOn (matrixCoronaPsi A) (Set.Ioi (matrixCoronaLambdaStar A)) Set.univ := by
  refine ⟨mapsTo_univ _ _, (strictMonoOn_matrixCoronaPsi_Ioi hA hk).injOn, fun y _ ↦ ?_⟩
  have hlstar_mem := (isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar hA hk).1
  obtain ⟨a, ha_lt, ha_mem⟩ := (((tendsto_matrixCoronaPsi_nhdsGT_atBot A hlstar_mem).eventually
    (eventually_lt_atBot y)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_ge, hb_gt⟩ := ((eventually_ge_atTop (a + 1)).and
    ((tendsto_matrixCoronaPsi_atTop hA).eventually (eventually_gt_atTop y))).exists
  have hsub : Icc a b ⊆ Ioi (matrixCoronaLambdaStar A) := fun _ hx ↦ lt_of_lt_of_le ha_mem hx.1
  have hcont := (continuousOn_matrixCoronaPsi A).mono
    (hsub.trans (Ioi_matrixCoronaLambdaStar_subset_compl_matrixCoronaOmegaZeroSet hA hk))
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith) hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨x, hsub hx, hfx⟩

/-- For real symmetric $A$, $\psi_A$ maps `matrixCoronaRightBranch A` bijectively onto
$\mathbb{R}$. -/
theorem bijOn_matrixCoronaPsi_matrixCoronaRightBranch {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Set.BijOn (matrixCoronaPsi A) (matrixCoronaRightBranch A) Set.univ := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · rw [matrixCoronaRightBranch_eq_univ_of_matrixMainOtherCount_eq_zero A hk]
    have hc : ((Fintype.card ι : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨mapsTo_univ _ _, fun x₁ _ x₂ _ h ↦ ?_, fun y _ ↦ ⟨((Fintype.card ι : ℝ) + 1) * y,
      trivial, by rw [matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero hA hk,
        mul_div_cancel_left₀ _ hc]⟩⟩
    rw [matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero hA hk,
      matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero hA hk,
      div_eq_div_iff hc hc] at h
    exact mul_right_cancel₀ hc h
  · rw [matrixCoronaRightBranch_eq_Ioi hA hk]
    exact bijOn_matrixCoronaPsi_Ioi hA hk

/-- The inverse $\psi_{A*}^{-1} : \mathbb{R} \to \mathrm{matrixCoronaRightBranch}(A)$ of the
rightmost branch $\psi_A|_{\mathrm{matrixCoronaRightBranch}(A)}$. -/
noncomputable def matrixCoronaPsiInv (A : Matrix ι ι ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (matrixCoronaPsi A) (matrixCoronaRightBranch A) y

theorem matrixCoronaPsiInv_def (A : Matrix ι ι ℝ) (y : ℝ) :
    matrixCoronaPsiInv A y =
      Function.invFunOn (matrixCoronaPsi A) (matrixCoronaRightBranch A) y := by rfl

/-- For symmetric $A$ with $1 \le k_A$, `matrixCoronaPsiInv A` equals `Function.invFunOn` on
`Set.Ioi (matrixCoronaLambdaStar A)`. -/
theorem matrixCoronaPsiInv_eq_invFunOn_Ioi {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) :
    matrixCoronaPsiInv A y =
      Function.invFunOn (matrixCoronaPsi A) (Set.Ioi (matrixCoronaLambdaStar A)) y := by
  rw [matrixCoronaPsiInv_def, matrixCoronaRightBranch_eq_Ioi hA hk]

/-- For symmetric $A$ and every $y \in \mathbb{R}$,
`matrixCoronaPsiInv A y ∈ matrixCoronaRightBranch A`. -/
theorem mem_matrixCoronaRightBranch_matrixCoronaPsiInv {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (y : ℝ) : matrixCoronaPsiInv A y ∈ matrixCoronaRightBranch A :=
  matrixCoronaPsiInv_def A y ▸
    Function.invFunOn_mem ((bijOn_matrixCoronaPsi_matrixCoronaRightBranch hA).surjOn trivial)

/-- Unconditional right-inverse identity $\psi_A(\psi_{A*}^{-1}(y)) = y$ for symmetric $A$. -/
theorem matrixCoronaPsi_matrixCoronaPsiInv_all {A : Matrix ι ι ℝ} (hA : A.IsSymm) (y : ℝ) :
    matrixCoronaPsi A (matrixCoronaPsiInv A y) = y :=
  matrixCoronaPsiInv_def A y ▸
    (bijOn_matrixCoronaPsi_matrixCoronaRightBranch hA).surjOn.rightInvOn_invFunOn trivial

/-- Closed form $\psi_{A*}^{-1}(y) = (|\iota| + 1) y$ for symmetric $A$ with $k_A = 0$. -/
theorem matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : matrixMainOtherCount A = 0) (y : ℝ) :
    matrixCoronaPsiInv A y = ((Fintype.card ι : ℝ) + 1) * y := by
  have hc : ((Fintype.card ι : ℝ) + 1) ≠ 0 := by positivity
  have hx : ((Fintype.card ι : ℝ) + 1) * y ∈ matrixCoronaRightBranch A := by
    simp [matrixCoronaRightBranch_eq_univ_of_matrixMainOtherCount_eq_zero A hk]
  have hy : matrixCoronaPsi A (((Fintype.card ι : ℝ) + 1) * y) = y := by
    rw [matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero hA hk,
      mul_div_cancel_left₀ _ hc]
  conv_lhs => rw [← hy, matrixCoronaPsiInv_def]
  exact (bijOn_matrixCoronaPsi_matrixCoronaRightBranch hA).injOn.leftInvOn_invFunOn hx

/-- For symmetric $A$ with $k_A = 0$, $\psi_{A*}^{-1}(y) \to -\infty$ as $y \to -\infty$. -/
theorem tendsto_matrixCoronaPsiInv_atBot_of_matrixMainOtherCount_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : matrixMainOtherCount A = 0) :
    Tendsto (matrixCoronaPsiInv A) atBot atBot := by
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  refine (tendsto_neg_atTop_atBot.comp
    (tendsto_const_nhds.pos_mul_atTop hc tendsto_neg_atBot_atTop)).congr fun y ↦ ?_
  dsimp
  rw [matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero hA hk]
  ring

/-- For every $y \in \mathbb{R}$, $\lambda_* < \psi_{A*}^{-1}(y)$. -/
theorem matrixCoronaLambdaStar_lt_matrixCoronaPsiInv {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) :
    matrixCoronaLambdaStar A < matrixCoronaPsiInv A y :=
  (matrixCoronaPsiInv_eq_invFunOn_Ioi hA hk y) ▸
    Function.invFunOn_mem ((bijOn_matrixCoronaPsi_Ioi hA hk).surjOn trivial)

/-- Right-inverse identity $\psi_A(\psi_{A*}^{-1}(y)) = y$ for all $y \in \mathbb{R}$. -/
@[simp]
theorem matrixCoronaPsi_matrixCoronaPsiInv {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) :
    matrixCoronaPsi A (matrixCoronaPsiInv A y) = y :=
  (matrixCoronaPsiInv_eq_invFunOn_Ioi hA hk y) ▸
    (bijOn_matrixCoronaPsi_Ioi hA hk).surjOn.rightInvOn_invFunOn trivial

/-- Left-inverse identity $\psi_{A*}^{-1}(\psi_A(\lambda)) = \lambda$ for
$\lambda > \lambda_*$. -/
theorem matrixCoronaPsiInv_matrixCoronaPsi {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) {lam : ℝ} (hlam : matrixCoronaLambdaStar A < lam) :
    matrixCoronaPsiInv A (matrixCoronaPsi A lam) = lam :=
  (matrixCoronaPsiInv_eq_invFunOn_Ioi hA hk _) ▸
    (bijOn_matrixCoronaPsi_Ioi hA hk).injOn.leftInvOn_invFunOn hlam

/-- $\psi_{A*}^{-1}$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_matrixCoronaPsiInv {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) : StrictMono (matrixCoronaPsiInv A) := fun y₁ y₂ hy ↦ by
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_matrixCoronaPsi_Ioi hA hk).monotoneOn
    (matrixCoronaLambdaStar_lt_matrixCoronaPsiInv hA hk y₂)
    (matrixCoronaLambdaStar_lt_matrixCoronaPsiInv hA hk y₁) hle
  rw [matrixCoronaPsi_matrixCoronaPsiInv hA hk y₂,
    matrixCoronaPsi_matrixCoronaPsiInv hA hk y₁] at hmono
  linarith

/-- For every real symmetric matrix $A$, $\psi_{A*}^{-1}$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_matrixCoronaPsiInv_all {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    StrictMono (matrixCoronaPsiInv A) := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · intro y₁ y₂ hy
    simp only [matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero hA hk]
    exact mul_lt_mul_of_pos_left hy (by positivity)
  · exact strictMono_matrixCoronaPsiInv hA hk

/-- $\psi_{A*}^{-1}$ is real-analytic at every point $y \in \mathbb{R}$. -/
theorem analyticAt_matrixCoronaPsiInv {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) : AnalyticAt ℝ (matrixCoronaPsiInv A) y := by
  let x := matrixCoronaPsiInv A y
  have hx_gt : matrixCoronaLambdaStar A < x := matrixCoronaLambdaStar_lt_matrixCoronaPsiInv hA hk y
  have hx_notMem := Ioi_matrixCoronaLambdaStar_subset_compl_matrixCoronaOmegaZeroSet hA hk hx_gt
  have hcomp : AnalyticAt ℝ (matrixCoronaPsiInv A ∘ matrixCoronaPsi A) x := analyticAt_id.congr
    (mem_of_superset (Ioi_mem_nhds hx_gt) fun _ hz ↦
      (matrixCoronaPsiInv_matrixCoronaPsi hA hk hz).symm)
  rw [← matrixCoronaPsi_matrixCoronaPsiInv hA hk y]
  exact (analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_matrixCoronaPsi A hx_notMem)
    (deriv_matrixCoronaPsi_pos A hx_notMem).ne').mp hcomp

/-- For every real symmetric matrix $A$, $\psi_{A*}^{-1}$ is real-analytic on $\mathbb{R}$. -/
theorem analyticAt_matrixCoronaPsiInv_all {A : Matrix ι ι ℝ} (hA : A.IsSymm) (y : ℝ) :
    AnalyticAt ℝ (matrixCoronaPsiInv A) y := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · rw [show matrixCoronaPsiInv A = fun z ↦ ((Fintype.card ι : ℝ) + 1) * z from
      funext (matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero hA hk)]
    exact analyticAt_const.mul analyticAt_id
  · exact analyticAt_matrixCoronaPsiInv hA hk y

/-- As $y \to -\infty$, $\psi_{A*}^{-1}(y) \to \lambda_*$. -/
theorem tendsto_matrixCoronaPsiInv_atBot {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    Tendsto (matrixCoronaPsiInv A) atBot (𝓝 (matrixCoronaLambdaStar A)) :=
  tendsto_order.mpr ⟨fun _ hb ↦ Eventually.of_forall fun y ↦
    hb.trans (matrixCoronaLambdaStar_lt_matrixCoronaPsiInv hA hk y), fun b hb ↦
    (eventually_lt_atBot (matrixCoronaPsi A b)).mono fun _ hy ↦
      (strictMono_matrixCoronaPsiInv hA hk hy).trans_eq
        (matrixCoronaPsiInv_matrixCoronaPsi hA hk hb)⟩

/-- For real symmetric $A$, $(\psi_{A*}^{-1}(y) : \mathrm{EReal}) \to \lambda_*$ at $-\infty$. -/
theorem tendsto_coe_matrixCoronaPsiInv_atBot {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Tendsto (fun y ↦ (matrixCoronaPsiInv A y : EReal)) atBot
      (𝓝 (matrixCoronaLambdaStarEReal A)) := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · rw [matrixCoronaLambdaStarEReal_eq_bot_of_matrixMainOtherCount_eq_zero hA hk]
    exact EReal.tendsto_coe_nhds_bot_iff.mpr
      (tendsto_matrixCoronaPsiInv_atBot_of_matrixMainOtherCount_eq_zero hA hk)
  · rw [matrixCoronaLambdaStarEReal_eq_coe_of_one_le hA hk]
    exact EReal.tendsto_coe.mpr (tendsto_matrixCoronaPsiInv_atBot hA hk)

/-- As $y \to +\infty$, $\psi_{A*}^{-1}(y) \to +\infty$. -/
theorem tendsto_matrixCoronaPsiInv_atTop {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) : Tendsto (matrixCoronaPsiInv A) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ let b' := max b (matrixCoronaLambdaStar A + 1)
    have hb' : matrixCoronaLambdaStar A < b' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    (eventually_ge_atTop (matrixCoronaPsi A b')).mono fun _ hy ↦ (le_max_left _ _).trans <|
      (matrixCoronaPsiInv_matrixCoronaPsi hA hk hb').symm.trans_le
        ((strictMono_matrixCoronaPsiInv hA hk).monotone hy)

/-- For every real symmetric matrix $A$, $\psi_{A*}^{-1}(y) \to +\infty$ as $y \to +\infty$. -/
theorem tendsto_matrixCoronaPsiInv_atTop_all {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Tendsto (matrixCoronaPsiInv A) atTop atTop := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · rw [show matrixCoronaPsiInv A = fun z ↦ ((Fintype.card ι : ℝ) + 1) * z from
      funext (matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero hA hk)]
    exact tendsto_const_nhds.pos_mul_atTop (by positivity) tendsto_id
  · exact tendsto_matrixCoronaPsiInv_atTop hA hk

/-- Value at $0$: $\psi_{A*}^{-1}(0) = -\min(\mathrm{ev}_{\mathrm{M}}(A) \cup \{-2\}) - 2$. -/
theorem matrixCoronaPsiInv_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) :
    matrixCoronaPsiInv A 0 = -sInf (matrixMainEigenvalues A ∪ {-2}) - 2 := by
  let α₁ := matrixMainAugOrderEmb A 0
  have hgt : matrixCoronaLambdaStar A < -α₁ - 2 := (matrixCoronaLambdaStar_mem_Ioo hA hk).2
  have hpsi0 : matrixCoronaPsi A (-α₁ - 2) = 0 := by
    rcases matrixMainAugOrderEmb_mem A 0 with hmain | hEq
    · by_cases hne : α₁ = -2
      · rw [hne, show -(-2 : ℝ) - 2 = 0 by ring, matrixCoronaPsi_zero]
      · exact matrixCoronaPsi_neg_sub_two A ⟨hmain, hne⟩
    · have hEq' : α₁ = -2 := mem_singleton_iff.mp hEq
      rw [hEq', show -(-2 : ℝ) - 2 = 0 by ring, matrixCoronaPsi_zero]
  rw [← matrixMainAugOrderEmb_zero_eq_sInf,
    ← matrixCoronaPsiInv_matrixCoronaPsi hA hk hgt, hpsi0]

/-- For real symmetric $A$ on nonempty $\iota$,
$\psi_{A*}^{-1}(0) = -\min(\mathrm{ev}_{\mathrm{M}}(A) \cup \{-2\}) - 2$. -/
theorem matrixCoronaPsiInv_zero_of_nonempty [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    matrixCoronaPsiInv A 0 = -sInf (matrixMainEigenvalues A ∪ {-2}) - 2 := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · rw [matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero hA hk, mul_zero,
      (matrixMainOtherCount_eq_zero_iff hA).mp hk, union_self, csInf_singleton]
    ring
  · exact matrixCoronaPsiInv_zero hA hk

/-- For every $y \in \mathbb{R}$, $\psi_{A*}^{-1}(y)$ is the largest real solution $\lambda$ to
$\psi_A(\lambda) = y$. -/
theorem isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) :
    IsGreatest {lam : ℝ | matrixCoronaPsi A lam = y} (matrixCoronaPsiInv A y) := by
  refine ⟨matrixCoronaPsi_matrixCoronaPsiInv hA hk y, fun x hx ↦ ?_⟩
  by_cases hle : x ≤ matrixCoronaLambdaStar A
  · exact hle.trans (matrixCoronaLambdaStar_lt_matrixCoronaPsiInv hA hk y).le
  · push Not at hle
    rw [← hx, matrixCoronaPsiInv_matrixCoronaPsi hA hk hle]

/-- For real symmetric $A$ and $y \in \mathbb{R}$, $\psi_{A*}^{-1}(y)$ is the largest real solution
$\lambda$ to $\psi_A(\lambda) = y$. -/
theorem isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv_all {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (y : ℝ) : IsGreatest {lam : ℝ | matrixCoronaPsi A lam = y} (matrixCoronaPsiInv A y) := by
  rcases Nat.eq_zero_or_pos (matrixMainOtherCount A) with hk | hk
  · have hc : ((Fintype.card ι : ℝ) + 1) ≠ 0 := by positivity
    refine ⟨matrixCoronaPsi_matrixCoronaPsiInv_all hA y, fun lam hlam ↦ le_of_eq ?_⟩
    change matrixCoronaPsi A lam = y at hlam
    rw [matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero hA hk,
      div_eq_iff hc] at hlam
    rw [matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero hA hk,
      hlam, mul_comm]
  · exact isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv hA hk y

/-- For every $y \in \mathbb{R}$, $\psi_{A*}^{-1}(y)$ is the largest element of
$\{\lambda \notin \mathrm{matrixCoronaOmegaZeroSet}(A) \mid \psi_A(\lambda) = y\}$. -/
theorem isGreatest_notMem_and_matrixCoronaPsi_eq_matrixCoronaPsiInv {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) :
    IsGreatest {lam : ℝ | lam ∉ matrixCoronaOmegaZeroSet A ∧ matrixCoronaPsi A lam = y}
      (matrixCoronaPsiInv A y) :=
  ⟨⟨Ioi_matrixCoronaLambdaStar_subset_compl_matrixCoronaOmegaZeroSet hA hk
      (matrixCoronaLambdaStar_lt_matrixCoronaPsiInv hA hk y),
      matrixCoronaPsi_matrixCoronaPsiInv hA hk y⟩,
    fun _ hlam ↦ (isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv hA hk y).2 hlam.2⟩

/-- Supremum characterization $\psi_{A*}^{-1}(y) = \sup \{\lambda \in \mathbb{R} \mid
\psi_A(\lambda) = y\}$. -/
theorem matrixCoronaPsiInv_eq_sSup {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hk : 1 ≤ matrixMainOtherCount A) (y : ℝ) :
    matrixCoronaPsiInv A y = sSup {lam : ℝ | matrixCoronaPsi A lam = y} :=
  ((isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv hA hk y).csSup_eq).symm

/-- Unconditional supremum $\psi_{A*}^{-1}(y) = \sup \{\lambda \in \mathbb{R} \mid
\psi_A(\lambda) = y\}$ for real symmetric $A$. -/
theorem matrixCoronaPsiInv_eq_sSup_all {A : Matrix ι ι ℝ} (hA : A.IsSymm) (y : ℝ) :
    matrixCoronaPsiInv A y = sSup {lam : ℝ | matrixCoronaPsi A lam = y} :=
  (isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv_all hA y).csSup_eq.symm

/-! ### 5. Non-Vacuity Benchmark Examples -/

/-- The $2 \times 2$ negative all-ones matrix $-J_2$, whose unique main eigenvalue is $-2$
($k_A = 0$). -/
def negAllOnesFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ -1

@[simp]
theorem negAllOnesFinTwo_def : negAllOnesFinTwo = Matrix.of fun _ _ ↦ -1 := by rfl

/-- `negAllOnesFinTwo` is symmetric. -/
theorem isSymm_negAllOnesFinTwo : negAllOnesFinTwo.IsSymm := by
  ext i j
  simp [negAllOnesFinTwo_def]

/-- `negAllOnesFinTwo` has `matrixMainOtherCount = 0`, $\omega_{-J_2}(\lambda) = 3$,
$\psi_{-J_2}(\lambda) = \lambda / 3$, and $\psi_{-J_2 *}^{-1}(y) = 3 y$. -/
theorem matrixMainOtherCount_negAllOnesFinTwo :
    matrixMainOtherCount negAllOnesFinTwo = 0 ∧
      (∀ lam : ℝ, matrixCoronaOmega negAllOnesFinTwo lam = 3) ∧
      (∀ lam : ℝ, matrixCoronaPsi negAllOnesFinTwo lam = lam / 3) ∧
      (∀ y : ℝ, matrixCoronaPsiInv negAllOnesFinTwo y = 3 * y) := by
  have hk : matrixMainOtherCount negAllOnesFinTwo = 0 := by
    rw [matrixMainOtherCount_eq_zero_iff isSymm_negAllOnesFinTwo]
    refine Subset.antisymm (fun α hα ↦ ?_) (singleton_subset_iff.mpr ?_)
    · rw [mem_matrixMainEigenvalues_iff, isMatrixMainEigenvalue_iff] at hα
      rcases hα with ⟨v, hv, hsum⟩
      have hv0 := congrFun hv 0
      have hv1 := congrFun hv 1
      simp only [negAllOnesFinTwo_def, mulVec, dotProduct, of_apply, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul] at hv0 hv1 hsum
      have hadd : (α + 2) * (v 0 + v 1) = 0 := by linarith
      exact mem_singleton_iff.mpr (by linarith [(mul_eq_zero.mp hadd).resolve_right hsum])
    · rw [mem_matrixMainEigenvalues_iff, isMatrixMainEigenvalue_iff]
      refine ⟨1, ?_, by simp⟩
      ext i
      simp [negAllOnesFinTwo_def, mulVec, dotProduct]
  refine ⟨hk, fun lam ↦ ?_, fun lam ↦ ?_, fun y ↦ ?_⟩
  · rw [matrixCoronaOmega_eq_card_add_one_of_matrixMainOtherCount_eq_zero
      isSymm_negAllOnesFinTwo hk lam]
    norm_num
  · rw [matrixCoronaPsi_eq_div_card_add_one_of_matrixMainOtherCount_eq_zero
      isSymm_negAllOnesFinTwo hk lam]
    norm_num
  · rw [matrixCoronaPsiInv_eq_mul_card_add_one_of_matrixMainOtherCount_eq_zero
      isSymm_negAllOnesFinTwo hk y]
    norm_num

/-- The 3-vertex path graph $P_3$ has symmetric real adjacency matrix with $k_{P_3} \ge 1$,
jointly witnessing all hypotheses of the non-constant $\omega_A$, $\psi_A$, and $\psi_{A*}^{-1}$
theorems on a non-regular graph. -/
theorem one_le_matrixMainOtherCount_pathGraph_three :
    ((pathGraph 3).adjMatrix ℝ).IsSymm ∧
      1 ≤ matrixMainOtherCount ((pathGraph 3).adjMatrix ℝ) := by
  refine ⟨isSymm_adjMatrix _, ?_⟩
  have hcard : (matrixMainEigenvalues ((pathGraph 3).adjMatrix ℝ)).ncard = 2 := by
    rw [matrixMainEigenvalues_adjMatrix]
    exact ncard_mainEigenvalues_pathGraph_three
  have hle : (matrixMainEigenvalues ((pathGraph 3).adjMatrix ℝ)).ncard ≤
      (matrixMainEigenvalues ((pathGraph 3).adjMatrix ℝ) ∪ {-2}).ncard :=
    Set.ncard_le_ncard Set.subset_union_left
      ((finite_matrixMainEigenvalues ((pathGraph 3).adjMatrix ℝ)).union
        (Set.finite_singleton (-2)))
  rw [hcard, ncard_matrixMainEigenvalues_union_neg_two] at hle
  omega

end DenPolyAndPsi

end Papers.arxiv_2512_17258
