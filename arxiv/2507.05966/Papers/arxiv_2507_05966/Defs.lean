module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Optimization.FirstOrder.GeneralizedSmoothness
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sign-Like Descent Formulation, Smoothness, Variance, and Conditions for Adam

Foundational definitions, smoothness and variance hierarchies, structural convergence conditions,
and nontriviality/separation witnesses for the sign-like descent analysis of Adam without bias
correction (`arXiv:2507.05966v1`, Section 2).

## Main declarations

- **Uncorrected Adam & effective constants**:
  `Papers.arxiv_2507_05966.adamUncorrectedStep`,
  `Papers.arxiv_2507_05966.adamUncorrectedRollout`,
  `Papers.arxiv_2507_05966.adamUpdateRatio`,
  `Papers.arxiv_2507_05966.adamRatioBound`,
  `Papers.arxiv_2507_05966.effectiveSmoothness`,
  `Papers.arxiv_2507_05966.effectiveNoise`,
  `Papers.arxiv_2507_05966.paperEffectiveNoise`.
- **Objective regularity & generalized smoothness hierarchy**:
  `Papers.arxiv_2507_05966.HasBoundedInfimum`,
  `Papers.arxiv_2507_05966.IsLSmooth`,
  `Papers.arxiv_2507_05966.IsAffineSmooth`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.IsLSmooth.isAffineSmooth`,
  `Papers.arxiv_2507_05966.IsAffineSmooth.isGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.IsLSmooth.isGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isAffineSmooth_of_exponent_one`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isLSmooth_of_right_zero`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isLSmooth_of_exponent_zero`,
  `Papers.arxiv_2507_05966.isGeneralizedPowerSmooth_of_isPowerSmooth`,
  `Papers.arxiv_2507_05966.isGeneralizedPowerSmooth_of_isPowerSmooth_of_lp_zero`,
  `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth.isPowerSmooth`.
- **Stochastic gradients & variance hierarchy**:
  `Papers.arxiv_2507_05966.IsStochasticGradient`,
  `Papers.arxiv_2507_05966.HasBoundedVariance`,
  `Papers.arxiv_2507_05966.HasAffineVariance`,
  `Papers.arxiv_2507_05966.HasPAffineVariance`,
  `Papers.arxiv_2507_05966.HasConditionalBoundedVariance`,
  `Papers.arxiv_2507_05966.HasConditionalAffineVariance`,
  `Papers.arxiv_2507_05966.HasConditionalPAffineVariance`,
  `Papers.arxiv_2507_05966.HasBoundedVariance.hasAffineVariance`,
  `Papers.arxiv_2507_05966.HasAffineVariance.hasPAffineVariance`,
  `Papers.arxiv_2507_05966.HasBoundedVariance.hasPAffineVariance`,
  `Papers.arxiv_2507_05966.HasPAffineVariance.hasAffineVariance_of_exponent_two`,
  `Papers.arxiv_2507_05966.HasPAffineVariance.hasBoundedVariance_of_right_zero`,
  `Papers.arxiv_2507_05966.HasPAffineVariance.hasBoundedVariance_of_exponent_zero`.
- **Structural convergence conditions**:
  `Papers.arxiv_2507_05966.HasPathwiseGradNormRatioBound`,
  `Papers.arxiv_2507_05966.HasExpectedGradNormRatioBound`,
  `Papers.arxiv_2507_05966.HasPathwiseGradNormRatioBound.toExpected_of_deterministic`,
  `Papers.arxiv_2507_05966.HasIdenticallyDistributedCoords`,
  `Papers.arxiv_2507_05966.HasUncorrelatedUpdateGrad`,
  `Papers.arxiv_2507_05966.HasGradL1L2Ratio`.
- **Nontriviality & separation witnesses**:
  `Papers.arxiv_2507_05966.exists_isGeneralizedPowerSmooth_nontrivial`,
  `Papers.arxiv_2507_05966.exists_isPowerSmooth_not_isGeneralizedPowerSmooth`,
  `Papers.arxiv_2507_05966.exists_hasPAffineVariance_bool`,
  `Papers.arxiv_2507_05966.exists_conditions_one_two_three_nontrivial`.

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- Section 1 & Section 2.2 (Eq. (1), lines 143–152 and 288): `adamUncorrectedStep`,
  `adamUncorrectedRollout`.
- Section 2.1 & Section 3 (lines 220 and 441): `EuclideanSpace.l1Norm`
  (`PaperLib.Optimization.SparseSphere.Basic`), `adamUpdateRatio`, `adamRatioBound`,
  `effectiveSmoothness`, `effectiveNoise`, `paperEffectiveNoise`.
- Section 2.3, Assumption A (line 294): `HasBoundedInfimum`.
- Section 2.3, Assumptions B.1–B.3 (lines 296–314): `IsLSmooth`, `IsAffineSmooth`,
  `IsGeneralizedPowerSmooth`, and hierarchy / PaperLib bridge theorems.
- Section 2.3, Assumptions C.1–C.3 (lines 317–336): `IsStochasticGradient`,
  `HasConditionalBoundedVariance`, `HasConditionalAffineVariance`,
  `HasConditionalPAffineVariance` (filtration-conditional bounds matching pointwise-in-$x$ noise),
  together with their weaker unconditional expectations `HasBoundedVariance`, `HasAffineVariance`,
  `HasPAffineVariance` and hierarchy theorems.
- Section 2.3, Conditions 1–3 (lines 342–349) & Corollary 3.3 proof (lines 1044–1052):
  `HasPathwiseGradNormRatioBound`, `HasExpectedGradNormRatioBound`,
  `HasIdenticallyDistributedCoords`, `HasUncorrelatedUpdateGrad`, `HasGradL1L2Ratio`.

## Formalization Notes

1. **Effective noise constant $\hat{\sigma}$**: Section 3 Theorem 3.1 (line 441), Section 3
   Corollary 3.3 (line 475), and Section 4 Proof Sketch (line 580) write
   $\hat{\sigma} := \sigma_0 + \sqrt{(2-p)/2}$, omitting the factor $\sigma_1$ retained in
   Eq. (17) (line 564), Eq. (50) (line 970), and Eq. (51) (line 981),
   $\sigma_0 + \sqrt{(2-p)/2}\,\sigma_1$. Both `effectiveNoise` (with $\sigma_1$) and
   `paperEffectiveNoise` (without $\sigma_1$) are provided.
2. **Nonnegativity vs. strict positivity in Assumptions B.3 and C.1**: Assumption B.3 (line 308)
   states $L_0, L_1 > 0$ while the immediately following remark (line 314) sets $L_1 = 0$ to
   recover Assumption B.1; similarly Assumption C.1 (line 317) states $\sigma_0 > 0$ while
   Assumptions C.2–C.3 state $\sigma_0, \sigma_1 \ge 0$. Requiring $0 \le L_0, L_1$ and
   $0 \le \sigma_0$ ensures the hierarchy reductions `B.1 → B.2 → B.3` and `C.1 → C.2 → C.3`
   hold unconditionally.
3. **Global first-order $(L_0, L_1, q)$-smoothness vs. Hessian-norm power smoothness**:
   Assumption B.3 (line 311) states the global gradient inequality
   $\|\nabla F(y) - \nabla F(x)\|_2 \le (L_0 + L_1 \|\nabla F(x)\|_2^q)\|x - y\|_2$ for all
   $x, y \in \mathbb{R}^d$ (requiring differentiability of $F$ so `gradient F` is non-totalized).
   While this implies PaperLib `Optimization.IsPowerSmooth` for $C^2$ functions with $q < 1$, the
   converse holds globally for $q = 0$ (or $L_1 = 0$) and fails for $0 < q < 1$ (witnessed by
   $F(x) = x_0^4 / 4 + x_0^2 / 2$ in `exists_isPowerSmooth_not_isGeneralizedPowerSmooth`).
4. **Conditional vs. unconditional variance (Assumptions C.1–C.3)**: Assumptions C.1–C.3
   (lines 317–333) are stated pointwise in $\bm{x}$, yielding conditional variance bounds given
   $\mathcal{F}_t$ (`HasConditionalBoundedVariance`, `HasConditionalAffineVariance`,
   `HasConditionalPAffineVariance`). Positive theorems under `HasExpectedGradNormRatioBound` also
   hold under the strictly weaker unconditional predicates (`HasBoundedVariance`,
   `HasAffineVariance`, `HasPAffineVariance`), while under the conditional predicates the main
   theorems hold directly with literal pathwise Condition 1 (`HasPathwiseGradNormRatioBound`).
5. **Conditions 1–3 formalization notes**: Condition 1 (line 342) is pathwise
   (`HasPathwiseGradNormRatioBound`), whereas Appendix B.3 Eq. (48) step `(x)` (lines 943–944)
   writes the expectation ratio `HasExpectedGradNormRatioBound` (not implied by pathwise
   Condition 1).
   Condition 2 (line 345) specifies i.i.d. coordinates; positive theorems require only identical
   coordinate distributions (`HasIdenticallyDistributedCoords`), while Corollary 3.3 counterexamples
   and witnesses verify coordinatewise `iIndepFun` as well. Condition 3 (line 349) writes
   $\nabla F(\bm{x})$ on the right-hand side in place of $\nabla F(\bm{x}_t)$, and the proof of
   Corollary 3.3 (line 1049) only uses the lower bound
   $(\sqrt{d}/C_1)\|\nabla F(\bm{x}_t)\|_2 \le \|\nabla F(\bm{x}_t)\|_1$ (matching Figure 2's
   upper bound on $C_1$). Step `(i)` of Appendix C (line 1052) claims $u_t^{(j)}$ and
   $|\nabla F(\bm{x}_t^{(j)})|$ are independent, which fails along coupled stochastic Adam
   trajectories (`not_hasUncorrelatedUpdateGrad_of_conditions`) and is formalized via the
   weaker inequality `HasUncorrelatedUpdateGrad`.
-/

public section

open Optimization Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2507_05966

/-! ### Uncorrected Adam algorithm and effective problem constants -/

section UncorrectedAdam

/-- Single step of Algorithm 1 without bias correction (Section 2.2 of Peng et al.): updates
`firstMoment` (`m_t = β₁ m_{t-1} + (1 - β₁) g_t`), `secondMoment`
(`v_t = β₂ v_{t-1} + (1 - β₂) g_t^2`), and `params`
(`x_{t+1} = x_t - γ m_t / (√v_t + ε)`). -/
@[expose]
noncomputable def adamUncorrectedStep {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : AdamState (Fin d) where
  step := st.step + 1
  params := fun j ↦ st.params j - cfg.lr *
    ((cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j) /
      (Real.sqrt (cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2) + cfg.eps))
  firstMoment := fun j ↦ cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j
  secondMoment := fun j ↦ cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamUncorrectedStep`. -/
theorem adamUncorrectedStep_def {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    adamUncorrectedStep cfg st g =
      { step := st.step + 1
        params := fun j ↦ st.params j - cfg.lr *
          ((cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j) /
            (Real.sqrt (cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2) +
              cfg.eps))
        firstMoment := fun j ↦ cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j
        secondMoment := fun j ↦ cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2 } :=
  rfl

@[simp, grind =]
theorem adamUncorrectedStep_step {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : (adamUncorrectedStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem adamUncorrectedStep_firstMoment {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (j : Fin d) : (adamUncorrectedStep cfg st g).firstMoment j =
    cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j := rfl

@[simp, grind =]
theorem adamUncorrectedStep_secondMoment {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (j : Fin d) : (adamUncorrectedStep cfg st g).secondMoment j =
    cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2 := rfl

@[simp, grind =]
theorem adamUncorrectedStep_params {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (adamUncorrectedStep cfg st g).params j = st.params j - cfg.lr *
      ((cfg.beta1 * st.firstMoment j + (1 - cfg.beta1) * g j) /
        (Real.sqrt (cfg.beta2 * st.secondMoment j + (1 - cfg.beta2) * (g j) ^ 2) + cfg.eps)) :=
  rfl

/-- Single-step nonnegativity preservation of `secondMoment` for `adamUncorrectedStep` when
`0 ≤ cfg.beta2 ≤ 1`. -/
theorem adamUncorrectedStep_secondMoment_nonneg {d : ℕ} (cfg : AdamParams)
    (st : AdamState (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment j) :
    0 ≤ (adamUncorrectedStep cfg st g).secondMoment j :=
  add_nonneg (mul_nonneg hβ2_0 hv) (mul_nonneg (sub_nonneg.mpr hβ2_1) (sq_nonneg _))

/-- `n`-step rollout of Algorithm 1 without bias correction under a time-varying gradient oracle
`grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def adamUncorrectedRollout {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → AdamState (Fin d) → AdamState (Fin d)
  | 0, st => st
  | n + 1, st =>
    let s := adamUncorrectedRollout cfg grad n st
    adamUncorrectedStep cfg s (grad s.step (WithLp.toLp 2 s.params))

@[simp, grind =]
theorem adamUncorrectedRollout_zero {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (st : AdamState (Fin d)) :
    adamUncorrectedRollout cfg grad 0 st = st := rfl

@[simp, grind =]
theorem adamUncorrectedRollout_succ {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (st : AdamState (Fin d)) : adamUncorrectedRollout cfg grad (n + 1) st =
    adamUncorrectedStep cfg (adamUncorrectedRollout cfg grad n st)
      (grad (adamUncorrectedRollout cfg grad n st).step
        (WithLp.toLp 2 (adamUncorrectedRollout cfg grad n st).params)) := rfl

@[simp, grind =]
theorem adamUncorrectedRollout_step {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (st : AdamState (Fin d)) :
    (adamUncorrectedRollout cfg grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [adamUncorrectedRollout_succ, adamUncorrectedStep_step, ih]; omega

/-- Semigroup composition law for `Papers.arxiv_2507_05966.adamUncorrectedRollout`. -/
theorem adamUncorrectedRollout_add {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m n : ℕ) (st : AdamState (Fin d)) : adamUncorrectedRollout cfg grad (m + n) st =
    adamUncorrectedRollout cfg grad n (adamUncorrectedRollout cfg grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, adamUncorrectedRollout_succ, adamUncorrectedRollout_succ, ih]

/-- Rollout invariance of coordinatewise second-moment nonnegativity when `0 ≤ cfg.beta2 ≤ 1`. -/
theorem adamUncorrectedRollout_secondMoment_nonneg {d : ℕ} (cfg : AdamParams)
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (st : AdamState (Fin d)) (j : Fin d)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment j) :
    0 ≤ (adamUncorrectedRollout cfg grad n st).secondMoment j := by
  induction n with
  | zero => exact hv
  | succ n ih => exact adamUncorrectedStep_secondMoment_nonneg cfg _ _ j hβ2_0 hβ2_1 ih

/-- Coordinatewise sign-like update ratio `u_t^{(j)} = |m_t^{(j)}| / (√(v_t^{(j)}) + ε)`. -/
@[expose]
noncomputable def adamUpdateRatio {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (j : Fin d) : ℝ :=
  |st.firstMoment j| / (Real.sqrt (st.secondMoment j) + cfg.eps)

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamUpdateRatio`. -/
theorem adamUpdateRatio_def {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d)) (j : Fin d) :
    adamUpdateRatio cfg st j = |st.firstMoment j| / (Real.sqrt (st.secondMoment j) + cfg.eps) :=
  rfl

@[simp, grind =]
theorem adamUpdateRatio_apply {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d)) (j : Fin d) :
    adamUpdateRatio cfg st j = |st.firstMoment j| / (Real.sqrt (st.secondMoment j) + cfg.eps) :=
  rfl

/-- Nonnegativity of `adamUpdateRatio` when `0 ≤ cfg.eps`. -/
theorem adamUpdateRatio_nonneg {d : ℕ} (cfg : AdamParams) (st : AdamState (Fin d))
    (j : Fin d) (heps : 0 ≤ cfg.eps) : 0 ≤ adamUpdateRatio cfg st j :=
  div_nonneg (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _) heps)

/-- Parameter displacement identity in terms of `adamUpdateRatio` for `adamUncorrectedStep`. -/
theorem abs_adamUncorrectedStep_params_sub_eq {d : ℕ} (cfg : AdamParams)
    (st : AdamState (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (hlr : 0 ≤ cfg.lr) (heps : 0 < cfg.eps) :
    |(adamUncorrectedStep cfg st g).params j - st.params j| =
      cfg.lr * adamUpdateRatio cfg (adamUncorrectedStep cfg st g) j := by
  have hden : 0 < Real.sqrt ((adamUncorrectedStep cfg st g).secondMoment j) + cfg.eps :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps
  rw [adamUncorrectedStep_secondMoment] at hden
  rw [adamUncorrectedStep_params, adamUpdateRatio_apply, adamUncorrectedStep_firstMoment,
    adamUncorrectedStep_secondMoment, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
    abs_of_nonneg hlr, abs_of_pos hden]

/-- Uniform coordinatewise upper bound `R = (1 - β₁) / (√(1 - β₂) √(1 - β₁² / β₂))` on the
uncorrected Adam update ratio when `β₁² < β₂`. -/
@[expose]
noncomputable def adamRatioBound (cfg : AdamParams) : ℝ :=
  (1 - cfg.beta1) / (Real.sqrt (1 - cfg.beta2) * Real.sqrt (1 - cfg.beta1 ^ 2 / cfg.beta2))

/-- Definitional unfolding of `Papers.arxiv_2507_05966.adamRatioBound`. -/
theorem adamRatioBound_def (cfg : AdamParams) : adamRatioBound cfg =
    (1 - cfg.beta1) / (Real.sqrt (1 - cfg.beta2) * Real.sqrt (1 - cfg.beta1 ^ 2 / cfg.beta2)) :=
  rfl

@[simp, grind =]
theorem adamRatioBound_apply (cfg : AdamParams) : adamRatioBound cfg =
    (1 - cfg.beta1) / (Real.sqrt (1 - cfg.beta2) * Real.sqrt (1 - cfg.beta1 ^ 2 / cfg.beta2)) :=
  rfl

/-- Strict positivity of `adamRatioBound cfg` when `cfg.beta1 < 1`, `0 < cfg.beta2 < 1`, and
`cfg.beta1 ^ 2 < cfg.beta2`. -/
theorem adamRatioBound_pos {cfg : AdamParams} (hβ1 : cfg.beta1 < 1) (hβ2_0 : 0 < cfg.beta2)
    (hβ2_1 : cfg.beta2 < 1) (hβ : cfg.beta1 ^ 2 < cfg.beta2) : 0 < adamRatioBound cfg := by
  rw [adamRatioBound_apply]
  exact div_pos (sub_pos.mpr hβ1)
    (mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hβ2_1))
      (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hβ2_0).mpr hβ))))

/-- Effective smoothness constant `L̂ = L₀ + (1 - q) * L₁` appearing in Young-inequality
linearizations of `(L₀, L₁, q)`-smoothness. -/
@[expose]
def effectiveSmoothness (L₀ L₁ q : ℝ) : ℝ := L₀ + (1 - q) * L₁

/-- Definitional unfolding of `Papers.arxiv_2507_05966.effectiveSmoothness`. -/
theorem effectiveSmoothness_def (L₀ L₁ q : ℝ) :
    effectiveSmoothness L₀ L₁ q = L₀ + (1 - q) * L₁ := rfl

@[simp, grind =]
theorem effectiveSmoothness_apply (L₀ L₁ q : ℝ) :
    effectiveSmoothness L₀ L₁ q = L₀ + (1 - q) * L₁ := rfl

/-- Nonnegativity of `effectiveSmoothness L₀ L₁ q` when `0 ≤ L₀`, `0 ≤ L₁`, and `q ≤ 1`. -/
theorem effectiveSmoothness_nonneg {L₀ L₁ q : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hq : q ≤ 1) :
    0 ≤ effectiveSmoothness L₀ L₁ q :=
  add_nonneg hL₀ (mul_nonneg (sub_nonneg.mpr hq) hL₁)

/-- Effective noise constant `σ̂ = σ₀ + √((2 - p) / 2) * σ₁` from the Young-inequality
reduction of `p`-affine variance (Eq. (50) of Peng et al., line 970). -/
@[expose]
noncomputable def effectiveNoise (σ₀ σ₁ p : ℝ) : ℝ :=
  σ₀ + Real.sqrt ((2 - p) / 2) * σ₁

/-- Definitional unfolding of `Papers.arxiv_2507_05966.effectiveNoise`. -/
theorem effectiveNoise_def (σ₀ σ₁ p : ℝ) :
    effectiveNoise σ₀ σ₁ p = σ₀ + Real.sqrt ((2 - p) / 2) * σ₁ := rfl

@[simp, grind =]
theorem effectiveNoise_apply (σ₀ σ₁ p : ℝ) :
    effectiveNoise σ₀ σ₁ p = σ₀ + Real.sqrt ((2 - p) / 2) * σ₁ := rfl

/-- Nonnegativity of `effectiveNoise σ₀ σ₁ p` when `0 ≤ σ₀` and `0 ≤ σ₁`. -/
theorem effectiveNoise_nonneg {σ₀ σ₁ p : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) :
    0 ≤ effectiveNoise σ₀ σ₁ p :=
  add_nonneg hσ₀ (mul_nonneg (Real.sqrt_nonneg _) hσ₁)

/-- Literal preprint effective noise constant `σ₀ + √((2 - p) / 2)` from Theorem 3.1 / Eq. (51)
of Peng et al. (which omits the factor `σ₁`), provided for counterexamples. -/
@[expose]
noncomputable def paperEffectiveNoise (σ₀ p : ℝ) : ℝ :=
  σ₀ + Real.sqrt ((2 - p) / 2)

/-- Definitional unfolding of `Papers.arxiv_2507_05966.paperEffectiveNoise`. -/
theorem paperEffectiveNoise_def (σ₀ p : ℝ) :
    paperEffectiveNoise σ₀ p = σ₀ + Real.sqrt ((2 - p) / 2) := rfl

@[simp, grind =]
theorem paperEffectiveNoise_apply (σ₀ p : ℝ) :
    paperEffectiveNoise σ₀ p = σ₀ + Real.sqrt ((2 - p) / 2) := rfl

/-- Nonnegativity of `paperEffectiveNoise σ₀ p` when `0 ≤ σ₀`. -/
theorem paperEffectiveNoise_nonneg {σ₀ p : ℝ} (hσ₀ : 0 ≤ σ₀) :
    0 ≤ paperEffectiveNoise σ₀ p :=
  add_nonneg hσ₀ (Real.sqrt_nonneg _)

end UncorrectedAdam

/-! ### Objective regularity and generalized smoothness assumptions (Assumptions A & B.1–B.3) -/

section SmoothnessAssumptions

/-- **Assumption A (Bounded Infimum)**: there exists `FStar : ℝ` such that `FStar ≤ F x` for all
`x : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def HasBoundedInfimum {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ FStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasBoundedInfimum`. -/
theorem hasBoundedInfimum_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedInfimum F = ∃ FStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x := rfl

theorem hasBoundedInfimum_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedInfimum F ↔ ∃ FStar : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x := Iff.rfl

/-- **Assumption B.1 ($L$-Smoothness)**: `0 ≤ L`, `F` is differentiable everywhere, and
`‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖` for all `x, y : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def IsLSmooth {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsLSmooth`. -/
theorem isLSmooth_def {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : IsLSmooth L F =
    (0 ≤ L ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖) := rfl

theorem isLSmooth_iff {d : ℕ} (L : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : IsLSmooth L F ↔
    (0 ≤ L ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖) := Iff.rfl

theorem IsLSmooth.nonneg {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : 0 ≤ L := h.1

theorem IsLSmooth.differentiable {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : Differentiable ℝ F := h.2.1

theorem IsLSmooth.norm_gradient_sub_le {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F y - gradient F x‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- **Assumption B.2 ($(L₀, L₁)$-Smoothness)**: `0 ≤ L₀`, `0 ≤ L₁`, `F` is differentiable
everywhere, and `‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖` for all
`x, y : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def IsAffineSmooth {d : ℕ} (L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsAffineSmooth`. -/
theorem isAffineSmooth_def {d : ℕ} (L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAffineSmooth L₀ L₁ F = (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖) := rfl

theorem isAffineSmooth_iff {d : ℕ} (L₀ L₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAffineSmooth L₀ L₁ F ↔ (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖) := Iff.rfl

theorem IsAffineSmooth.nonneg_left {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) : 0 ≤ L₀ := h.1

theorem IsAffineSmooth.nonneg_right {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) : 0 ≤ L₁ := h.2.1

theorem IsAffineSmooth.differentiable {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) : Differentiable ℝ F := h.2.2.1

theorem IsAffineSmooth.norm_gradient_sub_le {d : ℕ} {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsAffineSmooth L₀ L₁ F) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖) * ‖x - y‖ := h.2.2.2 x y

/-- **Assumption B.3 (Generalized $(L₀, L₁, q)$-Smoothness)**: `0 ≤ L₀`, `0 ≤ L₁`, `0 ≤ q ≤ 1`,
`F` is differentiable everywhere, and
`‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖` for all
`x, y : EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def IsGeneralizedPowerSmooth {d : ℕ} (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ q ∧ q ≤ 1 ∧ Differentiable ℝ F ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`. -/
theorem isGeneralizedPowerSmooth_def {d : ℕ} (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGeneralizedPowerSmooth L₀ L₁ q F = (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ q ∧ q ≤ 1 ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖) := rfl

theorem isGeneralizedPowerSmooth_iff {d : ℕ} (L₀ L₁ q : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGeneralizedPowerSmooth L₀ L₁ q F ↔ (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 ≤ q ∧ q ≤ 1 ∧ Differentiable ℝ F ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖) := Iff.rfl

theorem IsGeneralizedPowerSmooth.nonneg_left {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) : 0 ≤ L₀ := h.1

theorem IsGeneralizedPowerSmooth.nonneg_right {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) : 0 ≤ L₁ := h.2.1

theorem IsGeneralizedPowerSmooth.exponent_nonneg {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    0 ≤ q := h.2.2.1

theorem IsGeneralizedPowerSmooth.exponent_le_one {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    q ≤ 1 := h.2.2.2.1

theorem IsGeneralizedPowerSmooth.differentiable {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F) :
    Differentiable ℝ F := h.2.2.2.2.1

theorem IsGeneralizedPowerSmooth.norm_gradient_sub_le {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F y - gradient F x‖ ≤ (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖x - y‖ :=
  h.2.2.2.2.2 x y

/-- Classical $L$-smoothness implies $(L, 0)$-affine smoothness. -/
theorem IsLSmooth.isAffineSmooth {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : IsAffineSmooth L 0 F :=
  ⟨h.nonneg, le_refl 0, h.differentiable, fun x y ↦ by
    simpa only [zero_mul, add_zero] using h.norm_gradient_sub_le x y⟩

/-- Affine $(L₀, L₁)$-smoothness implies generalized $(L₀, L₁, 1)$-power smoothness. -/
theorem IsAffineSmooth.isGeneralizedPowerSmooth {d : ℕ} {L₀ L₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAffineSmooth L₀ L₁ F) :
    IsGeneralizedPowerSmooth L₀ L₁ 1 F :=
  ⟨h.nonneg_left, h.nonneg_right, zero_le_one, le_refl 1, h.differentiable, fun x y ↦ by
    simpa only [Real.rpow_one] using h.norm_gradient_sub_le x y⟩

/-- Classical $L$-smoothness implies generalized $(L, 0, 1)$-power smoothness. -/
theorem IsLSmooth.isGeneralizedPowerSmooth {d : ℕ} {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsLSmooth L F) : IsGeneralizedPowerSmooth L 0 1 F :=
  h.isAffineSmooth.isGeneralizedPowerSmooth

/-- Classical $L$-smoothness implies generalized $(L, 0, 0)$-power smoothness. -/
theorem IsLSmooth.isGeneralizedPowerSmooth_zero {d : ℕ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsLSmooth L F) :
    IsGeneralizedPowerSmooth L 0 0 F :=
  ⟨h.nonneg, le_refl 0, le_refl 0, zero_le_one, h.differentiable, fun x y ↦ by
    simpa only [zero_mul, add_zero] using h.norm_gradient_sub_le x y⟩

/-- Generalized $(L₀, L₁, 1)$-power smoothness reduces to affine $(L₀, L₁)$-smoothness. -/
theorem IsGeneralizedPowerSmooth.isAffineSmooth_of_exponent_one {d : ℕ} {L₀ L₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ 1 F) :
    IsAffineSmooth L₀ L₁ F :=
  ⟨h.nonneg_left, h.nonneg_right, h.differentiable, fun x y ↦ by
    simpa only [Real.rpow_one] using h.norm_gradient_sub_le x y⟩

/-- Generalized $(L₀, 0, q)$-power smoothness reduces to classical $L₀$-smoothness. -/
theorem IsGeneralizedPowerSmooth.isLSmooth_of_right_zero {d : ℕ} {L₀ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ 0 q F) :
    IsLSmooth L₀ F :=
  ⟨h.nonneg_left, h.differentiable, fun x y ↦ by
    simpa only [zero_mul, add_zero] using h.norm_gradient_sub_le x y⟩

/-- Generalized $(L₀, L₁, 0)$-power smoothness reduces to classical $(L₀ + L₁)$-smoothness. -/
theorem IsGeneralizedPowerSmooth.isLSmooth_of_exponent_zero {d : ℕ} {L₀ L₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ 0 F) :
    IsLSmooth (L₀ + L₁) F :=
  ⟨add_nonneg h.nonneg_left h.nonneg_right, h.differentiable, fun x y ↦ by
    simpa only [Real.rpow_zero, mul_one] using h.norm_gradient_sub_le x y⟩

private lemma differentiable_gradient_of_contDiff_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  ((InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)

/-- Bridge from PaperLib `Optimization.IsPowerSmooth` (at $q = 0$) to
`Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`. -/
theorem isGeneralizedPowerSmooth_of_isPowerSmooth {d : ℕ}
    {L₀ L₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : Optimization.IsPowerSmooth 0 L₀ L₁ F) : IsGeneralizedPowerSmooth L₀ L₁ 0 F := by
  have hgen := h.isGeneralizedSmooth
  have hcont : ContDiff ℝ 2 F := hgen.contDiff
  have hdiff_grad : Differentiable ℝ (gradient F) := differentiable_gradient_of_contDiff_two hcont
  refine ⟨h.2.2.1, h.2.2.2.1, le_refl 0, zero_le_one, hcont.differentiable (by norm_num),
    fun x y ↦ ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (gradient F) z‖ ≤ L₀ + L₁ := fun z ↦ by
    have hz := hgen.norm_fderiv_gradient_le z
    rwa [Optimization.powerModulus_apply, Real.rpow_zero, mul_one] at hz
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff_grad z) (fun z _ ↦ hbound z) (Set.mem_univ x) (Set.mem_univ y)
  rwa [Real.rpow_zero, mul_one, norm_sub_rev x y]

/-- Bridge from PaperLib `Optimization.IsPowerSmooth` (when `L₁ = 0`) to
`Papers.arxiv_2507_05966.IsGeneralizedPowerSmooth`. -/
theorem isGeneralizedPowerSmooth_of_isPowerSmooth_of_lp_zero {d : ℕ}
    {q L₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : Optimization.IsPowerSmooth q L₀ 0 F) : IsGeneralizedPowerSmooth L₀ 0 q F := by
  have hgen := h.isGeneralizedSmooth
  have hcont : ContDiff ℝ 2 F := hgen.contDiff
  have hdiff_grad : Differentiable ℝ (gradient F) := differentiable_gradient_of_contDiff_two hcont
  refine ⟨h.2.2.1, le_refl 0, h.1, h.2.1.le, hcont.differentiable (by norm_num), fun x y ↦ ?_⟩
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (gradient F) z‖ ≤ L₀ := fun z ↦ by
    have hz := hgen.norm_fderiv_gradient_le z
    rwa [Optimization.powerModulus_apply, zero_mul, add_zero] at hz
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff_grad z) (fun z _ ↦ hbound z) (Set.mem_univ x) (Set.mem_univ y)
  rwa [zero_mul, add_zero, norm_sub_rev x y]

/-- Converse bridge: any $C^2$ objective satisfying global $(L₀, L₁, q)$-smoothness with $q < 1$
satisfies PaperLib Hessian-norm power smoothness `Optimization.IsPowerSmooth q L₀ L₁ F`. -/
theorem IsGeneralizedPowerSmooth.isPowerSmooth {d : ℕ} {L₀ L₁ q : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsGeneralizedPowerSmooth L₀ L₁ q F)
    (hq : q < 1) (hF : ContDiff ℝ 2 F) : Optimization.IsPowerSmooth q L₀ L₁ F := by
  rw [Optimization.isPowerSmooth_iff]
  refine ⟨h.exponent_nonneg, hq, h.nonneg_left, h.nonneg_right,
    (Optimization.isGeneralizedSmooth_iff _ _).mpr ⟨hF, fun x ↦ ?_⟩⟩
  rw [Optimization.powerModulus_apply]
  have hC_nonneg : 0 ≤ L₀ + L₁ * ‖gradient F x‖ ^ q :=
    add_nonneg h.nonneg_left (mul_nonneg h.nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun v ↦ ?_
  have hgrad_diff : DifferentiableAt ℝ (gradient F) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (differentiable_gradient_of_contDiff_two hF) x
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hderiv : HasDerivAt (gradient F ∘ fun t : ℝ ↦ x + t • v)
      (fderiv ℝ (gradient F) (x + (0 : ℝ) • v) v) 0 :=
    hgrad_diff.hasFDerivAt.comp_hasDerivAt 0 hray
  have hderiv' : HasDerivAt (fun t : ℝ ↦ gradient F (x + t • v)) (fderiv ℝ (gradient F) x v) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using hderiv
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient F (x + t • v) - gradient F x)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (gradient F) x v‖) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv').mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
    simpa only [slope_def_module, sub_zero, zero_smul, add_zero] using hs.norm
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hstep := h.norm_gradient_sub_le x (x + t • v)
  have hdist : ‖x - (x + t • v)‖ = t * ‖v‖ := by
    rw [show x - (x + t • v) = -(t • v) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
  rw [hdist] at hstep
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
  calc t⁻¹ * ‖gradient F (x + t • v) - gradient F x‖
      ≤ t⁻¹ * ((L₀ + L₁ * ‖gradient F x‖ ^ q) * (t * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hstep (inv_pos.mpr ht_pos).le
    _ = (L₀ + L₁ * ‖gradient F x‖ ^ q) * ‖v‖ := by
        rw [mul_left_comm, inv_mul_cancel_left₀ ht_pos.ne']

end SmoothnessAssumptions

/-! ### Stochastic gradients and variance assumptions (Assumptions C.1–C.3) -/

section VarianceAssumptions

/-- A stochastic gradient sequence `g : ℕ → Ω → EuclideanSpace ℝ (Fin d)` along iterates
`x : ℕ → Ω → EuclideanSpace ℝ (Fin d)` adapted to a filtration `ℱ`: `x` is `ℱ`-adapted, each
`g t` is `ℱ (t + 1)`-measurable and square-integrable (`MemLp (g t) 2 ℙ`), and
`ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))`. -/
@[expose]
def IsStochasticGradient {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) : Prop :=
  StronglyAdapted ℱ x ∧ (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧
    (∀ t : ℕ, MemLp (g t) 2 ℙ) ∧ ∀ t : ℕ, ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))

/-- Definitional unfolding of `Papers.arxiv_2507_05966.IsStochasticGradient`. -/
theorem isStochasticGradient_def {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) :
    IsStochasticGradient F x g ℱ = (StronglyAdapted ℱ x ∧
      (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧ (∀ t : ℕ, MemLp (g t) 2 ℙ) ∧
      ∀ t : ℕ, ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))) := rfl

theorem isStochasticGradient_iff {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) :
    IsStochasticGradient F x g ℱ ↔ (StronglyAdapted ℱ x ∧
      (∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (g t)) ∧ (∀ t : ℕ, MemLp (g t) 2 ℙ) ∧
      ∀ t : ℕ, ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω))) := Iff.rfl

theorem IsStochasticGradient.stronglyAdapted {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) :
    StronglyAdapted ℱ x := h.1

theorem IsStochasticGradient.stronglyMeasurable_succ {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (g t) := h.2.1 t

theorem IsStochasticGradient.memLp {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) (t : ℕ) :
    MemLp (g t) 2 ℙ := h.2.2.1 t

theorem IsStochasticGradient.condExp_ae_eq {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : IsStochasticGradient F x g ℱ) (t : ℕ) :
    ℙ[g t | ℱ t] =ᵐ[ℙ] (fun ω ↦ gradient F (x t ω)) := h.2.2.2 t

/-- **Assumption C.1 (Bounded Variance, unconditional expectation)**: `0 ≤ σ₀`, square
integrability of the gradient noise, and `∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2`
for all `t : ℕ`. -/
@[expose]
def HasBoundedVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σ₀ ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
    ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasBoundedVariance`. -/
theorem hasBoundedVariance_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasBoundedVariance σ₀ F x g =
      (0 ≤ σ₀ ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
        ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2) := rfl

theorem hasBoundedVariance_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasBoundedVariance σ₀ F x g ↔
      (0 ≤ σ₀ ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
        ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2) := Iff.rfl

theorem HasBoundedVariance.nonneg {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : 0 ≤ σ₀ := h.1

theorem HasBoundedVariance.integrable_noise_sq {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) (t : ℕ) :
    Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ := h.2.1 t

theorem HasBoundedVariance.integral_sq_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) (t : ℕ) :
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2 := h.2.2 t

/-- **Assumption C.2 (Affine Variance, unconditional expectation)**: `0 ≤ σ₀`, `0 ≤ σ₁`,
integrability of noise and weighted gradient squares, and
`∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ`
for all `t : ℕ`. -/
@[expose]
def HasAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ℙ) ∧
    ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
      σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasAffineVariance`. -/
theorem hasAffineVariance_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasAffineVariance σ₀ σ₁ F x g = (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
      (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
      (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ℙ) ∧
      ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) := rfl

theorem hasAffineVariance_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasAffineVariance σ₀ σ₁ F x g ↔ (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
      (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
      (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ℙ) ∧
      ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) := Iff.rfl

theorem HasAffineVariance.nonneg_left {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) : 0 ≤ σ₀ := h.1

theorem HasAffineVariance.nonneg_right {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) : 0 ≤ σ₁ := h.2.1

theorem HasAffineVariance.integrable_noise_sq {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) (t : ℕ) :
    Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ := h.2.2.1 t

theorem HasAffineVariance.integrable_grad_sq {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) (t : ℕ) :
    Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ℙ := h.2.2.2.1 t

theorem HasAffineVariance.integral_sq_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) (t : ℕ) :
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
      σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ := h.2.2.2.2 t

/-- **Assumption C.3 ($p$-Affine Variance, unconditional expectation)**: `0 ≤ σ₀`, `0 ≤ σ₁`,
`0 ≤ p ≤ 2`, integrability of noise squares and weighted `p`-th powers, and
`∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤ σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ`
for all `t : ℕ`. -/
@[expose]
def HasPAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ℙ) ∧
    ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
      σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasPAffineVariance`. -/
theorem hasPAffineVariance_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPAffineVariance σ₀ σ₁ p F x g = (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧
      (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
      (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ℙ) ∧
      ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ) := rfl

theorem hasPAffineVariance_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPAffineVariance σ₀ σ₁ p F x g ↔ (0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧
      (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
      (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ℙ) ∧
      ∀ t : ℕ, ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
        σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ) := Iff.rfl

theorem HasPAffineVariance.nonneg_left {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : 0 ≤ σ₀ := h.1

theorem HasPAffineVariance.nonneg_right {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : 0 ≤ σ₁ := h.2.1

theorem HasPAffineVariance.exponent_nonneg {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : 0 ≤ p := h.2.2.1

theorem HasPAffineVariance.exponent_le_two {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) : p ≤ 2 := h.2.2.2.1

theorem HasPAffineVariance.integrable_noise_sq {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) (t : ℕ) :
    Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ := h.2.2.2.2.1 t

theorem HasPAffineVariance.integrable_grad_pow {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) (t : ℕ) :
    Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ℙ := h.2.2.2.2.2.1 t

theorem HasPAffineVariance.integral_sq_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ p F x g) (t : ℕ) :
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ^ 2 ∂ℙ ≤
      σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖gradient F (x t ω)‖ ^ p ∂ℙ := h.2.2.2.2.2.2 t

/-- Bounded variance (`σ₀`) implies affine variance (`σ₀, 0`). -/
theorem HasBoundedVariance.hasAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : HasAffineVariance σ₀ 0 F x g :=
  ⟨h.nonneg, le_refl 0, h.integrable_noise_sq,
    fun _ ↦ by simp only [sq, zero_mul]; exact integrable_zero Ω ℝ ℙ,
    fun t ↦ by simpa only [sq, zero_mul, add_zero] using h.integral_sq_le t⟩

/-- Affine variance (`σ₀, σ₁`) implies $2$-affine variance (`σ₀, σ₁, 2`). -/
theorem HasAffineVariance.hasPAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasAffineVariance σ₀ σ₁ F x g) : HasPAffineVariance σ₀ σ₁ 2 F x g :=
  ⟨h.nonneg_left, h.nonneg_right, zero_le_two, le_refl 2, h.integrable_noise_sq,
    fun t ↦ by simpa only [Real.rpow_two] using h.integrable_grad_sq t,
    fun t ↦ by simpa only [Real.rpow_two] using h.integral_sq_le t⟩

/-- Bounded variance (`σ₀`) implies $2$-affine variance (`σ₀, 0, 2`). -/
theorem HasBoundedVariance.hasPAffineVariance {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : HasPAffineVariance σ₀ 0 2 F x g :=
  h.hasAffineVariance.hasPAffineVariance

/-- Bounded variance (`σ₀`) implies $0$-affine variance (`σ₀, 0, 0`). -/
theorem HasBoundedVariance.hasPAffineVariance_zero {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedVariance σ₀ F x g) : HasPAffineVariance σ₀ 0 0 F x g :=
  ⟨h.nonneg, le_refl 0, le_refl 0, zero_le_two, h.integrable_noise_sq,
    fun _ ↦ by simp only [sq, zero_mul]; exact integrable_zero Ω ℝ ℙ,
    fun t ↦ by simpa only [sq, zero_mul, add_zero] using h.integral_sq_le t⟩

/-- $2$-affine variance (`σ₀, σ₁, 2`) reduces to affine variance (`σ₀, σ₁`). -/
theorem HasPAffineVariance.hasAffineVariance_of_exponent_two {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (h : HasPAffineVariance σ₀ σ₁ 2 F x g) :
    HasAffineVariance σ₀ σ₁ F x g :=
  ⟨h.nonneg_left, h.nonneg_right, h.integrable_noise_sq,
    fun t ↦ by simpa only [Real.rpow_two] using h.integrable_grad_pow t,
    fun t ↦ by simpa only [Real.rpow_two] using h.integral_sq_le t⟩

/-- $p$-affine variance (`σ₀, 0, p`) reduces to bounded variance (`σ₀`). -/
theorem HasPAffineVariance.hasBoundedVariance_of_right_zero {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] {σ₀ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (h : HasPAffineVariance σ₀ 0 p F x g) :
    HasBoundedVariance σ₀ F x g :=
  ⟨h.nonneg_left, h.integrable_noise_sq, fun t ↦ by
    simpa only [sq, zero_mul, add_zero] using h.integral_sq_le t⟩

/-- $0$-affine variance (`σ₀, σ₁, 0`) on a probability space reduces to bounded variance
(`√(σ₀ ^ 2 + σ₁ ^ 2)`). -/
theorem HasPAffineVariance.hasBoundedVariance_of_exponent_zero {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {σ₀ σ₁ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPAffineVariance σ₀ σ₁ 0 F x g) :
    HasBoundedVariance (Real.sqrt (σ₀ ^ 2 + σ₁ ^ 2)) F x g := by
  refine ⟨Real.sqrt_nonneg _, h.integrable_noise_sq, fun t ↦ ?_⟩
  have ht := h.integral_sq_le t
  simp only [Real.rpow_zero, integral_const, probReal_univ, one_smul, mul_one] at ht
  rwa [Real.sq_sqrt (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ₁))]

/-- **Assumption C.1 (Conditional Bounded Variance)**: `0 ≤ σ₀`, integrability of noise squares,
and `ℙ[‖g t - gradient F (x t)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ] (fun _ ↦ σ₀ ^ 2)` for all `t : ℕ`. -/
@[expose]
def HasConditionalBoundedVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (σ₀ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) : Prop :=
  0 ≤ σ₀ ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
    ∀ t : ℕ, ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ] (fun _ ↦ σ₀ ^ 2)

theorem HasConditionalBoundedVariance.nonneg {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalBoundedVariance σ₀ F x g ℱ) :
    0 ≤ σ₀ := h.1

theorem HasConditionalBoundedVariance.integrable_noise_sq {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalBoundedVariance σ₀ F x g ℱ)
    (t : ℕ) : Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ := h.2.1 t

theorem HasConditionalBoundedVariance.condExp_sq_le {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalBoundedVariance σ₀ F x g ℱ)
    (t : ℕ) :
    ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ] (fun _ ↦ σ₀ ^ 2) := h.2.2 t

/-- **Assumption C.2 (Conditional Affine Variance)**: `0 ≤ σ₀`, `0 ≤ σ₁`, integrability of noise
squares and weighted gradient squares, and
`ℙ[‖g t - gradient F (x t)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ] (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2)`
for all `t : ℕ`. -/
@[expose]
def HasConditionalAffineVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (σ₀ σ₁ : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ℙ) ∧
    ∀ t : ℕ, ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ]
      (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2)

theorem HasConditionalAffineVariance.nonneg_left {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ) :
    0 ≤ σ₀ := h.1

theorem HasConditionalAffineVariance.nonneg_right {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ) :
    0 ≤ σ₁ := h.2.1

theorem HasConditionalAffineVariance.integrable_noise_sq {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ)
    (t : ℕ) : Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ := h.2.2.1 t

theorem HasConditionalAffineVariance.integrable_grad_sq {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ)
    (t : ℕ) : Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ℙ := h.2.2.2.1 t

theorem HasConditionalAffineVariance.condExp_sq_le {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ)
    (t : ℕ) :
    ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ]
      (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) := h.2.2.2.2 t

/-- **Assumption C.3 (Conditional $p$-Affine Variance)**: `0 ≤ σ₀`, `0 ≤ σ₁`, `0 ≤ p ≤ 2`,
integrability of noise squares and weighted `p`-th powers, and
`ℙ[‖g t - gradient F (x t)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ] (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p)`
for all `t : ℕ`. -/
@[expose]
def HasConditionalPAffineVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    (σ₀ σ₁ p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℕ ms.toMeasurableSpace) : Prop :=
  0 ≤ σ₀ ∧ 0 ≤ σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ℙ) ∧
    ∀ t : ℕ, ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ]
      (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p)

theorem HasConditionalPAffineVariance.nonneg_left {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ) :
    0 ≤ σ₀ := h.1

theorem HasConditionalPAffineVariance.nonneg_right {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ) :
    0 ≤ σ₁ := h.2.1

theorem HasConditionalPAffineVariance.exponent_nonneg {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ) :
    0 ≤ p := h.2.2.1

theorem HasConditionalPAffineVariance.exponent_le_two {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ) :
    p ≤ 2 := h.2.2.2.1

theorem HasConditionalPAffineVariance.integrable_noise_sq {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ)
    (t : ℕ) : Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2) ℙ := h.2.2.2.2.1 t

theorem HasConditionalPAffineVariance.integrable_grad_pow {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ)
    (t : ℕ) : Integrable (fun ω ↦ σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ℙ := h.2.2.2.2.2.1 t

theorem HasConditionalPAffineVariance.condExp_sq_le {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ : Filtration ℕ ms.toMeasurableSpace} (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ)
    (t : ℕ) :
    ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[ℙ]
      (fun ω ↦ σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) := h.2.2.2.2.2.2 t

/-- Conditional bounded variance implies unconditional bounded variance on a probability space. -/
theorem HasConditionalBoundedVariance.hasBoundedVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalBoundedVariance σ₀ F x g ℱ) : HasBoundedVariance σ₀ F x g := by
  refine ⟨h.nonneg, h.integrable_noise_sq, fun t ↦ ?_⟩
  rw [← integral_condExp (ℱ.le t)]
  exact (integral_mono_ae integrable_condExp (integrable_const _) (h.condExp_sq_le t)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Conditional affine variance implies unconditional affine variance on a probability space. -/
theorem HasConditionalAffineVariance.hasAffineVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ) : HasAffineVariance σ₀ σ₁ F x g := by
  refine ⟨h.nonneg_left, h.nonneg_right, h.integrable_noise_sq, h.integrable_grad_sq, fun t ↦ ?_⟩
  rw [← integral_condExp (ℱ.le t)]
  have hint :
      ∫ ω, ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ω ∂ℙ ≤
        ∫ ω, (σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ 2) ∂ℙ :=
    integral_mono_ae integrable_condExp
      ((integrable_const _).add (h.integrable_grad_sq t)) (h.condExp_sq_le t)
  rw [integral_add (integrable_const _) (h.integrable_grad_sq t),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint
  exact hint

/-- Conditional $p$-affine variance implies unconditional $p$-affine variance on a probability
space. -/
theorem HasConditionalPAffineVariance.hasPAffineVariance {d : ℕ} {Ω : Type*} [ms : MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {σ₀ σ₁ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalPAffineVariance σ₀ σ₁ p F x g ℱ) : HasPAffineVariance σ₀ σ₁ p F x g := by
  refine ⟨h.nonneg_left, h.nonneg_right, h.exponent_nonneg, h.exponent_le_two,
    h.integrable_noise_sq, h.integrable_grad_pow, fun t ↦ ?_⟩
  rw [← integral_condExp (ℱ.le t)]
  have hint :
      ∫ ω, ℙ[fun ω ↦ ‖g t ω - gradient F (x t ω)‖ ^ 2 | ℱ t] ω ∂ℙ ≤
        ∫ ω, (σ₀ ^ 2 + σ₁ ^ 2 * ‖gradient F (x t ω)‖ ^ p) ∂ℙ :=
    integral_mono_ae integrable_condExp
      ((integrable_const _).add (h.integrable_grad_pow t)) (h.condExp_sq_le t)
  rw [integral_add (integrable_const _) (h.integrable_grad_pow t),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint
  exact hint

/-- Conditional bounded variance (`σ₀`) implies conditional affine variance (`σ₀, 0`). -/
theorem HasConditionalBoundedVariance.hasConditionalAffineVariance {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalBoundedVariance σ₀ F x g ℱ) :
    HasConditionalAffineVariance σ₀ 0 F x g ℱ :=
  ⟨h.nonneg, le_refl 0, h.integrable_noise_sq,
    fun _ ↦ by simp only [sq, zero_mul]; exact integrable_zero Ω ℝ ℙ,
    fun t ↦ by simpa only [sq, zero_mul, add_zero] using h.condExp_sq_le t⟩

/-- Conditional affine variance (`σ₀, σ₁`) implies conditional $2$-affine variance (`σ₀, σ₁, 2`). -/
theorem HasConditionalAffineVariance.hasConditionalPAffineVariance {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalAffineVariance σ₀ σ₁ F x g ℱ) :
    HasConditionalPAffineVariance σ₀ σ₁ 2 F x g ℱ :=
  ⟨h.nonneg_left, h.nonneg_right, zero_le_two, le_refl 2, h.integrable_noise_sq,
    fun t ↦ by simpa only [Real.rpow_two] using h.integrable_grad_sq t,
    fun t ↦ by simpa only [Real.rpow_two] using h.condExp_sq_le t⟩

/-- Conditional bounded variance (`σ₀`) implies conditional $2$-affine variance (`σ₀, 0, 2`). -/
theorem HasConditionalBoundedVariance.hasConditionalPAffineVariance {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalBoundedVariance σ₀ F x g ℱ) :
    HasConditionalPAffineVariance σ₀ 0 2 F x g ℱ :=
  h.hasConditionalAffineVariance.hasConditionalPAffineVariance

/-- Conditional bounded variance (`σ₀`) implies conditional $0$-affine variance (`σ₀, 0, 0`). -/
theorem HasConditionalBoundedVariance.hasConditionalPAffineVariance_zero {d : ℕ} {Ω : Type*}
    [ms : MeasureSpace Ω] {σ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalBoundedVariance σ₀ F x g ℱ) :
    HasConditionalPAffineVariance σ₀ 0 0 F x g ℱ :=
  ⟨h.nonneg, le_refl 0, le_refl 0, zero_le_two, h.integrable_noise_sq,
    fun _ ↦ by simp only [sq, zero_mul]; exact integrable_zero Ω ℝ ℙ,
    fun t ↦ by simpa only [sq, zero_mul, add_zero] using h.condExp_sq_le t⟩

/-- Conditional $2$-affine variance (`σ₀, σ₁, 2`) reduces to conditional affine variance. -/
theorem HasConditionalPAffineVariance.hasConditionalAffineVariance_of_exponent_two {d : ℕ}
    {Ω : Type*} [ms : MeasureSpace Ω] {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalPAffineVariance σ₀ σ₁ 2 F x g ℱ) :
    HasConditionalAffineVariance σ₀ σ₁ F x g ℱ :=
  ⟨h.nonneg_left, h.nonneg_right, h.integrable_noise_sq,
    fun t ↦ by simpa only [Real.rpow_two] using h.integrable_grad_pow t,
    fun t ↦ by simpa only [Real.rpow_two] using h.condExp_sq_le t⟩

/-- Conditional $p$-affine variance (`σ₀, 0, p`) reduces to conditional bounded variance (`σ₀`). -/
theorem HasConditionalPAffineVariance.hasConditionalBoundedVariance_of_right_zero {d : ℕ}
    {Ω : Type*} [ms : MeasureSpace Ω] {σ₀ p : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalPAffineVariance σ₀ 0 p F x g ℱ) :
    HasConditionalBoundedVariance σ₀ F x g ℱ :=
  ⟨h.nonneg_left, h.integrable_noise_sq, fun t ↦ by
    simpa only [sq, zero_mul, add_zero] using h.condExp_sq_le t⟩

/-- Conditional $0$-affine variance (`σ₀, σ₁, 0`) reduces to conditional bounded variance
(`√(σ₀ ^ 2 + σ₁ ^ 2)`). -/
theorem HasConditionalPAffineVariance.hasConditionalBoundedVariance_of_exponent_zero {d : ℕ}
    {Ω : Type*} [ms : MeasureSpace Ω] {σ₀ σ₁ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ ms.toMeasurableSpace}
    (h : HasConditionalPAffineVariance σ₀ σ₁ 0 F x g ℱ) :
    HasConditionalBoundedVariance (Real.sqrt (σ₀ ^ 2 + σ₁ ^ 2)) F x g ℱ := by
  refine ⟨Real.sqrt_nonneg _, h.integrable_noise_sq, fun t ↦ ?_⟩
  filter_upwards [h.condExp_sq_le t] with ω hω
  simp only [Real.rpow_zero, mul_one] at hω
  rwa [Real.sq_sqrt (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ₁))]

end VarianceAssumptions

/-! ### Structural convergence conditions (Conditions 1–3) -/

section ConvergenceConditions

/-- **Condition 1 (Pathwise Gradient-Norm Ratio Bound)**: `1 ≤ C₀` and along every sample path `ω`,
`√((∑ t ∈ range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤`
`C₀ * (∑ t ∈ range T, ‖gradient F (x t ω)‖) / T`. -/
@[expose]
def HasPathwiseGradNormRatioBound {d : ℕ} {Ω : Type*}
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ C₀ ∧ ∀ ω : Ω, Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
    C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasPathwiseGradNormRatioBound`. -/
theorem hasPathwiseGradNormRatioBound_def {d : ℕ} {Ω : Type*}
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPathwiseGradNormRatioBound C₀ T F x = (1 ≤ C₀ ∧ ∀ ω : Ω,
      Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T) := rfl

theorem hasPathwiseGradNormRatioBound_iff {d : ℕ} {Ω : Type*}
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasPathwiseGradNormRatioBound C₀ T F x ↔ (1 ≤ C₀ ∧ ∀ ω : Ω,
      Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T) := Iff.rfl

theorem HasPathwiseGradNormRatioBound.one_le {d : ℕ} {Ω : Type*}
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPathwiseGradNormRatioBound C₀ T F x) : 1 ≤ C₀ := h.1

theorem HasPathwiseGradNormRatioBound.bound {d : ℕ} {Ω : Type*}
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPathwiseGradNormRatioBound C₀ T F x) (ω : Ω) :
    Real.sqrt ((∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ^ 2) / T) ≤
      C₀ * (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) / T := h.2 ω

/-- **Condition 1 (Expected Gradient-Norm Ratio Bound)**: `1 ≤ C₀` and in expectation,
`√((∑ t ∈ range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤`
`C₀ * (∑ t ∈ range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T`. -/
@[expose]
def HasExpectedGradNormRatioBound {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ C₀ ∧ Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
    C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasExpectedGradNormRatioBound`. -/
theorem hasExpectedGradNormRatioBound_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasExpectedGradNormRatioBound C₀ T F x = (1 ≤ C₀ ∧
      Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T) := rfl

theorem hasExpectedGradNormRatioBound_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (C₀ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasExpectedGradNormRatioBound C₀ T F x ↔ (1 ≤ C₀ ∧
      Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
        C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T) := Iff.rfl

theorem HasExpectedGradNormRatioBound.one_le {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasExpectedGradNormRatioBound C₀ T F x) : 1 ≤ C₀ := h.1

theorem HasExpectedGradNormRatioBound.bound {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasExpectedGradNormRatioBound C₀ T F x) :
    Real.sqrt ((∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ) / T) ≤
      C₀ * (∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ) / T := h.2

/-- On a probability space, pathwise Condition 1 implies expected Condition 1 whenever the
iterate trajectory `x` is deterministic (`∀ t ω₁ ω₂, x t ω₁ = x t ω₂`). -/
theorem HasPathwiseGradNormRatioBound.toExpected_of_deterministic {d : ℕ} {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {C₀ : ℝ} {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasPathwiseGradNormRatioBound C₀ T F x) (hdet : ∀ t ω₁ ω₂, x t ω₁ = x t ω₂) :
    HasExpectedGradNormRatioBound C₀ T F x := by
  have hne : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have huniv := measure_univ (μ := (ℙ : Measure Ω))
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at huniv
    exact zero_ne_one huniv
  obtain ⟨ω₀⟩ := hne
  refine ⟨h.one_le, ?_⟩
  have hint2 : ∀ t, ∫ ω, ‖gradient F (x t ω)‖ ^ 2 ∂ℙ = ‖gradient F (x t ω₀)‖ ^ 2 := fun t ↦ by
    have hfn : (fun ω ↦ ‖gradient F (x t ω)‖ ^ 2) = fun _ ↦ ‖gradient F (x t ω₀)‖ ^ 2 :=
      funext fun ω ↦ by rw [hdet t ω ω₀]
    rw [hfn, integral_const, probReal_univ, one_smul]
  have hint1 : ∀ t, ∫ ω, ‖gradient F (x t ω)‖ ∂ℙ = ‖gradient F (x t ω₀)‖ := fun t ↦ by
    have hfn : (fun ω ↦ ‖gradient F (x t ω)‖) = fun _ ↦ ‖gradient F (x t ω₀)‖ :=
      funext fun ω ↦ by rw [hdet t ω ω₀]
    rw [hfn, integral_const, probReal_univ, one_smul]
  simp_rw [hint2, hint1]
  exact h.bound ω₀

/-- **Condition 2 (Identically Distributed Update Coordinates)**: at every iteration `t < T`, all
coordinates `j, k : Fin d` of the update ratio `u t · j` have the same law under `ℙ`. -/
@[expose]
def HasIdenticallyDistributedCoords {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (u : ℕ → Ω → Fin d → ℝ) : Prop :=
  ∀ t < T, ∀ j k : Fin d, IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasIdenticallyDistributedCoords`. -/
theorem hasIdenticallyDistributedCoords_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (u : ℕ → Ω → Fin d → ℝ) : HasIdenticallyDistributedCoords T u =
      (∀ t < T, ∀ j k : Fin d, IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ) := rfl

theorem hasIdenticallyDistributedCoords_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (u : ℕ → Ω → Fin d → ℝ) : HasIdenticallyDistributedCoords T u ↔
      (∀ t < T, ∀ j k : Fin d, IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ) := Iff.rfl

theorem HasIdenticallyDistributedCoords.identDistrib {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {T : ℕ} {u : ℕ → Ω → Fin d → ℝ} (h : HasIdenticallyDistributedCoords T u) {t : ℕ}
    (ht : t < T) (j k : Fin d) :
    IdentDistrib (fun ω ↦ u t ω j) (fun ω ↦ u t ω k) ℙ ℙ := h t ht j k

/-- Under Condition 2, all coordinates `j, k : Fin d` of `u t` have equal expectation for
`t < T`. -/
theorem HasIdenticallyDistributedCoords.integral_eq {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {T : ℕ} {u : ℕ → Ω → Fin d → ℝ} (h : HasIdenticallyDistributedCoords T u) {t : ℕ}
    (ht : t < T) (j k : Fin d) :
    ∫ ω, u t ω j ∂ℙ = ∫ ω, u t ω k ∂ℙ :=
  (h.identDistrib ht j k).integral_eq

/-- Nonnegative correlation between the coordinatewise update ratio `u t · j` and the coordinatewise
gradient magnitude `|gradient F (x t ·) j|` over `t < T` (weaker than the mutual independence
asserted in Appendix C step `(i)`, lines 1045 and 1052, and refuted under Conditions 1–3 by
`not_hasUncorrelatedUpdateGrad_of_conditions`). -/
@[expose]
def HasUncorrelatedUpdateGrad {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (u : ℕ → Ω → Fin d → ℝ) : Prop :=
  ∀ t < T, ∀ j : Fin d, (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
    ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasUncorrelatedUpdateGrad`. -/
theorem hasUncorrelatedUpdateGrad_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → Fin d → ℝ) : HasUncorrelatedUpdateGrad T F x u = (∀ t < T, ∀ j : Fin d,
      (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
        ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ) := rfl

theorem hasUncorrelatedUpdateGrad_iff {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℕ → Ω → Fin d → ℝ) : HasUncorrelatedUpdateGrad T F x u ↔ (∀ t < T, ∀ j : Fin d,
      (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
        ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ) := Iff.rfl

theorem HasUncorrelatedUpdateGrad.bound {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {T : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → Fin d → ℝ} (h : HasUncorrelatedUpdateGrad T F x u) {t : ℕ} (ht : t < T)
    (j : Fin d) : (∫ ω, u t ω j ∂ℙ) * (∫ ω, |gradient F (x t ω) j| ∂ℙ) ≤
      ∫ ω, u t ω j * |gradient F (x t ω) j| ∂ℙ := h t ht j

/-- **Condition 3 (Gradient $\ell_1 / \ell_2$ Ratio Bound)**: `1 ≤ C₁` and for all `t < T` and
`ω : Ω`,
`(Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))`. -/
@[expose]
def HasGradL1L2Ratio {d : ℕ} {Ω : Type*} (C₁ : ℝ) (T : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ C₁ ∧ ∀ t < T, ∀ ω : Ω,
    (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))

/-- Definitional unfolding of `Papers.arxiv_2507_05966.HasGradL1L2Ratio`. -/
theorem hasGradL1L2Ratio_def {d : ℕ} {Ω : Type*} (C₁ : ℝ) (T : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasGradL1L2Ratio C₁ T F x = (1 ≤ C₁ ∧ ∀ t < T, ∀ ω : Ω,
      (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))) :=
  rfl

theorem hasGradL1L2Ratio_iff {d : ℕ} {Ω : Type*} (C₁ : ℝ) (T : ℕ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    HasGradL1L2Ratio C₁ T F x ↔ (1 ≤ C₁ ∧ ∀ t < T, ∀ ω : Ω,
      (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω))) :=
  Iff.rfl

theorem HasGradL1L2Ratio.one_le {d : ℕ} {Ω : Type*} {C₁ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasGradL1L2Ratio C₁ T F x) : 1 ≤ C₁ := h.1

theorem HasGradL1L2Ratio.bound {d : ℕ} {Ω : Type*} {C₁ : ℝ} {T : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : HasGradL1L2Ratio C₁ T F x) {t : ℕ} (ht : t < T) (ω : Ω) :
    (Real.sqrt d / C₁) * ‖gradient F (x t ω)‖ ≤ EuclideanSpace.l1Norm (gradient F (x t ω)) :=
  h.2 t ht ω

end ConvergenceConditions

end Papers.arxiv_2507_05966
