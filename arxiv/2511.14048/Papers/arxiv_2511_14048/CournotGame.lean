module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14048.StochasticConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Agent Stochastic Nash–Cournot Game and Analytical Properties

This module formalizes the stochastic Nash–Cournot oligopoly model and its structural regularity
properties in Section 4 of Zifan Wang, Georgios Pantazis, Sergio Grammatico, Michael M. Zavlanos,
and Karl H. Johansson, *Wasserstein Distributionally Robust Nash Equilibrium Seeking with
Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with standard axioms
(followed by `Papers.arxiv_2511_14048.CournotInstantiation` for Table 1 and joint non-vacuity):

1. **Stochastic Nash–Cournot cost and sign convention**: the $N$-player cost function
   `cournotCost a c i x ξ = ((∑ j, x_{j,0}) - a + c_i + ξ_0) x_{i,0}` (minimizing net cost, i.e.,
   negative Cournot profit) alongside the literal equation `cournotLiteralCost` printed in
   `ifacconf.tex` line 630, proving why cost minimization has Jacobian
   $I_N + \mathbf{1}\mathbf{1}^\top \succeq I_N$ (`cournotLiteralCost_not_monotone_one`).
2. **Closed-form inner maximizer and $\rho_i = 1/\lambda_i$ risk-aversion envelope**: exact
   evaluation of `innerMaxMap`, `lagrangianEnvelope`, and `lagrangianAgentCost` for quadratic
   transport cost on $\Xi_i = \mathbb{R}$, showing that `riskAversionParam lam i = (lam i)⁻¹` adds
   a quadratic variance-aversion penalty $\frac{\rho_i}{4} x_{i,0}^2$
   (`lagrangianEnvelope_cournotCost_eq`, `lagrangianAgentCost_cournotCost_eq`).
3. **Regularity, Lipschitz moduli, and $1$-strong monotonicity**: verification that `cournotCost`
   is concave in $\xi_i$, convex in $x_i$, satisfies `IsCrossGradientLipschitz` with
   $L_{\xi_i} = 1$, `IsOwnGradLipschitzInUncertainty` with $L_{x_i} = 1$, and
   `IsNominalStrongMonotone` with $\mu = 1$ (`isNominalStrongMonotone_cournotCost`).

## Main declarations

- `Papers.arxiv_2511_14048.cournotCost`, `Papers.arxiv_2511_14048.cournotCost_def`,
  `Papers.arxiv_2511_14048.cournotLiteralCost`,
  `Papers.arxiv_2511_14048.cournotLiteralCost_def`,
  `Papers.arxiv_2511_14048.cournotLiteralCost_not_monotone_one`.
- `Papers.arxiv_2511_14048.riskAversionParam`,
  `Papers.arxiv_2511_14048.riskAversionParam_def`,
  `Papers.arxiv_2511_14048.innerMaxMap_cournotCost_eq`,
  `Papers.arxiv_2511_14048.lagrangianEnvelope_cournotCost_eq`,
  `Papers.arxiv_2511_14048.lagrangianAgentCost_cournotCost_eq`.
- `Papers.arxiv_2511_14048.continuous_toLp2`, `Papers.arxiv_2511_14048.cournotJointGrad`,
  `Papers.arxiv_2511_14048.cournotJointGrad_def`,
  `Papers.arxiv_2511_14048.isCrossGradientLipschitz_cournotCost`,
  `Papers.arxiv_2511_14048.isOwnGradLipschitzInUncertainty_cournotCost`,
  `Papers.arxiv_2511_14048.isNominalStrongMonotone_cournotCost`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:experiments}`, lines
621–660):

- Cournot cost model (Section 4.1, lines 627–633): `cournotCost`, `cournotLiteralCost`.
- Risk-aversion parameterization $\rho_i = 1 / \lambda_i$ (Section 4.2, line 658):
  `riskAversionParam`, `innerMaxMap_cournotCost_eq`, `lagrangianEnvelope_cournotCost_eq`,
  `lagrangianAgentCost_cournotCost_eq`.

## Formalization Notes

- **Nash–Cournot cost sign convention (`ifacconf.tex`, line 630)**: line 630 prints
  $p(x_{-i}) x_i + c_i x_i + \xi_i x_i$ with $p(x_{-i}) = a - \sum_j x_j$, omitting the minus
  sign in $-p(x_{-i}) x_i$ when converting Cournot profit maximization to cost minimization;
  `cournotLiteralCost_not_monotone_one` proves the literal formula is anti-monotone, while
  `cournotCost` uses the cost-minimization sign $(\sum_j x_j - a + c_i + \xi_i) x_i$. See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

/-! ### 1. Multi-Agent Stochastic Nash–Cournot Cost and Sign Convention -/

section CournotModel

/-- $N$-player stochastic Nash–Cournot cost function for inverse-demand intercept `a : ℝ` and
marginal costs `c : Fin N → ℝ`:
$$f_i(x, \xi_i) = \Bigl(\sum_{j=1}^N x_{j,0} - a + c_i + \xi_{i,0}\Bigr) x_{i,0},$$
representing negative Cournot profit $(c_i + \xi_{i,0} - p(x)) x_{i,0}$ with inverse demand
$p(x) = a - \sum_{j=1}^N x_{j,0}$. -/
def cournotCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) : ℝ :=
  ((∑ j : Fin N, x j 0) - a + c i + ξ 0) * x i 0

/-- Definitional unfolding of `cournotCost`. -/
theorem cournotCost_def {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) :
    cournotCost a c i x ξ = ((∑ j : Fin N, x j 0) - a + c i + ξ 0) * x i 0 :=
  rfl

/-- Literal expression printed in `ifacconf.tex` line 630,
$f_i^{\mathrm{lit}}(x, \xi_i) = (a - \sum_{j=1}^N x_{j,0}) x_{i,0} + c_i x_{i,0} +
\xi_{i,0} x_{i,0}$, which has the opposite sign on the market-clearing term
$(a - \sum_j x_{j,0}) x_{i,0}$. -/
def cournotLiteralCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) : ℝ :=
  (a - ∑ j : Fin N, x j 0) * x i 0 + c i * x i 0 + ξ 0 * x i 0

/-- Definitional unfolding of `cournotLiteralCost`. -/
theorem cournotLiteralCost_def {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) :
    cournotLiteralCost a c i x ξ =
      (a - ∑ j : Fin N, x j 0) * x i 0 + c i * x i 0 + ξ 0 * x i 0 :=
  rfl

/-- Relation between the cost-minimization objective `cournotCost` and the literal formula
`cournotLiteralCost`: their sum equals $2(c_i + \xi_{i,0}) x_{i,0}$. -/
theorem cournotCost_add_cournotLiteralCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) :
    cournotCost a c i x ξ + cournotLiteralCost a c i x ξ = 2 * (c i + ξ 0) * x i 0 := by
  simp only [cournotCost_def, cournotLiteralCost_def]
  ring

/-- For $N = 1$, $a = 1$, $c_0 = 0$, $\xi_0 = 0$, the literal objective `cournotLiteralCost` has
gradient $\partial_{x_0} f_0^{\mathrm{lit}}(x, 0) = 1 - 2 x_0$, which is strictly anti-monotone
(negative slope $-2$) rather than strongly monotone. -/
theorem cournotLiteralCost_not_monotone_one :
    let fLit := cournotLiteralCost (N := 1) 1 (fun _ ↦ 0)
    let x : JointDecision 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let y : JointDecision 1 1 := 0
    let ξ : Fin 1 → UncertaintyVec 1 := fun _ ↦ 0
    inner ℝ (nominalPseudoGrad fLit x ξ - nominalPseudoGrad fLit y ξ) (x - y) = -2 := by
  intro fLit x y ξ
  let e0 : DecisionVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hproj : ∀ z : DecisionVec 1, HasFDerivAt (fun w : DecisionVec 1 ↦ w 0) (innerSL ℝ e0) z :=
    fun z ↦ by
      have heq : (fun w : DecisionVec 1 ↦ w 0) = fun w ↦ innerSL ℝ e0 w := by
        funext w
        simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
          RCLike.inner_apply, conj_trivial, e0]
        simp
      rw [heq]
      exact (innerSL ℝ e0).hasFDerivAt
  have hgrad : ∀ z : JointDecision 1 1,
      gradient (fun w : DecisionVec 1 ↦ fLit 0 (updateDecision z 0 w) (ξ 0)) (z 0) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ 1 - 2 * z 0 0 := by
    intro z
    have hfun : (fun w : DecisionVec 1 ↦ fLit 0 (updateDecision z 0 w) (ξ 0)) =
        fun w : DecisionVec 1 ↦ w 0 - (w 0) ^ 2 := by
      ext w
      simp [fLit, cournotLiteralCost_def, ξ]
      ring
    rw [hfun]
    have hderiv : HasFDerivAt (fun w : DecisionVec 1 ↦ w 0 - (w 0) ^ 2)
        (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 - 2 * z 0 0)) (z 0) := by
      have hsq := (hproj (z 0)).pow 2
      convert (hproj (z 0)).sub hsq using 1
      ext v
      simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
        Fin.sum_univ_one, e0, RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat]
      simp
      ring
    exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hderiv).gradient
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, nominalPseudoGrad_apply, hgrad]
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [x, y]

end CournotModel

/-! ### 2. Risk-Aversion Parameter $\rho_i = 1/\lambda_i$ and Closed-Form Envelope -/

section RiskAversionEnvelope

/-- Agent $i$'s inverse-penalty risk-aversion parameter $\rho_i = 1 / \lambda_i$ (`ifacconf.tex`,
Section 4.2, line 658). -/
def riskAversionParam {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  (lam i)⁻¹

/-- Definitional unfolding of `riskAversionParam`. -/
theorem riskAversionParam_def {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    riskAversionParam lam i = (lam i)⁻¹ :=
  rfl

/-- Exact square-completion identity for the Nash–Cournot inner Lagrangian objective
$h_i(x, \xi, z) = f_i^{\mathrm{Cournot}}(x, \xi) - \lambda_i \|\xi - z\|^2$:
$$h_i(x, \xi, z) = f_i^{\mathrm{Cournot}}(x, z) + \frac{\rho_i}{4} x_{i,0}^2
  - \lambda_i \Bigl(\xi_0 - \bigl(z_0 + \tfrac{\rho_i}{2} x_{i,0}\bigr)\Bigr)^2.$$ -/
theorem lagrangianInnerObj_cournotCost_eq {N : ℕ} (a : ℝ) (c lam : Fin N → ℝ) (i : Fin N)
    (hlam : lam i ≠ 0) (x : JointDecision N 1) (ξ z : UncertaintyVec 1) :
    lagrangianInnerObj (cournotCost a c) (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ z =
      cournotCost a c i x z + riskAversionParam lam i * (x i 0) ^ 2 / 4 -
        lam i * (ξ 0 - (z 0 + riskAversionParam lam i * x i 0 / 2)) ^ 2 := by
  rw [lagrangianInnerObj_apply, cournotCost_def, cournotCost_def, riskAversionParam_def]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  field_simp [hlam]
  ring

/-- `cournotCost a c i x` is concave (in fact affine) in $\xi$ on any convex set `Ξ i`. -/
theorem concaveOn_cournotCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    {Ξ : Set (UncertaintyVec 1)} (hΞ : Convex ℝ Ξ) (x : JointDecision N 1) :
    ConcaveOn ℝ Ξ (cournotCost a c i x) := by
  refine ⟨hΞ, fun u _ v _ α β _ _ hαβ ↦ ?_⟩
  simp only [cournotCost_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have heq :
      α * (((∑ j, x j 0) - a + c i + u 0) * x i 0) +
        β * (((∑ j, x j 0) - a + c i + v 0) * x i 0) =
      ((∑ j, x j 0) - a + c i + (α * u 0 + β * v 0)) * x i 0 := by
    calc α * (((∑ j, x j 0) - a + c i + u 0) * x i 0) +
          β * (((∑ j, x j 0) - a + c i + v 0) * x i 0)
        = (α + β) * (((∑ j, x j 0) - a + c i) * x i 0) +
            α * (u 0 * x i 0) + β * (v 0 * x i 0) := by ring
      _ = 1 * (((∑ j, x j 0) - a + c i) * x i 0) +
            α * (u 0 * x i 0) + β * (v 0 * x i 0) := by rw [hαβ]
      _ = ((∑ j, x j 0) - a + c i + (α * u 0 + β * v 0)) * x i 0 := by ring
  exact heq.le

/-- Closed-form inner maximizer on any closed convex set `Ξ i` containing
`z + (ρ_i / 2) x_i` when `0 < lam i`:
$$\bar{M}_i(x, z) = z + \frac{\rho_i}{2} x_i.$$ -/
theorem innerMaxMap_cournotCost_eq_of_mem {N : ℕ} (a : ℝ) (c lam : Fin N → ℝ)
    {Ξ : Fin N → Set (UncertaintyVec 1)} (i : Fin N)
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i) (x : JointDecision N 1) (z : UncertaintyVec 1)
    (hmem : (WithLp.toLp 2 fun _ : Fin 1 ↦ z 0 + riskAversionParam lam i * x i 0 / 2) ∈ Ξ i) :
    innerMaxMap (cournotCost a c) Ξ lam i x z =
      WithLp.toLp 2 fun _ : Fin 1 ↦ z 0 + riskAversionParam lam i * x i 0 / 2 := by
  set ξStar : UncertaintyVec 1 :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ z 0 + riskAversionParam lam i * x i 0 / 2
  have hconc : ConcaveOn ℝ (Ξ i) (cournotCost a c i x) :=
    concaveOn_cournotCost a c i hΞ_conv x
  have hcont : ContinuousOn (cournotCost a c i x) (Ξ i) := by
    refine Continuous.continuousOn ?_
    have heq : cournotCost a c i x =
        fun ξ ↦ ((∑ j : Fin N, x j 0) - a + c i + ξ 0) * x i 0 :=
      funext (cournotCost_def a c i x)
    rw [heq]
    fun_prop
  have hmax : IsMaxOn (fun ξ ↦ lagrangianInnerObj (cournotCost a c) (fun u v ↦ ‖u - v‖ ^ 2)
      lam i x ξ z) (Ξ i) ξStar := by
    intro ξ _
    simp only [Set.mem_ofPred_eq]
    rw [lagrangianInnerObj_cournotCost_eq a c lam i hlam.ne' x ξ z,
      lagrangianInnerObj_cournotCost_eq a c lam i hlam.ne' x ξStar z]
    have hzero : ξStar 0 - (z 0 + riskAversionParam lam i * x i 0 / 2) = 0 := by
      simp [ξStar]
    rw [hzero]
    have hnonneg : 0 ≤ lam i * (ξ 0 - (z 0 + riskAversionParam lam i * x i 0 / 2)) ^ 2 :=
      mul_nonneg hlam.le (sq_nonneg _)
    linarith
  exact innerMaxMap_eq_of_isMaxOn hΞ_ne hΞ_closed hΞ_conv hcont hconc hlam hmem hmax

/-- Closed-form inner maximizer on $\Xi_i = \mathbb{R}$ (`Set.univ`) when $\lambda_i > 0$. -/
theorem innerMaxMap_cournotCost_eq {N : ℕ} (a : ℝ) (c lam : Fin N → ℝ) (i : Fin N)
    (hlam : 0 < lam i) (x : JointDecision N 1) (z : UncertaintyVec 1) :
    innerMaxMap (cournotCost a c) (fun _ ↦ Set.univ) lam i x z =
      WithLp.toLp 2 fun _ : Fin 1 ↦ z 0 + riskAversionParam lam i * x i 0 / 2 :=
  innerMaxMap_cournotCost_eq_of_mem a c lam i Set.univ_nonempty isClosed_univ convex_univ
    hlam x z (Set.mem_univ _)

/-- Closed-form inner envelope on $\Xi_i = \mathbb{R}$ when $\lambda_i > 0$:
$$\hat{H}_i(x, z) = f_i^{\mathrm{Cournot}}(x, z) + \frac{\rho_i}{4} x_{i,0}^2.$$ -/
theorem lagrangianEnvelope_cournotCost_eq {N : ℕ} (a : ℝ) (c lam : Fin N → ℝ) (i : Fin N)
    (hlam : 0 < lam i) (x : JointDecision N 1) (z : UncertaintyVec 1) :
    lagrangianEnvelope (cournotCost a c) (fun u v ↦ ‖u - v‖ ^ 2) (fun _ ↦ Set.univ) lam i x z =
      cournotCost a c i x z + riskAversionParam lam i * (x i 0) ^ 2 / 4 := by
  have hconc := concaveOn_cournotCost a c i (Ξ := Set.univ) convex_univ x
  have hcont : ContinuousOn (cournotCost a c i x) Set.univ := by
    refine Continuous.continuousOn ?_
    have heq : cournotCost a c i x =
        fun ξ ↦ ((∑ j : Fin N, x j 0) - a + c i + ξ 0) * x i 0 :=
      funext (cournotCost_def a c i x)
    rw [heq]
    fun_prop
  rw [lagrangianEnvelope_eq_innerMaxMap Set.univ_nonempty isClosed_univ convex_univ
      hcont hconc hlam,
    innerMaxMap_cournotCost_eq a c lam i hlam x z,
    lagrangianInnerObj_cournotCost_eq a c lam i hlam.ne' x _ z]
  simp

/-- Closed-form empirical Lagrangian cost $H_i(x)$ for the Nash–Cournot game on
$\Xi_i = \mathbb{R}$: increasing $\rho_i = 1/\lambda_i$ increases the quadratic risk-aversion
regularization $\frac{\rho_i}{4} x_{i,0}^2$ on player $i$'s output. -/
theorem lagrangianAgentCost_cournotCost_eq {N : ℕ} {K : Fin N → ℕ} (a : ℝ) (c : Fin N → ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec 1) (lam : Fin N → ℝ) (i : Fin N)
    (hK : 0 < K i) (hlam : 0 < lam i) (x : JointDecision N 1) :
    lagrangianAgentCost (cournotCost a c) (fun u v ↦ ‖u - v‖ ^ 2)
      (fun _ ↦ Set.univ) ξSample lam i x =
      ((K i : ℝ)⁻¹ * ∑ k : Fin (K i), cournotCost a c i x (ξSample i k)) +
        riskAversionParam lam i * (x i 0) ^ 2 / 4 := by
  rw [lagrangianAgentCost_eq_sum]
  simp_rw [lagrangianEnvelope_cournotCost_eq a c lam i hlam x]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add]
  have hK_pos : (0 : ℝ) < K i := Nat.cast_pos.mpr hK
  congr 1
  field_simp [hK_pos.ne']

end RiskAversionEnvelope

/-! ### 3. Differentiability, Lipschitz Constants, and $1$-Strong Monotonicity -/

section CournotProperties

/-- `cournotCost a c i x` is everywhere Fréchet differentiable in $\xi$. -/
theorem differentiable_cournotCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) :
    Differentiable ℝ (cournotCost a c i x) := by
  intro ξ
  let e0 : UncertaintyVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hproj : HasFDerivAt (fun ζ : UncertaintyVec 1 ↦ ζ 0) (innerSL ℝ e0) ξ := by
    have heq : (fun ζ : UncertaintyVec 1 ↦ ζ 0) = fun ζ ↦ innerSL ℝ e0 ζ := by
      funext ζ
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial, e0]
      simp
    rw [heq]
    exact (innerSL ℝ e0).hasFDerivAt
  have hconst : HasFDerivAt
      (fun _ : UncertaintyVec 1 ↦ ((∑ j : Fin N, x j 0) - a + c i) * x i 0) (0 : _ →L[ℝ] ℝ) ξ :=
    hasFDerivAt_const (((∑ j : Fin N, x j 0) - a + c i) * x i 0) ξ
  have hfun : cournotCost a c i x = fun ζ : UncertaintyVec 1 ↦
      ((∑ j : Fin N, x j 0) - a + c i) * x i 0 + x i 0 * ζ 0 := by
    ext ζ
    simp only [cournotCost_def]
    ring
  rw [hfun]
  exact (hconst.add (hproj.const_mul (x i 0))).differentiableAt

/-- `cournotCost a c i` is convex in player $i$'s own action `y` on any convex set `X i`. -/
theorem convexOn_cournotCost_own {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    {X : Set (DecisionVec 1)} (hX : Convex ℝ X) (x : JointDecision N 1) (ξ : UncertaintyVec 1) :
    ConvexOn ℝ X (fun y : DecisionVec 1 ↦ cournotCost a c i (updateDecision x i y) ξ) := by
  refine ⟨hX, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [cournotCost_def, updateDecision_self]
  let S : ℝ := ∑ j ∈ Finset.univ.erase i, x j 0
  have hsum : ∀ w : DecisionVec 1,
      (∑ j : Fin N, updateDecision x i w j 0) = w 0 + S := by
    intro w
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), updateDecision_self]
    simp only [S]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [updateDecision_ne _ _ (Finset.mem_erase.mp hj).1]
  rw [hsum (α • u + β • v), hsum u, hsum v]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let b : ℝ := S - a + c i + ξ 0
  have hquad :
      (α * ((u 0 + b) * u 0) + β * ((v 0 + b) * v 0)) -
        ((α * u 0 + β * v 0 + b) * (α * u 0 + β * v 0)) =
      (1 - α - β) * (α * u 0 ^ 2 + β * v 0 ^ 2) + α * β * (u 0 - v 0) ^ 2 := by
    ring
  have h1ab : 1 - α - β = 0 := by linarith
  rw [h1ab] at hquad
  have hnonneg : 0 ≤ α * β * (u 0 - v 0) ^ 2 :=
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
  linarith

/-- Exact uncertainty gradient $\nabla_{\xi_i} f_i^{\mathrm{Cournot}}(x, \xi) = x_i$. -/
theorem gradient_cournotCost_xi {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) :
    gradient (cournotCost a c i x) ξ = x i := by
  let e0 : UncertaintyVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hproj : HasFDerivAt (fun ζ : UncertaintyVec 1 ↦ ζ 0) (innerSL ℝ e0) ξ := by
    have heq : (fun ζ : UncertaintyVec 1 ↦ ζ 0) = fun ζ ↦ innerSL ℝ e0 ζ := by
      funext ζ
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial, e0]
      simp
    rw [heq]
    exact (innerSL ℝ e0).hasFDerivAt
  have hderiv : HasFDerivAt (cournotCost a c i x) (innerSL ℝ (x i)) ξ := by
    have hconst : HasFDerivAt
        (fun _ : UncertaintyVec 1 ↦ ((∑ j : Fin N, x j 0) - a + c i) * x i 0)
        (0 : _ →L[ℝ] ℝ) ξ :=
      hasFDerivAt_const (((∑ j : Fin N, x j 0) - a + c i) * x i 0) ξ
    have hlin := hproj.const_mul (x i 0)
    have hfun : cournotCost a c i x = fun ζ : UncertaintyVec 1 ↦
        ((∑ j : Fin N, x j 0) - a + c i) * x i 0 + x i 0 * ζ 0 := by
      ext ζ
      simp only [cournotCost_def]
      ring
    rw [hfun]
    convert hconst.add hlin using 1
    ext v
    simp only [zero_add, smul_apply, smul_eq_mul, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_one, e0, RCLike.inner_apply, conj_trivial]
    simp
    ring
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hderiv).gradient

/-- Exact unilateral decision gradient
$\nabla_{x_i} f_i^{\mathrm{Cournot}}(x, \xi)
  = (x_{i,0} + \sum_{j=1}^N x_{j,0} - a + c_i + \xi_0) e_0$. -/
theorem gradient_cournotCost_own {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N 1) (ξ : UncertaintyVec 1) :
    gradient (fun y : DecisionVec 1 ↦ cournotCost a c i (updateDecision x i y) ξ) (x i) =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x i 0 + (∑ j : Fin N, x j 0) - a + c i + ξ 0 := by
  let e0 : DecisionVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hproj : HasFDerivAt (fun y : DecisionVec 1 ↦ y 0) (innerSL ℝ e0) (x i) := by
    have heq : (fun y : DecisionVec 1 ↦ y 0) = fun y ↦ innerSL ℝ e0 y := by
      funext y
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial, e0]
      simp
    rw [heq]
    exact (innerSL ℝ e0).hasFDerivAt
  let S : ℝ := ∑ j ∈ Finset.univ.erase i, x j 0
  have hS_add : x i 0 + S = ∑ j : Fin N, x j 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hfun : (fun y : DecisionVec 1 ↦ cournotCost a c i (updateDecision x i y) ξ) =
      fun y : DecisionVec 1 ↦ (y 0) ^ 2 + (S - a + c i + ξ 0) * y 0 := by
    ext y
    simp only [cournotCost_def, updateDecision_self]
    have hsum : (∑ j : Fin N, updateDecision x i y j 0) = y 0 + S := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), updateDecision_self]
      simp only [S]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [updateDecision_ne _ _ (Finset.mem_erase.mp hj).1]
    rw [hsum]
    ring
  rw [hfun]
  have hsq := hproj.pow 2
  have hlin := hproj.const_mul (S - a + c i + ξ 0)
  have hderiv : HasFDerivAt (fun y : DecisionVec 1 ↦ (y 0) ^ 2 + (S - a + c i + ξ 0) * y 0)
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ x i 0 + (∑ j : Fin N, x j 0) - a + c i + ξ 0))
      (x i) := by
    convert hsq.add hlin using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_one, e0, RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    linear_combination -v 0 * hS_add
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hderiv).gradient

/-- Continuity of the canonical embedding `WithLp.toLp 2` from the pi topology to `PiLp 2`. -/
theorem continuous_toLp2 {n : ℕ} {β : Fin n → Type*}
    [∀ i, NormedAddCommGroup (β i)] :
    Continuous (WithLp.toLp 2 : (∀ i, β i) → PiLp 2 β) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin n, ‖(WithLp.toLp 2 y - WithLp.toLp 2 x : PiLp 2 β) i‖ ^ 2
        ≤ ∑ _ : Fin n, (ε / ((n : ℝ) + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [PiLp.sub_apply]
          have hi : ‖y i - x i‖ ≤ ε / ((n : ℝ) + 1) :=
            (norm_le_pi_norm (y - x) i).trans hy.le
          exact pow_le_pow_left₀ (norm_nonneg _) hi 2
      _ = (n : ℝ) * (ε / ((n : ℝ) + 1)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ε ^ 2 := by
          have h1 : (n : ℝ) < (n : ℝ) + 1 := by linarith
          have h2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
          calc (n : ℝ) * (ε / ((n : ℝ) + 1)) ^ 2
              = ((n : ℝ) / ((n : ℝ) + 1) ^ 2) * ε ^ 2 := by field_simp
            _ < 1 * ε ^ 2 := by
                refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hε)
                rw [div_lt_one hpos]
                linarith
            _ = ε ^ 2 := one_mul _
  exact (abs_lt_of_sq_lt_sq' (by nlinarith [norm_nonneg (WithLp.toLp 2 y - WithLp.toLp 2 x)])
    hε.le).2

/-- Full joint Fréchet gradient of `z ↦ cournotCost a c i z ξ`. -/
def cournotJointGrad {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (z : JointDecision N 1) (ξ : UncertaintyVec 1) : JointDecision N 1 :=
  WithLp.toLp 2 fun j : Fin N ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦
      z i 0 + if j = i then (∑ k : Fin N, z k 0) - a + c i + ξ 0 else 0

/-- Definitional unfolding of `cournotJointGrad`. -/
theorem cournotJointGrad_def {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (z : JointDecision N 1) (ξ : UncertaintyVec 1) :
    cournotJointGrad a c i z ξ =
      WithLp.toLp 2 fun j : Fin N ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦
          z i 0 + if j = i then (∑ k : Fin N, z k 0) - a + c i + ξ 0 else 0 :=
  rfl

/-- `cournotJointGrad` is jointly continuous in `(z, ξ)`. -/
theorem continuous_cournotJointGrad {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N) :
    Continuous (fun p : JointDecision N 1 × UncertaintyVec 1 ↦
      cournotJointGrad a c i p.1 p.2) := by
  simp_rw [cournotJointGrad_def]
  refine continuous_toLp2.comp (continuous_pi fun j ↦ ?_)
  refine continuous_toLp2.comp (continuous_pi fun _ ↦ ?_)
  by_cases hji : j = i
  · subst hji
    simp only [ite_true]
    fun_prop
  · simp only [hji, ite_false, add_zero]
    fun_prop

/-- `cournotJointGrad a c i z ξ` is the exact Fréchet gradient of `w ↦ cournotCost a c i w ξ` at
every `z : JointDecision N 1`. -/
theorem hasGradientAt_cournotCost_joint {N : ℕ} (a : ℝ) (c : Fin N → ℝ) (i : Fin N)
    (z : JointDecision N 1) (ξ : UncertaintyVec 1) :
    HasGradientAt (fun w : JointDecision N 1 ↦ cournotCost a c i w ξ)
      (cournotJointGrad a c i z ξ) z := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  let e0 : DecisionVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let coord : Fin N → JointDecision N 1 →L[ℝ] ℝ := fun j ↦
    (innerSL ℝ e0).comp (PiLp.proj (2 : ENNReal) (fun _ : Fin N ↦ DecisionVec 1) j)
  have hcoord : ∀ j : Fin N, HasFDerivAt (fun w : JointDecision N 1 ↦ w j 0) (coord j) z := by
    intro j
    have heq : (fun w : JointDecision N 1 ↦ w j 0) = fun w ↦ coord j w := by
      funext w
      simp only [coord, ContinuousLinearMap.comp_apply, PiLp.proj_apply, innerSL_apply_apply,
        PiLp.inner_apply, Fin.sum_univ_one, e0, RCLike.inner_apply, conj_trivial]
      simp
    rw [heq]
    exact (coord j).hasFDerivAt
  have hsum : HasFDerivAt (fun w : JointDecision N 1 ↦ (∑ j : Fin N, w j 0) - a + c i + ξ 0)
      (∑ j : Fin N, coord j) z := by
    have hs := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
    simpa using ((hs.sub_const a).add_const (c i)).add_const (ξ 0)
  have hprod := hsum.mul (hcoord i)
  have hfun : (fun w : JointDecision N 1 ↦ cournotCost a c i w ξ) =
      (fun w : JointDecision N 1 ↦ (∑ j : Fin N, w j 0) - a + c i + ξ 0) *
        (fun w : JointDecision N 1 ↦ w i 0) := by
    ext w
    simp [cournotCost_def]
  rw [hfun]
  convert hprod using 1
  ext v
  simp only [cournotJointGrad_def, coord, e0, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, mul_one, smul_eq_mul]
  simp_rw [mul_add, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Assumption 7 (`IsCrossGradientLipschitz`) holds for `cournotCost` with $L_{\xi_i} = 1$. -/
theorem isCrossGradientLipschitz_cournotCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ)
    (X : Fin N → Set (DecisionVec 1)) (Ξ : Fin N → Set (UncertaintyVec 1)) :
    IsCrossGradientLipschitz X (cournotCost a c) Ξ (fun _ ↦ 1) := by
  intro i x _ y _ ξ _
  rw [gradient_cournotCost_xi, gradient_cournotCost_xi, one_mul]
  exact PiLp.norm_apply_le (x - y) i

/-- Assumption 10 (`IsOwnGradLipschitzInUncertainty`) holds for `cournotCost` with $L_{x_i} = 1$. -/
theorem isOwnGradLipschitzInUncertainty_cournotCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ)
    (X : Fin N → Set (DecisionVec 1)) (Ξ : Fin N → Set (UncertaintyVec 1)) :
    IsOwnGradLipschitzInUncertainty X (cournotCost a c) Ξ (fun _ ↦ 1) := by
  intro i x _ ξ₁ _ ξ₂ _
  rw [gradient_cournotCost_own, gradient_cournotCost_own, one_mul]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hdiff :
      (x i 0 + (∑ j : Fin N, x j 0) - a + c i + ξ₁ 0) -
        (x i 0 + (∑ j : Fin N, x j 0) - a + c i + ξ₂ 0) = ξ₁ 0 - ξ₂ 0 := by
    ring
  rw [hdiff]

/-- Assumption 11 (`IsNominalStrongMonotone`) holds for `cournotCost` with $\mu = 1$:
$$\langle G(x, \xi) - G(y, \xi), x - y \rangle
  = \|x - y\|^2 + \Bigl(\sum_{i=1}^N (x_{i,0} - y_{i,0})\Bigr)^2 \ge 1 \cdot \|x - y\|^2.$$ -/
theorem isNominalStrongMonotone_cournotCost {N : ℕ} (a : ℝ) (c : Fin N → ℝ)
    (X : Fin N → Set (DecisionVec 1)) (Ξ : Fin N → Set (UncertaintyVec 1)) :
    IsNominalStrongMonotone X (cournotCost a c) Ξ 1 := by
  intro ξ _ x _ y _
  rw [PiLp.inner_apply, one_mul, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ i : Fin N,
      inner ℝ (nominalPseudoGrad (cournotCost a c) x ξ i -
        nominalPseudoGrad (cournotCost a c) y ξ i) (x i - y i) =
      ‖x i - y i‖ ^ 2 + (∑ j : Fin N, (x j 0 - y j 0)) * (x i 0 - y i 0) := by
    intro i
    simp only [nominalPseudoGrad_apply, gradient_cournotCost_own]
    rw [PiLp.inner_apply, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_sub_distrib]
    ring
  simp only [PiLp.sub_apply]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : 0 ≤ (∑ j : Fin N, (x j 0 - y j 0)) ^ 2 := sq_nonneg _
  linarith [show (∑ j : Fin N, (x j 0 - y j 0)) * (∑ i : Fin N, (x i 0 - y i 0)) =
    (∑ j : Fin N, (x j 0 - y j 0)) ^ 2 by ring]

end CournotProperties

end Papers.arxiv_2511_14048
