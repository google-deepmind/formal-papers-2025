module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08813.ForceGradient
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2506_08813.HarmonicTransfer
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HMC Acceptance-Rate Criterion and Third-Order Error Efficiency

Under standard Lean axioms, this module formalizes the Hamiltonian Monte Carlo acceptance-rate
tuning criterion (Section 1.2) and the third-order nested-commutator local truncation error and
error efficiency measure (Section 4.1) from Schäfers, Finkenrath, Günther, and Knechtli,
*Numerical stability of force-gradient integrators and their Hessian-free variants in lattice QCD
simulations* (`arXiv:2506.08813v2`). Relative stability thresholds, the universal Chebyshev bound,
and the fourth-order parameter families are formalized in
`Papers.arxiv_2506_08813.StabilityEfficiency`.

## Main declarations

- `optAcceptanceProb`, `optAcceptanceProb_mem_Ioo`, `hmcAcceptanceProb`, `erfcInv`, `erfc_erfcInv`,
  `erfcInv_erfc`, `strictAntiOn_erfcInv`, `erfcInv_nonneg`,
  `hmcAcceptanceProb_ge_optAcceptanceProb_iff`.
- `kineticDoubleBracketVectorField`, `kineticDoubleBracketVectorField_eq`, `order2ErrorVectorField`,
  `BchCubicState`, `bchCubicStep`, `bchCubicFold`, `stageAlpha`, `stageBeta`,
  `forceGradientIntegrator_sub_trajectory_cubic_isBigO_pow_four`,
  `splittingMethod_sub_trajectory_cubic_isBigO_pow_four`,
  `hessianFreeIntegrator_sub_trajectory_cubic_isBigO_pow_four`,
  `strang_harmonic1D_odd_part_sub_cubic_isBigO_pow_five`,
  `not_strang_sub_harmonic_cubic_isBigO_pow_five`, `order2PrincipalError`, `effErr`.

## Source correspondence

- `introduction.tex` (`arXiv:2506.08813v2`, Section 1.2):
  - Lines 22–41, Eq. (1): `optAcceptanceProb`,
    `hmcAcceptanceProb`, `erfcInv`, `hmcAcceptanceProb_ge_optAcceptanceProb_iff`.
- `detection.tex` (`arXiv:2506.08813v2`, Section 4.1):
  - Lines 10–50, Eqs. (21)–(23): `kineticDoubleBracketVectorField`,
    `order2ErrorVectorField`, `stageAlpha`, `stageBeta`,
    `forceGradientIntegrator_sub_trajectory_cubic_isBigO_pow_four`,
    `splittingMethod_sub_trajectory_cubic_isBigO_pow_four`,
    `hessianFreeIntegrator_sub_trajectory_cubic_isBigO_pow_four`,
    `strang_harmonic1D_odd_part_sub_cubic_isBigO_pow_five`,
    `not_strang_sub_harmonic_cubic_isBigO_pow_five`, `order2PrincipalError`, `effErr`.

## Formalization Notes

- In `detection.tex`, Section 4.1, Eq. (21)
  (`\label{eq:local_truncation_error_2nd_order}`, lines 15–22), the remainder of the one-sided map
  difference $\Phi_h(\mathbf{q}_0, \mathbf{p}_0) - (\mathbf{q}(h), \mathbf{p}(h))$ after
  subtracting $h^3 (\alpha [\hat{\mathcal{T}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]] +
  \beta [\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]])$ is written as
  $\mathcal{O}(h^5)$ (which holds for the symmetric BCH exponent and for the antisymmetric part
  $\frac{1}{2}((\Phi_h - \varphi_h) - (\Phi_{-h} - \varphi_{-h}))$, proved in
  `strang_harmonic1D_odd_part_sub_cubic_isBigO_pow_five`), whereas the one-sided flow difference is
  $\mathcal{O}(h^4)$ (`forceGradientIntegrator_sub_trajectory_cubic_isBigO_pow_four`) and fails
  $\mathcal{O}(h^5)$ for every $\alpha, \beta \in \mathbb{R}$ already for Strang splitting `BAB` on
  the 1D harmonic oscillator at $(1, 0)$ (`not_strang_sub_harmonic_cubic_isBigO_pow_five`).
-/

public section

open scoped Topology Matrix

namespace Papers.arxiv_2506_08813

open NumericalAnalysis

/-! ### 1. HMC Acceptance-Probability Tuning and Accuracy Criterion -/

section HMCTuning

/-- Optimal HMC acceptance probability $\exp(-1/n)$ for convergence order $n$. -/
@[expose] noncomputable def optAcceptanceProb (n : ℕ) : ℝ := Real.exp (-1 / (n : ℝ))
theorem optAcceptanceProb_def : optAcceptanceProb = fun n : ℕ ↦ Real.exp (-1 / (n : ℝ)) := rfl
@[simp, grind =] theorem optAcceptanceProb_apply (n : ℕ) :
    optAcceptanceProb n = Real.exp (-1 / (n : ℝ)) := rfl

/-- For every convergence order $n \ge 1$, the optimal acceptance probability lies in $(0, 1)$. -/
theorem optAcceptanceProb_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    optAcceptanceProb n ∈ Set.Ioo 0 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))⟩

/-- Mean HMC acceptance probability $\mathrm{erfc}(\sqrt{\sigma^2 / 8})$ for normally distributed
energy change of variance $\sigma^2$. -/
@[expose] noncomputable def hmcAcceptanceProb (σSq : ℝ) : ℝ :=
  TauCeti.Real.erfc (Real.sqrt (σSq / 8))
theorem hmcAcceptanceProb_def :
    hmcAcceptanceProb = fun σSq : ℝ ↦ TauCeti.Real.erfc (Real.sqrt (σSq / 8)) := rfl
@[simp, grind =] theorem hmcAcceptanceProb_apply (σSq : ℝ) :
    hmcAcceptanceProb σSq = TauCeti.Real.erfc (Real.sqrt (σSq / 8)) := rfl

/-- Inverse complementary error function $\mathrm{erfc}^{-1}(y) = \mathrm{erf}^{-1}(1 - y)$. -/
@[expose] noncomputable def erfcInv (y : ℝ) : ℝ := Real.erfInv (1 - y)
theorem erfcInv_def : erfcInv = fun y : ℝ ↦ Real.erfInv (1 - y) := rfl
@[simp, grind =] theorem erfcInv_apply (y : ℝ) : erfcInv y = Real.erfInv (1 - y) := rfl

/-- Right-inverse identity $\mathrm{erfc}(\mathrm{erfc}^{-1}(y)) = y$ for $y \in (0, 2)$. -/
theorem erfc_erfcInv {y : ℝ} (hy : y ∈ Set.Ioo 0 2) :
    TauCeti.Real.erfc (erfcInv y) = y := by
  rw [erfcInv_apply, TauCeti.Real.erfc_def,
    Real.erf_erfInv ⟨by linarith [hy.2], by linarith [hy.1]⟩]; ring

/-- Left-inverse identity $\mathrm{erfc}^{-1}(\mathrm{erfc}(x)) = x$ for all $x \in \mathbb{R}$. -/
theorem erfcInv_erfc (x : ℝ) : erfcInv (TauCeti.Real.erfc x) = x := by
  rw [erfcInv_apply, TauCeti.Real.erfc_def, sub_sub_cancel, Real.erfInv_erf]

/-- Strict antimonotonicity of `erfcInv` on $(0, 2)$. -/
theorem strictAntiOn_erfcInv : StrictAntiOn erfcInv (Set.Ioo 0 2) := fun _ hy₁ _ hy₂ _ ↦
  Real.strictMonoOn_erfInv ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
    ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ (by linarith)

/-- Nonnegativity of $\mathrm{erfc}^{-1}(y)$ on $(0, 1]$. -/
theorem erfcInv_nonneg {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 ≤ erfcInv y :=
  (Real.le_erfInv_iff ⟨by linarith, by linarith⟩).mpr (by rw [TauCeti.Real.erf_zero]; linarith)

/-- Equivalence between the HMC acceptance-rate target
$\langle P_{\mathrm{acc}}\rangle_{\mathrm{opt}} \le \langle P_{\mathrm{acc}}\rangle$ and the
energy-variance bound
$\sigma^2 \le 8 \, \mathrm{erfc}^{-1}(\langle P_{\mathrm{acc}}\rangle_{\mathrm{opt}})^2$. -/
theorem hmcAcceptanceProb_ge_optAcceptanceProb_iff {σSq : ℝ} {n : ℕ} (hσ : 0 ≤ σSq)
    (hn : 1 ≤ n) :
    optAcceptanceProb n ≤ hmcAcceptanceProb σSq ↔
      σSq ≤ 8 * erfcInv (optAcceptanceProb n) ^ 2 := by
  obtain ⟨hp0, hp1⟩ := optAcceptanceProb_mem_Ioo hn
  have hinv_nn : 0 ≤ erfcInv (optAcceptanceProb n) := erfcInv_nonneg hp0 hp1.le
  rw [hmcAcceptanceProb_apply]
  conv_lhs => rw [← erfc_erfcInv ⟨hp0, by linarith⟩]
  rw [TauCeti.Real.strictAnti_erfc.le_iff_ge,
    ← sq_le_sq₀ (Real.sqrt_nonneg (σSq / 8)) hinv_nn,
    Real.sq_sqrt (div_nonneg hσ (by norm_num))]
  constructor <;> intro h <;> linarith

end HMCTuning

/-! ### 2. Local Truncation Error and Error Efficiency Measure -/

section LocalTruncationAndErrorEfficiency

/-- Iterated kinetic-potential Lie bracket $[\hat{\mathcal{T}}, [\hat{\mathcal{T}},
\hat{\mathcal{V}}]]$ on phase space `E × E`. -/
@[expose] noncomputable def kineticDoubleBracketVectorField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) (gradV : E → E) : E × E → E × E :=
  VectorField.lieBracket ℝ (kineticVectorField M)
    (VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV))
theorem kineticDoubleBracketVectorField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) :
    kineticDoubleBracketVectorField M gradV = VectorField.lieBracket ℝ (kineticVectorField M)
      (VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV)) := rfl
@[simp, grind =] theorem kineticDoubleBracketVectorField_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) (gradV : E → E) (z : E × E) :
    kineticDoubleBracketVectorField M gradV z = VectorField.lieBracket ℝ (kineticVectorField M)
      (VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV)) z := rfl

/-- Explicit Fréchet-derivative formula for $[\hat{\mathcal{T}}, [\hat{\mathcal{T}},
\hat{\mathcal{V}}]](q, p)$ when `gradV` is $C^2$. -/
theorem kineticDoubleBracketVectorField_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV) (z : E × E) :
    kineticDoubleBracketVectorField M gradV z =
      ((2 : ℝ) • M (fderiv ℝ gradV z.1 (M z.2)),
        -fderiv ℝ (fderiv ℝ gradV) z.1 (M z.2) (M z.2)) := by
  have hdiff_grad : Differentiable ℝ gradV := (hgrad.of_le one_le_two).differentiable one_ne_zero
  let W := VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV)
  have hW_eq : W = fun w : E × E ↦ (M (gradV w.1), -fderiv ℝ gradV w.1 (M w.2)) :=
    funext fun w ↦ lieBracket_kinetic_potential M gradV (hdiff_grad w.1)
  let L_apply : (E × E) →L[ℝ] E :=
    (fderiv ℝ gradV z.1).comp (M.comp (ContinuousLinearMap.snd ℝ E E)) +
      ((fderiv ℝ (fderiv ℝ gradV) z.1).comp (ContinuousLinearMap.fst ℝ E E)).flip (M z.2)
  have hW_fderiv : HasFDerivAt W
      ((M.comp ((fderiv ℝ gradV z.1).comp (ContinuousLinearMap.fst ℝ E E))).prod (-L_apply)) z := by
    rw [hW_eq]
    exact (M.hasFDerivAt.comp z ((hdiff_grad z.1).hasFDerivAt.comp z hasFDerivAt_fst)).prodMk
      ((((hgrad.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero z.1).hasFDerivAt.comp z
        hasFDerivAt_fst).clm_apply (M.hasFDerivAt.comp z hasFDerivAt_snd)).neg
  have hK_fderiv : HasFDerivAt (kineticVectorField M)
      ((M.comp (ContinuousLinearMap.snd ℝ E E)).prod (0 : (E × E) →L[ℝ] E)) z :=
    (M.hasFDerivAt.comp z hasFDerivAt_snd).prodMk (hasFDerivAt_const (0 : E) z)
  rw [kineticDoubleBracketVectorField_apply]
  change VectorField.lieBracket ℝ (kineticVectorField M) W z = _
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [hW_fderiv.fderiv, hK_fderiv.fderiv, show W z = _ by rw [hW_eq]]
  ext <;> simp [kineticVectorField_def, L_apply, sub_neg_eq_add, two_smul]

/-- Principal third-order nested-commutator error vector field
$\alpha [\hat{\mathcal{T}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]] +
\beta [\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]]$ on `E × E`. -/
@[expose] noncomputable def order2ErrorVectorField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) (gradV : E → E) (α β : ℝ) (z : E × E) : E × E :=
  α • kineticDoubleBracketVectorField M gradV z + β • forceGradientVectorField M gradV z
theorem order2ErrorVectorField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (gradV : E → E) (α β : ℝ) :
    order2ErrorVectorField M gradV α β = fun z ↦
      α • kineticDoubleBracketVectorField M gradV z +
        β • forceGradientVectorField M gradV z := rfl
@[simp, grind =] theorem order2ErrorVectorField_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E →L[ℝ] E) (gradV : E → E) (α β : ℝ) (z : E × E) :
    order2ErrorVectorField M gradV α β z =
      α • kineticDoubleBracketVectorField M gradV z +
        β • forceGradientVectorField M gradV z := rfl

/-- Componentwise Fréchet-derivative formula for `order2ErrorVectorField` when `gradV` is $C^2$. -/
theorem order2ErrorVectorField_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV) (α β : ℝ) (z : E × E) :
    order2ErrorVectorField M gradV α β z =
      ((2 * α) • M (fderiv ℝ gradV z.1 (M z.2)),
        (-α) • fderiv ℝ (fderiv ℝ gradV) z.1 (M z.2) (M z.2) +
          (2 * β) • fderiv ℝ gradV z.1 (M (gradV z.1))) := by
  rw [order2ErrorVectorField_apply, kineticDoubleBracketVectorField_eq M hgrad z,
    forceGradientVectorField_eq M hgrad z]
  ext <;> simp [smul_smul, neg_smul, mul_comm]

/-- Cumulative third-order Baker–Campbell–Hausdorff Taylor coefficient state across stages. -/
@[ext]
structure BchCubicState : Type where
  /-- Cumulative drift sum $\sum a_\ell$. -/
  aSum : ℝ
  /-- Cumulative kick sum $\sum b_\ell$. -/
  bSum : ℝ
  /-- Second-order position weight $\sum_\ell a_\ell B_{\ell-1}$. -/
  c1 : ℝ
  /-- Second-order momentum weight $\sum_\ell b_\ell A_\ell$. -/
  c2 : ℝ
  /-- Third-order position weight $\sum_\ell a_\ell C_{2,\ell-1}$. -/
  d1 : ℝ
  /-- Third-order velocity-Hessian weight $\frac{1}{2}\sum_\ell b_\ell A_\ell^2$. -/
  d2 : ℝ
  /-- Third-order force-gradient weight $\sum_\ell (b_\ell C_{1,\ell} + 2 c_\ell)$. -/
  d3 : ℝ

/-- Single-stage update of `BchCubicState` under a position drift `st.a` followed by a
force-gradient step `(st.b, st.c)`. -/
noncomputable def bchCubicStep (s : BchCubicState) (st : ForceGradientStage) : BchCubicState :=
  let a' := s.aSum + st.a
  let c1' := s.c1 + st.a * s.bSum
  ⟨a', s.bSum + st.b, c1', s.c2 + st.b * a', s.d1 + st.a * s.c2,
    s.d2 + (1 / 2 : ℝ) * st.b * a' ^ 2, s.d3 + st.b * c1' + 2 * st.c⟩
theorem bchCubicStep_def (s : BchCubicState) (st : ForceGradientStage) :
    bchCubicStep s st = ⟨s.aSum + st.a, s.bSum + st.b, s.c1 + st.a * s.bSum,
      s.c2 + st.b * (s.aSum + st.a), s.d1 + st.a * s.c2,
      s.d2 + (1 / 2 : ℝ) * st.b * (s.aSum + st.a) ^ 2,
      s.d3 + st.b * (s.c1 + st.a * s.bSum) + 2 * st.c⟩ := by rfl
@[simp, grind =] theorem bchCubicStep_apply (s : BchCubicState) (st : ForceGradientStage) :
    bchCubicStep s st = ⟨s.aSum + st.a, s.bSum + st.b, s.c1 + st.a * s.bSum,
      s.c2 + st.b * (s.aSum + st.a), s.d1 + st.a * s.c2,
      s.d2 + (1 / 2 : ℝ) * st.b * (s.aSum + st.a) ^ 2,
      s.d3 + st.b * (s.c1 + st.a * s.bSum) + 2 * st.c⟩ := by rfl

/-- Cumulative third-order BCH coefficient fold of a stage list `stages`. -/
noncomputable def bchCubicFold (stages : List ForceGradientStage) : BchCubicState :=
  stages.foldl bchCubicStep ⟨0, 0, 0, 0, 0, 0, 0⟩
theorem bchCubicFold_def (stages : List ForceGradientStage) :
    bchCubicFold stages = stages.foldl bchCubicStep ⟨0, 0, 0, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem bchCubicFold_nil : bchCubicFold [] = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by rfl
theorem bchCubicFold_append_singleton (stages : List ForceGradientStage) (st : ForceGradientStage) :
    bchCubicFold (stages ++ [st]) = bchCubicStep (bchCubicFold stages) st := by
  simp [bchCubicFold_def]

/-- Leading third-order commutator error coefficient $\alpha$ of $[\hat{\mathcal{T}},
[\hat{\mathcal{T}}, \hat{\mathcal{V}}]]$ in Eq. (21) for a self-adjoint second-order stage list. -/
noncomputable def stageAlpha (stages : List ForceGradientStage) : ℝ :=
  1 / 12 - (bchCubicFold stages).d1 / 2
theorem stageAlpha_def :
    stageAlpha = fun stages : List ForceGradientStage ↦ 1 / 12 - (bchCubicFold stages).d1 / 2 := by
  rfl
@[simp, grind =] theorem stageAlpha_apply (stages : List ForceGradientStage) :
    stageAlpha stages = 1 / 12 - (bchCubicFold stages).d1 / 2 := by rfl

/-- Leading third-order commutator error coefficient $\beta$ of $[\hat{\mathcal{V}},
[\hat{\mathcal{T}}, \hat{\mathcal{V}}]]$ in Eq. (21) for a self-adjoint second-order stage list. -/
noncomputable def stageBeta (stages : List ForceGradientStage) : ℝ :=
  (bchCubicFold stages).d3 / 2 - 1 / 12
theorem stageBeta_def :
    stageBeta = fun stages : List ForceGradientStage ↦ (bchCubicFold stages).d3 / 2 - 1 / 12 := by
  rfl
@[simp, grind =] theorem stageBeta_apply (stages : List ForceGradientStage) :
    stageBeta stages = (bchCubicFold stages).d3 / 2 - 1 / 12 := by rfl

private lemma coeff_mul_zero (p q : Polynomial ℝ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by simp [Polynomial.coeff_mul]
private lemma coeff_mul_one (p q : Polynomial ℝ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]; simp
private lemma coeff_mul_two (p q : Polynomial ℝ) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]

private lemma bchCubicFold_invariants (stages : List ForceGradientStage) :
    (bchCubicFold stages).aSum = (stages.map (·.a)).sum ∧
      (bchCubicFold stages).bSum = (stages.map (·.b)).sum ∧
      (bchCubicFold stages).c1 + (bchCubicFold stages).c2 =
        (bchCubicFold stages).aSum * (bchCubicFold stages).bSum ∧
      (bchCubicFold stages).d1 + 2 * (bchCubicFold stages).d2 =
        (bchCubicFold stages).aSum * (bchCubicFold stages).c2 ∧
      (oscStabilityMatrixPoly stages 0 0).coeff 0 = 1 ∧
      (oscStabilityMatrixPoly stages 1 0).coeff 0 = 0 ∧
      (oscStabilityMatrixPoly stages 1 0).coeff 1 = -(bchCubicFold stages).bSum ∧
      (oscStabilityMatrixPoly stages 0 0).coeff 2 = -(bchCubicFold stages).c1 := by
  induction stages using List.reverseRecOn with
  | nil => simp [Polynomial.coeff_one]
  | append_singleton front st ih =>
    rcases ih with ⟨ha, hb, hc, hd, h00_0, h10_0, h10_1, h00_2⟩
    rw [bchCubicFold_append_singleton, bchCubicStep_apply, oscStabilityMatrixPoly_append,
      oscStabilityMatrixPoly_cons, oscStabilityMatrixPoly_nil, one_mul]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hS00 := stabilityStageMatPoly_apply_zero_zero st.toTriple
    have hS01 := stabilityStageMatPoly_apply_zero_one st.toTriple
    have hS10 := stabilityStageMatPoly_apply_one_zero st.toTriple
    have hS11 : stabilityStageMatPoly st.toTriple 1 1 =
        stabilityStageMatPoly st.toTriple 1 0 * stabilityStageMatPoly st.toTriple 0 1 + 1 := by
      rw [stabilityStageMatPoly_apply_one_one, hS10, hS01]
    have cS01_0 : (stabilityStageMatPoly st.toTriple 0 1).coeff 0 = 0 := by simp
    have cS01_1 : (stabilityStageMatPoly st.toTriple 0 1).coeff 1 = st.a := by
      simp [ForceGradientStage.toTriple_def]
    have cS01_2 : (stabilityStageMatPoly st.toTriple 0 1).coeff 2 = 0 := by
      rw [hS01, Polynomial.coeff_C_mul, Polynomial.coeff_X]; norm_num
    have cS10_0 : (stabilityStageMatPoly st.toTriple 1 0).coeff 0 = 0 := by
      rw [hS10, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have cS10_1 : (stabilityStageMatPoly st.toTriple 1 0).coeff 1 = -st.b := by
      rw [hS10, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ForceGradientStage.toTriple_def]; norm_num
    have cS11_0 : (stabilityStageMatPoly st.toTriple 1 1).coeff 0 = 1 := by
      rw [hS11, Polynomial.coeff_add, coeff_mul_zero, cS10_0, cS01_0, Polynomial.coeff_one]
      norm_num
    refine ⟨by linarith, by linarith, by linear_combination hc, by linear_combination hd,
      ?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Polynomial.coeff_add,
        coeff_mul_zero, coeff_mul_one, coeff_mul_two, h00_0, h10_0, h10_1, h00_2,
        cS01_0, cS01_1, cS01_2, cS10_0, cS10_1, cS11_0] <;> ring

private lemma bchCubicFold_consistent_selfAdjoint {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages) :
    (bchCubicFold stages).aSum = 1 ∧ (bchCubicFold stages).bSum = 1 ∧
      (bchCubicFold stages).c1 = 1 / 2 ∧ (bchCubicFold stages).c2 = 1 / 2 ∧
      1 / 6 - (bchCubicFold stages).d1 = 2 * stageAlpha stages ∧
      1 / 6 - (bchCubicFold stages).d2 = -stageAlpha stages ∧
      (bchCubicFold stages).d3 - 1 / 6 = 2 * stageBeta stages := by
  obtain ⟨ha, hb, hc, hd, _, _, _, h00_2⟩ := bchCubicFold_invariants stages
  obtain ⟨ha_one, hb_one⟩ := isConsistentStages_iff.mp hcons
  rw [ha_one] at ha; rw [hb_one] at hb
  have hdiag := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) (oscStabilityMatrixPoly_diag_eq hsym).1
  rw [h00_2, (oscStabilityPoly_consistent_low_coeffs hcons).2.2.1] at hdiag
  have hc1 : (bchCubicFold stages).c1 = 1 / 2 := by linarith
  have hc2 : (bchCubicFold stages).c2 = 1 / 2 := by rw [ha, hb, hc1] at hc; linarith
  rw [ha, hc2] at hd; rw [stageAlpha_apply, stageBeta_apply]
  exact ⟨ha, hb, hc1, hc2, by ring, by linarith, by ring⟩

private lemma eq_zero_of_const_mul_pow_isBigO_pow_succ {c : ℝ} {n : ℕ}
    (hO : (fun h : ℝ ↦ c * h ^ n) =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1))) : c = 0 := by
  by_contra hc
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC
  let B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right C 1)
  let h₀ : ℝ := min (r / 2) (|c| / (2 * B))
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hr_pos) (div_pos (abs_pos.mpr hc) (by positivity))
  have hh₀_lt : dist h₀ 0 < r := by
    rw [Real.dist_0_eq_abs, abs_of_pos hh₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hle := hr hh₀_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hh₀_pos,
    pow_succ] at hle
  have hle2 : |c| * h₀ ^ n ≤ B * (h₀ ^ n * h₀) :=
    hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hm := mul_le_mul_of_nonneg_left (min_le_right (r / 2) (|c| / (2 * B))) hB_pos.le
  rw [show B * (|c| / (2 * B)) = |c| / 2 by field_simp [hB_pos.ne']] at hm
  have hp_pos : 0 < h₀ ^ n := pow_pos hh₀_pos n
  have hle3 : B * (h₀ ^ n * h₀) ≤ (|c| / 2) * h₀ ^ n := by
    calc B * (h₀ ^ n * h₀) = h₀ ^ n * (B * h₀) := by ring
      _ ≤ h₀ ^ n * (|c| / 2) := mul_le_mul_of_nonneg_left hm hp_pos.le
      _ = (|c| / 2) * h₀ ^ n := by ring
  nlinarith [mul_lt_mul_of_pos_right (half_lt_self (abs_pos.mpr hc)) hp_pos]

private lemma isBigO_pow_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {n : ℕ} (h0 : g 0 = 0) (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hO : g' =O[𝓝 0] (fun t : ℝ ↦ t ^ n)) : g =O[𝓝 0] (fun t : ℝ ↦ t ^ (n + 1)) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hO
  let C : ℝ := max C₀ 0
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC₀
  refine Asymptotics.isBigO_iff.mpr ⟨C, Metric.eventually_nhds_iff.mpr ⟨r, hr_pos, fun h hh ↦ ?_⟩⟩
  let R : ℝ := |h|
  have hR_lt : R < r := by simpa [R, Real.dist_0_eq_abs] using hh
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℝ) R, ‖g' x‖ ≤ C * R ^ n := fun x hx ↦ by
    have hx_le : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_0_eq_abs] using hx
    have hx_lt : dist x 0 < r := by rw [Real.dist_0_eq_abs]; exact hx_le.trans_lt hR_lt
    calc ‖g' x‖ ≤ C₀ * ‖x ^ n‖ := hr hx_lt
      _ ≤ C * ‖x ^ n‖ := mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _)
      _ = C * |x| ^ n := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ C * R ^ n := by have : 0 ≤ C := le_max_right C₀ 0; gcongr
  have hmvt := (convex_closedBall (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := h) (fun x _ ↦ (hg x).hasDerivWithinAt) hbound
    (by simp [Metric.mem_closedBall, R]) (by simp [Metric.mem_closedBall, R])
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  calc ‖g h‖ ≤ C * |h| ^ n * |h| := hmvt
    _ = C * ‖h ^ (n + 1)‖ := by rw [Real.norm_eq_abs, abs_pow, pow_succ, ← mul_assoc]

private lemma isBigO_pow_le_local {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {m n : ℕ}
    (hmn : m ≤ n) (hg : g =O[𝓝 0] (fun h : ℝ ↦ h ^ n)) : g =O[𝓝 0] (fun h : ℝ ↦ h ^ m) := by
  refine hg.trans (Asymptotics.isBigO_iff.mpr ⟨1, Metric.eventually_nhds_iff.mpr
    ⟨1, one_pos, fun h hh ↦ ?_⟩⟩)
  have hle : |h| ≤ 1 := (by simpa [Real.dist_0_eq_abs] using hh : |h| < 1).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul,
    show n = m + (n - m) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) m) (pow_le_one₀ (abs_nonneg h) hle)

private lemma isBigO_mul_id_pow_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {g : ℝ → E} {n : ℕ} (hg : g =O[𝓝 0] (fun h : ℝ ↦ h ^ n)) :
    (fun h : ℝ ↦ (a * h) • g h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (n + 1)) := by
  have hk : (fun h : ℝ ↦ a * h) =O[𝓝 0] (fun h : ℝ ↦ h) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).const_mul_left a
  simpa [pow_succ, mul_comm] using hk.smul hg

private lemma isBigO_const_smul_pow_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (v : E) (n : ℕ) : (fun h : ℝ ↦ (a * h ^ n) • v) =O[𝓝 0] (fun h : ℝ ↦ h ^ n) :=
  Asymptotics.isBigO_iff.mpr ⟨|a| * ‖v‖, Filter.Eventually.of_forall fun h ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs, abs_pow]
    exact le_of_eq (by ring)⟩

private lemma exists_norm_sub_fderiv_le_sq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {g : E₁ → E₂}
    (hg : ContDiff ℝ 2 g) (q₀ : E₁) :
    ∃ r > 0, ∃ K ≥ 0, ∀ x, ‖x - q₀‖ ≤ r →
      ‖g x - g q₀ - fderiv ℝ g q₀ (x - q₀)‖ ≤ K * ‖x - q₀‖ ^ 2 := by
  let K : ℝ := ‖fderiv ℝ (fderiv ℝ g) q₀‖ + 1
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff.mp
    (((hg.fderiv_right (le_refl (1 + 1))).continuous_fderiv
      one_ne_zero).norm.continuousAt.eventually_lt tendsto_const_nhds (lt_add_one _))
  refine ⟨r / 2, half_pos hr_pos, K, by positivity, fun x hx ↦ ?_⟩
  let δ := x - q₀; let G : E₁ → E₂ := fun y ↦ g y - fderiv ℝ g q₀ y
  have hG_diff : ∀ y ∈ Metric.closedBall q₀ ‖δ‖, DifferentiableAt ℝ G y := fun y _ ↦
    ((hg.of_le one_le_two).differentiable one_ne_zero y).sub (fderiv ℝ g q₀).differentiableAt
  have hG_bound : ∀ y ∈ Metric.closedBall q₀ ‖δ‖, ‖fderiv ℝ G y‖ ≤ K * ‖δ‖ := fun y hy ↦ by
    have hy_sub : fderiv ℝ G y = fderiv ℝ g y - fderiv ℝ g q₀ :=
      (((hg.of_le one_le_two).differentiable one_ne_zero y).hasFDerivAt.sub
        (fderiv ℝ g q₀).hasFDerivAt).fderiv
    have hlip := (convex_closedBall q₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (x := q₀) (y := y)
      (fun u _ ↦ (hg.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero u)
      (fun u hu ↦ (hr_bound (by rw [Metric.mem_closedBall] at hu; linarith)).le)
      (by rw [Metric.mem_closedBall, dist_self]; positivity)
      (Metric.closedBall_subset_closedBall hx hy)
    have hy_le : ‖y - q₀‖ ≤ ‖δ‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    rw [hy_sub]; exact hlip.trans (mul_le_mul_of_nonneg_left hy_le (by positivity))
  have hmvt := (convex_closedBall q₀ ‖δ‖).norm_image_sub_le_of_norm_fderiv_le
    (x := q₀) (y := x) hG_diff hG_bound (by simp [Metric.mem_closedBall])
    (by simp [Metric.mem_closedBall, dist_eq_norm, δ])
  have hG_eq : G x - G q₀ = g x - g q₀ - fderiv ℝ g q₀ (x - q₀) := by simp only [G, map_sub]; abel
  rw [hG_eq] at hmvt; simpa [sq, mul_assoc, δ] using hmvt

private lemma isBigO_taylor2_of_contDiff3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ContDiff ℝ 3 F) {q : ℝ → E} {q₀ : E}
    (hq : (fun h : ℝ ↦ q h - q₀) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1)) :
    (fun h : ℝ ↦ F (q h) - F q₀ - fderiv ℝ F q₀ (q h - q₀) -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q₀ (q h - q₀) (q h - q₀))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by decide)
  obtain ⟨r, hr_pos, K, hK_nn, hDF_bnd⟩ :=
    exists_norm_sub_fderiv_le_sq (hF.fderiv_right (m := 2) (by decide)) q₀
  let B := fderiv ℝ (fderiv ℝ F) q₀
  have hB_symm : ∀ u v : E, B v u = B u v := fun u v ↦
    (hF2.contDiffAt (x := q₀)).isSymmSndFDerivAt (by simp) v u
  have hquad_fderiv : ∀ x : E,
      HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) • B (y - q₀) (y - q₀)) (B (x - q₀)) x := fun x ↦ by
    have hu : HasFDerivAt (fun y : E ↦ y - q₀) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const q₀
    refine (((B.hasFDerivAt.comp x hu).congr_fderiv (ContinuousLinearMap.comp_id B)).clm_apply
      hu |>.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply]
    change (1 / 2 : ℝ) • (B (x - q₀) v + B v (x - q₀)) = B (x - q₀) v
    rw [hB_symm (x - q₀) v]; module
  have hq_lim : Filter.Tendsto (fun h : ℝ ↦ ‖q h - q₀‖) (𝓝 0) (𝓝 0) := by
    have hp : Filter.Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 1).continuousAt (x := (0 : ℝ))).tendsto
    simpa using (hq.trans_tendsto hp).norm
  have hev : ∀ᶠ h : ℝ in 𝓝 0, ‖q h - q₀‖ ≤ r :=
    (hq_lim.eventually_lt tendsto_const_nhds hr_pos).mono fun _ hh ↦ hh.le
  have hrem : (fun h : ℝ ↦ F (q h) - F q₀ - fderiv ℝ F q₀ (q h - q₀) -
      (1 / 2 : ℝ) • B (q h - q₀) (q h - q₀)) =O[𝓝 0] (fun h : ℝ ↦ ‖q h - q₀‖ ^ 3) := by
    refine Asymptotics.isBigO_iff.mpr ⟨K, hev.mono fun h hh ↦ ?_⟩
    let δ := q h - q₀
    let G : E → E :=
      fun y ↦ F y - F q₀ - fderiv ℝ F q₀ (y - q₀) - (1 / 2 : ℝ) • B (y - q₀) (y - q₀)
    have hG_fderiv : ∀ y : E,
        HasFDerivAt G (fderiv ℝ F y - fderiv ℝ F q₀ - B (y - q₀)) y := fun y ↦
      ((((hF2.of_le one_le_two).differentiable one_ne_zero y).hasFDerivAt.sub_const (F q₀)).sub
        (((fderiv ℝ F q₀).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const q₀)).congr_fderiv
          (ContinuousLinearMap.comp_id _))).sub (hquad_fderiv y)
    have hmvt := (convex_closedBall q₀ ‖δ‖).norm_image_sub_le_of_norm_fderiv_le
      (x := q₀) (y := q h) (fun y _ ↦ (hG_fderiv y).differentiableAt)
      (fun y hy ↦ by
        rw [(hG_fderiv y).fderiv]
        have hy_le : ‖y - q₀‖ ≤ ‖δ‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        exact (hDF_bnd y (hy_le.trans hh)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_le 2) hK_nn))
      (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall, dist_eq_norm, δ])
    have hG0 : G q₀ = 0 := by simp [G]
    rw [hG0, sub_zero] at hmvt
    simpa [G, Real.norm_eq_abs, abs_pow, pow_succ, mul_assoc, δ] using hmvt
  exact hrem.trans (by simpa using hq.norm_left.pow 3)

private lemma isBigO_bilinear_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E) {u v : ℝ → E} {m n : ℕ}
    (hu : u =O[𝓝 0] (fun h : ℝ ↦ h ^ m)) (hv : v =O[𝓝 0] (fun h : ℝ ↦ h ^ n)) :
    (fun h : ℝ ↦ B (u h) (v h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (m + n)) := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hu
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hv
  refine Asymptotics.isBigO_iff.mpr ⟨‖B‖ * max C₁ 0 * max C₂ 0, ?_⟩
  filter_upwards [hC₁, hC₂] with h h1 h2
  have h1' : ‖u h‖ ≤ max C₁ 0 * |h| ^ m := by
    calc ‖u h‖ ≤ C₁ * ‖h ^ m‖ := h1
      _ = C₁ * |h| ^ m := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ max C₁ 0 * |h| ^ m := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity)
  have h2' : ‖v h‖ ≤ max C₂ 0 * |h| ^ n := by
    calc ‖v h‖ ≤ C₂ * ‖h ^ n‖ := h2
      _ = C₂ * |h| ^ n := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ max C₂ 0 * |h| ^ n := mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity)
  rw [Real.norm_eq_abs, abs_pow, pow_add]
  calc ‖B (u h) (v h)‖ ≤ ‖B‖ * ‖u h‖ * ‖v h‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (max C₁ 0 * |h| ^ m) * (max C₂ 0 * |h| ^ n) := by have := norm_nonneg B; gcongr
    _ = ‖B‖ * max C₁ 0 * max C₂ 0 * (|h| ^ m * |h| ^ n) := by ring

private lemma isBigO_bilinear_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E) {u u₀ : ℝ → E}
    (hu₀ : u₀ =O[𝓝 0] (fun h : ℝ ↦ h ^ 1))
    (hdiff : (fun h : ℝ ↦ u h - u₀ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2)) :
    (fun h : ℝ ↦ B (u h) (u h) - B (u₀ h) (u₀ h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  let e : ℝ → E := fun h ↦ u h - u₀ h
  have hu : u =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    convert hu₀.add (isBigO_pow_le_local (m := 1) (by decide) hdiff) using 1; funext h; abel
  have hid : (fun h : ℝ ↦ B (u h) (u h) - B (u₀ h) (u₀ h)) =
      fun h ↦ B (u h) (e h) + B (e h) (u₀ h) := funext fun h ↦ by
    have : u h = u₀ h + e h := by simp [e]
    simp only [this, map_add, add_apply]; abel
  rw [hid]
  have ht1 := isBigO_bilinear_comp B hu hdiff
  have ht2 := isBigO_bilinear_comp B hdiff hu₀
  rw [show (2 + 1 : ℕ) = 3 by decide] at ht2
  exact ht1.add ht2

private noncomputable def cubicApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (F : E → E) (z₀ : E × E) (s : BchCubicState) (h : ℝ) : E × E :=
  let v₀ := L z₀.2; let f₀ := F z₀.1
  let H₀ := fderiv ℝ F z₀.1; let T₀ := fderiv ℝ (fderiv ℝ F) z₀.1
  (z₀.1 + (s.aSum * h) • v₀ - (s.c1 * h ^ 2) • L f₀ - (s.d1 * h ^ 3) • L (H₀ v₀),
    z₀.2 - (s.bSum * h) • f₀ - (s.c2 * h ^ 2) • H₀ v₀ - (s.d2 * h ^ 3) • T₀ v₀ v₀ +
      (s.d3 * h ^ 3) • H₀ (L f₀))

private lemma cubicApprox_sub_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (F : E → E) (z₀ : E × E) (s : BchCubicState) :
    (fun h : ℝ ↦ cubicApprox L F z₀ s h -
      (z₀.1 + (s.aSum * h) • L z₀.2 - (s.c1 * h ^ 2) • L (F z₀.1),
        z₀.2 - (s.bSum * h) • F z₀.1 - (s.c2 * h ^ 2) • fderiv ℝ F z₀.1 (L z₀.2)))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  convert (isBigO_const_smul_pow_local (-s.d1) (L (fderiv ℝ F z₀.1 (L z₀.2))) 3).prod_left
    ((isBigO_const_smul_pow_local (-s.d2) (fderiv ℝ (fderiv ℝ F) z₀.1 (L z₀.2) (L z₀.2)) 3).add
      (isBigO_const_smul_pow_local s.d3 (fderiv ℝ F z₀.1 (L (F z₀.1))) 3)) using 1
  funext h; ext <;> { dsimp [cubicApprox]; module }

private lemma fgStep_sub_cubicApprox_isBigO_pow_four {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E) {F : E → E} (hF3 : ContDiff ℝ 3 F) (z₀ : E × E)
    {w : ℝ → E × E} {s : BchCubicState} (st : ForceGradientStage)
    (hw : (fun h : ℝ ↦ w h - cubicApprox L F z₀ s h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4)) :
    (fun h : ℝ ↦ forceGradientStep L F st.b st.c h (positionUpdate L (st.a * h) (w h)) -
      cubicApprox L F z₀ (bchCubicStep s st) h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  let v₀ := L z₀.2; let f₀ := F z₀.1
  let H₀ := fderiv ℝ F z₀.1; let T₀ := fderiv ℝ (fderiv ℝ F) z₀.1
  have hw_quad : (fun h : ℝ ↦ w h -
      (z₀.1 + (s.aSum * h) • v₀ - (s.c1 * h ^ 2) • L f₀,
        z₀.2 - (s.bSum * h) • f₀ - (s.c2 * h ^ 2) • H₀ v₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    convert (isBigO_pow_le_local (m := 3) (by decide) hw).add (cubicApprox_sub_quad L F z₀ s)
      using 1
    funext h; abel
  have hw_snd_quad : (fun h : ℝ ↦ L ((w h).2 - (z₀.2 - (s.bSum * h) • f₀ -
      (s.c2 * h ^ 2) • H₀ v₀))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    (L.isBigO_comp _ _).trans (((ContinuousLinearMap.snd ℝ E E).isBigO_comp _ _).trans hw_quad)
  let s₁ : BchCubicState :=
    ⟨s.aSum + st.a, s.bSum, s.c1 + st.a * s.bSum, s.c2, s.d1 + st.a * s.c2, s.d2, s.d3⟩
  let w₁ : ℝ → E × E := fun h ↦ positionUpdate L (st.a * h) (w h)
  have hw₁ : (fun h : ℝ ↦ w₁ h - cubicApprox L F z₀ s₁ h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    convert hw.add
      ((isBigO_mul_id_pow_local st.a hw_snd_quad).prod_left (Asymptotics.isBigO_zero _ _)) using 1
    funext h; ext
    · dsimp [w₁, s₁, cubicApprox, v₀, f₀, H₀]; simp only [map_sub, map_smul]; module
    · simp [w₁, s₁, cubicApprox]
  have hw₁_quad : (fun h : ℝ ↦ (w₁ h).1 - (z₀.1 + (s₁.aSum * h) • v₀ -
      (s₁.c1 * h ^ 2) • L f₀)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    convert ((ContinuousLinearMap.fst ℝ E E).isBigO_comp _ _).trans
      ((isBigO_pow_le_local (m := 3) (by decide) hw₁).add
        (cubicApprox_sub_quad L F z₀ s₁)) using 1
    funext h; dsimp [v₀, f₀]; abel
  have hw₁_lin : (fun h : ℝ ↦ ((w₁ h).1 - z₀.1) - (s₁.aSum * h) • v₀)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    convert (isBigO_pow_le_local (m := 2) (by decide) hw₁_quad).add
      (isBigO_const_smul_pow_local (-s₁.c1) (L f₀) 2) using 1
    funext h; module
  have hw₁_base : (fun h : ℝ ↦ (w₁ h).1 - z₀.1) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    convert (isBigO_pow_le_local (m := 1) (by decide) hw₁_lin).add
      (isBigO_const_smul_pow_local s₁.aSum v₀ 1) using 1
    funext h; simp [pow_one]
  have hrem_tay := isBigO_mul_id_pow_local (-st.b) (isBigO_taylor2_of_contDiff3 hF3 hw₁_base)
  have hrem_H := isBigO_mul_id_pow_local (-st.b) ((H₀.isBigO_comp _ _).trans hw₁_quad)
  have hrem_T := isBigO_mul_id_pow_local (-(st.b * (1 / 2 : ℝ)))
    (isBigO_bilinear_diff T₀
      (by simpa [pow_one] using isBigO_const_smul_pow_local s₁.aSum v₀ 1) hw₁_lin)
  let Ψ : E → E := fun x ↦ fderiv ℝ F x (L (F x))
  have hF2 : ContDiff ℝ 2 F := hF3.of_le (by decide)
  have hΨ_diff : DifferentiableAt ℝ Ψ z₀.1 :=
    ((hF2.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero z₀.1).clm_apply
      (L.differentiableAt.comp z₀.1 ((hF2.of_le one_le_two).differentiable one_ne_zero z₀.1))
  have hq₁_lim : Filter.Tendsto (fun h : ℝ ↦ (w₁ h).1) (𝓝 0) (𝓝 z₀.1) := by
    have hp : Filter.Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 1).continuousAt (x := (0 : ℝ))).tendsto
    simpa using (hw₁_base.trans_tendsto hp).add_const z₀.1
  have hΨ_O1 : (fun h : ℝ ↦ Ψ (w₁ h).1 - Ψ z₀.1) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
    (hΨ_diff.isBigO_sub.comp_tendsto hq₁_lim).trans hw₁_base
  have hrem_fg : (fun h : ℝ ↦ (2 * st.c * h ^ 3) • (Ψ (w₁ h).1 - Ψ z₀.1))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    have hk : (fun h : ℝ ↦ 2 * st.c * h ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left (2 * st.c)
    simpa [pow_succ, mul_assoc] using hk.smul hΨ_O1
  convert hw₁.add ((Asymptotics.isBigO_zero _ _).prod_left
    (((hrem_tay.add hrem_H).add hrem_T).add hrem_fg)) using 1
  funext h; ext
  · simp [w₁, s₁, bchCubicStep_apply, cubicApprox]
  · have hH : H₀ ((w₁ h).1 - (z₀.1 + (s₁.aSum * h) • v₀ - (s₁.c1 * h ^ 2) • L f₀)) =
        H₀ ((w₁ h).1 - z₀.1) - (s₁.aSum * h) • H₀ v₀ + (s₁.c1 * h ^ 2) • H₀ (L f₀) := by
      rw [show (w₁ h).1 - (z₀.1 + (s₁.aSum * h) • v₀ - (s₁.c1 * h ^ 2) • L f₀) =
          ((w₁ h).1 - z₀.1) - (s₁.aSum * h) • v₀ + (s₁.c1 * h ^ 2) • L f₀ by abel,
        map_add, map_sub, map_smul, map_smul]
    have hT : T₀ ((s₁.aSum * h) • v₀) ((s₁.aSum * h) • v₀) =
        (s₁.aSum ^ 2 * h ^ 2) • T₀ v₀ v₀ := by
      simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
    rw [bchCubicStep_apply] at ⊢
    dsimp only [Prod.snd_sub, Prod.snd_add, forceGradientStep_snd, cubicApprox,
      w₁, s₁, v₀, f₀, H₀, T₀, Ψ] at hH hT ⊢
    rw [hH, hT]
    simp only [smul_add, smul_sub, smul_smul]
    module

private lemma trajectory_sub_cubicApprox_isBigO_pow_four {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E) {F : E → E} (hF3 : ContDiff ℝ 3 F) {z : ℝ → E × E}
    (hz : ∀ t : ℝ, HasDerivAt z (kineticVectorField L (z t) + potentialVectorField F (z t)) t) :
    (fun h : ℝ ↦ z h - cubicApprox L F (z 0) ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 6⟩ h)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  let v₀ := L (z 0).2; let f₀ := F (z 0).1
  let H₀ := fderiv ℝ F (z 0).1; let T₀ := fderiv ℝ (fderiv ℝ F) (z 0).1
  have hz_comp : ∀ t : ℝ, HasDerivAt (fun s ↦ (z s).1) (L (z t).2) t ∧
      HasDerivAt (fun s ↦ (z s).2) (-F (z t).1) t := fun t ↦
    ⟨((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t)).congr_deriv (by simp),
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t)).congr_deriv (by simp)⟩
  have hadd_deriv : ∀ (c v : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ c + s • v) v t := fun c v t ↦
    ((hasDerivAt_const t c).add ((hasDerivAt_id t).smul_const v)).congr_deriv (by simp)
  have hsub_deriv : ∀ (c v : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ c - s • v) (-v) t := fun c v t ↦
    ((hasDerivAt_const t c).sub ((hasDerivAt_id t).smul_const v)).congr_deriv (by simp)
  have hz_O1 : (fun h : ℝ ↦ z h - z 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) := by
    convert (hz 0).differentiableAt.isBigO_sub using 1; funext h; simp [pow_one]
  have hq_O1 := ((ContinuousLinearMap.fst ℝ E E).isBigO_comp _ _).trans hz_O1
  have hp_O1 := ((ContinuousLinearMap.snd ℝ E E).isBigO_comp _ _).trans hz_O1
  let r₁ : ℝ → E × E := fun t ↦ z t - ((z 0).1 + t • v₀, (z 0).2 - t • f₀)
  have hr₁_O2 : r₁ =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    have hF_diff : Differentiable ℝ F := (hF3.of_le (by decide)).differentiable one_ne_zero
    have hq_lim : Filter.Tendsto (fun h : ℝ ↦ (z h).1) (𝓝 0) (𝓝 (z 0).1) := by
      have hp : Filter.Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_pow 1).continuousAt (x := (0 : ℝ))).tendsto
      simpa using (hq_O1.trans_tendsto hp).add_const (z 0).1
    refine isBigO_pow_succ_of_hasDerivAt (by ext <;> simp [r₁]) (fun t ↦ ?_)
      (((L.isBigO_comp _ _).trans hp_O1).prod_left
        ((((hF_diff (z 0).1).isBigO_sub.comp_tendsto hq_lim).trans hq_O1).neg_left))
    obtain ⟨hq, hp⟩ := hz_comp t
    refine ((hq.sub (hadd_deriv (z 0).1 v₀ t)).prodMk
      (hp.sub (hsub_deriv (z 0).2 f₀ t))).congr_deriv ?_
    ext
    · simp only [v₀, ContinuousLinearMap.coe_snd', map_sub]
    · dsimp only [Function.comp_apply, f₀]; module
  have hr₁_fst := ((ContinuousLinearMap.fst ℝ E E).isBigO_comp _ _).trans hr₁_O2
  have hr₁_snd := ((ContinuousLinearMap.snd ℝ E E).isBigO_comp _ _).trans hr₁_O2
  let r₂ : ℝ → E × E := fun t ↦ z t -
    ((z 0).1 + t • v₀ - ((1 / 2 : ℝ) * t ^ 2) • L f₀,
      (z 0).2 - t • f₀ - ((1 / 2 : ℝ) * t ^ 2) • H₀ v₀)
  have hr₂_O3 : r₂ =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    have hremF2 : (fun t : ℝ ↦ F (z t).1 - f₀ - H₀ ((z t).1 - (z 0).1))
        =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
      have hquad_T := (isBigO_bilinear_comp T₀ hq_O1 hq_O1).const_smul_left (1 / 2 : ℝ)
      convert (isBigO_pow_le_local (m := 2) (by decide)
        (isBigO_taylor2_of_contDiff3 hF3 hq_O1)).add hquad_T using 1
      funext t; dsimp [f₀, H₀, T₀]; abel
    refine isBigO_pow_succ_of_hasDerivAt (by ext <;> simp [r₂]) (fun t ↦ ?_)
      (((L.isBigO_comp _ _).trans hr₁_snd).prod_left
        ((hremF2.neg_left).sub ((H₀.isBigO_comp _ _).trans hr₁_fst)))
    obtain ⟨hq, hp⟩ := hz_comp t
    have hs2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t :=
      ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine ((hq.sub ((hadd_deriv (z 0).1 v₀ t).sub (hs2.smul_const (L f₀)))).prodMk
      (hp.sub ((hsub_deriv (z 0).2 f₀ t).sub (hs2.smul_const (H₀ v₀))))).congr_deriv ?_
    ext
    · simp only [r₁, v₀, f₀, ContinuousLinearMap.coe_snd', map_sub, map_smul]
    · simp only [r₁, v₀, f₀, H₀, ContinuousLinearMap.coe_fst', map_sub, map_add, map_smul]; abel
  have hr₂_fst := ((ContinuousLinearMap.fst ℝ E E).isBigO_comp _ _).trans hr₂_O3
  have hr₂_snd := ((ContinuousLinearMap.snd ℝ E E).isBigO_comp _ _).trans hr₂_O3
  have hT_diff : (fun t : ℝ ↦ (1 / 2 : ℝ) •
      (T₀ ((z t).1 - (z 0).1) ((z t).1 - (z 0).1) - T₀ (t • v₀) (t • v₀)))
      =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) :=
    (isBigO_bilinear_diff T₀ (by simpa [pow_one, one_mul] using isBigO_const_smul_pow_local 1 v₀ 1)
      (hr₁_fst.congr' (Filter.Eventually.of_forall fun t ↦ by simp [r₁, sub_add_eq_sub_sub])
        (Filter.Eventually.of_forall fun _ ↦ rfl))).const_smul_left (1 / 2 : ℝ)
  refine isBigO_pow_succ_of_hasDerivAt (by ext <;> simp [cubicApprox]) (fun t ↦ ?_)
    (((L.isBigO_comp _ _).trans hr₂_snd).prod_left
      ((((isBigO_taylor2_of_contDiff3 hF3 hq_O1).neg_left).sub
        ((H₀.isBigO_comp _ _).trans hr₂_fst)).sub hT_diff))
  obtain ⟨hq, hp⟩ := hz_comp t
  have hs2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t :=
    ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hs3 : HasDerivAt (fun s : ℝ ↦ (1 / 6 : ℝ) * s ^ 3) ((1 / 2 : ℝ) * t ^ 2) t :=
    ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).congr_deriv (by ring)
  have hq_c : HasDerivAt (fun s : ℝ ↦ (cubicApprox L F (z 0)
      ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 6⟩ s).1)
      (v₀ - t • L f₀ - ((1 / 2 : ℝ) * t ^ 2) • L (H₀ v₀)) t := by
    simp only [cubicApprox, one_mul]
    exact ((hadd_deriv (z 0).1 v₀ t).sub (hs2.smul_const (L f₀))).sub (hs3.smul_const (L (H₀ v₀)))
  have hp_c : HasDerivAt (fun s : ℝ ↦ (cubicApprox L F (z 0)
      ⟨1, 1, 1 / 2, 1 / 2, 1 / 6, 1 / 6, 1 / 6⟩ s).2)
      (-f₀ - t • H₀ v₀ - ((1 / 2 : ℝ) * t ^ 2) • T₀ v₀ v₀ +
        ((1 / 2 : ℝ) * t ^ 2) • H₀ (L f₀)) t := by
    simp only [cubicApprox, one_mul]
    exact (((hsub_deriv (z 0).2 f₀ t).sub (hs2.smul_const (H₀ v₀))).sub
      (hs3.smul_const (T₀ v₀ v₀))).add (hs3.smul_const (H₀ (L f₀)))
  refine ((hq.sub hq_c).prodMk (hp.sub hp_c)).congr_deriv ?_
  ext
  · simp only [r₂, v₀, f₀, H₀, ContinuousLinearMap.coe_snd', map_sub, map_smul]
  · have hH : H₀ (r₂ t).1 = H₀ ((z t).1 - (z 0).1) - t • H₀ v₀ +
        ((1 / 2 : ℝ) * t ^ 2) • H₀ (L f₀) := by
      dsimp [r₂]
      rw [show (z t).1 - ((z 0).1 + t • v₀ - ((1 / 2 : ℝ) * t ^ 2) • L f₀) =
          ((z t).1 - (z 0).1) - t • v₀ + ((1 / 2 : ℝ) * t ^ 2) • L f₀ by abel,
        map_add, map_sub, map_smul, map_smul]
    have hT : T₀ (t • v₀) (t • v₀) = (t ^ 2) • T₀ v₀ v₀ := by
      simp only [map_smul, smul_apply, smul_smul, sq]
    dsimp [v₀, f₀, H₀, T₀, ContinuousLinearMap.coe_fst'] at hH hT ⊢; rw [hH, hT]; module

/-- Third-order nested-commutator local truncation error (Eq. (21) with sharp one-sided
$\mathcal{O}(h^4)$ remainder): for any consistent self-adjoint `forceGradientIntegrator` and any
$C^4$ potential `V`, subtracting $h^3 (\alpha [\hat{\mathcal{T}}, [\hat{\mathcal{T}},
\hat{\mathcal{V}}]] + \beta [\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]])$ with
$\alpha = \mathtt{stageAlpha}(stages)$ and $\beta = \mathtt{stageBeta}(stages)$ leaves an
$\mathcal{O}(h^4)$ remainder along any solution of Hamilton's equations. -/
theorem forceGradientIntegrator_sub_trajectory_cubic_isBigO_pow_four {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 4 V)
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ forceGradientIntegrator (massLinearMap M) (coordGrad V) stages h (z 0) - z h -
      (h ^ 3) • order2ErrorVectorField (massLinearMap M) (coordGrad V)
        (stageAlpha stages) (stageBeta stages) (z 0))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  let L := massLinearMap M; let F := coordGrad V
  have hF3 : ContDiff ℝ 3 F := contDiff_coordGrad (n := 3) hV
  have hgen : ∀ (s : List ForceGradientStage) (w : ℝ → (Fin d → ℝ) × (Fin d → ℝ))
      (acc : BchCubicState),
      (fun h : ℝ ↦ w h - cubicApprox L F (z 0) acc h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) →
      (fun h : ℝ ↦ forceGradientIntegrator L F s h (w h) -
        cubicApprox L F (z 0) (s.foldl bchCubicStep acc) h)
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := fun s ↦ by
    induction s with
    | nil => intro _ _ hw; exact hw
    | cons st _ ih =>
      intro _ _ hw; exact ih _ _ (fgStep_sub_cubicApprox_isBigO_pow_four L hF3 (z 0) st hw)
  have hint := hgen stages (fun _ ↦ z 0) ⟨0, 0, 0, 0, 0, 0, 0⟩ (by
    rw [show (fun h : ℝ ↦ z 0 - cubicApprox L F (z 0) ⟨0, 0, 0, 0, 0, 0, 0⟩ h) = fun _ ↦ 0 by
      funext h; ext <;> simp [cubicApprox]]
    exact Asymptotics.isBigO_zero _ _)
  rw [← bchCubicFold_def] at hint
  obtain ⟨ha, hb, hc1, hc2, hd1, hd2, hd3⟩ := bchCubicFold_consistent_selfAdjoint hcons hsym
  convert hint.sub (trajectory_sub_cubicApprox_isBigO_pow_four L hF3 hz) using 1
  funext h
  rw [order2ErrorVectorField_eq L (hF3.of_le (by decide)) (stageAlpha stages) (stageBeta stages)]
  ext
  · simp only [cubicApprox, ha, hc1, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination h ^ 3 * (L (fderiv ℝ F (z 0).1 (L (z 0).2)) _) * hd1
  · simp only [cubicApprox, hb, hc2, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination
      h ^ 3 * (fderiv ℝ (fderiv ℝ F) (z 0).1 (L (z 0).2) (L (z 0).2) _) * hd2 +
      h ^ 3 * (fderiv ℝ F (z 0).1 (L (F (z 0).1)) _) * hd3

/-- Third-order nested-commutator local truncation error for consistent self-adjoint splitting
methods under a $C^4$ potential `V`. -/
theorem splittingMethod_sub_trajectory_cubic_isBigO_pow_four {d : ℕ}
    {stages : List SplittingStage} (hcons : IsConsistentSplitting stages)
    (hsym : IsSelfAdjointSplitting stages) (M : Matrix (Fin d) (Fin d) ℝ)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 4 V) {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ splittingMethod M V stages h (z 0) - z h -
      (h ^ 3) • order2ErrorVectorField (massLinearMap M) (coordGrad V)
        (stageAlpha (stages.map SplittingStage.toFGStage))
        (stageBeta (stages.map SplittingStage.toFGStage)) (z 0))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  simp_rw [splittingMethod_eq_forceGradientIntegrator]
  exact forceGradientIntegrator_sub_trajectory_cubic_isBigO_pow_four M hV
    ((isConsistentSplitting_iff_isConsistentStages stages).mp hcons)
    ((isSelfAdjointSplitting_iff_isSelfAdjointStages stages).mp hsym) hz

/-- Third-order nested-commutator local truncation error for consistent self-adjoint Hessian-free
force-gradient integrators under a $C^4$ potential `V` when every stage satisfies $b_\ell \ne 0$ or
$c_\ell = 0$. -/
theorem hessianFreeIntegrator_sub_trajectory_cubic_isBigO_pow_four {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 4 V)
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages) (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    {z : ℝ → (Fin d → ℝ) × (Fin d → ℝ)}
    (hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap M) (z t) + potentialVectorField (coordGrad V) (z t)) t) :
    (fun h : ℝ ↦ hessianFreeIntegrator (massLinearMap M) (coordGrad V) stages h (z 0) - z h -
      (h ^ 3) • order2ErrorVectorField (massLinearMap M) (coordGrad V)
        (stageAlpha stages) (stageBeta stages) (z 0))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  have h5 := coordHessianFreeIntegrator_sub_coordForceGradientIntegrator_isBigO M
    (hV.of_le (by decide)) hstages (z 0)
  simp_rw [coordHessianFreeIntegrator_eq_hessianFreeIntegrator,
    coordForceGradientIntegrator_eq_forceGradientIntegrator M (hV.of_le (by decide))] at h5
  convert (isBigO_pow_le_local (m := 4) (by decide) h5).add
    (forceGradientIntegrator_sub_trajectory_cubic_isBigO_pow_four M hV hcons hsym hz) using 1
  funext h; abel

private lemma sin_cos_taylor_bigO :
    (fun h : ℝ ↦ Real.sin h - (h - h ^ 3 / 6)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) ∧
      (fun h : ℝ ↦ Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
  have h1 : Real.sin =O[𝓝 0] (fun h : ℝ ↦ h ^ 1) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun h ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one, one_mul]; exact Real.abs_sin_le_abs⟩
  have h2 : (fun h : ℝ ↦ 1 - Real.cos h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    isBigO_pow_succ_of_hasDerivAt (by simp)
      (fun t ↦ ((hasDerivAt_const t 1).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)) h1
  have h3 : (fun h : ℝ ↦ h - Real.sin h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    isBigO_pow_succ_of_hasDerivAt (by simp)
      (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)) h2
  have h4 : (fun h : ℝ ↦ Real.cos h - (1 - h ^ 2 / 2)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) :=
    isBigO_pow_succ_of_hasDerivAt (by norm_num)
      (fun t ↦ ((Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)) h3
  have h5 : (fun h : ℝ ↦ Real.sin h - (h - h ^ 3 / 6)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    isBigO_pow_succ_of_hasDerivAt (by norm_num)
      (fun t ↦ ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)) h4
  have h6 : (fun h : ℝ ↦ Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) :=
    isBigO_pow_succ_of_hasDerivAt (by norm_num)
      (fun t ↦ ((Real.hasDerivAt_cos t).sub
        (((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24))).congr_deriv (by ring)) h5.neg_left
  exact ⟨h5, h6⟩

private lemma strang_harmonic1D_eval (h : ℝ) :
    splittingMethod 1 (quadraticPotential 1) [⟨0, 1 / 2⟩, ⟨1, 1 / 2⟩] h
      (fun _ : Fin 1 ↦ 1, fun _ : Fin 1 ↦ 0) =
      (fun _ ↦ 1 - h ^ 2 / 2, fun _ ↦ -h + h ^ 3 / 4) := by
  have hgrad : coordGrad (quadraticPotential (1 : Matrix (Fin 1) (Fin 1) ℝ)) = massLinearMap 1 :=
    coordGrad_quadraticPotential_of_isSymm Matrix.isSymm_one
  simp only [splittingMethod_cons, splittingMethod_nil, coordPositionUpdate_def,
    coordMomentumUpdate_def, hgrad, massLinearMap_apply, Matrix.one_mulVec]
  ext i <;> fin_cases i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- On the 1D harmonic oscillator $\mathcal{V}(q) = \frac{1}{2} q_0^2$ with trajectory
$z(t) = (\cos t, -\sin t)$ starting at $(1, 0)$, the antisymmetric (odd-in-$h$) part of the local
truncation error of Strang splitting `BAB` matches the cubic commutator vector field to order
$\mathcal{O}(h^5)$. -/
theorem strang_harmonic1D_odd_part_sub_cubic_isBigO_pow_five :
    let V : (Fin 1 → ℝ) → ℝ := quadraticPotential 1
    let stages : List SplittingStage := [⟨0, 1 / 2⟩, ⟨1, 1 / 2⟩]
    let z : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ Real.cos t, fun _ ↦ -Real.sin t)
    (fun h : ℝ ↦
      (1 / 2 : ℝ) • ((splittingMethod 1 V stages h (z 0) - z h) -
        (splittingMethod 1 V stages (-h) (z 0) - z (-h))) -
      (h ^ 3) • order2ErrorVectorField (massLinearMap 1) (coordGrad V)
        (stageAlpha (stages.map SplittingStage.toFGStage))
        (stageBeta (stages.map SplittingStage.toFGStage)) (z 0))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  intro V stages z
  have hgrad : coordGrad V = massLinearMap 1 :=
    coordGrad_quadraticPotential_of_isSymm Matrix.isSymm_one
  have hgrad2 : ContDiff ℝ 2 (coordGrad V) := by rw [hgrad]; exact (massLinearMap 1).contDiff
  have hfderiv1 : ∀ x : Fin 1 → ℝ, fderiv ℝ (massLinearMap 1) x = massLinearMap 1 :=
    fun _ ↦ (massLinearMap 1).fderiv
  have hfderiv2 : ∀ x : Fin 1 → ℝ,
      fderiv ℝ (fderiv ℝ (massLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ))) x = 0 := fun x ↦ by
    rw [show fderiv ℝ (massLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ)) = fun _ ↦ massLinearMap 1 from
      funext hfderiv1, (hasFDerivAt_const (massLinearMap 1) x).fderiv]
  have hbeta : stageBeta (stages.map SplittingStage.toFGStage) = 1 / 24 := by
    simp only [stages, List.map_cons, List.map_nil, SplittingStage.toFGStage_def, stageBeta_apply,
      bchCubicFold_def, List.foldl_cons, List.foldl_nil, bchCubicStep_apply]; norm_num
  have hz0 : z 0 = (fun _ ↦ 1, fun _ ↦ 0) := by ext i <;> simp [z]
  have herr_eval : order2ErrorVectorField (massLinearMap 1) (coordGrad V)
      (stageAlpha (stages.map SplittingStage.toFGStage))
      (stageBeta (stages.map SplittingStage.toFGStage)) (z 0) = (0, fun _ ↦ 1 / 12) := by
    rw [order2ErrorVectorField_eq (massLinearMap 1) hgrad2, hbeta, hz0]
    simp only [hgrad, hfderiv1, hfderiv2, zero_apply, massLinearMap_apply, Matrix.one_mulVec]
    ext i <;> fin_cases i <;> simp; norm_num
  have hfun_eq : (fun h : ℝ ↦
      (1 / 2 : ℝ) • ((splittingMethod 1 V stages h (z 0) - z h) -
        (splittingMethod 1 V stages (-h) (z 0) - z (-h))) -
      (h ^ 3) • order2ErrorVectorField (massLinearMap 1) (coordGrad V)
        (stageAlpha (stages.map SplittingStage.toFGStage))
        (stageBeta (stages.map SplittingStage.toFGStage)) (z 0)) =
      fun h : ℝ ↦ (0, fun _ ↦ Real.sin h - (h - h ^ 3 / 6)) := by
    funext h
    rw [herr_eval, hz0, strang_harmonic1D_eval h, strang_harmonic1D_eval (-h)]
    ext i <;> fin_cases i
    · simp [z, Real.cos_neg]
    · simp only [z, Real.sin_neg, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
  rw [hfun_eq]
  refine (Asymptotics.isBigO_zero _ _).prod_left ?_
  rw [Asymptotics.isBigO_pi]; intro _; exact sin_cos_taylor_bigO.1

/-- Counterexample to the literal $\mathcal{O}(h^5)$ remainder in Eq. (21) (`detection.tex`,
lines 15–20): on the 1D harmonic oscillator $\mathcal{V}(q) = \frac{1}{2} q_0^2$ with solution
$z(t) = (\cos t, -\sin t)$ at $z(0) = (1, 0)$, Strang velocity splitting `BAB` satisfies all
hypotheses of Section 4.1, yet for **every** $\alpha, \beta \in \mathbb{R}$ the one-sided difference
$\Phi_h(z(0)) - z(h) - h^3 (\alpha [\hat{\mathcal{T}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]] +
\beta [\hat{\mathcal{V}}, [\hat{\mathcal{T}}, \hat{\mathcal{V}}]])(z(0))$ fails to be
$\mathcal{O}(h^5)$ as $h \to 0$. -/
theorem not_strang_sub_harmonic_cubic_isBigO_pow_five :
    let V : (Fin 1 → ℝ) → ℝ := quadraticPotential 1
    let stages : List SplittingStage := [⟨0, 1 / 2⟩, ⟨1, 1 / 2⟩]
    let z : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ Real.cos t, fun _ ↦ -Real.sin t)
    ContDiff ℝ 4 V ∧ IsConsistentSplitting stages ∧ IsSelfAdjointSplitting stages ∧
      (∀ t : ℝ, HasDerivAt z
        (kineticVectorField (massLinearMap 1) (z t) +
          potentialVectorField (coordGrad V) (z t)) t) ∧
      ∀ α β : ℝ, ¬ ((fun h : ℝ ↦ splittingMethod 1 V stages h (z 0) - z h -
        (h ^ 3) • order2ErrorVectorField (massLinearMap 1) (coordGrad V) α β (z 0))
        =O[𝓝 0] (fun h : ℝ ↦ h ^ 5)) := by
  intro V stages z
  have hgrad : coordGrad V = massLinearMap 1 :=
    coordGrad_quadraticPotential_of_isSymm Matrix.isSymm_one
  have hcons : IsConsistentSplitting stages := by
    rw [isConsistentSplitting_iff]; simp [stages]; norm_num
  have hsym : IsSelfAdjointSplitting stages := by
    rw [isSelfAdjointSplitting_iff]; left; rw [isVelocitySymmetricSplitting_iff]
    refine ⟨fun _ ↦ rfl, fun i hi ↦ ?_, fun i ↦ ?_⟩
    · have hi0 : i = 0 := by simp [stages] at hi; omega
      subst hi0; simp [stages]
    · fin_cases i <;> simp [stages]
  have hz : ∀ t : ℝ, HasDerivAt z
      (kineticVectorField (massLinearMap 1) (z t) +
        potentialVectorField (coordGrad V) (z t)) t := fun t ↦ by
    refine (hasDerivAt_hamiltonianEquations_iff 1 V z t).mp ⟨?_, ?_⟩
    · rw [Matrix.one_mulVec]; exact hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_cos t
    · rw [hgrad, massLinearMap_apply, Matrix.one_mulVec]
      exact hasDerivAt_pi.mpr fun _ ↦ (Real.hasDerivAt_sin t).neg
  refine ⟨contDiff_quadraticPotential 1, hcons, hsym, hz, fun α β hO5 ↦ ?_⟩
  have hgrad2 : ContDiff ℝ 2 (coordGrad V) := by rw [hgrad]; exact (massLinearMap 1).contDiff
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).isBigO_comp _ _ |>.trans hO5
  have hz0 : z 0 = (fun _ ↦ 1, fun _ ↦ 0) := by ext i <;> simp [z]
  have hfst_eq : (fun h : ℝ ↦ ((splittingMethod 1 V stages h (z 0) - z h -
      (h ^ 3) • order2ErrorVectorField (massLinearMap 1) (coordGrad V) α β (z 0)).1) 0) =
      fun h : ℝ ↦ (1 - h ^ 2 / 2) - Real.cos h := by
    funext h
    rw [order2ErrorVectorField_eq (massLinearMap 1) hgrad2 α β (z 0), hz0, strang_harmonic1D_eval h]
    simp only [hgrad, massLinearMap_apply, Matrix.one_mulVec, z,
      show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, map_zero, smul_zero,
      Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.zero_apply]; ring
  have hcos_O5 : (fun h : ℝ ↦ (1 - h ^ 2 / 2) - Real.cos h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) :=
    hproj.congr' (Filter.Eventually.of_forall fun h ↦ congrFun hfst_eq h)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hquartic : (fun h : ℝ ↦ -(1 / 24 : ℝ) * h ^ 4) =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
    convert hcos_O5.add (isBigO_pow_le_local (m := 5) (by decide) sin_cos_taylor_bigO.2) using 1
    funext h; ring
  have hzero := eq_zero_of_const_mul_pow_isBigO_pow_succ hquartic
  norm_num at hzero

/-- Euclidean norm $\sqrt{\alpha^2 + \beta^2}$ of the two leading third-order error coefficients
of a self-adjoint second-order integrator. -/
@[expose] noncomputable def order2PrincipalError (α β : ℝ) : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
theorem order2PrincipalError_def :
    order2PrincipalError = fun α β : ℝ ↦ Real.sqrt (α ^ 2 + β ^ 2) := rfl
@[simp, grind =] theorem order2PrincipalError_apply (α β : ℝ) :
    order2PrincipalError α β = Real.sqrt (α ^ 2 + β ^ 2) := rfl

/-- Nonnegativity of `order2PrincipalError`. -/
theorem order2PrincipalError_nonneg (α β : ℝ) : 0 ≤ order2PrincipalError α β :=
  Real.sqrt_nonneg _

/-- Sign invariance of `order2PrincipalError` in the second argument. -/
theorem order2PrincipalError_neg_right (α β : ℝ) :
    order2PrincipalError α (-β) = order2PrincipalError α β := by simp [order2PrincipalError_apply]

/-- Strict positivity characterization of `order2PrincipalError`. -/
theorem order2PrincipalError_pos_iff (α β : ℝ) :
    0 < order2PrincipalError α β ↔ α ≠ 0 ∨ β ≠ 0 := by
  rw [order2PrincipalError_apply, Real.sqrt_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨rfl, rfl⟩; norm_num at h
  · exact h.elim (fun hα ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα) (sq_nonneg β))
      (fun hβ ↦ add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_ne_zero hβ))

/-- Error efficiency measure $\mathrm{Eff}_{\mathtt{err}}^{(n)} = ((n_f + \xi n_g)^n \, E)^{-1}$. -/
@[expose] noncomputable def effErr (n nf ng : ℕ) (ξ errNorm : ℝ) : ℝ :=
  1 / (((nf : ℝ) + ξ * (ng : ℝ)) ^ n * errNorm)
theorem effErr_def : effErr = fun (n nf ng : ℕ) (ξ errNorm : ℝ) ↦
    1 / (((nf : ℝ) + ξ * (ng : ℝ)) ^ n * errNorm) := rfl
@[simp, grind =] theorem effErr_apply (n nf ng : ℕ) (ξ errNorm : ℝ) :
    effErr n nf ng ξ errNorm = 1 / (((nf : ℝ) + ξ * (ng : ℝ)) ^ n * errNorm) := rfl

end LocalTruncationAndErrorEfficiency

end Papers.arxiv_2506_08813
