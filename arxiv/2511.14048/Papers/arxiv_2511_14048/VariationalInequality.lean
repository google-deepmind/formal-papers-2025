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

public import Papers.arxiv_2511_14048.DanskinEnvelope
public import Papers.arxiv_2511_14048.LagrangianDuality

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variational Inequality Reformulation of Lagrangian DRNEPs

This module formalizes Proposition 9 in Section 3.1 of Zifan Wang, Georgios Pantazis, Sergio
Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash
Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean
with standard axioms (followed by `Papers.arxiv_2511_14048.StrongMonotonicity`):

1. **Lagrangian pseudo-gradient**: `lagrangianPseudoGrad` assembling each player's empirical
   partial gradient across inner maximizers `innerMaxMap`.
2. **Variational inequality equivalence (Proposition 9)**: equivalence between
   `IsVariationalInequalitySol` for `lagrangianPseudoGrad` and `IsLagrangianDRNE` under standing
   regularity and own-action convexity (`isVariationalInequalitySol_iff_isLagrangianDRNE`).
3. **Own-action convexity counterexample**: smooth 1-agent game satisfying all standing assumptions
   where $x^\star = 0$ solves the VI yet fails `IsLagrangianDRNE`
   (`counterexampleNonConvex_not_isLagrangianDRNE_of_viSol`).

## Main declarations

- `Papers.arxiv_2511_14048.lagrangianPseudoGrad`,
  `Papers.arxiv_2511_14048.lagrangianPseudoGrad_apply`,
  `Papers.arxiv_2511_14048.isVariationalInequalitySol_iff_isLagrangianDRNE`,
  `Papers.arxiv_2511_14048.counterexampleNonConvex_not_isLagrangianDRNE_of_viSol`.

## Source correspondence

Source file: `ifacconf.tex` (Section 3.1, lines 294–309):

- Proposition 9 (lines 294–309): `lagrangianPseudoGrad`,
  `isVariationalInequalitySol_iff_isLagrangianDRNE`.

## Formalization Notes

**Proposition 9 own-action convexity (`ifacconf.tex`, lines 294–309)**: The VI-to-DRNE direction of
Proposition 9 requires convexity of $x_i \mapsto f_i(x_i, x_{-i}, \xi_i)$ on $X_i$; without
$x_i$-convexity, a stationary point solving $\mathrm{VI}(X, F_K)$ can maximize rather than minimize
the Lagrangian agent cost (`counterexampleNonConvex_not_isLagrangianDRNE_of_viSol`).
See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section VariationalInequality

/-- The finite-dimensional Lagrangian pseudo-gradient mapping
$$F_K(x) = \mathrm{col}\!\left(\frac{1}{K_i}\sum_{k=1}^{K_i}
\nabla_{x_i} f_i(x, \bar{M}_i(x, \xi_i^{(k)}))\right)_{i=1}^N$$
on `JointDecision N n`, matching $\nabla_{x_i} H_i(x)$ under Danskin's envelope formula. -/
def lagrangianPseudoGrad {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (x : JointDecision N n) : JointDecision N n :=
  WithLp.toLp 2 fun i : Fin N ↦
    (K i : ℝ)⁻¹ • ∑ k : Fin (K i),
      gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y)
        (innerMaxMap f Ξ lam i x (ξSample i k))) (x i)

/-- Definitional unfolding of `lagrangianPseudoGrad`. -/
theorem lagrangianPseudoGrad_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (x : JointDecision N n) :
    lagrangianPseudoGrad f Ξ ξSample lam x =
      WithLp.toLp 2 fun i : Fin N ↦
        (K i : ℝ)⁻¹ • ∑ k : Fin (K i),
          gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y)
            (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) :=
  rfl

@[simp, grind =]
theorem lagrangianPseudoGrad_apply {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (x : JointDecision N n) (i : Fin N) :
    lagrangianPseudoGrad f Ξ ξSample lam x i =
      (K i : ℝ)⁻¹ • ∑ k : Fin (K i),
        gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y)
          (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) :=
  rfl

private lemma convexOn_lagrangianEnvelope_slice {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {X_i : Set (DecisionVec n)}
    {i : Fin N} {x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hX_conv : Convex ℝ X_i)
    (hf_conv : ∀ ξ ∈ Ξ i, ConvexOn ℝ X_i (fun y ↦ f i (updateDecision x i y) ξ))
    (hbdd : ∀ y ∈ X_i, BddAbove
      ((fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i
        (updateDecision x i y) ξ ξHat) '' Ξ i))
    (hΞ_ne : (Ξ i).Nonempty) :
    ConvexOn ℝ X_i (fun y ↦ lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2)
      Ξ lam i (updateDecision x i y) ξHat) := by
  refine ⟨hX_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hmem : a • u + b • v ∈ X_i := hX_conv hu hv ha hb hab
  have hne : ((fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i
      (updateDecision x i (a • u + b • v)) ξ ξHat) '' Ξ i).Nonempty := by
    obtain ⟨ξ₀, hξ₀⟩ := hΞ_ne; exact ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩
  change lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i
      (updateDecision x i (a • u + b • v)) ξHat ≤
    a • lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i (updateDecision x i u) ξHat +
      b • lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i (updateDecision x i v) ξHat
  rw [lagrangianEnvelope_apply]
  refine csSup_le hne ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hlin : lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i
      (updateDecision x i (a • u + b • v)) ξ ξHat ≤
      a * lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i (updateDecision x i u) ξ ξHat +
      b * lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i (updateDecision x i v) ξ ξHat := by
    simp only [lagrangianInnerObj_apply]
    have hcv := (hf_conv ξ hξ).2 hu hv ha hb hab
    simp only [smul_eq_mul] at hcv
    have hsplit : lam i * ‖ξ - ξHat‖ ^ 2 =
        a * (lam i * ‖ξ - ξHat‖ ^ 2) + b * (lam i * ‖ξ - ξHat‖ ^ 2) := by
      calc lam i * ‖ξ - ξHat‖ ^ 2 = (a + b) * (lam i * ‖ξ - ξHat‖ ^ 2) := by rw [hab, one_mul]
        _ = a * (lam i * ‖ξ - ξHat‖ ^ 2) + b * (lam i * ‖ξ - ξHat‖ ^ 2) := by ring
    linarith
  have h1 := le_lagrangianEnvelope (f := f) (c := fun u v ↦ ‖u - v‖ ^ 2) (Ξ := Ξ)
    (lam := lam) (i := i) (x := updateDecision x i u) (ξHat := ξHat) hξ (hbdd u hu)
  have h2 := le_lagrangianEnvelope (f := f) (c := fun u v ↦ ‖u - v‖ ^ 2) (Ξ := Ξ)
    (lam := lam) (i := i) (x := updateDecision x i v) (ξHat := ξHat) hξ (hbdd v hv)
  simp only [smul_eq_mul]
  nlinarith

private lemma convexOn_lagrangianAgentCost_slice {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {X_i : Set (DecisionVec n)}
    {i : Fin N} {x : JointDecision N n}
    (hX_conv : Convex ℝ X_i)
    (hf_conv : ∀ ξ ∈ Ξ i, ConvexOn ℝ X_i (fun y ↦ f i (updateDecision x i y) ξ))
    (hbdd : ∀ k : Fin (K i), ∀ y ∈ X_i, BddAbove
      ((fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i
        (updateDecision x i y) ξ (ξSample i k)) '' Ξ i))
    (hΞ_ne : (Ξ i).Nonempty) :
    ConvexOn ℝ X_i (fun y ↦ lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2)
      Ξ ξSample lam i (updateDecision x i y)) := by
  have hsum : ConvexOn ℝ X_i (fun y ↦ ∑ k : Fin (K i),
      lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i
        (updateDecision x i y) (ξSample i k)) := by
    refine ⟨hX_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (convexOn_lagrangianEnvelope_slice (ξHat := ξSample i k)
      hX_conv hf_conv (hbdd k) hΞ_ne).2 hu hv ha hb hab
    simpa only [smul_eq_mul] using hk
  have hsmul := hsum.smul (by positivity : (0 : ℝ) ≤ (K i : ℝ)⁻¹)
  convert hsmul using 1
  funext y
  rw [lagrangianAgentCost_eq_sum, smul_eq_mul]

/-- **Proposition 9 (VI characterization of Lagrangian DRNE)**: under convexity of $X_i$,
nonempty closed convex $\Xi_i$, $\lambda_i > 0$, $x_i$-convexity and $\xi_i$-concavity of
$f_i$, and joint $C^1$ regularity near every feasible profile $x \in X$ with gradient
`gx i x ξ`, the solution set of $\mathrm{VI}(X, F_K)$ coincides with the set of
`IsLagrangianDRNE` of $(G_L)$ (for squared Euclidean transport cost). -/
theorem isVariationalInequalitySol_iff_isLagrangianDRNE {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ}
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hX_conv : ∀ i, Convex ℝ (X i))
    (hΞ_ne : ∀ i, (Ξ i).Nonempty) (hΞ_closed : ∀ i, IsClosed (Ξ i))
    (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hf_conc : ∀ i x, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff_xi : ∀ i x, Differentiable ℝ (f i x))
    (hf_conv_x : ∀ i x ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision x i y) ξ))
    (hgrad_xi_cont : ∀ i x k, ContinuousAt
      (fun z ↦ gradient (f i z) (innerMaxMap f Ξ lam i x (ξSample i k))) x)
    (hf_grad_x : ∀ i x k, ∀ᶠ p in 𝓝 (x, innerMaxMap f Ξ lam i x (ξSample i k)),
      HasGradientAt (fun z ↦ f i z p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i x k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (x, innerMaxMap f Ξ lam i x (ξSample i k)))
    {x : JointDecision N n} :
    GameTheory.IsVariationalInequalitySol (jointStrategySet X)
        (lagrangianPseudoGrad f Ξ ξSample lam) x ↔
      IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam x := by
  have hslice_grad : ∀ i (z : JointDecision N n),
      HasGradientAt (fun y : DecisionVec n ↦
          lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam i (updateDecision z i y))
        (lagrangianPseudoGrad f Ξ ξSample lam z i) (z i) := by
    intro i z
    have hgrad_base := hasGradientAt_lagrangianAgentCost_slice (ξSample := ξSample)
      (hΞ_ne i) (hΞ_closed i) (hΞ_conv i) (hlam i)
      (Eventually.of_forall fun w ↦ hf_conc i w)
      (Eventually.of_forall fun w ↦ hf_diff_xi i w)
      (fun k ↦ hgrad_xi_cont i z k)
      (fun k ↦ hf_grad_x i z k)
      (fun k ↦ hgx_cont i z k)
    have hcomp_eq : ∀ k : Fin (K i),
        gx i z (innerMaxMap f Ξ lam i z (ξSample i k)) i =
        gradient (fun y : DecisionVec n ↦ f i (updateDecision z i y)
          (innerMaxMap f Ξ lam i z (ξSample i k))) (z i) := by
      intro k
      have hp0 := (hf_grad_x i z k).self_of_nhds
      have hslice := hasGradientAt_restrict_slice i hp0
      exact hslice.gradient.symm
    have heq_grad : (K i : ℝ)⁻¹ • ∑ k : Fin (K i),
        (gx i z (innerMaxMap f Ξ lam i z (ξSample i k))) i =
        lagrangianPseudoGrad f Ξ ξSample lam z i := by
      rw [lagrangianPseudoGrad_apply]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hcomp_eq k
    exact heq_grad ▸ hgrad_base
  have hvi_iff : GameTheory.IsVariationalInequalitySol (jointStrategySet X)
        (lagrangianPseudoGrad f Ξ ξSample lam) x ↔
      ∀ i, x i ∈ X i ∧
        ∀ y ∈ X i, 0 ≤ inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam x i) (y - x i) := by
    simpa only [jointStrategySet_def] using
      (GameTheory.isVariationalInequalitySol_piLpStrategySet_iff (S := X)
        (G := lagrangianPseudoGrad f Ξ ξSample lam) (x := x))
  rw [hvi_iff, isLagrangianDRNE_iff, mem_jointStrategySet_iff]
  have hbdd_env : ∀ i z (k : Fin (K i)), ∀ y ∈ X i, BddAbove
      ((fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i
        (updateDecision z i y) ξ (ξSample i k)) '' Ξ i) := by
    intro i z k y _
    refine Optimization.bddAbove_image_of_strongConcaveOn ?_
      (strongConcaveOn_lagrangianInnerObj (hΞ_conv i) (hf_conc i (updateDecision z i y))
        (hlam i).le)
      (by linarith [hlam i])
    have hpen : Continuous (fun ξ : UncertaintyVec m ↦ lam i * ‖ξ - ξSample i k‖ ^ 2) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
    have hsub : ContinuousOn
        (fun ξ ↦ f i (updateDecision z i y) ξ - lam i * ‖ξ - ξSample i k‖ ^ 2) (Ξ i) :=
      ContinuousOn.sub (hf_diff_xi i (updateDecision z i y)).continuous.continuousOn
        hpen.continuousOn
    simpa only [lagrangianInnerObj_apply] using hsub
  refine ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i y hy ↦ ?_⟩, fun h i ↦ ⟨h.1 i, fun y hy ↦ ?_⟩⟩
  · have hconv_i : ConvexOn ℝ (X i) (fun w ↦ lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2)
        Ξ ξSample lam i (updateDecision x i w)) :=
      convexOn_lagrangianAgentCost_slice (hX_conv i) (hf_conv_x i x)
        (hbdd_env i x) (hΞ_ne i)
    have hvi_i : GameTheory.IsVariationalInequalitySol (X i)
        (fun _ ↦ lagrangianPseudoGrad f Ξ ξSample lam x i) (x i) := ⟨(h i).1, (h i).2⟩
    have hmin_iff := (GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv_i
      (h i).1 (hslice_grad i x)).mpr hvi_i
    have hle := isMinOn_iff.mp hmin_iff y hy
    simpa only [updateDecision_eq_self] using hle
  · have hconv_i : ConvexOn ℝ (X i) (fun w ↦ lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2)
        Ξ ξSample lam i (updateDecision x i w)) :=
      convexOn_lagrangianAgentCost_slice (hX_conv i) (hf_conv_x i x)
        (hbdd_env i x) (hΞ_ne i)
    have hmin : IsMinOn (fun w ↦ lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2)
        Ξ ξSample lam i (updateDecision x i w)) (X i) (x i) := by
      rw [isMinOn_iff]; intro y' hy'
      simpa only [updateDecision_eq_self] using h.2 i y' hy'
    exact ((GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
      (g := fun _ ↦ lagrangianPseudoGrad f Ξ ξSample lam x i) hconv_i
      (h.1 i) (hslice_grad i x)).mp hmin).2 y hy

/-- Counterexample showing that Proposition 9's VI-to-DRNE implication requires convexity of
$x_i \mapsto f_i(x_i, x_{-i}, \xi_i)$: for $f_0(x, \xi) = -x^2$ on $X_0 = [-1, 1]$ with
$\Xi_0 = \{0\}, \xi^{(1)} = 0, \lambda_0 = 1$, the standing regularity assumptions
(`IsStandingStrategySet X`, closed convex nonempty $\Xi_0$, `IsStandingCostConcave f Ξ`, and
`IsCrossGradientLipschitz X f Ξ (fun _ ↦ 0)`) are verified (with $-x^2$ also continuously
$x$-differentiable), and $x^\star = 0$ solves $\mathrm{VI}(X, F_K)$ since $F_K(0) = 0$, yet
$x^\star = 0$ maximizes rather than minimizes the agent cost and is not an `IsLagrangianDRNE`. -/
theorem counterexampleNonConvex_not_isLagrangianDRNE_of_viSol :
    let X : Fin 1 → Set (DecisionVec 1) := fun _ ↦ {u | u 0 ∈ Set.Icc (-1 : ℝ) 1}
    let f : Fin 1 → JointDecision 1 1 → UncertaintyVec 1 → ℝ := fun _ x _ ↦ -(x 0 0) ^ 2
    let Ξ : Fin 1 → Set (UncertaintyVec 1) := fun _ ↦ {WithLp.toLp 2 fun _ ↦ (0 : ℝ)}
    let ξSample : ∀ i : Fin 1, Fin ((fun _ : Fin 1 ↦ 1) i) → UncertaintyVec 1 :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let x0 : JointDecision 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    IsStandingStrategySet X ∧
    (∀ i, (Ξ i).Nonempty ∧ IsClosed (Ξ i) ∧ Convex ℝ (Ξ i)) ∧
    IsStandingCostConcave f Ξ ∧
    IsCrossGradientLipschitz X f Ξ (fun _ ↦ 0) ∧
    GameTheory.IsVariationalInequalitySol (jointStrategySet X)
      (lagrangianPseudoGrad f Ξ ξSample lam) x0 ∧
    ¬ IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam x0 := by
  intro X f Ξ ξSample lam x0
  have hX_stand : IsStandingStrategySet X := by
    intro i
    refine ⟨?_, ?_, ⟨0, by simp [X]⟩⟩
    · have heq : X i = (fun u : DecisionVec 1 ↦ u 0) ⁻¹' Set.Icc (-1 : ℝ) 1 := rfl
      rw [heq]
      exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    · intro u hu v hv a b ha hb hab
      simp only [X, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hu hv ⊢
      constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hΞ_stand : ∀ i, (Ξ i).Nonempty ∧ IsClosed (Ξ i) ∧ Convex ℝ (Ξ i) := fun _ ↦
    ⟨⟨_, rfl⟩, isClosed_singleton, convex_singleton _⟩
  have hx0_mem : x0 ∈ jointStrategySet X := by
    rw [mem_jointStrategySet_iff]; intro i
    change x0 i 0 ∈ Set.Icc (-1 : ℝ) 1
    simp [x0]
  have hf_conc : IsStandingCostConcave f Ξ := by
    intro i x
    refine ⟨⟨convex_singleton _, fun u _ v _ a b _ _ hab ↦ ?_⟩, differentiable_const _⟩
    simp only [f, smul_eq_mul]
    have heq : a * -(x 0 0) ^ 2 + b * -(x 0 0) ^ 2 = -(x 0 0) ^ 2 := by
      calc a * -(x 0 0) ^ 2 + b * -(x 0 0) ^ 2 = (a + b) * -(x 0 0) ^ 2 := by ring
        _ = -(x 0 0) ^ 2 := by rw [hab, one_mul]
    linarith
  have hLipXi : IsCrossGradientLipschitz X f Ξ (fun _ ↦ 0) := by
    intro i x _ y _ ξ _
    simp [f]
  have hF0 : lagrangianPseudoGrad f Ξ ξSample lam x0 = 0 := by
    ext i r
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim r 0
    rw [lagrangianPseudoGrad_apply]
    have hgrad0 : gradient (fun y : DecisionVec 1 ↦ f 0 (updateDecision x0 0 y)
        (innerMaxMap f Ξ lam 0 x0 (ξSample 0 0))) (x0 0) = 0 := by
      have hfd : HasFDerivAt (fun y : DecisionVec 1 ↦ -(y 0) ^ 2)
          (0 : DecisionVec 1 →L[ℝ] ℝ) (x0 0) := by
        let e0 : DecisionVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
        have hproj : HasFDerivAt (fun y : DecisionVec 1 ↦ y 0) (innerSL ℝ e0) (x0 0) := by
          have heq : (fun y : DecisionVec 1 ↦ y 0) = fun y ↦ innerSL ℝ e0 y := by
            funext y
            simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
              RCLike.inner_apply, conj_trivial, e0]
            simp
          rw [heq]
          exact (innerSL ℝ e0).hasFDerivAt
        have hneg := (hproj.pow 2).neg
        convert hneg using 1
        ext v
        simp only [zero_apply, FunLike.coe_neg, Pi.neg_apply,
          smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        have hx00 : (x0 0) 0 = 0 := rfl
        rw [hx00]
        ring
      have hfun : (fun y : DecisionVec 1 ↦ f 0 (updateDecision x0 0 y)
          (innerMaxMap f Ξ lam 0 x0 (ξSample 0 0))) = fun y ↦ -(y 0) ^ 2 := by
        funext y; simp only [f, updateDecision_self]
      rw [hfun]
      have hinner0 : (0 : DecisionVec 1 →L[ℝ] ℝ) = innerSL ℝ (0 : DecisionVec 1) := by
        ext v; simp
      exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hinner0 ▸ hfd)).gradient
    simp [hgrad0]
  refine ⟨hX_stand, hΞ_stand, hf_conc, hLipXi,
    ⟨hx0_mem, fun y _ ↦ by rw [hF0, inner_zero_left]⟩, fun hDRNE ↦ ?_⟩
  rw [isLagrangianDRNE_iff] at hDRNE
  let x1 : DecisionVec 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hx1 : x1 ∈ X 0 := by change x1 0 ∈ Set.Icc (-1 : ℝ) 1; simp [x1]
  have hle := hDRNE.2 0 x1 hx1
  have hcost0 : lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam 0 x0 = 0 := by
    rw [lagrangianAgentCost_eq_sum, Fin.sum_univ_one]
    simp only [lagrangianEnvelope_apply, lagrangianInnerObj_apply, f, x0, Ξ, ξSample, lam]
    have himg : (fun ξ : UncertaintyVec 1 ↦ -(0 : ℝ) ^ 2 - 1 * ‖ξ - WithLp.toLp 2 fun _ ↦ 0‖ ^ 2) ''
        {WithLp.toLp 2 fun _ ↦ (0 : ℝ)} = {(0 : ℝ)} := by
      ext r; simp
    rw [himg, csSup_singleton, mul_zero]
  have hcost1 : lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam 0
      (updateDecision x0 0 x1) = -1 := by
    rw [lagrangianAgentCost_eq_sum, Fin.sum_univ_one]
    simp only [lagrangianEnvelope_apply, lagrangianInnerObj_apply, f, updateDecision_self,
      x1, Ξ, ξSample, lam]
    have himg : (fun ξ : UncertaintyVec 1 ↦
        -(1 : ℝ) ^ 2 - 1 * ‖ξ - WithLp.toLp 2 fun _ ↦ 0‖ ^ 2) ''
        {WithLp.toLp 2 fun _ ↦ (0 : ℝ)} = {(-1 : ℝ)} := by
      ext r; simp
    rw [himg, csSup_singleton]
    norm_num
  rw [hcost0, hcost1] at hle
  linarith

end VariationalInequality

end Papers.arxiv_2511_14048
