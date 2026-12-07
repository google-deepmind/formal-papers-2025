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

public import Papers.arxiv_2511_14048.StrongMonotonicity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexample to Proposition 12's $\sqrt{n}$ vs $\sqrt{N}$ Factor ($N = 5, n = 1$)

This module formalizes the explicit sharpness counterexample to the literal
$\mu > \sqrt{n}\,\mu_\xi$ condition of Proposition 12 in Section 3.1 of Zifan Wang, Georgios
Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein
Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach*
(`arXiv:2511.14048v2`), in Lean with standard axioms:

- **Smooth coupled 5-player game**: `counterexampleSqrtNCost` with $N = 5, n = 1, m = 1$,
  $\lambda_i = 5/2$, $\mu = 1$, $L_{x_i} = 1$, and $L_{\xi_i} = \sqrt{17}$.
- **Refutation of $\sqrt{n}$ monotonicity threshold**: `counterexampleSqrtN_not_stronglyMonotone`
  verifies all standing assumptions (`IsStandingStrategySet`, `IsStandingCostConcave`,
  $x_i$-convexity, `IsCrossGradientLipschitz`, `IsOwnGradLipschitzInUncertainty`,
  `IsNominalStrongMonotone`) and $\mu > \sqrt{n}\,\mu_\xi$, while proving that
  `lagrangianPseudoGrad` fails monotonicity at $x = (1, 1, 1, 1, 1)$ and $y = 0$.

## Main declarations

- `Papers.arxiv_2511_14048.counterexampleSqrtNCost`,
  `Papers.arxiv_2511_14048.counterexampleSqrtNCost_def`,
  `Papers.arxiv_2511_14048.counterexampleSqrtNCost_apply`,
  `Papers.arxiv_2511_14048.counterexampleSqrtN_not_stronglyMonotone`.

## Source correspondence

Source file: `ifacconf.tex` (Section 3.1, Proposition 12,
lines 335–360). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section CounterexampleSqrtN

/-- Smooth coupled costs for $N = 5, n = 1, m = 1$:
$$f_i(x, \xi) = \frac{1}{2} x_i^2 - x_i \xi + 2 \Big(\sum_{j \ne i} x_j\Big) \xi.$$
With $\lambda_i = \frac{5}{2}$, we have $\mu = 1$, $L_{x_i} = 1$, $L_{\xi_i} = \sqrt{17}$, and
$\mu_\xi = \frac{\sqrt{17}}{5} < 1$, so Proposition 12's literal condition $\mu > \sqrt{n}\,\mu_\xi$
holds at $n = 1$; yet $\mu - \sqrt{N}\,\mu_\xi = 1 - \frac{\sqrt{85}}{5} < 0$, and at
$x = (1, 1, 1, 1, 1)$ we have $\langle F_K(x) - F_K(0), x - 0\rangle = -2 < 0$. -/
def counterexampleSqrtNCost : Fin 5 → JointDecision 5 1 → UncertaintyVec 1 → ℝ :=
  fun i x ξ ↦ (1 / 2 : ℝ) * (x i 0) ^ 2 +
    (-x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0) * (ξ 0)

/-- Definitional unfolding of `counterexampleSqrtNCost`. -/
theorem counterexampleSqrtNCost_def :
    counterexampleSqrtNCost = fun i (x : JointDecision 5 1) (ξ : UncertaintyVec 1) ↦
      (1 / 2 : ℝ) * (x i 0) ^ 2 +
        (-x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0) * (ξ 0) :=
  rfl

@[simp, grind =]
theorem counterexampleSqrtNCost_apply (i : Fin 5) (x : JointDecision 5 1) (ξ : UncertaintyVec 1) :
    counterexampleSqrtNCost i x ξ =
      (1 / 2 : ℝ) * (x i 0) ^ 2 +
        (-x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0) * (ξ 0) :=
  rfl

private lemma counterexampleSqrtN_grad_xi (i : Fin 5) (x : JointDecision 5 1)
    (ξ : UncertaintyVec 1) :
    gradient (counterexampleSqrtNCost i x) ξ =
      WithLp.toLp 2 fun _ : Fin 1 ↦ -x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0 := by
  let e0 : UncertaintyVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hproj : HasFDerivAt (fun ζ : UncertaintyVec 1 ↦ ζ 0) (innerSL ℝ e0) ξ := by
    have heq : (fun ζ : UncertaintyVec 1 ↦ ζ 0) = fun ζ ↦ innerSL ℝ e0 ζ := by
      funext ζ
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial, e0]
      simp
    rw [heq]
    exact (innerSL ℝ e0).hasFDerivAt
  let c : ℝ := -x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0
  have hfd : HasFDerivAt (counterexampleSqrtNCost i x) (c • innerSL ℝ e0) ξ := by
    have hconst : HasFDerivAt (fun _ : UncertaintyVec 1 ↦ (1 / 2 : ℝ) * (x i 0) ^ 2)
        (0 : UncertaintyVec 1 →L[ℝ] ℝ) ξ := hasFDerivAt_const _ ξ
    have hlin := hproj.const_mul c
    have hadd := hconst.add hlin
    convert hadd using 1
    · funext ζ; simp [counterexampleSqrtNCost_apply, c]
    · ext v; simp
  have hinner : c • innerSL ℝ e0 =
      innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ c) := by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
      e0, RCLike.inner_apply, conj_trivial]
    ring
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hinner ▸ hfd)).gradient

private lemma counterexampleSqrtN_grad_x_slice (i : Fin 5) (x : JointDecision 5 1)
    (ξ : UncertaintyVec 1) :
    gradient (fun y : DecisionVec 1 ↦ counterexampleSqrtNCost i (updateDecision x i y) ξ) (x i) =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x i 0 - ξ 0 := by
  let e0 : DecisionVec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hproj : HasFDerivAt (fun y : DecisionVec 1 ↦ y 0) (innerSL ℝ e0) (x i) := by
    have heq : (fun y : DecisionVec 1 ↦ y 0) = fun y ↦ innerSL ℝ e0 y := by
      funext y
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial, e0]
      simp
    rw [heq]
    exact (innerSL ℝ e0).hasFDerivAt
  let rest : ℝ := ∑ j ∈ Finset.univ.erase i, x j 0
  have hrest : ∀ y : DecisionVec 1,
      (∑ j ∈ Finset.univ.erase i, updateDecision x i y j 0) = rest := by
    intro y
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [updateDecision_ne _ _ hji]
  have hfd : HasFDerivAt
      (fun y : DecisionVec 1 ↦ counterexampleSqrtNCost i (updateDecision x i y) ξ)
      ((x i 0 - ξ 0) • innerSL ℝ e0) (x i) := by
    have hsq := (hproj.pow 2).const_mul (1 / 2 : ℝ)
    have hlin := (hproj.neg.add_const (2 * rest)).mul_const (ξ 0)
    have hadd := hsq.add hlin
    convert hadd using 1
    · funext y
      simp only [Pi.add_apply, counterexampleSqrtNCost_apply, updateDecision_self, hrest y,
        Pi.neg_apply]
    · ext v
      simp only [add_apply, smul_apply, smul_eq_mul, FunLike.coe_neg, Pi.neg_apply,
        innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one, e0, RCLike.inner_apply,
        conj_trivial, nsmul_eq_mul, Nat.cast_ofNat]
      simp
      ring
  have hinner : ((x i 0 - ξ 0) • innerSL ℝ e0) =
      innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ x i 0 - ξ 0) := by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
      e0, RCLike.inner_apply, conj_trivial]
    ring
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hinner ▸ hfd)).gradient

/-- **Refutation of Proposition 12's $\sqrt{n}$ condition at $N = 5, n = 1$**:
`counterexampleSqrtNCost` satisfies all standing assumptions (`IsStandingStrategySet`,
`IsStandingCostConcave`, $x_i$-convexity, `IsCrossGradientLipschitz` with $L_{\xi_i} = \sqrt{17}$,
`IsOwnGradLipschitzInUncertainty` with $L_{x_i} = 1$, `IsNominalStrongMonotone` with $\mu = 1$),
and satisfies the literal $\mu > \sqrt{n}\,\mu_\xi$ condition ($1 > \sqrt{17}/5$), yet the
Lagrangian pseudo-gradient `lagrangianPseudoGrad` fails monotonicity on $X$: at
$x = (1,1,1,1,1)$ and $y = 0$, $\langle F_K(x) - F_K(y), x - y\rangle = -2 < 0$. -/
theorem counterexampleSqrtN_not_stronglyMonotone :
    let X : Fin 5 → Set (DecisionVec 1) := fun _ ↦ Set.univ
    let Ξ : Fin 5 → Set (UncertaintyVec 1) := fun _ ↦ Set.univ
    let ξSample : ∀ i : Fin 5, Fin ((fun _ : Fin 5 ↦ 1) i) → UncertaintyVec 1 :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let lam : Fin 5 → ℝ := fun _ ↦ 5 / 2
    let L_xi : Fin 5 → ℝ := fun _ ↦ Real.sqrt 17
    let L_x : Fin 5 → ℝ := fun _ ↦ 1
    let μ : ℝ := 1
    IsStandingStrategySet X ∧
    IsStandingCostConcave counterexampleSqrtNCost Ξ ∧
    (∀ i x ξ, ConvexOn ℝ (X i) (fun y ↦ counterexampleSqrtNCost i (updateDecision x i y) ξ)) ∧
    IsCrossGradientLipschitz X counterexampleSqrtNCost Ξ L_xi ∧
    IsOwnGradLipschitzInUncertainty X counterexampleSqrtNCost Ξ L_x ∧
    IsNominalStrongMonotone X counterexampleSqrtNCost Ξ μ ∧
    μ > Real.sqrt 1 * muXi L_x L_xi lam ∧
    ¬ GameTheory.IsMonotoneOperatorOn (jointStrategySet X)
        (lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam) := by
  intro X Ξ ξSample lam L_xi L_x μ
  have hX_stand : IsStandingStrategySet X := fun i ↦ ⟨isClosed_univ, convex_univ, ⟨0, trivial⟩⟩
  have hf_conc : IsStandingCostConcave counterexampleSqrtNCost Ξ := by
    intro i x
    refine ⟨⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩, ?_⟩
    · simp only [counterexampleSqrtNCost_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hconst : (1 / 2 : ℝ) * (x i 0) ^ 2 =
          a * ((1 / 2 : ℝ) * (x i 0) ^ 2) + b * ((1 / 2 : ℝ) * (x i 0) ^ 2) := by
        calc (1 / 2 : ℝ) * (x i 0) ^ 2 = (a + b) * ((1 / 2 : ℝ) * (x i 0) ^ 2) := by
              rw [hab, one_mul]
          _ = _ := by ring
      nlinarith
    · intro ξ
      have hproj : DifferentiableAt ℝ (fun ζ : UncertaintyVec 1 ↦ ζ 0) ξ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).differentiableAt
      exact (differentiableAt_const _).add (hproj.const_mul _)
  have hf_conv_x : ∀ i x ξ,
      ConvexOn ℝ (X i) (fun y ↦ counterexampleSqrtNCost i (updateDecision x i y) ξ) := by
    intro i x ξ
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    let rest : ℝ := ∑ j ∈ Finset.univ.erase i, x j 0
    have hrest : ∀ y : DecisionVec 1,
        (∑ j ∈ Finset.univ.erase i, updateDecision x i y j 0) = rest := by
      intro y
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [updateDecision_ne _ _ hji]
    simp only [counterexampleSqrtNCost_apply, updateDecision_self, hrest, smul_eq_mul]
    have hdiff : (a * ((1 / 2 : ℝ) * (u 0) ^ 2 + (-u 0 + 2 * rest) * ξ 0) +
        b * ((1 / 2 : ℝ) * (v 0) ^ 2 + (-v 0 + 2 * rest) * ξ 0)) -
        ((1 / 2 : ℝ) * ((a • u + b • v) 0) ^ 2 + (-((a • u + b • v) 0) + 2 * rest) * ξ 0) =
        (1 / 2 : ℝ) * a * b * (u 0 - v 0) ^ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this; ring
    nlinarith [sq_nonneg (u 0 - v 0), mul_nonneg ha hb]
  have hLipXi : IsCrossGradientLipschitz X counterexampleSqrtNCost Ξ L_xi := by
    intro i x _ y _ ξ _
    rw [counterexampleSqrtN_grad_xi, counterexampleSqrtN_grad_xi]
    let w : Fin 5 → ℝ := fun j ↦ if j = i then -1 else 2
    have hlin_diff : (-x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0) -
        (-y i 0 + 2 * ∑ j ∈ Finset.univ.erase i, y j 0) =
        ∑ j : Fin 5, w j * (x j 0 - y j 0) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j * (x j 0 - y j 0)) (Finset.mem_univ i)]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, w j * (x j 0 - y j 0) =
          2 * (∑ j ∈ Finset.univ.erase i, x j 0 - ∑ j ∈ Finset.univ.erase i, y j 0) := by
        have hstep1 : ∑ j ∈ Finset.univ.erase i, w j * (x j 0 - y j 0) =
            ∑ j ∈ Finset.univ.erase i, 2 * (x j 0 - y j 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [w, hji, ite_false]
        rw [hstep1, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hsum_er]
      simp only [w, ite_true]
      ring
    have hnorm_lhs : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦
          -x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0) : UncertaintyVec 1) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦
          -y i 0 + 2 * ∑ j ∈ Finset.univ.erase i, y j 0)‖ =
        |∑ j : Fin 5, w j * (x j 0 - y j 0)| := by
      have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦
            -x i 0 + 2 * ∑ j ∈ Finset.univ.erase i, x j 0) : UncertaintyVec 1) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦
            -y i 0 + 2 * ∑ j ∈ Finset.univ.erase i, y j 0)‖ ^ 2 =
          |∑ j : Fin 5, w j * (x j 0 - y j 0)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, hlin_diff, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm_lhs]
    have hcs : (∑ j : Fin 5, w j * (x j 0 - y j 0)) ^ 2 ≤
        (∑ j : Fin 5, w j ^ 2) * ∑ j : Fin 5, (x j 0 - y j 0) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j ↦ x j 0 - y j 0)
    have hw_sq : ∑ j : Fin 5, w j ^ 2 = 17 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j ^ 2) (Finset.mem_univ i)]
      have her : ∑ j ∈ Finset.univ.erase i, w j ^ 2 =
          ∑ _ ∈ Finset.univ.erase i, (4 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [w, hji, ite_false]; norm_num
      rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      simp only [w, ite_true]
      norm_num
    have hnorm_xy : ∑ j : Fin 5, (x j 0 - y j 0) ^ 2 = ‖x - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs]
    rw [hw_sq, hnorm_xy] at hcs
    have hsq : |∑ j : Fin 5, w j * (x j 0 - y j 0)| ^ 2 ≤ (Real.sqrt 17 * ‖x - y‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      exact hcs
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hLipX : IsOwnGradLipschitzInUncertainty X counterexampleSqrtNCost Ξ L_x := by
    intro i x _ ξ₁ _ ξ₂ _
    rw [counterexampleSqrtN_grad_x_slice, counterexampleSqrtN_grad_x_slice]
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ x i 0 - ξ₁ 0) : DecisionVec 1) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ x i 0 - ξ₂ 0)‖ ^ 2 =
        (1 * ‖ξ₁ - ξ₂‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      conv_rhs => rw [one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      ring
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
  have hMono : IsNominalStrongMonotone X counterexampleSqrtNCost Ξ μ := by
    intro ξ _ x _ y _
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
    simp only [μ, one_mul, PiLp.sub_apply, nominalPseudoGrad_apply,
      counterexampleSqrtN_grad_x_slice]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial]
    rw [sq_abs]
    ring_nf; rfl
  have hmuXi_val : muXi L_x L_xi lam = Real.sqrt 17 / 5 := by
    have hne : (Finset.univ : Finset (Fin 5)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [muXi_def, dite_eq_left hne]
    refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦ ?_) ?_
    · simp only [L_x, L_xi, lam]; ring_nf; rfl
    · have h0 := Finset.le_sup' (fun i : Fin 5 ↦ L_x i * L_xi i / (2 * lam i)) (Finset.mem_univ 0)
      simp only [L_x, L_xi, lam] at h0
      linarith
  have hgt : μ > Real.sqrt 1 * muXi L_x L_xi lam := by
    rw [Real.sqrt_one, one_mul, hmuXi_val]
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hsqrt17_nn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
    have hsqrt17_lt : Real.sqrt 17 < 5 := by nlinarith
    dsimp [μ]; linarith
  refine ⟨hX_stand, hf_conc, hf_conv_x, hLipXi, hLipX, hMono, hgt, fun hmono_FK ↦ ?_⟩
  let xOne : JointDecision 5 1 :=
    WithLp.toLp 2 fun _ : Fin 5 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hxOne_mem : xOne ∈ jointStrategySet X := fun _ ↦ trivial
  have hzero_mem : (0 : JointDecision 5 1) ∈ jointStrategySet X := fun _ ↦ trivial
  have hineq := hmono_FK xOne hxOne_mem 0 hzero_mem
  have hM_val : ∀ z : JointDecision 5 1, ∀ i : Fin 5,
      innerMaxMap counterexampleSqrtNCost Ξ lam i z (ξSample i 0) =
        WithLp.toLp 2 fun _ : Fin 1 ↦
          (-z i 0 + 2 * ∑ j ∈ Finset.univ.erase i, z j 0) / 5 := by
    intro z i
    let c_i : ℝ := -z i 0 + 2 * ∑ j ∈ Finset.univ.erase i, z j 0
    have hmax : IsMaxOn (fun ξ ↦ lagrangianInnerObj counterexampleSqrtNCost
        (fun u v ↦ ‖u - v‖ ^ 2) lam i z ξ (ξSample i 0)) (Ξ i)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ c_i / 5) := by
      rw [isMaxOn_iff]; intro ξ _
      simp only [lagrangianInnerObj_apply, counterexampleSqrtNCost_apply, ξSample, lam]
      have hnorm : ‖ξ - WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))‖ ^ 2 = (ξ 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
      have hnorm0 : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c_i / 5) : UncertaintyVec 1) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))‖ ^ 2 = (c_i / 5) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        ring
      rw [hnorm, hnorm0]
      change (1 / 2 : ℝ) * (z i 0) ^ 2 + c_i * (ξ 0) - (5 / 2 : ℝ) * (ξ 0) ^ 2 ≤
        (1 / 2 : ℝ) * (z i 0) ^ 2 + c_i * (c_i / 5) - (5 / 2 : ℝ) * (c_i / 5) ^ 2
      nlinarith [sq_nonneg (ξ 0 - c_i / 5)]
    exact innerMaxMap_eq_of_isMaxOn ⟨0, trivial⟩ isClosed_univ convex_univ
      (hf_conc i z).2.continuous.continuousOn (hf_conc i z).1
      (by norm_num : 0 < lam i) trivial hmax
  have hF_xOne : ∀ i : Fin 5,
      lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam xOne i =
        WithLp.toLp 2 fun _ : Fin 1 ↦ -(2 / 5 : ℝ) := by
    intro i
    rw [lagrangianPseudoGrad_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
      hM_val xOne i, counterexampleSqrtN_grad_x_slice]
    ext r
    have hsum_er : ∑ j ∈ Finset.univ.erase i, xOne j 0 = 4 := by
      have hcon : ∑ j ∈ Finset.univ.erase i, xOne j 0 =
          ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    simp only [xOne, hsum_er]
    norm_num
  have hF_zero : ∀ i : Fin 5,
      lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam 0 i = 0 := by
    intro i
    rw [lagrangianPseudoGrad_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
      hM_val 0 i, counterexampleSqrtN_grad_x_slice]
    ext r
    simp
  rw [PiLp.inner_apply] at hineq
  have hsum_val : ∑ i : Fin 5, inner ℝ
      ((lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam xOne -
        lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam 0) i)
      ((xOne - 0) i) = -2 := by
    have hterm : ∀ i : Fin 5, inner ℝ
        ((lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam xOne -
          lagrangianPseudoGrad counterexampleSqrtNCost Ξ ξSample lam 0) i)
        ((xOne - 0) i) = -(2 / 5 : ℝ) := by
      intro i
      rw [PiLp.sub_apply, hF_xOne i, hF_zero i, sub_zero, PiLp.sub_apply,
        PiLp.inner_apply, Fin.sum_univ_one]
      simp [xOne]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hsum_val] at hineq
  linarith

end CounterexampleSqrtN

end Papers.arxiv_2511_14048
