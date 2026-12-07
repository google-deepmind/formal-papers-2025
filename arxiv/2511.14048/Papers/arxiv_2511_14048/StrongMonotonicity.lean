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

public import Papers.arxiv_2511_14048.VariationalInequality

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strong Monotonicity and Unique Existence of Lagrangian DRNE

This module continues the formalization of Section 3.1 of Zifan Wang, Georgios Pantazis, Sergio
Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash
Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in
Lean with standard axioms (see also `StrongMonotonicityCounterexample` for the $N = 5, n = 1$
sharpness counterexample):

1. **Strong monotonicity of the Lagrangian pseudo-gradient**: cross-Lipschitz regularity in
   uncertainty (`IsOwnGradLipschitzInUncertainty`), strong monotonicity of the nominal game
   pseudo-gradient (`IsNominalStrongMonotone`), the perturbation modulus `muXi`, and the sharp
   strong monotonicity modulus $\mu - \sqrt{N}\,\mu_\xi$ for `lagrangianPseudoGrad`
   (`isStronglyMonotoneOperatorOn_lagrangianPseudoGrad`).
2. **Unique existence of Lagrangian DRNE**: combining VI equivalence from
   `Papers.arxiv_2511_14048.VariationalInequality` with strong monotonicity and Lipschitz
   continuity of `lagrangianPseudoGrad` (`existsUnique_isLagrangianDRNE`).

## Main declarations

- `Papers.arxiv_2511_14048.IsOwnGradLipschitzInUncertainty`,
  `Papers.arxiv_2511_14048.nominalPseudoGrad`,
  `Papers.arxiv_2511_14048.IsNominalStrongMonotone`,
  `Papers.arxiv_2511_14048.muXi`.
- `Papers.arxiv_2511_14048.isStronglyMonotoneOperatorOn_lagrangianPseudoGrad`,
  `Papers.arxiv_2511_14048.existsUnique_isLagrangianDRNE`.

## Source correspondence

Source file: `ifacconf.tex` (Section 3.1, lines 311–361):

- Assumption 10: `IsOwnGradLipschitzInUncertainty`.
- Assumption 11: `nominalPseudoGrad`, `IsNominalStrongMonotone`.
- Proposition 12 (lines 335–360): `muXi`, `isStronglyMonotoneOperatorOn_lagrangianPseudoGrad`,
  `existsUnique_isLagrangianDRNE`.

## Formalization Notes

**Proposition 12 factor $\sqrt{N}$ vs $\sqrt{n}$ (`ifacconf.tex`, lines 335–360)**: The
Cauchy–Schwarz bound across $N$ agents yields $\sum_{i=1}^N \|x_i - y_i\| \le \sqrt{N}\|x - y\|$,
so the sharp strong monotonicity modulus is $\mu - \sqrt{N}\,\mu_\xi$ rather than
$\mu - \sqrt{n}\,\mu_\xi$. See `Papers.arxiv_2511_14048.StrongMonotonicityCounterexample` and
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section StrongMonotonicityAndUniqueness

/-- Assumption 10 (`assump:3`): for each player $i$, the player gradient $\nabla_{x_i} f_i(x, \xi)$
is $L_{x_i}$-Lipschitz continuous in $\xi$ uniformly over $x \in X$ and $\xi, \xi' \in \Xi_i$. -/
def IsOwnGradLipschitzInUncertainty {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (L_x : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, ∀ x ∈ jointStrategySet X, ∀ ξ₁ ∈ Ξ i, ∀ ξ₂ ∈ Ξ i,
    ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ₁) (x i) -
      gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ₂) (x i)‖ ≤
      L_x i * ‖ξ₁ - ξ₂‖

/-- Definitional unfolding of `IsOwnGradLipschitzInUncertainty`. -/
theorem isOwnGradLipschitzInUncertainty_def {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (L_x : Fin N → ℝ) :
    IsOwnGradLipschitzInUncertainty X f Ξ L_x =
      (∀ i : Fin N, ∀ x ∈ jointStrategySet X, ∀ ξ₁ ∈ Ξ i, ∀ ξ₂ ∈ Ξ i,
        ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ₁) (x i) -
          gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ₂) (x i)‖ ≤
          L_x i * ‖ξ₁ - ξ₂‖) :=
  rfl

@[simp, grind =]
theorem isOwnGradLipschitzInUncertainty_iff {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {L_x : Fin N → ℝ} :
    IsOwnGradLipschitzInUncertainty X f Ξ L_x ↔
      ∀ i : Fin N, ∀ x ∈ jointStrategySet X, ∀ ξ₁ ∈ Ξ i, ∀ ξ₂ ∈ Ξ i,
        ‖gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ₁) (x i) -
          gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) ξ₂) (x i)‖ ≤
          L_x i * ‖ξ₁ - ξ₂‖ :=
  Iff.rfl

/-- The nominal pseudo-gradient mapping
$G(x, \xi) = \mathrm{col}(\nabla_{x_i} f_i(x, \xi_i))_{i=1}^N$ on `JointDecision N n`. -/
def nominalPseudoGrad {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (x : JointDecision N n) (ξ : Fin N → UncertaintyVec m) : JointDecision N n :=
  WithLp.toLp 2 fun i : Fin N ↦
    gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) (ξ i)) (x i)

/-- Definitional unfolding of `nominalPseudoGrad`. -/
theorem nominalPseudoGrad_def {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (x : JointDecision N n) (ξ : Fin N → UncertaintyVec m) :
    nominalPseudoGrad f x ξ =
      WithLp.toLp 2 fun i : Fin N ↦
        gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) (ξ i)) (x i) :=
  rfl

@[simp, grind =]
theorem nominalPseudoGrad_apply {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (x : JointDecision N n) (ξ : Fin N → UncertaintyVec m) (i : Fin N) :
    nominalPseudoGrad f x ξ i =
      gradient (fun y : DecisionVec n ↦ f i (updateDecision x i y) (ξ i)) (x i) :=
  rfl

/-- Assumption 11 (`assump:4`): the nominal pseudo-gradient $G(\cdot, \xi)$ is $\mu$-strongly
monotone on $X$ uniformly across all uncertainty realizations $\xi \in \prod_{i=1}^N \Xi_i$. -/
def IsNominalStrongMonotone {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (μ : ℝ) : Prop :=
  ∀ ξ : Fin N → UncertaintyVec m, (∀ i, ξ i ∈ Ξ i) →
    GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μ
      (fun x ↦ nominalPseudoGrad f x ξ)

/-- Definitional unfolding of `IsNominalStrongMonotone`. -/
theorem isNominalStrongMonotone_def {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (μ : ℝ) :
    IsNominalStrongMonotone X f Ξ μ =
      (∀ ξ : Fin N → UncertaintyVec m, (∀ i, ξ i ∈ Ξ i) →
        GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μ
          (fun x ↦ nominalPseudoGrad f x ξ)) :=
  rfl

@[simp, grind =]
theorem isNominalStrongMonotone_iff {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {μ : ℝ} :
    IsNominalStrongMonotone X f Ξ μ ↔
      ∀ ξ : Fin N → UncertaintyVec m, (∀ i, ξ i ∈ Ξ i) →
        GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μ
          (fun x ↦ nominalPseudoGrad f x ξ) :=
  Iff.rfl

/-- Perturbation coefficient $\mu_\xi := \max_{i} \frac{L_{x_i} L_{\xi_i}}{2\lambda_i}$
(returning $0$ when $N = 0$). -/
def muXi {N : ℕ} (L_x L_xi lam : Fin N → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.sup' Finset.univ h (fun i ↦ L_x i * L_xi i / (2 * lam i))
  else 0

/-- Definitional unfolding of `muXi`. -/
theorem muXi_def {N : ℕ} (L_x L_xi lam : Fin N → ℝ) :
    muXi L_x L_xi lam =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.sup' Finset.univ h (fun i ↦ L_x i * L_xi i / (2 * lam i))
      else 0 :=
  rfl

/-- Pointwise upper bound $L_{x_i} L_{\xi_i} / (2\lambda_i) \le \mu_\xi$ for every agent $i$. -/
theorem le_muXi {N : ℕ} (L_x L_xi lam : Fin N → ℝ) (i : Fin N) :
    L_x i * L_xi i / (2 * lam i) ≤ muXi L_x L_xi lam := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [muXi_def, dite_eq_left hne]
  exact Finset.le_sup' (fun j ↦ L_x j * L_xi j / (2 * lam j)) (Finset.mem_univ i)

private lemma sum_norm_le_sqrt_mul_norm {N n : ℕ} (v : JointDecision N n) :
    ∑ i : Fin N, ‖v i‖ ≤ Real.sqrt N * ‖v‖ := by
  have hcs : (∑ i : Fin N, (1 : ℝ) * ‖v i‖) ^ 2 ≤
      (∑ _ : Fin N, (1 : ℝ) ^ 2) * ∑ i : Fin N, ‖v i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hnorm_sq : ∑ i : Fin N, ‖v i‖ ^ 2 = ‖v‖ ^ 2 :=
    (PiLp.norm_sq_eq_of_L2 (ι := Fin N) (β := fun _ : Fin N ↦ DecisionVec n) v).symm
  rw [hnorm_sq] at hcs
  have hsq : (∑ i : Fin N, ‖v i‖) ^ 2 ≤ (Real.sqrt N * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact hcs
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- **Proposition 12 (Strong monotonicity of $F_K$ with corrected player-count factor $\sqrt{N}$)**:
under standing concavity on $\Xi_i$, $\lambda_i > 0$, $0 < K_i$, Assumptions 7, 10, and 11, and
nonnegative Lipschitz moduli $L_{x_i} \ge 0$, the Lagrangian pseudo-gradient `lagrangianPseudoGrad`
is $(\mu - \sqrt{N}\,\mu_\xi)$-strongly monotone on $X$. -/
theorem isStronglyMonotoneOperatorOn_lagrangianPseudoGrad {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x L_xi : Fin N → ℝ} {μ : ℝ}
    (hK : ∀ i, 0 < K i)
    (hΞ_ne : ∀ i, (Ξ i).Nonempty) (hΞ_closed : ∀ i, IsClosed (Ξ i))
    (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hLx : ∀ i, 0 ≤ L_x i)
    (hf_conc : ∀ i, ∀ z ∈ jointStrategySet X, ConcaveOn ℝ (Ξ i) (f i z))
    (hf_diff : ∀ i, ∀ z ∈ jointStrategySet X, Differentiable ℝ (f i z))
    (hLipXi : IsCrossGradientLipschitz X f Ξ L_xi)
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hMono : IsNominalStrongMonotone X f Ξ μ) :
    GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X)
        (μ - Real.sqrt N * muXi L_x L_xi lam)
      (lagrangianPseudoGrad f Ξ ξSample lam) := by
  intro x hx y hy
  by_cases hN0 : N = 0
  · subst hN0
    have hxy : x = y := by ext i; exact Fin.elim0 i
    subst hxy
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hneN : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
    have hcomb_split : inner ℝ (lagrangianPseudoGrad f Ξ ξSample lam x -
          lagrangianPseudoGrad f Ξ ξSample lam y) (x - y) =
        ∑ i : Fin N, (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
          inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
              (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) -
            gradient (fun w ↦ f i (updateDecision y i w)
              (innerMaxMap f Ξ lam i y (ξSample i k))) (y i)) (x i - y i) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, lagrangianPseudoGrad_apply, ← smul_sub,
        real_inner_smul_left, inner_sub_left]
      congr 1
      rw [sum_inner, sum_inner, ← Finset.sum_sub_distrib]
    have havg_bound : ∀ kChoice : ∀ i : Fin N, Fin (K i),
        μ * ‖x - y‖ ^ 2 - ∑ i : Fin N,
            (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ ≤
          ∑ i : Fin N,
            inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
                (innerMaxMap f Ξ lam i x (ξSample i (kChoice i)))) (x i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) := by
      intro kChoice
      let ξVec : Fin N → UncertaintyVec m := fun i ↦
        innerMaxMap f Ξ lam i x (ξSample i (kChoice i))
      have hξ_mem : ∀ i, ξVec i ∈ Ξ i := fun i ↦
        innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
          ((hf_diff i x hx).continuous.continuousOn) (hf_conc i x hx) (hlam i)
      have hnom := hMono ξVec hξ_mem x hx y hy
      rw [PiLp.inner_apply] at hnom
      have hpert : ∀ i : Fin N,
          -(L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ ≤
            inner ℝ (gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) := by
        intro i
        have hMx_mem : ξVec i ∈ Ξ i := hξ_mem i
        have hMy_mem : innerMaxMap f Ξ lam i y (ξSample i (kChoice i)) ∈ Ξ i :=
          innerMaxMap_mem (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
            ((hf_diff i y hy).continuous.continuousOn) (hf_conc i y hy) (hlam i)
        have hlip_y := hLipX i y hy (ξVec i) hMx_mem
          (innerMaxMap f Ξ lam i y (ξSample i (kChoice i))) hMy_mem
        have hlip_M := norm_innerMaxMap_sub_le (hΞ_ne i) (hΞ_closed i) (hΞ_conv i)
          (hlam i) (hf_conc i) (hf_diff i) hLipXi hx hy (ξSample i (kChoice i))
        have hprod_le : ‖gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
            gradient (fun w ↦ f i (updateDecision y i w)
              (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)‖ ≤
            (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ := by
          calc
            _ ≤ L_x i * ‖ξVec i - innerMaxMap f Ξ lam i y (ξSample i (kChoice i))‖ := hlip_y
            _ ≤ L_x i * ((L_xi i / (2 * lam i)) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left hlip_M (hLx i)
            _ = (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ := by ring
        have hcs : -inner ℝ (gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) ≤
            ‖gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)‖ * ‖x i - y i‖ := by
          rw [← inner_neg_left]
          calc
            inner ℝ (-(gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
                gradient (fun w ↦ f i (updateDecision y i w)
                  (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i))) (x i - y i) ≤
              ‖-(gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
                gradient (fun w ↦ f i (updateDecision y i w)
                  (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i))‖ * ‖x i - y i‖ :=
                real_inner_le_norm _ _
            _ = _ := by rw [norm_neg]
        nlinarith [norm_nonneg (x i - y i)]
      have hdecomp : ∀ i : Fin N,
          inner ℝ (gradient (fun w ↦ f i (updateDecision x i w) (ξVec i)) (x i) -
            gradient (fun w ↦ f i (updateDecision y i w)
              (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) =
          inner ℝ (nominalPseudoGrad f x ξVec i - nominalPseudoGrad f y ξVec i) (x i - y i) +
          inner ℝ (gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
            gradient (fun w ↦ f i (updateDecision y i w)
              (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) := by
        intro i
        simp only [nominalPseudoGrad_apply, ← inner_add_left]
        congr 1; abel
      have hsum_ge : μ * ‖x - y‖ ^ 2 +
          ∑ i : Fin N, -(L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ ≤
          ∑ i : Fin N,
            inner ℝ (gradient (fun w ↦ f i (updateDecision x i w) (ξVec i)) (x i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) := by
        simp_rw [hdecomp, Finset.sum_add_distrib]
        have hnom' : μ * ‖x - y‖ ^ 2 ≤
            ∑ i : Fin N, inner ℝ (nominalPseudoGrad f x ξVec i - nominalPseudoGrad f y ξVec i)
              (x i - y i) := by
          simpa only [PiLp.sub_apply] using hnom
        have hpert_sum : ∑ i : Fin N, -(L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ ≤
            ∑ i : Fin N, inner ℝ (gradient (fun w ↦ f i (updateDecision y i w) (ξVec i)) (y i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) :=
          Finset.sum_le_sum fun i _ ↦ hpert i
        linarith
      have hneg_sum : ∑ i : Fin N, -(L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ =
          -∑ i : Fin N, (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    let B : Fin N → ℝ := fun i ↦ (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
      inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
          (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) -
        gradient (fun w ↦ f i (updateDecision y i w)
          (innerMaxMap f Ξ lam i y (ξSample i k))) (y i)) (x i - y i)
    have hmin_term : ∀ i : Fin N, ∃ k₀ : Fin (K i),
        inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
            (innerMaxMap f Ξ lam i x (ξSample i k₀))) (x i) -
          gradient (fun w ↦ f i (updateDecision y i w)
            (innerMaxMap f Ξ lam i y (ξSample i k₀))) (y i)) (x i - y i) ≤ B i := by
      intro i
      have hne_i : (Finset.univ : Finset (Fin (K i))).Nonempty :=
        ⟨⟨0, hK i⟩, Finset.mem_univ _⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ
        (fun k : Fin (K i) ↦
          inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
              (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) -
            gradient (fun w ↦ f i (updateDecision y i w)
              (innerMaxMap f Ξ lam i y (ξSample i k))) (y i)) (x i - y i)) hne_i
      refine ⟨k₀, ?_⟩
      have hsum_le : (K i : ℝ) *
          inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
              (innerMaxMap f Ξ lam i x (ξSample i k₀))) (x i) -
            gradient (fun w ↦ f i (updateDecision y i w)
              (innerMaxMap f Ξ lam i y (ξSample i k₀))) (y i)) (x i - y i) ≤
          ∑ k : Fin (K i),
            inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
                (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) -
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i k))) (y i)) (x i - y i) := by
        calc (K i : ℝ) * _ = ∑ _ : Fin (K i), _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
      have hK_pos : (0 : ℝ) < K i := Nat.cast_pos.mpr (hK i)
      calc _ = (K i : ℝ)⁻¹ * ((K i : ℝ) * _) := by
            rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
        _ ≤ (K i : ℝ)⁻¹ * ∑ k : Fin (K i), _ :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK_pos.le)
    choose kChoice hkChoice using hmin_term
    have h1 := havg_bound kChoice
    have h2 : ∑ i : Fin N,
        inner ℝ (gradient (fun w ↦ f i (updateDecision x i w)
            (innerMaxMap f Ξ lam i x (ξSample i (kChoice i)))) (x i) -
          gradient (fun w ↦ f i (updateDecision y i w)
            (innerMaxMap f Ξ lam i y (ξSample i (kChoice i)))) (y i)) (x i - y i) ≤
        ∑ i : Fin N, B i := Finset.sum_le_sum fun i _ ↦ hkChoice i
    have h3 : ∑ i : Fin N, (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ ≤
        muXi L_x L_xi lam * ‖x - y‖ * ∑ i : Fin N, ‖x i - y i‖ := by
      calc
        ∑ i : Fin N, (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ ≤
          ∑ i : Fin N, muXi L_x L_xi lam * ‖x - y‖ * ‖x i - y i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_muXi L_x L_xi lam i) (norm_nonneg _))
              (norm_nonneg _)
        _ = muXi L_x L_xi lam * ‖x - y‖ * ∑ i : Fin N, ‖x i - y i‖ := by
            rw [← Finset.mul_sum]
    have hmuXi_nonneg : 0 ≤ muXi L_x L_xi lam ∨ x = y := by
      by_cases hxy : x = y
      · exact Or.inr hxy
      · refine Or.inl ?_
        have i₀ : Fin N := ⟨0, hNpos⟩
        have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        obtain ⟨ξ₀, hξ₀⟩ := hΞ_ne i₀
        have h1' := hLipXi i₀ x hx y hy ξ₀ hξ₀
        have hLxi0 : 0 ≤ L_xi i₀ :=
          (mul_nonneg_iff_of_pos_right hpos).mp ((norm_nonneg _).trans h1')
        exact le_trans (div_nonneg (mul_nonneg (hLx i₀) hLxi0) (by positivity [hlam i₀]))
          (le_muXi L_x L_xi lam i₀)
    rcases hmuXi_nonneg with hmu_nn | rfl
    · have h4 : muXi L_x L_xi lam * ‖x - y‖ * ∑ i : Fin N, ‖x i - y i‖ ≤
          muXi L_x L_xi lam * ‖x - y‖ * (Real.sqrt N * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_mul_norm (x - y))
          (mul_nonneg hmu_nn (norm_nonneg (x - y)))
      rw [hcomb_split]
      calc
        (μ - Real.sqrt N * muXi L_x L_xi lam) * ‖x - y‖ ^ 2 =
            μ * ‖x - y‖ ^ 2 - muXi L_x L_xi lam * ‖x - y‖ * (Real.sqrt N * ‖x - y‖) := by ring
        _ ≤ μ * ‖x - y‖ ^ 2 - muXi L_x L_xi lam * ‖x - y‖ * ∑ i : Fin N, ‖x i - y i‖ := by
            linarith
        _ ≤ μ * ‖x - y‖ ^ 2 -
              ∑ i : Fin N, (L_x i * L_xi i / (2 * lam i)) * ‖x - y‖ * ‖x i - y i‖ := by linarith
        _ ≤ ∑ i : Fin N, B i := h1.trans h2
    · simp

/-- **Unique existence of Lagrangian DRNE**: if `jointStrategySet X` is nonempty and closed,
$F_K = \mathrm{lagrangianPseudoGrad}$ is $L_{F_K}$-Lipschitz on $X$, and
$\mu - \sqrt{N}\,\mu_\xi > 0$,
then $(G_L)$ admits a unique `IsLagrangianDRNE` on `jointStrategySet X`. -/
theorem existsUnique_isLagrangianDRNE {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam L_x L_xi : Fin N → ℝ} {μ L_FK : ℝ}
    {gx : Fin N → JointDecision N n → UncertaintyVec m → JointDecision N n}
    (hK : ∀ i, 0 < K i)
    (hX_ne : ∀ i, (X i).Nonempty) (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (hΞ_ne : ∀ i, (Ξ i).Nonempty) (hΞ_closed : ∀ i, IsClosed (Ξ i))
    (hΞ_conv : ∀ i, Convex ℝ (Ξ i))
    (hlam : ∀ i, 0 < lam i)
    (hLx : ∀ i, 0 ≤ L_x i)
    (hf_conc : ∀ i x, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff : ∀ i x, Differentiable ℝ (f i x))
    (hf_conv_x : ∀ i x ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision x i y) ξ))
    (hgrad_xi_cont : ∀ i x k, ContinuousAt
      (fun z ↦ gradient (f i z) (innerMaxMap f Ξ lam i x (ξSample i k))) x)
    (hf_grad_x : ∀ i x k, ∀ᶠ p in 𝓝 (x, innerMaxMap f Ξ lam i x (ξSample i k)),
      HasGradientAt (fun z ↦ f i z p.2) (gx i p.1 p.2) p.1)
    (hgx_cont : ∀ i x k,
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx i p.1 p.2)
        (x, innerMaxMap f Ξ lam i x (ξSample i k)))
    (hLipXi : IsCrossGradientLipschitz X f Ξ L_xi)
    (hLipX : IsOwnGradLipschitzInUncertainty X f Ξ L_x)
    (hMono : IsNominalStrongMonotone X f Ξ μ)
    (hmu_pos : 0 < μ - Real.sqrt N * muXi L_x L_xi lam)
    (hLipFK : ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X,
      ‖lagrangianPseudoGrad f Ξ ξSample lam x - lagrangianPseudoGrad f Ξ ξSample lam y‖ ≤
        L_FK * ‖x - y‖) :
    ∃! xStar : JointDecision N n,
      IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar := by
  have hX_joint_ne : (jointStrategySet X).Nonempty := nonempty_jointStrategySet hX_ne
  have hX_joint_comp : IsComplete (jointStrategySet X) :=
    (GameTheory.isClosed_piLpStrategySet hX_closed).isComplete
  have hX_joint_conv : Convex ℝ (jointStrategySet X) :=
    GameTheory.convex_piLpStrategySet hX_conv
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X)
      (μ - Real.sqrt N * muXi L_x L_xi lam) (lagrangianPseudoGrad f Ξ ξSample lam) :=
    isStronglyMonotoneOperatorOn_lagrangianPseudoGrad hK hΞ_ne hΞ_closed hΞ_conv hlam hLx
      (fun i z _ ↦ hf_conc i z) (fun i z _ ↦ hf_diff i z) hLipXi hLipX hMono
  have hL_ge : μ - Real.sqrt N * muXi L_x L_xi lam ≤
      max (μ - Real.sqrt N * muXi L_x L_xi lam) L_FK :=
    le_max_left _ _
  have hLip' : ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X,
      ‖lagrangianPseudoGrad f Ξ ξSample lam x - lagrangianPseudoGrad f Ξ ξSample lam y‖ ≤
        max (μ - Real.sqrt N * muXi L_x L_xi lam) L_FK * ‖x - y‖ := fun x hx y hy ↦
    (hLipFK x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨xStar, hxStar_vi, huniq_vi⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hX_joint_ne hX_joint_comp hX_joint_conv hmu_pos hL_ge hstrong hLip'
  have heq_iff : ∀ y,
      GameTheory.IsVariationalInequalitySol (jointStrategySet X)
          (lagrangianPseudoGrad f Ξ ξSample lam) y ↔
        IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam y := fun y ↦
    isVariationalInequalitySol_iff_isLagrangianDRNE hX_conv hΞ_ne hΞ_closed hΞ_conv hlam
      hf_conc hf_diff hf_conv_x hgrad_xi_cont hf_grad_x hgx_cont
  exact ⟨xStar, (heq_iff xStar).mp hxStar_vi, fun y hy ↦ huniq_vi y ((heq_iff y).mpr hy)⟩

end StrongMonotonicityAndUniqueness

end Papers.arxiv_2511_14048
