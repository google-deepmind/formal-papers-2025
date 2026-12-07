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

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Papers.arxiv_2511_14048.LagrangianFormulation

/-!
# Inner Strong Concavity and Canonical Inner Maximizer

This module formalizes Assumption 5, Lemma 6, and the canonical inner-maximizer map
$\bar{M}_i(x, \hat{\xi}_i)$ from Section 3.1 of Zifan Wang, Georgios Pantazis, Sergio Grammatico,
Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash Equilibrium
Seeking with Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with
standard axioms:

1. **Standing assumptions**: closedness, convexity, and nonemptiness of decision sets
   (`IsStandingStrategySet`), and uncertainty concavity plus differentiability of agent costs
   (`IsStandingCostConcave`).
2. **Strong concavity of the inner penalized objective (Lemma 6)**: $2\lambda_i$-strong concavity
   of `lagrangianInnerObj` under squared Euclidean transport cost
   (`strongConcaveOn_lagrangianInnerObj`), together with a counterexample showing that linear norm
   transport cost fails strong concavity (`not_strongConcaveOn_lagrangianInnerObj_norm`).
3. **Canonical inner maximizer**: unique existence (`existsUnique_isMaxOn_lagrangianInnerObj`), the
   selection map `innerMaxMap`, feasibility (`innerMaxMap_mem`), optimality
   (`isMaxOn_innerMaxMap`), envelope evaluation (`lagrangianEnvelope_eq_innerMaxMap`), and
   uniqueness (`innerMaxMap_eq_of_isMaxOn`).

## Main declarations

- `Papers.arxiv_2511_14048.IsStandingStrategySet`,
  `Papers.arxiv_2511_14048.IsStandingCostConcave`.
- `Papers.arxiv_2511_14048.strongConcaveOn_lagrangianInnerObj`,
  `Papers.arxiv_2511_14048.not_strongConcaveOn_lagrangianInnerObj_norm`,
  `Papers.arxiv_2511_14048.existsUnique_isMaxOn_lagrangianInnerObj`.
- `Papers.arxiv_2511_14048.innerMaxMap`,
  `Papers.arxiv_2511_14048.innerMaxMap_mem`,
  `Papers.arxiv_2511_14048.isMaxOn_innerMaxMap`,
  `Papers.arxiv_2511_14048.lagrangianEnvelope_eq_innerMaxMap`,
  `Papers.arxiv_2511_14048.innerMaxMap_eq_of_isMaxOn`.

## Source correspondence

Source file: `ifacconf.tex` (Section 3.1, lines 255–276):

- Assumption 5: `IsStandingStrategySet`, `IsStandingCostConcave`.
- Lemma 6: `strongConcaveOn_lagrangianInnerObj`,
  `existsUnique_isMaxOn_lagrangianInnerObj`, `innerMaxMap`.

## Formalization Notes

**Lemma 6 and quadratic transport cost (`ifacconf.tex`, lines 143, 216, 264–266)**: Lemma 6 asserts
$2\lambda_i$-strong concavity of $h_i(x, \xi_i, \hat{\xi}_i) = f_i(x, \xi_i) - \lambda_i
c(\xi_i, \hat{\xi}_i)$, which requires the squared Euclidean cost $c(\xi, \hat{\xi}) = \|\xi -
\hat{\xi}\|_2^2$ (with $\lambda_i \ge 0$ and convex $\Xi_i$); the linear norm cost
$\|\xi - \hat{\xi}\|_2$ fails strong concavity (`not_strongConcaveOn_lagrangianInnerObj_norm`).
See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section InnerStrongConcavity

/-- Standing Assumption 5(a): each player's decision set $X_i \subseteq \mathbb{R}^n$ is closed,
convex, and nonempty. -/
def IsStandingStrategySet {N n : ℕ} (X : Fin N → Set (DecisionVec n)) : Prop :=
  ∀ i : Fin N, IsClosed (X i) ∧ Convex ℝ (X i) ∧ (X i).Nonempty

/-- Definitional unfolding of `IsStandingStrategySet`. -/
theorem isStandingStrategySet_def {N n : ℕ} (X : Fin N → Set (DecisionVec n)) :
    IsStandingStrategySet X = (∀ i : Fin N, IsClosed (X i) ∧ Convex ℝ (X i) ∧ (X i).Nonempty) :=
  rfl

@[simp, grind =]
theorem isStandingStrategySet_iff {N n : ℕ} {X : Fin N → Set (DecisionVec n)} :
    IsStandingStrategySet X ↔
      ∀ i : Fin N, IsClosed (X i) ∧ Convex ℝ (X i) ∧ (X i).Nonempty :=
  Iff.rfl

/-- Standing Assumption 5(b): for each player $i$ and each $x$, $f_i(x, \cdot)$ is concave on the
support set $\Xi_i$ and differentiable in uncertainty $\xi_i$. -/
def IsStandingCostConcave {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) : Prop :=
  ∀ i : Fin N, ∀ x : JointDecision N n,
    ConcaveOn ℝ (Ξ i) (f i x) ∧ Differentiable ℝ (f i x)

/-- Definitional unfolding of `IsStandingCostConcave`. -/
theorem isStandingCostConcave_def {N n m : ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) :
    IsStandingCostConcave f Ξ =
      (∀ i : Fin N, ∀ x : JointDecision N n,
        ConcaveOn ℝ (Ξ i) (f i x) ∧ Differentiable ℝ (f i x)) :=
  rfl

@[simp, grind =]
theorem isStandingCostConcave_iff {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} :
    IsStandingCostConcave f Ξ ↔
      ∀ i : Fin N, ∀ x : JointDecision N n,
        ConcaveOn ℝ (Ξ i) (f i x) ∧ Differentiable ℝ (f i x) :=
  Iff.rfl

private lemma strongConcaveOn_neg_sq_norm {m : ℕ} (center : UncertaintyVec m) :
    StrongConcaveOn (Set.univ : Set (UncertaintyVec m)) 2 (fun ξ ↦ -‖ξ - center‖ ^ 2) := by
  rw [strongConcaveOn_iff_convex]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hid : ∀ z : UncertaintyVec m,
      -‖z - center‖ ^ 2 + 2 / 2 * ‖z‖ ^ 2 =
        2 * inner ℝ center z - ‖center‖ ^ 2 := fun z ↦ by
    rw [norm_sub_sq_real, div_self two_ne_zero, one_mul, real_inner_comm]
    ring
  simp only [hid, smul_eq_mul]
  have hlin : (2 : ℝ) * inner ℝ center (a • u + b • v) - ‖center‖ ^ 2 =
      a * (2 * inner ℝ center u - ‖center‖ ^ 2) +
        b * (2 * inner ℝ center v - ‖center‖ ^ 2) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have : ‖center‖ ^ 2 = (a + b) * ‖center‖ ^ 2 := by rw [hab, one_mul]
    linarith
  exact le_of_eq hlin.symm

private lemma strongConcaveOn_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {μ : ℝ} {φ : E → ℝ} (hφ : StrongConcaveOn S μ φ) {c : ℝ} (hc : 0 ≤ c) :
    StrongConcaveOn S (c * μ) (fun x ↦ c * φ x) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hφ.2 hx hy ha hb hab) hc
  simp only [smul_eq_mul] at h ⊢
  linarith

private lemma strongConcaveOn_add_concaveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {μ : ℝ} {φ ψ : E → ℝ} (hφ : StrongConcaveOn S μ φ) (hψ : ConcaveOn ℝ S ψ) :
    StrongConcaveOn S μ (fun x ↦ φ x + ψ x) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hφ.2 hx hy ha hb hab
  have h2 := hψ.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

/-- **Lemma 6 (Strong concavity of the inner penalized objective)**: for squared Euclidean
transport cost $c(\xi, \hat{\xi}) = \|\xi - \hat{\xi}\|_2^2$, if $f_i(x, \cdot)$ is concave on a
convex set $\Xi_i$ and $\lambda_i \ge 0$, then $\xi \mapsto h_i(x, \xi, \hat{\xi}) =
f_i(x, \xi) - \lambda_i \|\xi - \hat{\xi}\|_2^2$ is $2\lambda_i$-strongly concave on $\Xi_i$. -/
theorem strongConcaveOn_lagrangianInnerObj {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_conv : Convex ℝ (Ξ i))
    (hf_conc : ConcaveOn ℝ (Ξ i) (f i x))
    (hlam : 0 ≤ lam i) :
    StrongConcaveOn (Ξ i) (2 * lam i)
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat) := by
  have h2 : StrongConcaveOn (Ξ i) 2 (fun ξ ↦ -‖ξ - ξHat‖ ^ 2) :=
    ⟨hΞ_conv, fun u _ v _ a b ha hb hab ↦
      (strongConcaveOn_neg_sq_norm ξHat).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab⟩
  have hsq : StrongConcaveOn (Ξ i) (2 * lam i) (fun ξ ↦ -(lam i * ‖ξ - ξHat‖ ^ 2)) := by
    have h3 := strongConcaveOn_const_smul h2 hlam
    rw [mul_comm (lam i) 2] at h3
    convert h3 using 2
    ring
  have hadd := strongConcaveOn_add_concaveOn hsq hf_conc
  convert hadd using 1
  funext ξ
  rw [lagrangianInnerObj_apply]
  ring

/-- Counterexample showing that linear Euclidean norm transport cost $c(\xi, \hat{\xi}) =
\|\xi - \hat{\xi}\|_2$ does not yield $\mu$-strong concavity of `lagrangianInnerObj` for any
modulus $\mu > 0$. -/
theorem not_strongConcaveOn_lagrangianInnerObj_norm :
    ∀ μ : ℝ, 0 < μ →
      ¬ StrongConcaveOn (Set.univ : Set (UncertaintyVec 1)) μ
          (fun ξ ↦ lagrangianInnerObj (fun (_ : Fin 1) (_ : JointDecision 1 1) _ ↦ 0)
            (fun u v ↦ ‖u - v‖) (fun _ ↦ 1) 0 (WithLp.toLp 2 fun _ ↦ 0) ξ
            (WithLp.toLp 2 fun _ ↦ 0)) := by
  intro μ hμ hsc
  let u : UncertaintyVec 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let v : UncertaintyVec 1 := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
  have hineq := hsc.2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hnorm_u : ‖u - (WithLp.toLp 2 fun _ ↦ (0 : ℝ))‖ = 1 := by
    have hsq : ‖u - (WithLp.toLp 2 fun _ ↦ (0 : ℝ))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [u]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnorm_v : ‖v - (WithLp.toLp 2 fun _ ↦ (0 : ℝ))‖ = 3 := by
    have hsq : ‖v - (WithLp.toLp 2 fun _ ↦ (0 : ℝ))‖ ^ 2 = 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [v]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hnorm_mid :
      ‖((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) - (WithLp.toLp 2 fun _ ↦ (0 : ℝ))‖ = 2 := by
    have hsq :
        ‖((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) - (WithLp.toLp 2 fun _ ↦ (0 : ℝ))‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v, sub_zero,
        Real.norm_eq_abs]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hnorm_uv : ‖u - v‖ = 2 := by
    have hsq : ‖u - v‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, u, v, Real.norm_eq_abs]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  simp only [lagrangianInnerObj_apply, zero_sub, one_mul, hnorm_u, hnorm_v, hnorm_mid,
    hnorm_uv, smul_eq_mul] at hineq
  linarith

/-- Unique existence of the inner maximizer of
$\xi \mapsto f_i(x, \xi) - \lambda_i \|\xi - \hat{\xi}\|_2^2$ on a nonempty closed convex
support set $\Xi_i$ when $f_i(x, \cdot)$ is continuous and concave on $\Xi_i$ and
$\lambda_i > 0$. -/
theorem existsUnique_isMaxOn_lagrangianInnerObj {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hf_cont : ContinuousOn (f i x) (Ξ i)) (hf_conc : ConcaveOn ℝ (Ξ i) (f i x))
    (hlam : 0 < lam i) :
    ∃! ξStar : UncertaintyVec m, ξStar ∈ Ξ i ∧
      IsMaxOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
        (Ξ i) ξStar := by
  have hcont_inner :
      ContinuousOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
        (Ξ i) := by
    have hpen : Continuous (fun ξ : UncertaintyVec m ↦ lam i * ‖ξ - ξHat‖ ^ 2) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
    have hsub : ContinuousOn (fun ξ ↦ f i x ξ - lam i * ‖ξ - ξHat‖ ^ 2) (Ξ i) :=
      ContinuousOn.sub hf_cont hpen.continuousOn
    simpa only [lagrangianInnerObj_apply] using hsub
  exact Optimization.existsUnique_isMaxOn_of_strongConcaveOn hΞ_ne hΞ_closed hcont_inner
    (strongConcaveOn_lagrangianInnerObj hΞ_conv hf_conc hlam.le) (by linarith)

/-- Canonical inner maximizer map $\bar{M}_i(x, \hat{\xi}_i) = \arg\max_{\xi_i \in \Xi_i}
[f_i(x, \xi_i) - \lambda_i \|\xi_i - \hat{\xi}_i\|_2^2]$, returning the unique maximizer when
one exists and defaulting to $\hat{\xi}_i$ otherwise. -/
def innerMaxMap {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (lam : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N n) (ξHat : UncertaintyVec m) : UncertaintyVec m :=
  @dite (UncertaintyVec m)
    (∃! ξ, ξ ∈ Ξ i ∧
      IsMaxOn (fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ ξHat) (Ξ i) ξ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ ξHat)

/-- Definitional unfolding of `innerMaxMap`. -/
theorem innerMaxMap_def {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (lam : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N n) (ξHat : UncertaintyVec m) :
    innerMaxMap f Ξ lam i x ξHat =
      @dite (UncertaintyVec m)
        (∃! ξ, ξ ∈ Ξ i ∧
          IsMaxOn (fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ ξHat)
            (Ξ i) ξ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ ξHat) :=
  rfl

/-- Under strong concavity / unique existence, `innerMaxMap f Ξ lam i x ξHat` belongs to `Ξ i`. -/
theorem innerMaxMap_mem {N n m : ℕ} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hf_cont : ContinuousOn (f i x) (Ξ i)) (hf_conc : ConcaveOn ℝ (Ξ i) (f i x))
    (hlam : 0 < lam i) :
    innerMaxMap f Ξ lam i x ξHat ∈ Ξ i := by
  have hex := existsUnique_isMaxOn_lagrangianInnerObj (ξHat := ξHat)
    hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam
  rw [innerMaxMap_def, dite_eq_left hex]
  exact (Classical.choose_spec hex.exists).1

/-- Under strong concavity / unique existence, `innerMaxMap f Ξ lam i x ξHat` maximizes
`lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x · ξHat` over `Ξ i`. -/
theorem isMaxOn_innerMaxMap {N n m : ℕ} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hf_cont : ContinuousOn (f i x) (Ξ i)) (hf_conc : ConcaveOn ℝ (Ξ i) (f i x))
    (hlam : 0 < lam i) :
    IsMaxOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (Ξ i) (innerMaxMap f Ξ lam i x ξHat) := by
  have hex := existsUnique_isMaxOn_lagrangianInnerObj (ξHat := ξHat)
    hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam
  rw [innerMaxMap_def, dite_eq_left hex]
  exact (Classical.choose_spec hex.exists).2

/-- Evaluation of `lagrangianEnvelope` at the squared transport cost via `innerMaxMap`. -/
theorem lagrangianEnvelope_eq_innerMaxMap {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hf_cont : ContinuousOn (f i x) (Ξ i)) (hf_conc : ConcaveOn ℝ (Ξ i) (f i x))
    (hlam : 0 < lam i) :
    lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i x ξHat =
      lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x
        (innerMaxMap f Ξ lam i x ξHat) ξHat :=
  lagrangianEnvelope_eq_of_isMaxOn
    (innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam)
    (isMaxOn_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam)

/-- Uniqueness equation: any maximizer `ξ ∈ Ξ i` of the inner penalized objective coincides with
`innerMaxMap f Ξ lam i x ξHat`. -/
theorem innerMaxMap_eq_of_isMaxOn {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x : JointDecision N n} {ξHat ξ : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hf_cont : ContinuousOn (f i x) (Ξ i)) (hf_conc : ConcaveOn ℝ (Ξ i) (f i x))
    (hlam : 0 < lam i) (hξ : ξ ∈ Ξ i)
    (hmax : IsMaxOn (fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ ξHat)
      (Ξ i) ξ) :
    innerMaxMap f Ξ lam i x ξHat = ξ := by
  have hex := existsUnique_isMaxOn_lagrangianInnerObj (ξHat := ξHat)
    hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam
  exact hex.unique
    ⟨innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam,
      isMaxOn_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hf_cont hf_conc hlam⟩
    ⟨hξ, hmax⟩

end InnerStrongConcavity

end Papers.arxiv_2511_14048
