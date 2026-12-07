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

public import PaperLib.Optimization.GameTheory.NormalMap
public import Papers.arxiv_2511_14048.WassersteinGame

/-!
# Lagrangian Relaxation Objectives and Regular Measure Sets

This module defines the pointwise and measure-level objectives for the extended Lagrangian
relaxation game $(G_L)$ in Section 2 of Zifan Wang, Georgios Pantazis, Sergio Grammatico, Michael M.
Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash Equilibrium Seeking with
Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with standard axioms:

1. **Pointwise and empirical envelope objectives**: `lagrangianInnerObj`, `lagrangianEnvelope`,
   and `lagrangianAgentCost` with its finite sample-average expansion `lagrangianAgentCost_eq_sum`.
2. **Measure-level penalized objectives and regular domains**: `penalizedTransportObj`,
   `penalizedWassersteinObj`, `transportRegularMeasures`, and `wassersteinRegularMeasures`, together
   with their `p = 1` equivalence lemmas (`penalizedWassersteinObj_one`,
   `wassersteinRegularMeasures_one`).

## Main declarations

- `Papers.arxiv_2511_14048.lagrangianInnerObj`, `Papers.arxiv_2511_14048.lagrangianEnvelope`,
  `Papers.arxiv_2511_14048.lagrangianAgentCost`,
  `Papers.arxiv_2511_14048.lagrangianAgentCost_eq_sum`.
- `Papers.arxiv_2511_14048.penalizedTransportObj`,
  `Papers.arxiv_2511_14048.penalizedWassersteinObj`,
  `Papers.arxiv_2511_14048.transportRegularMeasures`,
  `Papers.arxiv_2511_14048.wassersteinRegularMeasures`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:1_problem}`, lines
195–225):

- `\label{eq:obj0}` and `\label{eq:obj1}`: `lagrangianInnerObj`, `lagrangianEnvelope`,
  `lagrangianAgentCost`, `penalizedTransportObj`, `penalizedWassersteinObj`,
  `transportRegularMeasures`, `wassersteinRegularMeasures`.

## Formalization Notes

See `Papers.arxiv_2511_14048.LagrangianDuality` and
`Papers.arxiv_2511_14048.LagrangianCounterexample` (plus `README.md#formalization-notes`) for
the $p = 1$ vs. $p > 1$ reformulation discrepancy in Lemma 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_14048

/-! ### 1. Pointwise Inner Objective, Worst-Case Envelope, and Empirical Cost -/

/-- Pointwise inner penalized objective $h_i(x, \xi_i, \hat{\xi}_i) = f_i(x, \xi_i) -
\lambda_i c(\xi_i, \hat{\xi}_i)$ of agent `i`. -/
def lagrangianInnerObj {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (lam : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N n) (ξ ξHat : UncertaintyVec m) : ℝ :=
  f i x ξ - lam i * c ξ ξHat

/-- Definitional unfolding of `lagrangianInnerObj`. -/
theorem lagrangianInnerObj_def {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (lam : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N n) (ξ ξHat : UncertaintyVec m) :
    lagrangianInnerObj f c lam i x ξ ξHat = f i x ξ - lam i * c ξ ξHat := rfl

@[simp, grind =]
theorem lagrangianInnerObj_apply {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (lam : Fin N → ℝ) (i : Fin N)
    (x : JointDecision N n) (ξ ξHat : UncertaintyVec m) :
    lagrangianInnerObj f c lam i x ξ ξHat = f i x ξ - lam i * c ξ ξHat := rfl

/-- Worst-case per-sample envelope $\hat{H}_i(x, \hat{\xi}_i) = \sup_{\xi_i \in \Xi_i}
h_i(x, \xi_i, \hat{\xi}_i)$ over the support set `Ξ i`. -/
def lagrangianEnvelope {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (ξHat : UncertaintyVec m) : ℝ :=
  sSup ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ ξHat) '' Ξ i)

/-- Definitional unfolding of `lagrangianEnvelope`. -/
theorem lagrangianEnvelope_def {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (ξHat : UncertaintyVec m) :
    lagrangianEnvelope f c Ξ lam i x ξHat =
      sSup ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ ξHat) '' Ξ i) := rfl

@[simp, grind =]
theorem lagrangianEnvelope_apply {N n m : ℕ} (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (ξHat : UncertaintyVec m) :
    lagrangianEnvelope f c Ξ lam i x ξHat =
      sSup ((fun ξ ↦ lagrangianInnerObj f c lam i x ξ ξHat) '' Ξ i) := rfl

/-- Pointwise bound `lagrangianInnerObj f c lam i x ξ ξHat ≤ lagrangianEnvelope f c Ξ lam i x ξHat`
for `ξ ∈ Ξ i` when the inner objective image is bounded above. -/
theorem le_lagrangianEnvelope {N n m : ℕ} {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n} {ξ ξHat : UncertaintyVec m}
    (hξ : ξ ∈ Ξ i)
    (hbdd : BddAbove ((fun ζ ↦ lagrangianInnerObj f c lam i x ζ ξHat) '' Ξ i)) :
    lagrangianInnerObj f c lam i x ξ ξHat ≤ lagrangianEnvelope f c Ξ lam i x ξHat := by
  rw [lagrangianEnvelope_def]
  exact le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- When `ξStar ∈ Ξ i` maximizes `ξ ↦ lagrangianInnerObj f c lam i x ξ ξHat` on `Ξ i`, the
envelope `lagrangianEnvelope` evaluates to `lagrangianInnerObj` at `ξStar`. -/
theorem lagrangianEnvelope_eq_of_isMaxOn {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n} {ξStar ξHat : UncertaintyVec m}
    (hξStar : ξStar ∈ Ξ i)
    (hmax : IsMaxOn (fun ζ ↦ lagrangianInnerObj f c lam i x ζ ξHat) (Ξ i) ξStar) :
    lagrangianEnvelope f c Ξ lam i x ξHat = lagrangianInnerObj f c lam i x ξStar ξHat := by
  have hbdd : BddAbove ((fun ζ ↦ lagrangianInnerObj f c lam i x ζ ξHat) '' Ξ i) :=
    ⟨lagrangianInnerObj f c lam i x ξStar ξHat,
      fun _ ⟨ζ, hζ, hζr⟩ ↦ hζr ▸ isMaxOn_iff.mp hmax ζ hζ⟩
  refine le_antisymm ?_ (le_lagrangianEnvelope hξStar hbdd)
  rw [lagrangianEnvelope_def]
  exact csSup_le ⟨_, ⟨ξStar, hξStar, rfl⟩⟩ fun _ ⟨ζ, hζ, hζr⟩ ↦ hζr ▸ isMaxOn_iff.mp hmax ζ hζ

/-- Agent `i`'s empirical envelope cost $H_i(x) = \mathbb{E}_{\hat{\xi}_i \sim \hat{\mathbb{P}}_i}
[\hat{H}_i(x, \hat{\xi}_i)]$ in the Lagrangian relaxation game $(G_L)$. -/
def lagrangianAgentCost {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) : ℝ :=
  ∫ ξHat, lagrangianEnvelope f c Ξ lam i x ξHat ∂empiricalDist ξSample i

/-- Definitional unfolding of `lagrangianAgentCost`. -/
theorem lagrangianAgentCost_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) :
    lagrangianAgentCost f c Ξ ξSample lam i x =
      ∫ ξHat, lagrangianEnvelope f c Ξ lam i x ξHat ∂empiricalDist ξSample i := rfl

@[simp, grind =]
theorem lagrangianAgentCost_apply {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) :
    lagrangianAgentCost f c Ξ ξSample lam i x =
      ∫ ξHat, lagrangianEnvelope f c Ξ lam i x ξHat ∂empiricalDist ξSample i := rfl

/-- Finite sample-average expansion $H_i(x) = \frac{1}{K_i} \sum_{k=1}^{K_i}
\hat{H}_i(x, \xi_i^{(k)})$. -/
theorem lagrangianAgentCost_eq_sum {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) :
    lagrangianAgentCost f c Ξ ξSample lam i x =
      (K i : ℝ)⁻¹ * ∑ k : Fin (K i), lagrangianEnvelope f c Ξ lam i x (ξSample i k) := by
  rw [lagrangianAgentCost_def, integral_empiricalDist, smul_eq_mul]

/-! ### 2. Measure-Level Penalized Objectives and Regular Measure Sets -/

/-- Measure-level penalized optimal-transport objective $\mathbb{E}_{\xi \sim Q}[f_i(x, \xi)] -
\lambda_i W_c(\hat{\mathbb{P}}_{K_i}, Q)$ with reversed cost pairing `c ξ ξHat` matching
`lagrangianInnerObj`. -/
def penalizedTransportObj {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) : ℝ :=
  (∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat)
    (empiricalDist ξSample i) Q).toReal

/-- Definitional unfolding of `penalizedTransportObj`. -/
theorem penalizedTransportObj_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) :
    penalizedTransportObj f c ξSample lam i x Q =
      (∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat)
        (empiricalDist ξSample i) Q).toReal := rfl

@[simp, grind =]
theorem penalizedTransportObj_apply {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) :
    penalizedTransportObj f c ξSample lam i x Q =
      (∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat)
        (empiricalDist ξSample i) Q).toReal := rfl

/-- Under a symmetric cost `c`, `penalizedTransportObj` equals
`(∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy c (empiricalDist ξSample i) Q).toReal` and
`(∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy c Q (empiricalDist ξSample i)).toReal`. -/
theorem penalizedTransportObj_eq_of_symm {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} (hsymm : ∀ ξ ζ, c ξ ζ = c ζ ξ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) :
    penalizedTransportObj f c ξSample lam i x Q =
      (∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy c (empiricalDist ξSample i) Q).toReal ∧
    penalizedTransportObj f c ξSample lam i x Q =
      (∫ ξ, f i x ξ ∂Q) - lam i * (otDiscrepancy c Q (empiricalDist ξSample i)).toReal := by
  have hcost : (fun ξHat ξ ↦ c ξ ξHat) = c := by funext ξHat ξ; exact hsymm ξ ξHat
  refine ⟨by rw [penalizedTransportObj_def, hcost], ?_⟩
  rw [penalizedTransportObj_def, hcost, otDiscrepancy_comm hsymm]

/-- Measure-level $p$-Wasserstein penalized objective $\mathbb{E}_{\xi \sim Q}[f_i(x, \xi)] -
\lambda_i W_p(\hat{\mathbb{P}}_{K_i}, Q)$ as written in the Lagrangian game $(G_L)$. -/
def penalizedWassersteinObj {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) : ℝ :=
  (∫ ξ, f i x ξ ∂Q) - lam i * (wassersteinCostDist (fun ξHat ξ ↦ c ξ ξHat) p
    (empiricalDist ξSample i) Q).toReal

/-- Definitional unfolding of `penalizedWassersteinObj`. -/
theorem penalizedWassersteinObj_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) :
    penalizedWassersteinObj f c p ξSample lam i x Q =
      (∫ ξ, f i x ξ ∂Q) - lam i * (wassersteinCostDist (fun ξHat ξ ↦ c ξ ξHat) p
        (empiricalDist ξSample i) Q).toReal := rfl

@[simp, grind =]
theorem penalizedWassersteinObj_apply {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) :
    penalizedWassersteinObj f c p ξSample lam i x Q =
      (∫ ξ, f i x ξ ∂Q) - lam i * (wassersteinCostDist (fun ξHat ξ ↦ c ξ ξHat) p
        (empiricalDist ξSample i) Q).toReal := rfl

/-- At `p = 1`, `penalizedWassersteinObj` coincides identically with `penalizedTransportObj`. -/
@[grind =]
theorem penalizedWassersteinObj_one {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ)
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (lam : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (Q : Measure (UncertaintyVec m)) :
    penalizedWassersteinObj f c 1 ξSample lam i x Q =
      penalizedTransportObj f c ξSample lam i x Q := by
  rw [penalizedWassersteinObj_def, penalizedTransportObj_def, wassersteinCostDist_one]

/-- Domain of regular Borel probability measures `Q` supported on `Ξ i` for which `f i x` is
`Q`-integrable and the optimal-transport discrepancy from `empiricalDist ξSample i` is finite. -/
def transportRegularMeasures {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (i : Fin N) (x : JointDecision N n) : Set (Measure (UncertaintyVec m)) :=
  {Q | IsProbabilityMeasure Q ∧ Q (Ξ i)ᶜ = 0 ∧ Integrable (f i x) Q ∧
    otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q ≠ ⊤}

/-- Definitional unfolding of `transportRegularMeasures`. -/
theorem transportRegularMeasures_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) (x : JointDecision N n) :
    transportRegularMeasures f c Ξ ξSample i x =
      {Q | IsProbabilityMeasure Q ∧ Q (Ξ i)ᶜ = 0 ∧ Integrable (f i x) Q ∧
        otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_transportRegularMeasures_iff {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {i : Fin N} {x : JointDecision N n} {Q : Measure (UncertaintyVec m)} :
    Q ∈ transportRegularMeasures f c Ξ ξSample i x ↔
      IsProbabilityMeasure Q ∧ Q (Ξ i)ᶜ = 0 ∧ Integrable (f i x) Q ∧
        otDiscrepancy (fun ξHat ξ ↦ c ξ ξHat) (empiricalDist ξSample i) Q ≠ ⊤ := Iff.rfl

/-- Domain of regular Borel probability measures `Q` supported on `Ξ i` for which `f i x` is
`Q`-integrable and the $p$-Wasserstein cost distance from `empiricalDist ξSample i` is finite. -/
def wassersteinRegularMeasures {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (i : Fin N) (x : JointDecision N n) : Set (Measure (UncertaintyVec m)) :=
  {Q | IsProbabilityMeasure Q ∧ Q (Ξ i)ᶜ = 0 ∧ Integrable (f i x) Q ∧
    wassersteinCostDist (fun ξHat ξ ↦ c ξ ξHat) p (empiricalDist ξSample i) Q ≠ ⊤}

/-- Definitional unfolding of `wassersteinRegularMeasures`. -/
theorem wassersteinRegularMeasures_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (p : ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) (x : JointDecision N n) :
    wassersteinRegularMeasures f c p Ξ ξSample i x =
      {Q | IsProbabilityMeasure Q ∧ Q (Ξ i)ᶜ = 0 ∧ Integrable (f i x) Q ∧
        wassersteinCostDist (fun ξHat ξ ↦ c ξ ξHat) p (empiricalDist ξSample i) Q ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_wassersteinRegularMeasures_iff {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {c : UncertaintyVec m → UncertaintyVec m → ℝ} {p : ℝ} {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {i : Fin N} {x : JointDecision N n} {Q : Measure (UncertaintyVec m)} :
    Q ∈ wassersteinRegularMeasures f c p Ξ ξSample i x ↔
      IsProbabilityMeasure Q ∧ Q (Ξ i)ᶜ = 0 ∧ Integrable (f i x) Q ∧
        wassersteinCostDist (fun ξHat ξ ↦ c ξ ξHat) p (empiricalDist ξSample i) Q ≠ ⊤ := Iff.rfl

@[simp, grind =]
theorem wassersteinRegularMeasures_one {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (c : UncertaintyVec m → UncertaintyVec m → ℝ) (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) (x : JointDecision N n) :
    wassersteinRegularMeasures f c 1 Ξ ξSample i x =
      transportRegularMeasures f c Ξ ξSample i x := by
  ext Q
  simp only [mem_wassersteinRegularMeasures_iff, mem_transportRegularMeasures_iff,
    wassersteinCostDist_one]

end Papers.arxiv_2511_14048
