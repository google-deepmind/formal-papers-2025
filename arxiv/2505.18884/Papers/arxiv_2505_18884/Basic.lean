module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borna Khodabandeh, Amirabbas Afzali,
   Amirhossein Afsharrad, Seyed Shahabeddin Mousavi, Sanjay Lall, Sajjad Amini, Seyed-Mohsen
   Moosavi-Dezfooli, "LORE: Lagrangian-Optimized Robust Embeddings for Visual Encoders",
   arXiv:2505.18884 (v2), https://arxiv.org/abs/2505.18884v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions, Constant-Multiplier Relaxation, and KL Variant for LORE

This module formalizes the core definitions and structural properties for LORE
("Lagrangian-Optimized Robust Embeddings for Visual Encoders", `arXiv:2505.18884v2`):

1. **Perturbation sets, squared-$\ell_2$ geometry, and FARE/LORE losses**: the $\ell_\infty$
   perturbation ball `lInfBall`, scale-invariant squared-$\ell_2$ divergence `sqL2Dist` and
   margin `sqL2Margin`, pointwise and expected adversarial losses (`pointwiseAdvLoss`, `fareLoss`,
   `expectedAdvLoss`), and clean loss (`cleanLoss`).
2. **Fidelity-constrained optimization**: the fidelity class `fidelityClass` ($\mathcal{H}_\rho$),
   constrained primal value `primalOptVal`, unconstrained value `unconstrainedOptVal`, Lagrangian
   `lagrangian`, dual evaluation `dualEval`, and dual optimal value `dualOptVal`.
3. **Constant-$\lambda$ minimax relaxation**: exact equivalence between `⨅ φ ∈ H, ⨆ ω ≥ 0, L(φ, ω)`
   and the average-constrained problem over `avgFidelityClass`, plus weak minimax inequality
   `constDualOptVal_le_dualOptVal` and `constDualOptVal_le_avgPrimalOptVal`.
4. **Supervised KL-entropy variant**: `klEntropyMargin`, `klFidelityClass`,
   `supervisedKLLagrangian`, `supervisedKLFidelityClass`, `supervisedKLJointLagrangian`,
   `supervisedKLPrimalOptVal`, `supervisedKLDualEval`, `supervisedKLDualOptVal`, and weak duality
   `supervisedKLDualOptVal_le_primalOptVal` over discrete class probability mass functions `PMF C`.

## Main declarations

* `Papers.arxiv_2505_18884.lInfBall`, `Papers.arxiv_2505_18884.sqL2Dist`,
  `Papers.arxiv_2505_18884.sqL2Margin`, `Papers.arxiv_2505_18884.sqL2Dist_smul_le_iff`
* `Papers.arxiv_2505_18884.pointwiseAdvLoss`, `Papers.arxiv_2505_18884.fareLoss`,
  `Papers.arxiv_2505_18884.expectedAdvLoss`, `Papers.arxiv_2505_18884.cleanLoss`
* `Papers.arxiv_2505_18884.fidelityClass`, `Papers.arxiv_2505_18884.primalOptVal`,
  `Papers.arxiv_2505_18884.unconstrainedOptVal`, `Papers.arxiv_2505_18884.dualCone`,
  `Papers.arxiv_2505_18884.lagrangian`, `Papers.arxiv_2505_18884.dualEval`,
  `Papers.arxiv_2505_18884.dualOptVal`
* `Papers.arxiv_2505_18884.avgFidelityClass`, `Papers.arxiv_2505_18884.constLagrangian`,
  `Papers.arxiv_2505_18884.iSup_constLagrangian_eq_of_mem`,
  `Papers.arxiv_2505_18884.iSup_constLagrangian_eq_top_of_not_mem`,
  `Papers.arxiv_2505_18884.iInf_iSup_constLagrangian_eq_avgPrimal`
* `Papers.arxiv_2505_18884.klEntropyMargin`, `Papers.arxiv_2505_18884.klFidelityClass`,
  `Papers.arxiv_2505_18884.supervisedKLLagrangian`,
  `Papers.arxiv_2505_18884.supervisedKLFidelityClass`,
  `Papers.arxiv_2505_18884.supervisedKLJointLagrangian`,
  `Papers.arxiv_2505_18884.supervisedKLPrimalOptVal`,
  `Papers.arxiv_2505_18884.supervisedKLDualEval`,
  `Papers.arxiv_2505_18884.supervisedKLDualOptVal`,
  `Papers.arxiv_2505_18884.supervisedKLDualOptVal_le_primalOptVal`

## Source correspondence

* `sec/preliminary.tex:51`: `fareLoss`, `fareLoss_def`
* `sec/method.tex:142-155, 184-212`: `sqL2Dist`, `sqL2Margin`, `sqL2Dist_smul_le_iff`,
  `fidelityClass`, `primalOptVal`, `lagrangian`, `dualOptVal`
* `sec/experiment.tex:90-113`: `pointwiseAdvLoss`, `expectedAdvLoss`,
  `fidelityClass`, `fidelityClass_mono`, `primalOptVal_antitone`
* `sec/appendix.tex:353-391` (Appendix B, constant-$\lambda$ relaxation): `avgFidelityClass`,
  `constLagrangian`, `iSup_constLagrangian_eq_of_mem`, `iInf_iSup_constLagrangian_eq_avgPrimal`,
  `constDualOptVal_le_avgPrimalOptVal`, `avgPrimalOptVal_le_primalOptVal`
* `sec/appendix.tex:1280-1292` (Appendix J.7, KL-entropy variant): `klEntropyMargin`,
  `klFidelityClass`, `supervisedKLLagrangian`, `supervisedKLFidelityClass`,
  `supervisedKLJointLagrangian`, `supervisedKLPrimalOptVal`, `supervisedKLDualEval`,
  `supervisedKLDualOptVal`, `supervisedKLDualOptVal_le_primalOptVal`

## Formalization Notes

In `sec/appendix.tex:1280-1292` (Appendix J.7), the supervised KL-entropy objective integrates a
sample-label loss $L_{\mathrm{sup}}(x, y; \theta)$ over $(x, y) \sim \mathcal{D}$ with an
$x$-dependent KL constraint. `supervisedKLLagrangian` takes an already label-marginalized loss
`supLoss : (X → PMF C) → X → ℝ` over `Measure X`, while `supervisedKLJointLagrangian` retains the
explicit label `y : L` over a joint probability measure `μ : Measure (X × L)`. To avoid both
`ENNReal.ofReal` clamping at negative $\rho$ and `ENNReal.toReal ⊤ = 0` totalization when a
predictor in `H` has infinite KL divergence (`klDiv = ⊤`), `klFidelityClass` and
`supervisedKLFidelityClass` compare
`(klDiv ... : EReal) ≤ ((ρ * klEntropyMargin p₀ _ : ℝ) : EReal)`,
and the KL Lagrangians (`supervisedKLLagrangian`, `supervisedKLJointLagrangian`) and dual/primal
values (`supervisedKLPrimalOptVal`, `supervisedKLDualEval`, `supervisedKLDualOptVal`) are
formulated in `EReal` using the Lebesgue integral of the `ℝ≥0∞`-valued KL penalty.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_18884

/-! ### 1. Perturbation Balls and Scale-Invariant Squared-l2 Geometry -/
section PerturbationAndGeometry

/-- The closed $\ell_\infty$ perturbation ball of radius $\varepsilon$ in $\mathbb{R}^k$. -/
def lInfBall (k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {δ | ∀ i : Fin k, |δ i| ≤ ε}

/-- Definitional expansion of `lInfBall`. -/
lemma lInfBall_def (k : ℕ) (ε : ℝ) :
    lInfBall k ε = {δ : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |δ i| ≤ ε} := by rfl

/-- Membership characterization for `lInfBall`. -/
@[grind =] theorem mem_lInfBall_iff {k : ℕ} {ε : ℝ} {δ : EuclideanSpace ℝ (Fin k)} :
    δ ∈ lInfBall k ε ↔ ∀ i : Fin k, |δ i| ≤ ε := Iff.rfl

/-- Zero lies in `lInfBall k ε` whenever `0 ≤ ε`. -/
theorem zero_mem_lInfBall (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈ lInfBall k ε :=
  fun _ ↦ by simpa using hε

/-- `lInfBall k ε` is nonempty whenever `0 ≤ ε`. -/
theorem lInfBall_nonempty (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : (lInfBall k ε).Nonempty :=
  ⟨0, zero_mem_lInfBall k hε⟩

/-- Monotonicity of `lInfBall` in the radius $\varepsilon$. -/
theorem lInfBall_mono {k : ℕ} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) :
    lInfBall k ε₁ ⊆ lInfBall k ε₂ :=
  fun _ h i ↦ (h i).trans hle

/-- At radius `0`, `lInfBall k 0` reduces to `{0}`. -/
@[simp] theorem lInfBall_zero (k : ℕ) : lInfBall k 0 = ({0} : Set (EuclideanSpace ℝ (Fin k))) := by
  ext δ
  simp only [mem_lInfBall_iff, mem_singleton_iff, PiLp.ext_iff]
  exact forall_congr' fun i ↦ by
    rw [PiLp.zero_apply]; constructor <;> intro h <;> [exact abs_nonpos_iff.mp h; simp [h]]

/-- Every coordinate projection on `EuclideanSpace ℝ (Fin k)` is continuous, so `lInfBall k ε` is
closed and bounded, hence compact. -/
theorem isCompact_lInfBall (k : ℕ) (ε : ℝ) : IsCompact (lInfBall k ε) := by
  have hclosed : IsClosed (lInfBall k ε) := by
    rw [show lInfBall k ε = ⋂ i : Fin k, {δ : EuclideanSpace ℝ (Fin k) | |δ i| ≤ ε} by
      ext δ; simp [mem_lInfBall_iff]]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i))) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rcases lt_or_ge ε 0 with hneg | hnn
  · by_cases hk : k = 0
    · subst hk
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨0, fun δ _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Subsingleton.elim δ 0, norm_zero]⟩
    · have hem : lInfBall k ε = ∅ := by
        ext δ; simp only [mem_lInfBall_iff, mem_empty_iff_false, iff_false]
        intro h
        have h0 := (abs_nonneg (δ ⟨0, Nat.pos_of_ne_zero hk⟩)).trans
          (h ⟨0, Nat.pos_of_ne_zero hk⟩)
        linarith
      rw [hem]; exact Bornology.isBounded_empty
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨√(k : ℝ) * ε, fun δ hδ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin k, ‖δ i‖ ^ 2 ≤ (√(k : ℝ) * ε) ^ 2 := by
      calc ∑ i : Fin k, ‖δ i‖ ^ 2
          ≤ ∑ _i : Fin k, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (δ i), hδ i]) (hδ i)
        _ = (k : ℝ) * ε ^ 2 := by simp
        _ = (√(k : ℝ) * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hnn))

/-- Squared $\ell_2$ divergence $d(z_1, z_2) = \|z_1 - z_2\|^2$. -/
def sqL2Dist {Y : Type*} [NormedAddCommGroup Y] (z₁ z₂ : Y) : ℝ := ‖z₁ - z₂‖ ^ 2

/-- Definitional expansion of `sqL2Dist`. -/
lemma sqL2Dist_def {Y : Type*} [NormedAddCommGroup Y] (z₁ z₂ : Y) :
    sqL2Dist z₁ z₂ = ‖z₁ - z₂‖ ^ 2 := by rfl

/-- `sqL2Dist` is unconditionally nonnegative. -/
theorem sqL2Dist_nonneg {Y : Type*} [NormedAddCommGroup Y] (z₁ z₂ : Y) :
    0 ≤ sqL2Dist z₁ z₂ := sq_nonneg _

/-- `sqL2Dist z z` vanishes. -/
@[simp, grind =] theorem sqL2Dist_self {Y : Type*} [NormedAddCommGroup Y] (z : Y) :
    sqL2Dist z z = 0 := by simp [sqL2Dist_def]

/-- `sqL2Dist` is symmetric. -/
theorem sqL2Dist_comm {Y : Type*} [NormedAddCommGroup Y] (z₁ z₂ : Y) :
    sqL2Dist z₁ z₂ = sqL2Dist z₂ z₁ := by
  simp [sqL2Dist_def, norm_sub_rev]

/-- Sample-specific squared-$\ell_2$ margin $m(x) = \|\phi_0(x)\|^2$. -/
def sqL2Margin {X Y : Type*} [NormedAddCommGroup Y] (φ₀ : X → Y) (x : X) : ℝ := ‖φ₀ x‖ ^ 2

/-- Definitional expansion of `sqL2Margin`. -/
lemma sqL2Margin_def {X Y : Type*} [NormedAddCommGroup Y] (φ₀ : X → Y) (x : X) :
    sqL2Margin φ₀ x = ‖φ₀ x‖ ^ 2 := by rfl

/-- `sqL2Margin` is unconditionally nonnegative. -/
theorem sqL2Margin_nonneg {X Y : Type*} [NormedAddCommGroup Y] (φ₀ : X → Y) (x : X) :
    0 ≤ sqL2Margin φ₀ x := sq_nonneg _

/-- Scale-invariance of the squared-$\ell_2$ proximity constraint
$\|c u - c v\|^2 \le \rho \|c v\|^2 \iff \|u - v\|^2 \le \rho \|v\|^2$ for $c \ne 0$. -/
theorem sqL2Dist_smul_le_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : ℝ} (hc : c ≠ 0) (u v : Y) (ρ : ℝ) :
    sqL2Dist (c • u) (c • v) ≤ ρ * ‖c • v‖ ^ 2 ↔ sqL2Dist u v ≤ ρ * ‖v‖ ^ 2 := by
  rw [sqL2Dist_def, sqL2Dist_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    mul_pow]
  have hc2 : 0 < |c| ^ 2 := sq_pos_of_pos (abs_pos.mpr hc)
  calc |c| ^ 2 * ‖u - v‖ ^ 2 ≤ ρ * (|c| ^ 2 * ‖v‖ ^ 2)
      ↔ |c| ^ 2 * ‖u - v‖ ^ 2 ≤ |c| ^ 2 * (ρ * ‖v‖ ^ 2) := by ring_nf
    _ ↔ ‖u - v‖ ^ 2 ≤ ρ * ‖v‖ ^ 2 := mul_le_mul_iff_right₀ hc2

end PerturbationAndGeometry

/-! ### 2. Adversarial, FARE, and Clean Loss Functionals -/
section Losses

/-- Pointwise adversarial loss $\ell_{\mathrm{adv}}(\phi, x; \phi_0) =
\sup_{\delta \in \Delta} d(\phi(x + \delta), \phi_0(x))$. -/
def pointwiseAdvLoss {X Y : Type*} [Add X] (d : Y → Y → ℝ) (Δ : Set X) (φ φ₀ : X → Y)
    (x : X) : ℝ :=
  sSup ((fun δ ↦ d (φ (x + δ)) (φ₀ x)) '' Δ)

/-- Definitional expansion of `pointwiseAdvLoss`. -/
lemma pointwiseAdvLoss_def {X Y : Type*} [Add X] (d : Y → Y → ℝ) (Δ : Set X) (φ φ₀ : X → Y)
    (x : X) :
    pointwiseAdvLoss d Δ φ φ₀ x = sSup ((fun δ ↦ d (φ (x + δ)) (φ₀ x)) '' Δ) := by rfl

/-- When $d \ge 0$, `pointwiseAdvLoss` is nonnegative. -/
theorem pointwiseAdvLoss_nonneg {X Y : Type*} [Add X] {d : Y → Y → ℝ}
    (hd : ∀ u v, 0 ≤ d u v) (Δ : Set X) (φ φ₀ : X → Y) (x : X) :
    0 ≤ pointwiseAdvLoss d Δ φ φ₀ x :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ hd _ _

/-- Any admissible perturbation $\delta \in \Delta$ gives a lower bound on `pointwiseAdvLoss`
under `BddAbove`. -/
theorem le_pointwiseAdvLoss {X Y : Type*} [Add X] {d : Y → Y → ℝ} {Δ : Set X}
    {φ φ₀ : X → Y} {x : X}
    (hbdd : BddAbove ((fun δ ↦ d (φ (x + δ)) (φ₀ x)) '' Δ)) {δ : X} (hδ : δ ∈ Δ) :
    d (φ (x + δ)) (φ₀ x) ≤ pointwiseAdvLoss d Δ φ φ₀ x :=
  le_csSup hbdd ⟨δ, hδ, rfl⟩

/-- Upper bound criterion for `pointwiseAdvLoss` on nonempty $\Delta$. -/
theorem pointwiseAdvLoss_le {X Y : Type*} [Add X] {d : Y → Y → ℝ} {Δ : Set X}
    (hΔ : Δ.Nonempty) (φ φ₀ : X → Y) (x : X) {b : ℝ}
    (hb : ∀ δ ∈ Δ, d (φ (x + δ)) (φ₀ x) ≤ b) :
    pointwiseAdvLoss d Δ φ φ₀ x ≤ b :=
  csSup_le (hΔ.image _) fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hb δ hδ

/-- When $\Delta = \{0\}$, `pointwiseAdvLoss` reduces to the clean divergence at $x$. -/
@[simp] theorem pointwiseAdvLoss_singleton_zero {X Y : Type*} [AddMonoid X] (d : Y → Y → ℝ)
    (φ φ₀ : X → Y) (x : X) :
    pointwiseAdvLoss d ({0} : Set X) φ φ₀ x = d (φ x) (φ₀ x) := by
  simp [pointwiseAdvLoss_def]

/-- FARE pointwise adversarial loss
$\mathcal{L}_{\mathrm{FARE}}(\phi, x) = \sup_{\|\delta\|_\infty \le \varepsilon}
\|\phi(x + \delta) - \phi_0(x)\|_2^2$. -/
def fareLoss {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  pointwiseAdvLoss sqL2Dist (lInfBall k ε) φ φ₀ x

/-- Definitional expansion of `fareLoss`. -/
lemma fareLoss_def {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    fareLoss φ φ₀ ε x = pointwiseAdvLoss sqL2Dist (lInfBall k ε) φ φ₀ x := by rfl

/-- `fareLoss` is unconditionally nonnegative. -/
theorem fareLoss_nonneg {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (ε : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ fareLoss φ φ₀ ε x :=
  pointwiseAdvLoss_nonneg sqL2Dist_nonneg _ φ φ₀ x

/-- At $\varepsilon = 0$, `fareLoss` equals $\|\phi(x) - \phi_0(x)\|^2$. -/
@[simp] theorem fareLoss_zero {k : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (φ φ₀ : EuclideanSpace ℝ (Fin k) → Y) (x : EuclideanSpace ℝ (Fin k)) :
    fareLoss φ φ₀ 0 x = ‖φ x - φ₀ x‖ ^ 2 := by
  simp [fareLoss_def, lInfBall_zero, sqL2Dist_def]

/-- Expected adversarial loss $\ell_{\mathrm{adv}}(\phi; \phi_0) =
\mathbb{E}_{x \sim \mu}[\ell_{\mathrm{adv}}(\phi, x; \phi_0)]$. -/
def expectedAdvLoss {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ φ₀ : X → Y) : ℝ :=
  ∫ x, pointwiseAdvLoss d Δ φ φ₀ x ∂μ

/-- Definitional expansion of `expectedAdvLoss`. -/
lemma expectedAdvLoss_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ φ₀ : X → Y) :
    expectedAdvLoss μ d Δ φ φ₀ = ∫ x, pointwiseAdvLoss d Δ φ φ₀ x ∂μ := by rfl

/-- When $d \ge 0$, `expectedAdvLoss` is nonnegative. -/
theorem expectedAdvLoss_nonneg {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) (Δ : Set X) (φ φ₀ : X → Y) :
    0 ≤ expectedAdvLoss μ d Δ φ φ₀ :=
  integral_nonneg fun x ↦ pointwiseAdvLoss_nonneg hd Δ φ φ₀ x

/-- Expected clean loss $\ell_{\mathrm{clean}}(\phi; \phi_0) =
\mathbb{E}_{x \sim \mu}[d(\phi(x), \phi_0(x))]$. -/
def cleanLoss {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (d : Y → Y → ℝ) (φ φ₀ : X → Y) : ℝ :=
  ∫ x, d (φ x) (φ₀ x) ∂μ

/-- Definitional expansion of `cleanLoss`. -/
lemma cleanLoss_def {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (d : Y → Y → ℝ) (φ φ₀ : X → Y) :
    cleanLoss μ d φ φ₀ = ∫ x, d (φ x) (φ₀ x) ∂μ := by rfl

/-- When $d \ge 0$, `cleanLoss` is nonnegative. -/
theorem cleanLoss_nonneg {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) (φ φ₀ : X → Y) :
    0 ≤ cleanLoss μ d φ φ₀ :=
  integral_nonneg fun _ ↦ hd _ _

/-- When $0 \in \Delta$, clean loss never exceeds expected adversarial loss under integrability
and pointwise boundedness. -/
theorem cleanLoss_le_expectedAdvLoss {X Y : Type*} [MeasurableSpace X] [AddMonoid X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} (h0 : (0 : X) ∈ Δ) {φ φ₀ : X → Y}
    (hc : Integrable (fun x ↦ d (φ x) (φ₀ x)) μ)
    (ha : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x) μ)
    (hbdd : ∀ᵐ x ∂μ, BddAbove ((fun δ ↦ d (φ (x + δ)) (φ₀ x)) '' Δ)) :
    cleanLoss μ d φ φ₀ ≤ expectedAdvLoss μ d Δ φ φ₀ :=
  integral_mono_ae hc ha (hbdd.mono fun x hx ↦ by
    simpa only [add_zero] using le_pointwiseAdvLoss hx h0)

end Losses

/-! ### 3. Fidelity-Constrained Class, Primal Program, and Lagrangian Dual -/
section ConstrainedAndDual

/-- The fidelity-constrained hypothesis class
$\mathcal{H}_\rho = \{\phi \in \mathcal{H} \mid
d(\phi(x), \phi_0(x)) \le \rho m(x)\text{ a.e.}\}$. -/
def fidelityClass {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (d : Y → Y → ℝ)
    (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ) (H : Set (X → Y)) : Set (X → Y) :=
  {φ ∈ H | ∀ᵐ x ∂μ, d (φ x) (φ₀ x) ≤ ρ * m x}

/-- Definitional expansion of `fidelityClass`. -/
lemma fidelityClass_def {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (d : Y → Y → ℝ)
    (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ) (H : Set (X → Y)) :
    fidelityClass μ d φ₀ m ρ H = {φ ∈ H | ∀ᵐ x ∂μ, d (φ x) (φ₀ x) ≤ ρ * m x} := by rfl

/-- Membership characterization for `fidelityClass`. -/
@[grind =] theorem mem_fidelityClass_iff {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : Y → Y → ℝ} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ} {H : Set (X → Y)} {φ : X → Y} :
    φ ∈ fidelityClass μ d φ₀ m ρ H ↔ φ ∈ H ∧ ∀ᵐ x ∂μ, d (φ x) (φ₀ x) ≤ ρ * m x := Iff.rfl

/-- `fidelityClass` is a subset of `H`. -/
theorem fidelityClass_subset {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (d : Y → Y → ℝ)
    (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ) (H : Set (X → Y)) :
    fidelityClass μ d φ₀ m ρ H ⊆ H :=
  fun _ h ↦ h.1

/-- Whenever $\phi_0 \in \mathcal{H}$, $d(\phi_0(x), \phi_0(x)) = 0$, $\rho \ge 0$, and $m \ge 0$
a.e., the reference encoder $\phi_0$ belongs to $\mathcal{H}_\rho$. -/
theorem ref_mem_fidelityClass {X Y : Type*} [MeasurableSpace X] {μ : Measure X} {d : Y → Y → ℝ}
    {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ} {H : Set (X → Y)} (hφ₀ : φ₀ ∈ H)
    (hdiag : ∀ x, d (φ₀ x) (φ₀ x) = 0) (hρ : 0 ≤ ρ) (hm : ∀ᵐ x ∂μ, 0 ≤ m x) :
    φ₀ ∈ fidelityClass μ d φ₀ m ρ H :=
  ⟨hφ₀, hm.mono fun x hx ↦ by rw [hdiag x]; exact mul_nonneg hρ hx⟩

/-- Monotonicity of $\mathcal{H}_\rho$ in the tolerance $\rho$ when $m \ge 0$ a.e. -/
theorem fidelityClass_mono {X Y : Type*} [MeasurableSpace X] {μ : Measure X} {d : Y → Y → ℝ}
    {φ₀ : X → Y} {m : X → ℝ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hm : ∀ᵐ x ∂μ, 0 ≤ m x)
    (H : Set (X → Y)) :
    fidelityClass μ d φ₀ m ρ₁ H ⊆ fidelityClass μ d φ₀ m ρ₂ H :=
  fun _ ⟨hφ, hle⟩ ↦ ⟨hφ, hle.mp (hm.mono fun _ hmx hx ↦
    hx.trans (mul_le_mul_of_nonneg_right hρ hmx))⟩

/-- Real-valued primal optimal value
$R_\rho = p^* = \inf_{\phi \in \mathcal{H}_\rho} \ell_{\mathrm{adv}}(\phi; \phi_0)$. -/
def primalOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) : ℝ :=
  sInf ((fun φ ↦ expectedAdvLoss μ d Δ φ φ₀) '' fidelityClass μ d φ₀ m ρ H)

/-- Definitional expansion of `primalOptVal`. -/
lemma primalOptVal_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) :
    primalOptVal μ d Δ φ₀ m ρ H =
      sInf ((fun φ ↦ expectedAdvLoss μ d Δ φ φ₀) '' fidelityClass μ d φ₀ m ρ H) := by rfl

/-- Real-valued unconstrained optimal value
$R = \inf_{\phi \in \mathcal{H}} \ell_{\mathrm{adv}}(\phi; \phi_0)$. -/
def unconstrainedOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (H : Set (X → Y)) : ℝ :=
  sInf ((fun φ ↦ expectedAdvLoss μ d Δ φ φ₀) '' H)

/-- Definitional expansion of `unconstrainedOptVal`. -/
lemma unconstrainedOptVal_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (H : Set (X → Y)) :
    unconstrainedOptVal μ d Δ φ₀ H =
      sInf ((fun φ ↦ expectedAdvLoss μ d Δ φ φ₀) '' H) := by rfl

/-- Any feasible $\phi \in \mathcal{H}_\rho$ bounds `primalOptVal` from above when $d \ge 0$. -/
theorem primalOptVal_le_of_mem {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) {Δ : Set X} {φ₀ : X → Y}
    {m : X → ℝ} {ρ : ℝ} {H : Set (X → Y)} {φ : X → Y} (hφ : φ ∈ fidelityClass μ d φ₀ m ρ H) :
    primalOptVal μ d Δ φ₀ m ρ H ≤ expectedAdvLoss μ d Δ φ φ₀ :=
  csInf_le ⟨0, fun _ ⟨ψ, _, h⟩ ↦ h ▸ expectedAdvLoss_nonneg μ hd Δ ψ φ₀⟩ ⟨φ, hφ, rfl⟩

/-- Antitonicity of `primalOptVal` in $\rho$ when $m \ge 0$ a.e., $d \ge 0$, and the tighter
feasible class is nonempty. -/
theorem primalOptVal_antitone {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) (Δ : Set X) (φ₀ : X → Y)
    {m : X → ℝ} (hm : ∀ᵐ x ∂μ, 0 ≤ m x) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (H : Set (X → Y))
    (hne : (fidelityClass μ d φ₀ m ρ₁ H).Nonempty) :
    primalOptVal μ d Δ φ₀ m ρ₂ H ≤ primalOptVal μ d Δ φ₀ m ρ₁ H :=
  csInf_le_csInf ⟨0, fun _ ⟨ψ, _, h⟩ ↦ h ▸ expectedAdvLoss_nonneg μ hd Δ ψ φ₀⟩ (hne.image _)
    (image_mono (fidelityClass_mono hρ hm H))

/-- Unconstrained optimal value is at most constrained optimal value when $\mathcal{H}_\rho$ is
nonempty and $d \ge 0$. -/
theorem unconstrainedOptVal_le_primalOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} (hd : ∀ u v, 0 ≤ d u v) (Δ : Set X) (φ₀ : X → Y)
    (m : X → ℝ) (ρ : ℝ) (H : Set (X → Y)) (hne : (fidelityClass μ d φ₀ m ρ H).Nonempty) :
    unconstrainedOptVal μ d Δ φ₀ H ≤ primalOptVal μ d Δ φ₀ m ρ H :=
  csInf_le_csInf ⟨0, fun _ ⟨ψ, _, h⟩ ↦ h ▸ expectedAdvLoss_nonneg μ hd Δ ψ φ₀⟩ (hne.image _)
    (image_mono (fidelityClass_subset μ d φ₀ m ρ H))

/-- The nonnegative dual multiplier cone $\Lambda = \{\lambda : \mathcal{X} \to [0, \infty)\}$. -/
def dualCone (X : Type*) : Set (X → ℝ) := {lam | ∀ x, 0 ≤ lam x}

/-- Definitional expansion of `dualCone`. -/
lemma dualCone_def (X : Type*) : dualCone X = {lam : X → ℝ | ∀ x, 0 ≤ lam x} := by rfl

/-- Membership characterization for `dualCone`. -/
@[grind =] theorem mem_dualCone_iff {X : Type*} {lam : X → ℝ} :
    lam ∈ dualCone X ↔ ∀ x, 0 ≤ lam x := Iff.rfl

/-- LORE Lagrangian functional
$L(\phi, \lambda) = \mathbb{E}_x[\ell_{\mathrm{adv}}(\phi, x; \phi_0) +
\lambda(x)(d(\phi(x), \phi_0(x)) - \rho m(x))]$. -/
def lagrangian {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (φ : X → Y) (lam : X → ℝ) : ℝ :=
  ∫ x, (pointwiseAdvLoss d Δ φ φ₀ x + lam x * (d (φ x) (φ₀ x) - ρ * m x)) ∂μ

/-- Definitional expansion of `lagrangian`. -/
lemma lagrangian_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (φ : X → Y) (lam : X → ℝ) :
    lagrangian μ d Δ φ₀ m ρ φ lam =
      ∫ x, (pointwiseAdvLoss d Δ φ φ₀ x + lam x * (d (φ x) (φ₀ x) - ρ * m x)) ∂μ := by rfl

/-- On any primal feasible $\phi \in \mathcal{H}_\rho$ and nonnegative $\lambda$, the Lagrangian
is at most the expected adversarial loss under integrability. -/
theorem lagrangian_le_expectedAdvLoss_of_mem {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ}
    {H : Set (X → Y)} {φ : X → Y} (hφ : φ ∈ fidelityClass μ d φ₀ m ρ H)
    {lam : X → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (hintL : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x +
      lam x * (d (φ x) (φ₀ x) - ρ * m x)) μ)
    (hintAdv : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x) μ) :
    lagrangian μ d Δ φ₀ m ρ φ lam ≤ expectedAdvLoss μ d Δ φ φ₀ :=
  integral_mono_ae hintL hintAdv (hφ.2.mono fun x hx ↦ by
    have hnonpos : lam x * (d (φ x) (φ₀ x) - ρ * m x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hlam x) (sub_nonpos.mpr hx)
    linarith)

/-- Dual evaluation $\inf_{\phi \in \mathcal{H}} L(\phi, \lambda)$ for fixed $\lambda$. -/
def dualEval {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) (lam : X → ℝ) : ℝ :=
  sInf ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam) '' H)

/-- Definitional expansion of `dualEval`. -/
lemma dualEval_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) (lam : X → ℝ) :
    dualEval μ d Δ φ₀ m ρ H lam = sInf ((fun φ ↦ lagrangian μ d Δ φ₀ m ρ φ lam) '' H) := by rfl

/-- Real-valued dual optimal value
$d^* = \sup_{\lambda \in \Lambda} \inf_{\phi \in \mathcal{H}} L(\phi, \lambda)$. -/
def dualOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) (Lambda : Set (X → ℝ)) : ℝ :=
  sSup ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda)

/-- Definitional expansion of `dualOptVal`. -/
lemma dualOptVal_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) (Lambda : Set (X → ℝ)) :
    dualOptVal μ d Δ φ₀ m ρ H Lambda =
      sSup ((fun lam ↦ dualEval μ d Δ φ₀ m ρ H lam) '' Lambda) := by rfl

end ConstrainedAndDual

/-! ### 4. Constant-Multiplier Relaxation and Minimax Characterization -/
section ConstantLambda

/-- The average-constrained hypothesis class
$\mathcal{H}_{\mathrm{avg},\rho} = \{\phi \in \mathcal{H} \mid
\mathbb{E}[d(\phi(x), \phi_0(x))] \le \rho\,\mathbb{E}[m(x)]\}$. -/
def avgFidelityClass {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (d : Y → Y → ℝ)
    (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ) (H : Set (X → Y)) : Set (X → Y) :=
  {φ ∈ H | ∫ x, d (φ x) (φ₀ x) ∂μ ≤ ρ * ∫ x, m x ∂μ}

/-- Definitional expansion of `avgFidelityClass`. -/
lemma avgFidelityClass_def {X Y : Type*} [MeasurableSpace X] (μ : Measure X) (d : Y → Y → ℝ)
    (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ) (H : Set (X → Y)) :
    avgFidelityClass μ d φ₀ m ρ H =
      {φ ∈ H | ∫ x, d (φ x) (φ₀ x) ∂μ ≤ ρ * ∫ x, m x ∂μ} := by rfl

/-- Membership characterization for `avgFidelityClass`. -/
@[grind =] theorem mem_avgFidelityClass_iff {X Y : Type*} [MeasurableSpace X]
    {μ : Measure X} {d : Y → Y → ℝ} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ} {H : Set (X → Y)}
    {φ : X → Y} :
    φ ∈ avgFidelityClass μ d φ₀ m ρ H ↔
      φ ∈ H ∧ ∫ x, d (φ x) (φ₀ x) ∂μ ≤ ρ * ∫ x, m x ∂μ := Iff.rfl

/-- Every per-sample feasible encoder satisfies the average constraint under integrability. -/
theorem fidelityClass_subset_avgFidelityClass {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : Y → Y → ℝ} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ} {H : Set (X → Y)}
    (hm : Integrable m μ)
    (hd : ∀ φ ∈ H, Integrable (fun x ↦ d (φ x) (φ₀ x)) μ) :
    fidelityClass μ d φ₀ m ρ H ⊆ avgFidelityClass μ d φ₀ m ρ H := by
  intro φ ⟨hφH, hφae⟩
  refine ⟨hφH, ?_⟩
  calc ∫ x, d (φ x) (φ₀ x) ∂μ
      ≤ ∫ x, ρ * m x ∂μ := integral_mono_ae (hd φ hφH) (hm.const_mul ρ) hφae
    _ = ρ * ∫ x, m x ∂μ := integral_const_mul ρ m

/-- Constant-$\lambda$ relaxed Lagrangian
$L(\phi, \omega) = \ell_{\mathrm{adv}}(\phi; \phi_0) +
\omega\,(\mathbb{E}[d(\phi(x), \phi_0(x))] - \rho\,\mathbb{E}[m(x)])$. -/
def constLagrangian {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (φ : X → Y) (ω : ℝ) : ℝ :=
  expectedAdvLoss μ d Δ φ φ₀ + ω * (∫ x, d (φ x) (φ₀ x) ∂μ - ρ * ∫ x, m x ∂μ)

/-- Definitional expansion of `constLagrangian`. -/
lemma constLagrangian_def {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (φ : X → Y) (ω : ℝ) :
    constLagrangian μ d Δ φ₀ m ρ φ ω =
      expectedAdvLoss μ d Δ φ φ₀ + ω * (∫ x, d (φ x) (φ₀ x) ∂μ - ρ * ∫ x, m x ∂μ) := by rfl

/-- `constLagrangian` coincides with `lagrangian` evaluated at the constant function
`fun _ ↦ ω` under integrability. -/
theorem constLagrangian_eq_lagrangian {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ}
    {φ : X → Y} (ω : ℝ)
    (hadv : Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x) μ)
    (hd : Integrable (fun x ↦ d (φ x) (φ₀ x)) μ)
    (hm : Integrable m μ) :
    constLagrangian μ d Δ φ₀ m ρ φ ω = lagrangian μ d Δ φ₀ m ρ φ (fun _ ↦ ω) := by
  have hsub : Integrable (fun x ↦ d (φ x) (φ₀ x) - ρ * m x) μ := hd.sub (hm.const_mul ρ)
  rw [lagrangian_def, integral_add hadv (hsub.const_mul ω), integral_const_mul,
    integral_sub hd (hm.const_mul ρ), integral_const_mul, constLagrangian_def, expectedAdvLoss_def]

/-- For fixed $\phi \in \mathcal{H}_{\mathrm{avg},\rho}$, the supremum over $\omega \ge 0$ of
`constLagrangian` equals `expectedAdvLoss`. -/
theorem iSup_constLagrangian_eq_of_mem {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) {φ : X → Y} (hφ : φ ∈ avgFidelityClass μ d φ₀ m ρ H) :
    (⨆ ω ∈ Set.Ici (0 : ℝ), (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)) =
      (expectedAdvLoss μ d Δ φ φ₀ : EReal) := by
  have hg : ∫ x, d (φ x) (φ₀ x) ∂μ - ρ * ∫ x, m x ∂μ ≤ 0 := sub_nonpos.mpr hφ.2
  refine le_antisymm (iSup₂_le fun ω hω ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · rw [constLagrangian_def]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hω hg)
  · refine le_iSup₂_of_le 0 (le_refl 0) ?_
    simp [constLagrangian_def]

/-- For fixed $\phi \notin \mathcal{H}_{\mathrm{avg},\rho}$, the supremum over $\omega \ge 0$ of
`constLagrangian` diverges to `⊤`. -/
theorem iSup_constLagrangian_eq_top_of_not_mem {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) {φ : X → Y} (hφH : φ ∈ H)
    (hnmem : φ ∉ avgFidelityClass μ d φ₀ m ρ H) :
    (⨆ ω ∈ Set.Ici (0 : ℝ), (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)) = ⊤ := by
  set c : ℝ := expectedAdvLoss μ d Δ φ φ₀
  set g : ℝ := ∫ x, d (φ x) (φ₀ x) ∂μ - ρ * ∫ x, m x ∂μ
  have hg : 0 < g := by
    by_contra hle; push Not at hle
    exact hnmem ⟨hφH, sub_nonpos.mp hle⟩
  set s : EReal := ⨆ ω ∈ Set.Ici (0 : ℝ), (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)
  have hbot : s ≠ ⊥ := by
    have h0 : (constLagrangian μ d Δ φ₀ m ρ φ 0 : EReal) ≤ s :=
      le_iSup₂_of_le 0 (le_refl 0) le_rfl
    intro hs; rw [hs] at h0; exact EReal.bot_lt_coe _ |>.not_ge h0
  by_contra htop
  have hlt : (s.toReal : EReal) < s := by
    let ω : ℝ := max 0 ((s.toReal + 1 - c) / g)
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
      (le_iSup₂_of_le ω (le_max_left _ _) le_rfl)
    rw [constLagrangian_def]
    have hmul : g * ω ≥ s.toReal + 1 - c := by
      calc s.toReal + 1 - c = g * ((s.toReal + 1 - c) / g) := (mul_div_cancel₀ _ hg.ne').symm
        _ ≤ g * ω := mul_le_mul_of_nonneg_left (le_max_right _ _) hg.le
    linarith [mul_comm ω g]
  rw [← EReal.coe_toReal htop hbot] at hlt
  exact lt_irrefl _ hlt

/-- The primal minimax value of the constant-$\lambda$ Lagrangian equals the average-constrained
primal value in `EReal`. -/
theorem iInf_iSup_constLagrangian_eq_avgPrimal {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) :
    (⨅ φ ∈ H, ⨆ ω ∈ Set.Ici (0 : ℝ), (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)) =
      ⨅ φ ∈ avgFidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal) := by
  refine le_antisymm (le_iInf₂ fun φ hφ ↦ ?_) (le_iInf₂ fun φ hφ ↦ ?_)
  · refine iInf₂_le_of_le φ hφ.1 ?_
    rw [iSup_constLagrangian_eq_of_mem μ d Δ φ₀ m ρ H hφ]
  · by_cases hmem : φ ∈ avgFidelityClass μ d φ₀ m ρ H
    · rw [iSup_constLagrangian_eq_of_mem μ d Δ φ₀ m ρ H hmem]
      exact iInf₂_le φ hmem
    · rw [iSup_constLagrangian_eq_top_of_not_mem μ d Δ φ₀ m ρ H hφ hmem]
      exact le_top

/-- Weak minimax inequality for the constant-$\lambda$ relaxation in `EReal`:
`⨆ ω ≥ 0, ⨅ φ ∈ H, L(φ, ω) ≤ ⨅ φ ∈ H_avg, expectedAdvLoss(φ)`. -/
theorem constDualOptVal_le_avgPrimalOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    (μ : Measure X) (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) (m : X → ℝ) (ρ : ℝ)
    (H : Set (X → Y)) :
    (⨆ ω ∈ Set.Ici (0 : ℝ), ⨅ φ ∈ H, (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)) ≤
      ⨅ φ ∈ avgFidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal) := by
  calc (⨆ ω ∈ Set.Ici (0 : ℝ), ⨅ φ ∈ H, (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal))
      ≤ ⨅ φ ∈ H, ⨆ ω ∈ Set.Ici (0 : ℝ), (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal) :=
        Optimization.iSup_iInf_le_iInf_iSup H (Set.Ici 0)
          (fun φ ω ↦ (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal))
    _ = ⨅ φ ∈ avgFidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal) :=
        iInf_iSup_constLagrangian_eq_avgPrimal μ d Δ φ₀ m ρ H

/-- Under integrability, the average-constrained primal optimal value is at most the per-sample
constrained primal optimal value in `EReal`. -/
theorem avgPrimalOptVal_le_primalOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} (d : Y → Y → ℝ) (Δ : Set X) (φ₀ : X → Y) {m : X → ℝ} (ρ : ℝ)
    {H : Set (X → Y)} (hm : Integrable m μ)
    (hd : ∀ φ ∈ H, Integrable (fun x ↦ d (φ x) (φ₀ x)) μ) :
    (⨅ φ ∈ avgFidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal)) ≤
      ⨅ φ ∈ fidelityClass μ d φ₀ m ρ H, (expectedAdvLoss μ d Δ φ φ₀ : EReal) :=
  le_iInf₂ fun φ hφ ↦ iInf₂_le φ (fidelityClass_subset_avgFidelityClass hm hd hφ)

/-- Constant-$\lambda$ dual value never exceeds full dual value whenever every constant
nonnegative function belongs to `Lambda`. -/
theorem constDualOptVal_le_dualOptVal {X Y : Type*} [MeasurableSpace X] [Add X]
    {μ : Measure X} {d : Y → Y → ℝ} {Δ : Set X} {φ₀ : X → Y} {m : X → ℝ} {ρ : ℝ}
    {H : Set (X → Y)} {Lambda : Set (X → ℝ)} (hconst : ∀ ω : ℝ, 0 ≤ ω → (fun _ : X ↦ ω) ∈ Lambda)
    (hm : Integrable m μ) (hd : ∀ φ ∈ H, Integrable (fun x ↦ d (φ x) (φ₀ x)) μ)
    (hadv : ∀ φ ∈ H, Integrable (fun x ↦ pointwiseAdvLoss d Δ φ φ₀ x) μ) :
    (⨆ ω ∈ Set.Ici (0 : ℝ), ⨅ φ ∈ H, (constLagrangian μ d Δ φ₀ m ρ φ ω : EReal)) ≤
      ⨆ lam ∈ Lambda, ⨅ φ ∈ H, (lagrangian μ d Δ φ₀ m ρ φ lam : EReal) := by
  refine iSup₂_le fun ω hω ↦ le_iSup₂_of_le (fun _ ↦ ω) (hconst ω hω) ?_
  refine le_iInf₂ fun φ hφ ↦ iInf₂_le_of_le φ hφ ?_
  rw [constLagrangian_eq_lagrangian ω (hadv φ hφ) (hd φ hφ) hm]

end ConstantLambda

/-! ### 5. Supervised KL-Entropy LORE Variant -/
section SupervisedKL

/-- Entropy-modulated margin $m(x) = H(p_0(\cdot \mid x))$ using discrete Shannon entropy on a
finite class label space `C`. -/
def klEntropyMargin {X C : Type*} [Fintype C] (p₀ : X → PMF C) (x : X) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (p₀ x)

/-- Definitional expansion of `klEntropyMargin`. -/
lemma klEntropyMargin_def {X C : Type*} [Fintype C] (p₀ : X → PMF C) (x : X) :
    klEntropyMargin p₀ x = InformationTheory.pmfShannonEntropyReal (p₀ x) := by rfl

/-- The entropy-modulated margin is unconditionally nonnegative. -/
theorem klEntropyMargin_nonneg {X C : Type*} [Fintype C] (p₀ : X → PMF C) (x : X) :
    0 ≤ klEntropyMargin p₀ x :=
  InformationTheory.pmfShannonEntropyReal_nonneg (p₀ x)

/-- KL-constrained fidelity class
$\{p \in \mathcal{H} \mid D_{\mathrm{KL}}(p_0(\cdot \mid x) \,\Vert\, p(\cdot \mid x))
\le \rho\, H(p_0(\cdot \mid x))\text{ a.e.}\}$, using an `EReal` comparison so negative $\rho$
is not clamped to $0$. -/
def klFidelityClass {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    (μ : Measure X) (p₀ : X → PMF C) (ρ : ℝ)
    (H : Set (X → PMF C)) : Set (X → PMF C) :=
  {p ∈ H | ∀ᵐ x ∂μ,
    (InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure : EReal) ≤
      ((ρ * klEntropyMargin p₀ x : ℝ) : EReal)}

/-- Definitional expansion of `klFidelityClass`. -/
lemma klFidelityClass_def {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    (μ : Measure X) (p₀ : X → PMF C) (ρ : ℝ)
    (H : Set (X → PMF C)) :
    klFidelityClass μ p₀ ρ H = {p ∈ H | ∀ᵐ x ∂μ,
      (InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure : EReal) ≤
        ((ρ * klEntropyMargin p₀ x : ℝ) : EReal)} := by rfl

/-- Membership characterization for `klFidelityClass`. -/
@[grind =] theorem mem_klFidelityClass_iff {X C : Type*} [MeasurableSpace X] [Fintype C]
    [MeasurableSpace C] {μ : Measure X} {p₀ : X → PMF C} {ρ : ℝ}
    {H : Set (X → PMF C)} {p : X → PMF C} :
    p ∈ klFidelityClass μ p₀ ρ H ↔ p ∈ H ∧ ∀ᵐ x ∂μ,
      (InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure : EReal) ≤
        ((ρ * klEntropyMargin p₀ x : ℝ) : EReal) := Iff.rfl

/-- The reference predictor `p₀` belongs to `klFidelityClass μ p₀ ρ H` whenever `p₀ ∈ H` and
`0 ≤ ρ`. -/
theorem ref_mem_klFidelityClass {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    {μ : Measure X} {p₀ : X → PMF C} {ρ : ℝ} (hρ : 0 ≤ ρ) {H : Set (X → PMF C)}
    (hp₀ : p₀ ∈ H) :
    p₀ ∈ klFidelityClass μ p₀ ρ H :=
  ⟨hp₀, ae_of_all μ fun x ↦ by
    simpa [InformationTheory.klDiv_self] using
      (EReal.coe_nonneg.mpr (mul_nonneg hρ (klEntropyMargin_nonneg p₀ x)))⟩

/-- Monotonicity of `klFidelityClass` in $\rho$. -/
theorem klFidelityClass_mono {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    (μ : Measure X) (p₀ : X → PMF C) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (H : Set (X → PMF C)) :
    klFidelityClass μ p₀ ρ₁ H ⊆ klFidelityClass μ p₀ ρ₂ H :=
  fun _ ⟨hp, hle⟩ ↦ ⟨hp, hle.mono fun x hx ↦ hx.trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right hρ (klEntropyMargin_nonneg p₀ x)))⟩

/-- `EReal`-valued supervised KL-entropy LORE Lagrangian for a supervised sample loss `supLoss` and
dual multiplier `lam`, avoiding `.toReal` totalization when `klDiv = ⊤`. -/
def supervisedKLLagrangian {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    (μ : Measure X) (supLoss : (X → PMF C) → X → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (p : X → PMF C) (lam : X → ℝ) : EReal :=
  ((∫ x, (supLoss p x - lam x * (ρ * klEntropyMargin p₀ x)) ∂μ : ℝ) : EReal) +
    ((∫⁻ x, ENNReal.ofReal (lam x) *
      InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure ∂μ : ℝ≥0∞) : EReal) +
    -((∫⁻ x, ENNReal.ofReal (-lam x) *
      InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure ∂μ : ℝ≥0∞) : EReal)

/-- Definitional expansion of `supervisedKLLagrangian`. -/
lemma supervisedKLLagrangian_def {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    (μ : Measure X) (supLoss : (X → PMF C) → X → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (p : X → PMF C) (lam : X → ℝ) :
    supervisedKLLagrangian μ supLoss p₀ ρ p lam =
      ((∫ x, (supLoss p x - lam x * (ρ * klEntropyMargin p₀ x)) ∂μ : ℝ) : EReal) +
        ((∫⁻ x, ENNReal.ofReal (lam x) *
          InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure ∂μ : ℝ≥0∞) : EReal) +
        -((∫⁻ x, ENNReal.ofReal (-lam x) *
          InformationTheory.klDiv (p₀ x).toMeasure (p x).toMeasure ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- Joint image-label KL-constrained fidelity class over `(x, y) ~ μ`:
$\{p \in \mathcal{H} \mid D_{\mathrm{KL}}(p_0(\cdot \mid x) \,\Vert\, p(\cdot \mid x))
\le \rho\, H(p_0(\cdot \mid x))\text{ for }\mu\text{-a.e. }(x, y)\}$, using an `EReal`
comparison so negative $\rho$ is not clamped to $0$. -/
def supervisedKLFidelityClass {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (p₀ : X → PMF C) (ρ : ℝ)
    (H : Set (X → PMF C)) : Set (X → PMF C) :=
  {p ∈ H | ∀ᵐ xy ∂μ,
    (InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure : EReal) ≤
      ((ρ * klEntropyMargin p₀ xy.1 : ℝ) : EReal)}

/-- Definitional expansion of `supervisedKLFidelityClass`. -/
lemma supervisedKLFidelityClass_def {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (p₀ : X → PMF C) (ρ : ℝ)
    (H : Set (X → PMF C)) :
    supervisedKLFidelityClass μ p₀ ρ H = {p ∈ H | ∀ᵐ xy ∂μ,
      (InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure : EReal) ≤
        ((ρ * klEntropyMargin p₀ xy.1 : ℝ) : EReal)} := by rfl

/-- Membership characterization for `supervisedKLFidelityClass`. -/
theorem mem_supervisedKLFidelityClass_iff {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C] {μ : Measure (X × L)} {p₀ : X → PMF C} {ρ : ℝ}
    {H : Set (X → PMF C)} {p : X → PMF C} :
    p ∈ supervisedKLFidelityClass μ p₀ ρ H ↔ p ∈ H ∧ ∀ᵐ xy ∂μ,
      (InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure : EReal) ≤
        ((ρ * klEntropyMargin p₀ xy.1 : ℝ) : EReal) := Iff.rfl

/-- The reference predictor `p₀` belongs to `supervisedKLFidelityClass μ p₀ ρ H` whenever
`p₀ ∈ H` and `0 ≤ ρ`. -/
theorem ref_mem_supervisedKLFidelityClass {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C] {μ : Measure (X × L)} {p₀ : X → PMF C} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {H : Set (X → PMF C)} (hp₀ : p₀ ∈ H) :
    p₀ ∈ supervisedKLFidelityClass μ p₀ ρ H :=
  ⟨hp₀, ae_of_all μ fun xy ↦ by
    simpa [InformationTheory.klDiv_self] using
      (EReal.coe_nonneg.mpr (mul_nonneg hρ (klEntropyMargin_nonneg p₀ xy.1)))⟩

/-- Monotonicity of `supervisedKLFidelityClass` in $\rho$. -/
theorem supervisedKLFidelityClass_mono {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C] (μ : Measure (X × L)) (p₀ : X → PMF C)
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (H : Set (X → PMF C)) :
    supervisedKLFidelityClass μ p₀ ρ₁ H ⊆ supervisedKLFidelityClass μ p₀ ρ₂ H :=
  fun _ ⟨hp, hle⟩ ↦ ⟨hp, hle.mono fun xy hxy ↦ hxy.trans (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right hρ (klEntropyMargin_nonneg p₀ xy.1)))⟩

/-- Label-explicit `EReal`-valued supervised KL-entropy LORE Lagrangian over `(x, y) ~ μ`
(matching `sec/appendix.tex:1280-1292`):
$\mathbb{E}_{(x,y)\sim\mu}[L_{\mathrm{sup}}(p, x, y) +
\lambda(x)(D_{\mathrm{KL}}(p_0(\cdot\mid x) \,\Vert\, p(\cdot\mid x)) -
\rho\,H(p_0(\cdot\mid x)))]$, formulated in `EReal` so `klDiv = ⊤` is not collapsed to `0`. -/
def supervisedKLJointLagrangian {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (p : X → PMF C) (lam : X → ℝ) : EReal :=
  ((∫ xy, (supLoss p xy.1 xy.2 - lam xy.1 * (ρ * klEntropyMargin p₀ xy.1)) ∂μ : ℝ) : EReal) +
    ((∫⁻ xy, ENNReal.ofReal (lam xy.1) *
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ : ℝ≥0∞) : EReal) +
    -((∫⁻ xy, ENNReal.ofReal (-lam xy.1) *
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ : ℝ≥0∞) : EReal)

/-- Definitional expansion of `supervisedKLJointLagrangian`. -/
lemma supervisedKLJointLagrangian_def {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (p : X → PMF C) (lam : X → ℝ) :
    supervisedKLJointLagrangian μ supLoss p₀ ρ p lam =
      ((∫ xy, (supLoss p xy.1 xy.2 - lam xy.1 * (ρ * klEntropyMargin p₀ xy.1)) ∂μ : ℝ) : EReal) +
        ((∫⁻ xy, ENNReal.ofReal (lam xy.1) *
          InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ : ℝ≥0∞) : EReal) +
        -((∫⁻ xy, ENNReal.ofReal (-lam xy.1) *
          InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- Supervised KL-constrained primal optimal value in `EReal`:
$\inf_{p \in \mathcal{H}_{\mathrm{KL},\rho}}
\mathbb{E}_{(x,y)\sim\mu}[L_{\mathrm{sup}}(p, x, y)]$. -/
def supervisedKLPrimalOptVal {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (H : Set (X → PMF C)) : EReal :=
  ⨅ p ∈ supervisedKLFidelityClass μ p₀ ρ H,
    ((∫ xy, supLoss p xy.1 xy.2 ∂μ : ℝ) : EReal)

/-- Definitional expansion of `supervisedKLPrimalOptVal`. -/
lemma supervisedKLPrimalOptVal_def {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (H : Set (X → PMF C)) :
    supervisedKLPrimalOptVal μ supLoss p₀ ρ H =
      ⨅ p ∈ supervisedKLFidelityClass μ p₀ ρ H,
        ((∫ xy, supLoss p xy.1 xy.2 ∂μ : ℝ) : EReal) := by rfl

/-- Dual evaluation for the supervised KL-entropy Lagrangian in `EReal`. -/
def supervisedKLDualEval {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (H : Set (X → PMF C)) (lam : X → ℝ) : EReal :=
  ⨅ p ∈ H, supervisedKLJointLagrangian μ supLoss p₀ ρ p lam

/-- Definitional expansion of `supervisedKLDualEval`. -/
lemma supervisedKLDualEval_def {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (H : Set (X → PMF C)) (lam : X → ℝ) :
    supervisedKLDualEval μ supLoss p₀ ρ H lam =
      ⨅ p ∈ H, supervisedKLJointLagrangian μ supLoss p₀ ρ p lam := by rfl

/-- Dual optimal value for the supervised KL-entropy Lagrangian in `EReal`. -/
def supervisedKLDualOptVal {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (H : Set (X → PMF C)) (Lambda : Set (X → ℝ)) : EReal :=
  ⨆ lam ∈ Lambda, supervisedKLDualEval μ supLoss p₀ ρ H lam

/-- Definitional expansion of `supervisedKLDualOptVal`. -/
lemma supervisedKLDualOptVal_def {X L C : Type*} [MeasurableSpace X] [MeasurableSpace L]
    [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × L)) (supLoss : (X → PMF C) → X → L → ℝ)
    (p₀ : X → PMF C) (ρ : ℝ) (H : Set (X → PMF C)) (Lambda : Set (X → ℝ)) :
    supervisedKLDualOptVal μ supLoss p₀ ρ H Lambda =
      ⨆ lam ∈ Lambda, supervisedKLDualEval μ supLoss p₀ ρ H lam := by rfl

private lemma lintegral_neg_lam_klDiv_eq_zero {X L C : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace C]
    (μ : Measure (X × L)) (p₀ p : X → PMF C) {lam : X → ℝ} (hlam : ∀ x, 0 ≤ lam x) :
    (∫⁻ xy, ENNReal.ofReal (-lam xy.1) *
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ) = 0 := by
  have hzero : (fun xy : X × L ↦ ENNReal.ofReal (-lam xy.1) *
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure) = fun _ ↦ 0 := by
    ext xy
    simp [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hlam xy.1))]
  rw [hzero]; exact lintegral_zero

/-- When `klDiv = ⊤` and `0 < lam xy.1` on a measurable set of positive `μ`-measure (with
`0 ≤ lam` everywhere), `supervisedKLJointLagrangian` evaluates to `⊤ : EReal`. -/
theorem supervisedKLJointLagrangian_eq_top_of_klDiv_eq_top {X L C : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [Fintype C] [MeasurableSpace C]
    {μ : Measure (X × L)} (supLoss : (X → PMF C) → X → L → ℝ)
    {p₀ : X → PMF C} (ρ : ℝ) {p : X → PMF C} {lam : X → ℝ}
    (hlam : ∀ x, 0 ≤ lam x) {s : Set (X × L)} (hs : MeasurableSet s) (hμs : 0 < μ s)
    (hkl : ∀ xy ∈ s, 0 < lam xy.1 ∧
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure = ⊤) :
    supervisedKLJointLagrangian μ supLoss p₀ ρ p lam = ⊤ := by
  have hneg := lintegral_neg_lam_klDiv_eq_zero μ p₀ p hlam
  have htop : (∫⁻ xy, ENNReal.ofReal (lam xy.1) *
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ) = ⊤ := by
    refine eq_top_iff.mpr ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * μ s := (ENNReal.top_mul hμs.ne').symm
      _ = ∫⁻ xy, s.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) xy ∂μ := by
          rw [lintegral_indicator hs, setLIntegral_const]
      _ ≤ ∫⁻ xy, ENNReal.ofReal (lam xy.1) *
            InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ := by
          refine lintegral_mono fun xy ↦ ?_
          by_cases hxy : xy ∈ s
          · obtain ⟨hpos, hinf⟩ := hkl xy hxy
            rw [Set.indicator_of_mem hxy, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
          · rw [Set.indicator_of_notMem hxy]; exact zero_le
  rw [supervisedKLJointLagrangian_def, hneg, htop, EReal.coe_ennreal_zero, neg_zero, add_zero,
    EReal.coe_ennreal_top, EReal.coe_add_top]

/-- When `0 ≤ lam`, `klDiv ≠ ⊤` a.e., and both the shifted loss and the KL penalty are integrable,
`supervisedKLJointLagrangian` agrees with the coerced Bochner integral. -/
theorem supervisedKLJointLagrangian_eq_integral_of_ae_ne_top {X L C : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [Fintype C] [MeasurableSpace C]
    {μ : Measure (X × L)} {supLoss : (X → PMF C) → X → L → ℝ}
    {p₀ : X → PMF C} {ρ : ℝ} {p : X → PMF C} {lam : X → ℝ}
    (hlam : ∀ x, 0 ≤ lam x)
    (hne : ∀ᵐ xy ∂μ, InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ≠ ⊤)
    (hintSub : Integrable (fun xy ↦ supLoss p xy.1 xy.2 -
      lam xy.1 * (ρ * klEntropyMargin p₀ xy.1)) μ)
    (hintKL : Integrable (fun xy ↦ lam xy.1 *
      (InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure).toReal) μ) :
    supervisedKLJointLagrangian μ supLoss p₀ ρ p lam =
      ((∫ xy, (supLoss p xy.1 xy.2 + lam xy.1 *
        ((InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure).toReal -
          ρ * klEntropyMargin p₀ xy.1)) ∂μ : ℝ) : EReal) := by
  have hneg := lintegral_neg_lam_klDiv_eq_zero μ p₀ p hlam
  have hpos : (∫⁻ xy, ENNReal.ofReal (lam xy.1) *
      InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ) =
      ENNReal.ofReal (∫ xy, lam xy.1 *
        (InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintKL
      (ae_of_all μ fun xy ↦ mul_nonneg (hlam xy.1) ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae (hne.mono fun xy hxy ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_mul (hlam xy.1), ENNReal.ofReal_toReal hxy]
  have hkl_nn : 0 ≤ ∫ xy, lam xy.1 *
      (InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure).toReal ∂μ :=
    integral_nonneg fun xy ↦ mul_nonneg (hlam xy.1) ENNReal.toReal_nonneg
  rw [supervisedKLJointLagrangian_def, hneg, EReal.coe_ennreal_zero, neg_zero, add_zero, hpos,
    EReal.coe_ennreal_ofReal, max_eq_left hkl_nn, ← EReal.coe_add, ← integral_add hintSub hintKL]
  refine congrArg (fun r : ℝ ↦ (r : EReal)) (integral_congr_ae (ae_of_all μ fun xy ↦ ?_))
  ring

/-- On any feasible predictor `p ∈ supervisedKLFidelityClass μ p₀ ρ H` with `0 ≤ lam`,
`supervisedKLJointLagrangian` is at most the expected supervised loss in `EReal` under
integrability. -/
theorem supervisedKLJointLagrangian_le_expectedLoss_of_mem {X L C : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [Fintype C] [MeasurableSpace C]
    {μ : Measure (X × L)} {supLoss : (X → PMF C) → X → L → ℝ}
    {p₀ : X → PMF C} {ρ : ℝ} {H : Set (X → PMF C)} {p : X → PMF C}
    (hp : p ∈ supervisedKLFidelityClass μ p₀ ρ H) {lam : X → ℝ} (hlam : ∀ x, 0 ≤ lam x)
    (hintSup : Integrable (fun xy ↦ supLoss p xy.1 xy.2) μ)
    (hintLamM : Integrable (fun xy ↦ lam xy.1 * (ρ * klEntropyMargin p₀ xy.1)) μ) :
    supervisedKLJointLagrangian μ supLoss p₀ ρ p lam ≤
      ((∫ xy, supLoss p xy.1 xy.2 ∂μ : ℝ) : EReal) := by
  have hneg := lintegral_neg_lam_klDiv_eq_zero μ p₀ p hlam
  have hm_nn : ∀ᵐ xy ∂μ, 0 ≤ ρ * klEntropyMargin p₀ xy.1 := hp.2.mono fun xy hxy ↦
    EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hxy)
  have hkl_le : ∀ᵐ xy ∂μ,
      ENNReal.ofReal (lam xy.1) *
        InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ≤
      ENNReal.ofReal (lam xy.1 * (ρ * klEntropyMargin p₀ xy.1)) := by
    refine hp.2.mp (hm_nn.mono fun xy hmm hxy ↦ ?_)
    rw [ENNReal.ofReal_mul (hlam xy.1)]
    refine mul_le_mul_right ?_ _
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hmm]
    exact hxy
  have hlin_le :
      (∫⁻ xy, ENNReal.ofReal (lam xy.1) *
        InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ) ≤
      ENNReal.ofReal (∫ xy, lam xy.1 * (ρ * klEntropyMargin p₀ xy.1) ∂μ) := by
    refine (lintegral_mono_ae hkl_le).trans_eq ?_
    exact (ofReal_integral_eq_lintegral_ofReal hintLamM
      (hm_nn.mono fun xy hmm ↦ mul_nonneg (hlam xy.1) hmm)).symm
  have hint_nn : 0 ≤ ∫ xy, lam xy.1 * (ρ * klEntropyMargin p₀ xy.1) ∂μ :=
    integral_nonneg_of_ae (hm_nn.mono fun xy hmm ↦ mul_nonneg (hlam xy.1) hmm)
  rw [supervisedKLJointLagrangian_def, hneg, EReal.coe_ennreal_zero, neg_zero, add_zero,
    integral_sub hintSup hintLamM]
  calc ((∫ xy, supLoss p xy.1 xy.2 ∂μ -
          ∫ xy, lam xy.1 * (ρ * klEntropyMargin p₀ xy.1) ∂μ : ℝ) : EReal) +
        ((∫⁻ xy, ENNReal.ofReal (lam xy.1) *
          InformationTheory.klDiv (p₀ xy.1).toMeasure (p xy.1).toMeasure ∂μ : ℝ≥0∞) : EReal)
      ≤ ((∫ xy, supLoss p xy.1 xy.2 ∂μ -
            ∫ xy, lam xy.1 * (ρ * klEntropyMargin p₀ xy.1) ∂μ : ℝ) : EReal) +
          ((ENNReal.ofReal (∫ xy, lam xy.1 *
            (ρ * klEntropyMargin p₀ xy.1) ∂μ) : ℝ≥0∞) : EReal) :=
        add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlin_le)
    _ = ((∫ xy, supLoss p xy.1 xy.2 ∂μ : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hint_nn, ← EReal.coe_add, sub_add_cancel]

/-- Weak duality for the label-explicit supervised KL-entropy formulation in `EReal` when
`Lambda ⊆ dualCone X`. -/
theorem supervisedKLDualOptVal_le_primalOptVal {X L C : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [Fintype C] [MeasurableSpace C]
    {μ : Measure (X × L)} {supLoss : (X → PMF C) → X → L → ℝ}
    {p₀ : X → PMF C} {ρ : ℝ}
    {H : Set (X → PMF C)} {Lambda : Set (X → ℝ)} (hLambda : Lambda ⊆ dualCone X)
    (hintSup : ∀ p ∈ supervisedKLFidelityClass μ p₀ ρ H,
      Integrable (fun xy ↦ supLoss p xy.1 xy.2) μ)
    (hintLamM : ∀ lam ∈ Lambda,
      Integrable (fun xy ↦ lam xy.1 * (ρ * klEntropyMargin p₀ xy.1)) μ) :
    supervisedKLDualOptVal μ supLoss p₀ ρ H Lambda ≤
      supervisedKLPrimalOptVal μ supLoss p₀ ρ H := by
  rw [supervisedKLDualOptVal_def, supervisedKLPrimalOptVal_def]
  refine iSup₂_le fun lam hlam ↦ le_iInf₂ fun p hp ↦ ?_
  rw [supervisedKLDualEval_def]
  exact iInf₂_le_of_le p hp.1
    (supervisedKLJointLagrangian_le_expectedLoss_of_mem hp (hLambda hlam)
      (hintSup p hp) (hintLamM lam hlam))

end SupervisedKL

end Papers.arxiv_2505_18884
