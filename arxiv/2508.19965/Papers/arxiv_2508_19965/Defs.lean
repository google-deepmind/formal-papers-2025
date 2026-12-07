module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicMaxPrinciple
public import PaperLib.NumericalAnalysis.TimeIntegration.CaputoL21Sigma.Dissipation
public import Papers.arxiv_2508_19965.ContinuousSAV

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete Spaces, Numerical Schemes, and Matrix Coercivity for Nonuniform tFAC-sESAV

Defines the finite-difference spatial grid norms, discrete potential energy, exponential SAV
ratio, modified discrete energy, cut-off linear extrapolation predictor, the balanced
$L1$-sESAV and $L2$-$1_\sigma$-sESAV time-stepping schemes, and the unbalanced
$L2$-$1_\sigma$-sESAV scheme on the two-dimensional periodic grid `ZMod M × ZMod M → ℝ`
(`[NeZero M]`), together with the two discrete MBP matrix/reaction lemmas (`lem:MBP_left`,
`lem:MBP_right`) and strict diagonal dominance of the shifted periodic Laplacian operator.

## Main declarations

- `Papers.arxiv_2508_19965.gridSupNorm`, `Papers.arxiv_2508_19965.cutOffExtrap`,
  `Papers.arxiv_2508_19965.discretePotentialEnergy`,
  `Papers.arxiv_2508_19965.esavRatio`, `Papers.arxiv_2508_19965.discreteEnergy`,
  `Papers.arxiv_2508_19965.l21WeightGrid`.
- `Papers.arxiv_2508_19965.IsL1PredSolution`, `Papers.arxiv_2508_19965.l1PredIterMap`,
  `Papers.arxiv_2508_19965.IsL1PredIterSeq`, `Papers.arxiv_2508_19965.IsL1Step1`,
  `Papers.arxiv_2508_19965.IsL1StepN`, `Papers.arxiv_2508_19965.IsL1SESAVScheme`,
  `Papers.arxiv_2508_19965.IsL1UniformForm`.
- `Papers.arxiv_2508_19965.IsL21PredSolution`, `Papers.arxiv_2508_19965.l21PredIterMap`,
  `Papers.arxiv_2508_19965.IsL21PredIterSeq`, `Papers.arxiv_2508_19965.IsL21Step1`,
  `Papers.arxiv_2508_19965.IsL21StepN`, `Papers.arxiv_2508_19965.IsL21SESAVScheme`,
  `Papers.arxiv_2508_19965.IsL21UniformForm`.
- `Papers.arxiv_2508_19965.IsUnbalancedL21Step1`,
  `Papers.arxiv_2508_19965.IsUnbalancedL21StepN`,
  `Papers.arxiv_2508_19965.IsUnbalancedL21SESAVScheme`,
  `Papers.arxiv_2508_19965.unbalancedPenalty`.
- `Papers.arxiv_2508_19965.lem_MBP_left`, `Papers.arxiv_2508_19965.lem_MBP_right`,
  `Papers.arxiv_2508_19965.lem_MBP_right_lipschitz`,
  `Papers.arxiv_2508_19965.strictDiagDom_scalar_sub_smul_periodicLaplacian2DMatrix`.

## Source correspondence

- `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Section 2.1 (L358–451): `gridSupNorm`, `cutOffExtrap`,
    `discretePotentialEnergy`, `esavRatio`, `IsL1PredSolution`, `IsL1Step1`, `IsL1StepN`,
    `IsL1SESAVScheme`.
  - Section 2.1 Remark 2 (Eq. (2.15), L465–473):
    `l1PredIterMap`, `IsL1PredIterSeq`.
  - Section 2.2 Lemma 2.3 (L595–597): `lem_MBP_left` (backed by
    `Matrix.abs_inv_mulVec_scalar_sub_smul_periodicLaplacian2DMatrix_le`).
  - Section 2.2 Lemma 2.4 (L599–601): `lem_MBP_right`,
    `lem_MBP_right_lipschitz`.
  - Section 2.2 (Eqs. (2.22)–(2.23), L663–675): `IsL1UniformForm`.
  - Section 2.3 (L693–697): `discreteEnergy`.
  - Section 4 (L1368–1375): `l21WeightGrid`.
  - Section 4.1–4.3 (Eqs. (4.3)–(4.8), Eqs. (4.11)–(4.12), Eqs. (4.25)–(4.28),
    L1437–1505, L1682–1732): `IsL21PredSolution`, `l21PredIterMap`, `IsL21PredIterSeq`,
    `IsL21Step1`, `IsL21StepN`, `IsL21SESAVScheme`, `IsL21UniformForm`,
    `IsUnbalancedL21Step1`, `IsUnbalancedL21StepN`, `IsUnbalancedL21SESAVScheme`,
    `unbalancedPenalty`, `strictDiagDom_scalar_sub_smul_periodicLaplacian2DMatrix`.

## Formalization Notes

None (discrepancies in Theorem 2.5 and Lemma 4.1 are
formalized in `L1Scheme.lean`, `L21Scheme.lean`, and `ErrataAndWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2508_19965

open Matrix NumericalAnalysis Real Set
open scoped BigOperators NNReal

/-! ### 1. Discrete Norms, Energies, ESAV Ratio, and Extrapolation Operators -/

section DiscreteOperators

/-- Discrete $\ell^\infty$ supremum norm $\|v\|_\infty = \max_{p \in \mathbb{Z}_M^2} |v_p|$
on the periodic 2D grid `ZMod M × ZMod M → ℝ` (`[NeZero M]`). -/
noncomputable def gridSupNorm (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |v p|)

/-- Unfolding identity for `gridSupNorm`. -/
lemma gridSupNorm_def (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    gridSupNorm M v = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |v p|) := (rfl)

/-- Equivalence between `gridSupNorm M v` and `dist v 0` on the pi metric space
`ZMod M × ZMod M → ℝ`. -/
theorem gridSupNorm_eq_dist_zero (M : ℕ) [NeZero M]
    (v : ZMod M × ZMod M → ℝ) : gridSupNorm M v = dist v 0 := by
  rw [gridSupNorm_def, dist_pi_def]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p hp ↦ ?_
    have hle := Finset.le_sup (f := fun q ↦ nndist (v q) ((0 : ZMod M × ZMod M → ℝ) q)) hp
    have hcoe : ((nndist (v p) ((0 : ZMod M × ZMod M → ℝ) p) : ℝ≥0) : ℝ) ≤
        ((Finset.univ.sup (fun q ↦ nndist (v q) ((0 : ZMod M × ZMod M → ℝ) q)) : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hle
    simpa [Real.nndist_eq] using hcoe
  · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q ↦ nndist (v q) ((0 : ZMod M × ZMod M → ℝ) q))
    rw [hsup]
    have h1 : ((nndist (v p) ((0 : ZMod M × ZMod M → ℝ) p) : ℝ≥0) : ℝ) = |v p| := by simp
    rw [h1]
    exact Finset.le_sup' (fun q ↦ |v q|) hp

/-- Distance identity `gridSupNorm M (u - v) = dist u v` on `ZMod M × ZMod M → ℝ`. -/
@[simp] theorem gridSupNorm_sub_eq_dist (M : ℕ) [NeZero M] (u v : ZMod M × ZMod M → ℝ) :
    gridSupNorm M (u - v) = dist u v := by
  rw [gridSupNorm_eq_dist_zero, dist_zero_right, ← dist_eq_norm]

/-- Nonnegativity `0 ≤ gridSupNorm M v`. -/
theorem gridSupNorm_nonneg (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    0 ≤ gridSupNorm M v := by
  rw [gridSupNorm_eq_dist_zero]; exact dist_nonneg

/-- Pointwise bound `|v p| ≤ gridSupNorm M v`. -/
theorem abs_le_gridSupNorm (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) : |v p| ≤ gridSupNorm M v := by
  rw [gridSupNorm_def]
  exact Finset.le_sup' (fun q ↦ |v q|) (Finset.mem_univ p)

/-- Equivalence `gridSupNorm M v ≤ β ↔ ∀ p, |v p| ≤ β`. -/
@[simp] theorem gridSupNorm_le_iff (M : ℕ) [NeZero M] {v : ZMod M × ZMod M → ℝ} {β : ℝ} :
    gridSupNorm M v ≤ β ↔ ∀ p, |v p| ≤ β := by
  rw [gridSupNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h p ↦ h p (Finset.mem_univ p), fun h p _ ↦ h p⟩

/-- Closed-ball membership equivalence `v ∈ Metric.closedBall 0 β ↔ gridSupNorm M v ≤ β`. -/
theorem mem_closedBall_zero_iff_gridSupNorm_le (M : ℕ) [NeZero M]
    {v : ZMod M × ZMod M → ℝ} {β : ℝ} :
    v ∈ Metric.closedBall (0 : ZMod M × ZMod M → ℝ) β ↔ gridSupNorm M v ≤ β := by
  rw [Metric.mem_closedBall, gridSupNorm_eq_dist_zero]

/-- Homogeneous scaling `gridSupNorm M (c • v) = |c| * gridSupNorm M v`. -/
@[simp] theorem gridSupNorm_smul (M : ℕ) [NeZero M] (c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    gridSupNorm M (c • v) = |c| * gridSupNorm M v := by
  rw [gridSupNorm_eq_dist_zero, gridSupNorm_eq_dist_zero, dist_zero_right, dist_zero_right,
    norm_smul, Real.norm_eq_abs]

/-- Negation invariance `gridSupNorm M (-v) = gridSupNorm M v`. -/
@[simp] theorem gridSupNorm_neg (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    gridSupNorm M (-v) = gridSupNorm M v := by
  rw [gridSupNorm_eq_dist_zero, gridSupNorm_eq_dist_zero, dist_zero_right, dist_zero_right,
    norm_neg]

/-- Zero property `gridSupNorm M 0 = 0`. -/
@[simp] theorem gridSupNorm_zero (M : ℕ) [NeZero M] :
    gridSupNorm M (0 : ZMod M × ZMod M → ℝ) = 0 := by
  rw [gridSupNorm_eq_dist_zero, dist_self]

/-- Vanishing equivalence `gridSupNorm M v = 0 ↔ v = 0`. -/
@[simp] theorem gridSupNorm_eq_zero (M : ℕ) [NeZero M] {v : ZMod M × ZMod M → ℝ} :
    gridSupNorm M v = 0 ↔ v = 0 := by
  rw [gridSupNorm_eq_dist_zero, dist_eq_zero]

/-- Triangle inequality `gridSupNorm M (u + v) ≤ gridSupNorm M u + gridSupNorm M v`. -/
theorem gridSupNorm_add_le (M : ℕ) [NeZero M] (u v : ZMod M × ZMod M → ℝ) :
    gridSupNorm M (u + v) ≤ gridSupNorm M u + gridSupNorm M v := by
  rw [gridSupNorm_le_iff]
  intro p
  exact (abs_add_le (u p) (v p)).trans
    (add_le_add (abs_le_gridSupNorm M u p) (abs_le_gridSupNorm M v p))

/-- Convex combination bound in `gridSupNorm`: if `0 ≤ θ ≤ 1`,
`‖(1 - θ) • u + θ • v‖_∞ ≤ max ‖u‖_∞ ‖v‖_∞`. -/
theorem gridSupNorm_convex_combo_le (M : ℕ) [NeZero M] {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {u v : ZMod M × ZMod M → ℝ} {β : ℝ} (hu : gridSupNorm M u ≤ β) (hv : gridSupNorm M v ≤ β) :
    gridSupNorm M ((1 - θ) • u + θ • v) ≤ β := by
  rw [gridSupNorm_le_iff]
  intro p
  have h1 : |((1 - θ) • u + θ • v) p| ≤ (1 - θ) * |u p| + θ * |v p| := by
    refine (abs_add_le _ _).trans ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  have h2 := add_le_add
    (mul_le_mul_of_nonneg_left ((abs_le_gridSupNorm M u p).trans hu) (sub_nonneg.mpr hθ1))
    (mul_le_mul_of_nonneg_left ((abs_le_gridSupNorm M v p).trans hv) hθ0)
  linarith

/-- Cut-off two-level nonuniform linear extrapolation predictor (Eq. (2.12)):
$\hat{\phi}^n = \min\{\max\{(1 + r_n)\phi^{n-1} - r_n \phi^{n-2}, -\beta\}, \beta\}$. -/
noncomputable def cutOffExtrap {M : ℕ} (r β : ℝ) (u v : ZMod M × ZMod M → ℝ) :
    ZMod M × ZMod M → ℝ :=
  fun p ↦ min (max ((1 + r) * u p - r * v p) (-β)) β

/-- Unfolding identity for `cutOffExtrap`. -/
lemma cutOffExtrap_def {M : ℕ} (r β : ℝ) (u v : ZMod M × ZMod M → ℝ) :
    cutOffExtrap r β u v = fun p ↦ min (max ((1 + r) * u p - r * v p) (-β)) β := (rfl)

/-- Pointwise evaluation formula for `cutOffExtrap`. -/
@[simp, grind =] theorem cutOffExtrap_apply {M : ℕ} (r β : ℝ) (u v : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) :
    cutOffExtrap r β u v p = min (max ((1 + r) * u p - r * v p) (-β)) β := (rfl)

/-- Unconditional MBP preservation for the cut-off extrapolation predictor `cutOffExtrap`
whenever `0 ≤ β`. -/
theorem gridSupNorm_cutOffExtrap_le (M : ℕ) [NeZero M] (r : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (u v : ZMod M × ZMod M → ℝ) :
    gridSupNorm M (cutOffExtrap r β u v) ≤ β := by
  rw [gridSupNorm_le_iff]
  intro p
  rw [cutOffExtrap_apply, abs_le]
  exact ⟨le_min (le_max_right _ (-β)) (by linarith), min_le_right _ β⟩

/-- Discrete potential energy $E_{1h}[v] = h^2 \sum_{p} F(v_p)$ on `ZMod M × ZMod M`. -/
noncomputable def discretePotentialEnergy (M : ℕ) [NeZero M] (h : ℝ) (F : ℝ → ℝ)
    (v : ZMod M × ZMod M → ℝ) : ℝ :=
  periodicInner M h (fun p ↦ F (v p)) (fun _ ↦ 1)

/-- Unfolding identity for `discretePotentialEnergy`. -/
lemma discretePotentialEnergy_def (M : ℕ) [NeZero M] (h : ℝ) (F : ℝ → ℝ)
    (v : ZMod M × ZMod M → ℝ) :
    discretePotentialEnergy M h F v = periodicInner M h (fun p ↦ F (v p)) (fun _ ↦ 1) := (rfl)

/-- Pointwise sum formula for `discretePotentialEnergy`. -/
@[simp, grind =] theorem discretePotentialEnergy_eq_sum (M : ℕ) [NeZero M] (h : ℝ) (F : ℝ → ℝ)
    (v : ZMod M × ZMod M → ℝ) :
    discretePotentialEnergy M h F v = h ^ 2 * ∑ p : ZMod M × ZMod M, F (v p) := by
  simp [discretePotentialEnergy_def, periodicInner_def, dotProduct]

/-- Exponential scalar auxiliary variable (ESAV) ratio
$g_h(v, R) = \exp(R) / \exp(E_{1h}[v])$. -/
noncomputable def esavRatio (M : ℕ) [NeZero M] (h : ℝ) (F : ℝ → ℝ)
    (v : ZMod M × ZMod M → ℝ) (R : ℝ) : ℝ :=
  Real.exp R / Real.exp (discretePotentialEnergy M h F v)

/-- Unfolding identity for `esavRatio`. -/
lemma esavRatio_def (M : ℕ) [NeZero M] (h : ℝ) (F : ℝ → ℝ)
    (v : ZMod M × ZMod M → ℝ) (R : ℝ) :
    esavRatio M h F v R = Real.exp R / Real.exp (discretePotentialEnergy M h F v) := (rfl)

/-- Strict positivity of `esavRatio`. -/
theorem esavRatio_pos (M : ℕ) [NeZero M] (h : ℝ) (F : ℝ → ℝ)
    (v : ZMod M × ZMod M → ℝ) (R : ℝ) :
    0 < esavRatio M h F v R := by
  rw [esavRatio_def]
  exact div_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Discrete modified ESAV energy
$\mathcal{E}_h[\phi, R] = \frac{\varepsilon^2}{2}\|\nabla_h \phi\|^2 + R$. -/
noncomputable def discreteEnergy (M : ℕ) [NeZero M] (h ε : ℝ)
    (φ : ZMod M × ZMod M → ℝ) (R : ℝ) : ℝ :=
  (ε ^ 2 / 2) * periodicGradNormSq M h φ + R

/-- Unfolding identity for `discreteEnergy`. -/
@[simp, grind =] theorem discreteEnergy_def (M : ℕ) [NeZero M] (h ε : ℝ)
    (φ : ZMod M × ZMod M → ℝ) (R : ℝ) :
    discreteEnergy M h ε φ R = (ε ^ 2 / 2) * periodicGradNormSq M h φ + R := (rfl)

/-- Spatial $L2$-$1_\sigma$ offset-weighted grid function
$w^{n-\sigma} = (1 - \alpha/2) w^n + (\alpha/2) w^{n-1}$. -/
noncomputable def l21WeightGrid {M : ℕ} (α : ℝ) (w : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    ZMod M × ZMod M → ℝ :=
  fun p ↦ l21Weight α (fun k ↦ w k p) n

/-- Unfolding identity for `l21WeightGrid`. -/
lemma l21WeightGrid_def {M : ℕ} (α : ℝ) (w : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    l21WeightGrid α w n = fun p ↦ l21Weight α (fun k ↦ w k p) n := (rfl)

/-- Pointwise evaluation formula for `l21WeightGrid`. -/
@[simp, grind =] theorem l21WeightGrid_apply {M : ℕ} (α : ℝ) (w : ℕ → ZMod M × ZMod M → ℝ)
    (n : ℕ) (p : ZMod M × ZMod M) :
    l21WeightGrid α w n p = (1 - α / 2) * w n p + (α / 2) * w (n - 1) p := by
  rw [l21WeightGrid_def]
  dsimp only
  rw [l21Weight_def]

/-- Convex-combination identity for `l21WeightGrid`. -/
theorem l21WeightGrid_eq_smul {M : ℕ} (α : ℝ) (w : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    l21WeightGrid α w n = (1 - l21Sigma α) • w n + l21Sigma α • w (n - 1) := by
  ext p
  rw [l21WeightGrid_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    l21Sigma_def]

/-- MBP preservation for `l21WeightGrid` when `0 ≤ α ≤ 2`: if `‖w n‖_∞ ≤ β` and
`‖w (n - 1)‖_∞ ≤ β`, then `‖l21WeightGrid α w n‖_∞ ≤ β`. -/
theorem gridSupNorm_l21WeightGrid_le (M : ℕ) [NeZero M] {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (w : ℕ → ZMod M × ZMod M → ℝ) (n : ℕ) {β : ℝ}
    (hn : gridSupNorm M (w n) ≤ β) (hn1 : gridSupNorm M (w (n - 1)) ≤ β) :
    gridSupNorm M (l21WeightGrid α w n) ≤ β := by
  rw [l21WeightGrid_eq_smul, l21Sigma_def]
  exact gridSupNorm_convex_combo_le M (by linarith) (by linarith) hn hn1

end DiscreteOperators

/-! ### 2. $L1$-sESAV Scheme Specifications and Prediction Map -/

section L1SchemeSpecs

/-- Nonlinear first-step predictor equation (Eq. (2.9)):
$A_0^{(1)} (\hat{\phi}^1 - \phi^0) = m (\varepsilon^2 \Delta_h \hat{\phi}^1 + f(\hat{\phi}^1))$. -/
def IsL1PredSolution (M : ℕ) [NeZero M] (α h m ε : ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ)
    (φ₀ ψ : ZMod M × ZMod M → ℝ) : Prop :=
  (l1Kernel α t 1 1 • (ψ - φ₀)) =
    m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ ψ) + fun p ↦ f (ψ p))

/-- Logical equivalence for `IsL1PredSolution`. -/
@[simp, grind =] theorem isL1PredSolution_iff (M : ℕ) [NeZero M] (α h m ε : ℝ)
    (t : ℕ → ℝ) (f : ℝ → ℝ) (φ₀ ψ : ZMod M × ZMod M → ℝ) :
    IsL1PredSolution M α h m ε t f φ₀ ψ ↔
      (l1Kernel α t 1 1 • (ψ - φ₀)) =
        m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ ψ) + fun p ↦ f (ψ p)) :=
  Iff.rfl

/-- Stabilized linear iteration operator $\mathcal{T}$ for Eq. (2.15) / Eq. (2.20):
given $v \in \mathbb{V}_h$, $w = \mathcal{T}[v]$ solves
$((A_0^{(1)} + \kappa m) I - m \varepsilon^2 \Delta_h) w
= A_0^{(1)} \phi^0 + m (\kappa v + f(v))$. -/
noncomputable def l1PredIterMap (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (f : ℝ → ℝ) (φ₀ v : ZMod M × ZMod M → ℝ) : ZMod M × ZMod M → ℝ :=
  ((l1Kernel α t 1 1 + κ * m) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h)⁻¹ *ᵥ
    (l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p)))

/-- Unfolding identity for `l1PredIterMap`. -/
lemma l1PredIterMap_def (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (f : ℝ → ℝ) (φ₀ v : ZMod M × ZMod M → ℝ) :
    l1PredIterMap M α h m ε κ t f φ₀ v =
      ((l1Kernel α t 1 1 + κ * m) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          (m * ε ^ 2) • periodicLaplacian2DMatrix M h)⁻¹ *ᵥ
        (l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p))) := (rfl)

/-- Linear algebraic form of `l1PredIterMap` under invertibility (`A₀^(1) + κ m > 0`,
`m ε² ≥ 0`, `h ≠ 0`). -/
theorem scalar_sub_smul_mulVec_l1PredIterMap (M : ℕ) [NeZero M] {α h m ε κ : ℝ}
    {t : ℕ → ℝ} (hlam : 0 < l1Kernel α t 1 1 + κ * m) (hc : 0 ≤ m * ε ^ 2) (hh : h ≠ 0)
    (f : ℝ → ℝ) (φ₀ v : ZMod M × ZMod M → ℝ) :
    ((l1Kernel α t 1 1 + κ * m) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ
      l1PredIterMap M α h m ε κ t f φ₀ v =
      l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p)) := by
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    (l1Kernel α t 1 1 + κ * m) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (isUnit_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh)
  change A *ᵥ (A⁻¹ *ᵥ (l1Kernel α t 1 1 • φ₀ + m • (κ • v + fun p ↦ f (v p)))) = _
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]

/-- Iterative sequence predicate (Eq. (2.15)):
$\hat{\phi}^1_{(0)} = \phi^0$ and
$A_0^{(1)} (\hat{\phi}^1_{(s+1)} - \phi^0) =
m (\varepsilon^2 \Delta_h \hat{\phi}^1_{(s+1)} + f(\hat{\phi}^1_{(s)})
- \kappa (\hat{\phi}^1_{(s+1)} - \hat{\phi}^1_{(s)}))$ for all $s \ge 0$. -/
def IsL1PredIterSeq (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ)
    (φ₀ : ZMod M × ZMod M → ℝ) (ψseq : ℕ → ZMod M × ZMod M → ℝ) : Prop :=
  ψseq 0 = φ₀ ∧
    ∀ s : ℕ, l1Kernel α t 1 1 • (ψseq (s + 1) - φ₀) =
      m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ ψseq (s + 1)) +
        (fun p ↦ f (ψseq s p)) - κ • (ψseq (s + 1) - ψseq s))

/-- Logical characterization of `IsL1PredIterSeq`. -/
@[simp, grind =] theorem isL1PredIterSeq_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ)
    (t : ℕ → ℝ) (f : ℝ → ℝ) (φ₀ : ZMod M × ZMod M → ℝ)
    (ψseq : ℕ → ZMod M × ZMod M → ℝ) :
    IsL1PredIterSeq M α h m ε κ t f φ₀ ψseq ↔
      ψseq 0 = φ₀ ∧
        ∀ s : ℕ, l1Kernel α t 1 1 • (ψseq (s + 1) - φ₀) =
          m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ ψseq (s + 1)) +
            (fun p ↦ f (ψseq s p)) - κ • (ψseq (s + 1) - ψseq s)) :=
  Iff.rfl

/-- Step 1 of the $L1$-sESAV scheme (Eqs. (2.10)–(2.11)): predictor
$\hat{\phi}^1$ and corrected pair $(\phi^1, R^1)$ with $V^1 = V(g_h(\hat{\phi}^1, R^0))$. -/
def IsL1Step1 (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) : Prop :=
  let V1 := V (esavRatio M h F (φhat 1) (R 0))
  (∀ p, l1Caputo α t (fun k ↦ φ k p) 1 =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ 1) p +
        V1 * f (φhat 1 p) - κ * V1 * (φ 1 p - φhat 1 p))) ∧
    (R 1 - R 0) / gridStep t 1 =
      V1 * periodicInner M h (fun p ↦ -f (φhat 1 p) + κ * (φ 1 p - φhat 1 p))
        (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1)

/-- Logical characterization of `IsL1Step1`. -/
@[simp, grind =] theorem isL1Step1_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsL1Step1 M α h m ε κ t F f V φ φhat R ↔
      (∀ p, l1Caputo α t (fun k ↦ φ k p) 1 =
          m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ 1) p +
            V (esavRatio M h F (φhat 1) (R 0)) * f (φhat 1 p) -
            κ * V (esavRatio M h F (φhat 1) (R 0)) * (φ 1 p - φhat 1 p))) ∧
        (R 1 - R 0) / gridStep t 1 =
          V (esavRatio M h F (φhat 1) (R 0)) *
            periodicInner M h
              (fun p ↦ -f (φhat 1 p) + κ * (φ 1 p - φhat 1 p))
              (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1) :=
  Iff.rfl

/-- Step 2 (`n ≥ 2`) of the $L1$-sESAV scheme (Eqs. (2.12)–(2.14)). -/
def IsL1StepN (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) : Prop :=
  let Vn := V (esavRatio M h F (φhat n) (R (n - 1)))
  φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
    (∀ p, l1Caputo α t (fun k ↦ φ k p) n =
        m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ n) p +
          Vn * f (φhat n p) - κ * Vn * (φ n p - φhat n p))) ∧
    (R n - R (n - 1)) / gridStep t n =
      Vn * periodicInner M h (fun p ↦ -f (φhat n p) + κ * (φ n p - φhat n p))
        (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n)

/-- Logical characterization of `IsL1StepN`. -/
@[simp, grind =] theorem isL1StepN_iff (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) :
    IsL1StepN M α h m ε κ β t F f V φ φhat R n ↔
      φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
        (∀ p, l1Caputo α t (fun k ↦ φ k p) n =
            m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ n) p +
              V (esavRatio M h F (φhat n) (R (n - 1))) * f (φhat n p) -
              κ * V (esavRatio M h F (φhat n) (R (n - 1))) * (φ n p - φhat n p))) ∧
        (R n - R (n - 1)) / gridStep t n =
          V (esavRatio M h F (φhat n) (R (n - 1))) *
            periodicInner M h
              (fun p ↦ -f (φhat n p) + κ * (φ n p - φhat n p))
              (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) :=
  Iff.rfl

/-- Full $L1$-sESAV trajectory predicate covering Eqs. (2.9)–(2.14)
for all time levels `n ≥ 1`. -/
def IsL1SESAVScheme (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) : Prop :=
  φhat 0 = φ 0 ∧
    IsL1PredSolution M α h m ε t f (φ 0) (φhat 1) ∧
    IsL1Step1 M α h m ε κ t F f V φ φhat R ∧
    ∀ n : ℕ, 2 ≤ n → IsL1StepN M α h m ε κ β t F f V φ φhat R n

/-- Logical characterization of `IsL1SESAVScheme`. -/
@[simp, grind =] theorem isL1SESAVScheme_iff (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsL1SESAVScheme M α h m ε κ β t F f V φ φhat R ↔
      φhat 0 = φ 0 ∧
        IsL1PredSolution M α h m ε t f (φ 0) (φhat 1) ∧
        IsL1Step1 M α h m ε κ t F f V φ φhat R ∧
        ∀ n : ℕ, 2 ≤ n → IsL1StepN M α h m ε κ β t F f V φ φhat R n :=
  Iff.rfl

/-- Uniform matrix-vector reformulation (Eqs. (2.22)–(2.23)) of the $L1$-sESAV
step at level `n ≥ 1`. -/
def IsL1UniformForm (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) : Prop :=
  let Vn := V (esavRatio M h F (φhat n) (R (n - 1)))
  ((l1Kernel α t n n + κ * m * Vn) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ n =
    (fun p ↦ l1Kernel α t n n * φ (n - 1) p -
      ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (φ k p - φ (k - 1) p) +
      m * Vn * (κ * φhat n p + f (φhat n p))) ∧
  R n = R (n - 1) +
    Vn * periodicInner M h (fun p ↦ -f (φhat n p) + κ * (φ n p - φhat n p))
      (φ n - φ (n - 1))

/-- Logical characterization of `IsL1UniformForm`. -/
@[simp, grind =] theorem isL1UniformForm_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) :
    IsL1UniformForm M α h m ε κ t F f V φ φhat R n ↔
      ((l1Kernel α t n n + κ * m * V (esavRatio M h F (φhat n) (R (n - 1)))) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          (m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ n =
        (fun p ↦ l1Kernel α t n n * φ (n - 1) p -
          ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (φ k p - φ (k - 1) p) +
          m * V (esavRatio M h F (φhat n) (R (n - 1))) * (κ * φhat n p + f (φhat n p))) ∧
      R n = R (n - 1) +
        V (esavRatio M h F (φhat n) (R (n - 1))) *
          periodicInner M h (fun p ↦ -f (φhat n p) + κ * (φ n p - φhat n p))
            (φ n - φ (n - 1)) :=
  Iff.rfl

end L1SchemeSpecs

/-! ### 3. $L2$-$1_\sigma$-sESAV and Unbalanced $L2$-$1_\sigma$-sESAV Scheme Specifications -/

section L21SchemeSpecs

/-- Nonlinear first-step predictor equation (Eq. (4.3)) for the $L2$-$1_\sigma$
schemes:
$B_0^{(1)} (\hat{\phi}^1 - \phi^0) = m (\varepsilon^2 \Delta_h \hat{\phi}^{1-\varsigma} +
f(\hat{\phi}^{1-\varsigma}))$ where $\hat{\phi}^{1-\varsigma} = (1 - \varsigma)\hat{\phi}^1 +
\varsigma \phi^0$. -/
def IsL21PredSolution (M : ℕ) [NeZero M] (α h m ε : ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ)
    (φ₀ ψ : ZMod M × ZMod M → ℝ) : Prop :=
  let ψσ : ZMod M × ZMod M → ℝ :=
    (1 - l21Sigma α) • ψ + l21Sigma α • φ₀
  (l21Kernel α t 1 1 • (ψ - φ₀)) =
    m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ ψσ) + fun p ↦ f (ψσ p))

/-- Logical characterization of `IsL21PredSolution`. -/
@[simp, grind =] theorem isL21PredSolution_iff (M : ℕ) [NeZero M] (α h m ε : ℝ)
    (t : ℕ → ℝ) (f : ℝ → ℝ) (φ₀ ψ : ZMod M × ZMod M → ℝ) :
    IsL21PredSolution M α h m ε t f φ₀ ψ ↔
      (l21Kernel α t 1 1 • (ψ - φ₀)) =
        m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ
            ((1 - l21Sigma α) • ψ + l21Sigma α • φ₀)) +
          fun p ↦ f (((1 - l21Sigma α) • ψ + l21Sigma α • φ₀) p)) :=
  Iff.rfl

/-- Linear fixed-point operator for Theorem 4.3 (Appendix B):
given $v \in \mathbb{V}_h$, $w = \mathcal{T}_{L21}[v]$ solves
$\bigl((B_0^{(1)}/(1-\varsigma) + \kappa m) I - m \varepsilon^2 \Delta_h\bigr) w
= \frac{B_0^{(1)}}{1 - \varsigma} \phi^0 + m(\kappa v + f(v))$, representing the shifted
weighted state $\hat{\phi}^{1-\varsigma}_{(\mathfrak{s})}$. -/
noncomputable def l21PredIterMap (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (f : ℝ → ℝ) (φ₀ v : ZMod M × ZMod M → ℝ) : ZMod M × ZMod M → ℝ :=
  ((l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h)⁻¹ *ᵥ
    ((l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀ + m • (κ • v + fun p ↦ f (v p)))

/-- Unfolding identity for `l21PredIterMap`. -/
lemma l21PredIterMap_def (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (f : ℝ → ℝ) (φ₀ v : ZMod M × ZMod M → ℝ) :
    l21PredIterMap M α h m ε κ t f φ₀ v =
      ((l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          (m * ε ^ 2) • periodicLaplacian2DMatrix M h)⁻¹ *ᵥ
        ((l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀ + m • (κ • v + fun p ↦ f (v p))) := (rfl)

/-- Linear algebraic form of `l21PredIterMap` under invertibility. -/
theorem scalar_sub_smul_mulVec_l21PredIterMap (M : ℕ) [NeZero M] {α h m ε κ : ℝ}
    {t : ℕ → ℝ} (hlam : 0 < l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) (hc : 0 ≤ m * ε ^ 2)
    (hh : h ≠ 0) (f : ℝ → ℝ) (φ₀ v : ZMod M × ZMod M → ℝ) :
    ((l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        (m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ
      l21PredIterMap M α h m ε κ t f φ₀ v =
      (l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀ + m • (κ • v + fun p ↦ f (v p)) := by
  let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
    (l21Kernel α t 1 1 / (1 - l21Sigma α) + κ * m) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (m * ε ^ 2) • periodicLaplacian2DMatrix M h
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp
      (isUnit_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh)
  change A *ᵥ (A⁻¹ *ᵥ ((l21Kernel α t 1 1 / (1 - l21Sigma α)) • φ₀ +
      m • (κ • v + fun p ↦ f (v p)))) = _
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]

/-- Iterative sequence predicate (Eq. (4.8)):
$\hat{\phi}^1_{(0)} = \phi^0$ and
$B_0^{(1)}(\hat{\phi}^1_{(s+1)} - \phi^0) =
m(\varepsilon^2 \Delta_h \hat{\phi}^{1-\varsigma}_{(s+1)} + f(\hat{\phi}^{1-\varsigma}_{(s)})
- \kappa (\hat{\phi}^{1-\varsigma}_{(s+1)} - \hat{\phi}^{1-\varsigma}_{(s)}))$ where
$\hat{\phi}^{1-\varsigma}_{(\ell)} = (1 - \varsigma)\hat{\phi}^1_{(\ell)} + \varsigma \phi^0$. -/
def IsL21PredIterSeq (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ)
    (φ₀ : ZMod M × ZMod M → ℝ) (ψseq : ℕ → ZMod M × ZMod M → ℝ) : Prop :=
  let w : ℕ → ZMod M × ZMod M → ℝ := fun ℓ ↦ (1 - l21Sigma α) • ψseq ℓ + l21Sigma α • φ₀
  ψseq 0 = φ₀ ∧
    ∀ s : ℕ, l21Kernel α t 1 1 • (ψseq (s + 1) - φ₀) =
      m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ w (s + 1)) +
        (fun p ↦ f (w s p)) - κ • (w (s + 1) - w s))

/-- Logical characterization of `IsL21PredIterSeq`. -/
@[simp, grind =] theorem isL21PredIterSeq_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ)
    (t : ℕ → ℝ) (f : ℝ → ℝ) (φ₀ : ZMod M × ZMod M → ℝ)
    (ψseq : ℕ → ZMod M × ZMod M → ℝ) :
    IsL21PredIterSeq M α h m ε κ t f φ₀ ψseq ↔
      ψseq 0 = φ₀ ∧
        ∀ s : ℕ,
          let w1 := (1 - l21Sigma α) • ψseq (s + 1) + l21Sigma α • φ₀
          let w0 := (1 - l21Sigma α) • ψseq s + l21Sigma α • φ₀
          l21Kernel α t 1 1 • (ψseq (s + 1) - φ₀) =
            m • ((ε ^ 2) • (periodicLaplacian2DMatrix M h *ᵥ w1) +
              (fun p ↦ f (w0 p)) - κ • (w1 - w0)) :=
  Iff.rfl

/-- Step 1 of the balanced $L2$-$1_\sigma$-sESAV scheme
(Eqs. (4.4)–(4.5)): uses
$\hat{\phi}^{1-\varsigma} = (1 - \varsigma)\hat{\phi}^1 + \varsigma \phi^0$ and
$V^{1-\varsigma} = V(g_h(\hat{\phi}^{1-\varsigma}, R^0))$. -/
def IsL21Step1 (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) : Prop :=
  let φhat1σ := (1 - l21Sigma α) • φhat 1 + l21Sigma α • φ 0
  let φ1σ := l21WeightGrid α φ 1
  let V1σ := V (esavRatio M h F φhat1σ (R 0))
  (∀ p, l21Caputo α t (fun k ↦ φ k p) 1 =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ1σ) p +
        V1σ * f (φhat1σ p) - κ * V1σ * (φ1σ p - φhat1σ p))) ∧
    (R 1 - R 0) / gridStep t 1 =
      V1σ * periodicInner M h (fun p ↦ -f (φhat1σ p) + κ * (φ1σ p - φhat1σ p))
        (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1)

/-- Logical characterization of `IsL21Step1`. -/
@[simp, grind =] theorem isL21Step1_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsL21Step1 M α h m ε κ t F f V φ φhat R ↔
      let φhat1σ := (1 - l21Sigma α) • φhat 1 + l21Sigma α • φ 0
      let φ1σ := l21WeightGrid α φ 1
      let V1σ := V (esavRatio M h F φhat1σ (R 0))
      (∀ p, l21Caputo α t (fun k ↦ φ k p) 1 =
          m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ1σ) p +
            V1σ * f (φhat1σ p) - κ * V1σ * (φ1σ p - φhat1σ p))) ∧
        (R 1 - R 0) / gridStep t 1 =
          V1σ * periodicInner M h (fun p ↦ -f (φhat1σ p) + κ * (φ1σ p - φhat1σ p))
            (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1) :=
  Iff.rfl

/-- Step 2 (`n ≥ 2`) of the balanced $L2$-$1_\sigma$-sESAV scheme
(Eq. (2.12), Eqs. (4.6)–(4.7)). -/
def IsL21StepN (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) : Prop :=
  let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
  let φnσ := l21WeightGrid α φ n
  let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
  φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
    (∀ p, l21Caputo α t (fun k ↦ φ k p) n =
        m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p +
          Vnσ * f (φhatnσ p) - κ * Vnσ * (φnσ p - φhatnσ p))) ∧
    (R n - R (n - 1)) / gridStep t n =
      Vnσ * periodicInner M h (fun p ↦ -f (φhatnσ p) + κ * (φnσ p - φhatnσ p))
        (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n)

/-- Logical characterization of `IsL21StepN`. -/
@[simp, grind =] theorem isL21StepN_iff (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) :
    IsL21StepN M α h m ε κ β t F f V φ φhat R n ↔
      let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
      let φnσ := l21WeightGrid α φ n
      let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
      φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
        (∀ p, l21Caputo α t (fun k ↦ φ k p) n =
            m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p +
              Vnσ * f (φhatnσ p) - κ * Vnσ * (φnσ p - φhatnσ p))) ∧
        (R n - R (n - 1)) / gridStep t n =
          Vnσ * periodicInner M h (fun p ↦ -f (φhatnσ p) + κ * (φnσ p - φhatnσ p))
            (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) :=
  Iff.rfl

/-- Full balanced $L2$-$1_\sigma$-sESAV trajectory predicate
(Eqs. (4.3)–(4.7)). -/
def IsL21SESAVScheme (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) : Prop :=
  φhat 0 = φ 0 ∧
    IsL21PredSolution M α h m ε t f (φ 0) (φhat 1) ∧
    IsL21Step1 M α h m ε κ t F f V φ φhat R ∧
    ∀ n : ℕ, 2 ≤ n → IsL21StepN M α h m ε κ β t F f V φ φhat R n

/-- Logical characterization of `IsL21SESAVScheme`. -/
@[simp, grind =] theorem isL21SESAVScheme_iff (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsL21SESAVScheme M α h m ε κ β t F f V φ φhat R ↔
      φhat 0 = φ 0 ∧
        IsL21PredSolution M α h m ε t f (φ 0) (φhat 1) ∧
        IsL21Step1 M α h m ε κ t F f V φ φhat R ∧
        ∀ n : ℕ, 2 ≤ n → IsL21StepN M α h m ε κ β t F f V φ φhat R n :=
  Iff.rfl

/-- Uniform matrix-vector reformulation (Eqs. (4.11)–(4.12)) of the balanced
$L2$-$1_\sigma$-sESAV step at level `n ≥ 1` (with the exact sign on the history term). -/
def IsL21UniformForm (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) : Prop :=
  let σ := l21Sigma α
  let φhatnσ := (1 - σ) • φhat n + σ • φ (n - 1)
  let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
  ((l21Kernel α t n n + κ * (1 - σ) * m * Vnσ) •
      (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ((1 - σ) * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ n =
    ((l21Kernel α t n n - κ * σ * m * Vnσ) •
        (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
        (σ * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ (n - 1) -
      (fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p)) +
      (m * Vnσ) • (κ • φhatnσ + fun p ↦ f (φhatnσ p)) ∧
  R n = R (n - 1) +
    Vnσ * periodicInner M h (fun p ↦ -f (φhatnσ p) + κ * (l21WeightGrid α φ n p - φhatnσ p))
      (φ n - φ (n - 1))

/-- Logical characterization of `IsL21UniformForm`. -/
@[simp, grind =] theorem isL21UniformForm_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) :
    IsL21UniformForm M α h m ε κ t F f V φ φhat R n ↔
      let σ := l21Sigma α
      let φhatnσ := (1 - σ) • φhat n + σ • φ (n - 1)
      let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
      ((l21Kernel α t n n + κ * (1 - σ) * m * Vnσ) •
          (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          ((1 - σ) * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ n =
        ((l21Kernel α t n n - κ * σ * m * Vnσ) •
            (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
            (σ * m * ε ^ 2) • periodicLaplacian2DMatrix M h) *ᵥ φ (n - 1) -
          (fun p ↦ ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (φ k p - φ (k - 1) p)) +
          (m * Vnσ) • (κ • φhatnσ + fun p ↦ f (φhatnσ p)) ∧
      R n = R (n - 1) +
        Vnσ * periodicInner M h (fun p ↦ -f (φhatnσ p) + κ * (l21WeightGrid α φ n p - φhatnσ p))
          (φ n - φ (n - 1)) :=
  Iff.rfl

/-- Step 1 of the novel unbalanced $L2$-$1_\sigma$-sESAV scheme
(Eqs. (4.25)–(4.26)), replacing `κ V^{1-ς} (φ^{1-ς} - φhat^{1-ς})`
by `κ (φ^{1-ς} - V^{1-ς} φhat^{1-ς})`. -/
def IsUnbalancedL21Step1 (M : ℕ) [NeZero M] (α h m ε κ : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) : Prop :=
  let φhat1σ := (1 - l21Sigma α) • φhat 1 + l21Sigma α • φ 0
  let φ1σ := l21WeightGrid α φ 1
  let V1σ := V (esavRatio M h F φhat1σ (R 0))
  (∀ p, l21Caputo α t (fun k ↦ φ k p) 1 =
      m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ1σ) p +
        V1σ * f (φhat1σ p) - κ * (φ1σ p - V1σ * φhat1σ p))) ∧
    (R 1 - R 0) / gridStep t 1 =
      -V1σ * periodicInner M h (fun p ↦ f (φhat1σ p))
          (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1) +
        κ * periodicInner M h (fun p ↦ φ1σ p - V1σ * φhat1σ p)
          (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1)

/-- Logical characterization of `IsUnbalancedL21Step1`. -/
@[simp, grind =] theorem isUnbalancedL21Step1_iff (M : ℕ) [NeZero M] (α h m ε κ : ℝ)
    (t : ℕ → ℝ) (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsUnbalancedL21Step1 M α h m ε κ t F f V φ φhat R ↔
      let φhat1σ := (1 - l21Sigma α) • φhat 1 + l21Sigma α • φ 0
      let φ1σ := l21WeightGrid α φ 1
      let V1σ := V (esavRatio M h F φhat1σ (R 0))
      (∀ p, l21Caputo α t (fun k ↦ φ k p) 1 =
          m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φ1σ) p +
            V1σ * f (φhat1σ p) - κ * (φ1σ p - V1σ * φhat1σ p))) ∧
        (R 1 - R 0) / gridStep t 1 =
          -V1σ * periodicInner M h (fun p ↦ f (φhat1σ p))
              (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1) +
            κ * periodicInner M h (fun p ↦ φ1σ p - V1σ * φhat1σ p)
              (fun p ↦ (φ 1 p - φ 0 p) / gridStep t 1) :=
  Iff.rfl

/-- Step 2 (`n ≥ 2`) of the novel unbalanced $L2$-$1_\sigma$-sESAV scheme
(Eq. (2.12), Eqs. (4.27)–(4.28)). -/
def IsUnbalancedL21StepN (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ) (F f V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) : Prop :=
  let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
  let φnσ := l21WeightGrid α φ n
  let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
  φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
    (∀ p, l21Caputo α t (fun k ↦ φ k p) n =
        m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p +
          Vnσ * f (φhatnσ p) - κ * (φnσ p - Vnσ * φhatnσ p))) ∧
    (R n - R (n - 1)) / gridStep t n =
      -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
          (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) +
        κ * periodicInner M h (fun p ↦ φnσ p - Vnσ * φhatnσ p)
          (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n)

/-- Logical characterization of `IsUnbalancedL21StepN`. -/
@[simp, grind =] theorem isUnbalancedL21StepN_iff (M : ℕ) [NeZero M] (α h m ε κ β : ℝ)
    (t : ℕ → ℝ) (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ)
    (n : ℕ) :
    IsUnbalancedL21StepN M α h m ε κ β t F f V φ φhat R n ↔
      let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
      let φnσ := l21WeightGrid α φ n
      let Vnσ := V (esavRatio M h F φhatnσ (R (n - 1)))
      φhat n = cutOffExtrap (gridRatio t n) β (φ (n - 1)) (φ (n - 2)) ∧
        (∀ p, l21Caputo α t (fun k ↦ φ k p) n =
            m * (ε ^ 2 * (periodicLaplacian2DMatrix M h *ᵥ φnσ) p +
              Vnσ * f (φhatnσ p) - κ * (φnσ p - Vnσ * φhatnσ p))) ∧
        (R n - R (n - 1)) / gridStep t n =
          -Vnσ * periodicInner M h (fun p ↦ f (φhatnσ p))
              (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) +
            κ * periodicInner M h (fun p ↦ φnσ p - Vnσ * φhatnσ p)
              (fun p ↦ (φ n p - φ (n - 1) p) / gridStep t n) :=
  Iff.rfl

/-- Full unbalanced $L2$-$1_\sigma$-sESAV trajectory predicate
(Eq. (4.3), Eqs. (4.25)–(4.28)). -/
def IsUnbalancedL21SESAVScheme (M : ℕ) [NeZero M] (α h m ε κ β : ℝ) (t : ℕ → ℝ)
    (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) : Prop :=
  φhat 0 = φ 0 ∧
    IsL21PredSolution M α h m ε t f (φ 0) (φhat 1) ∧
    IsUnbalancedL21Step1 M α h m ε κ t F f V φ φhat R ∧
    ∀ n : ℕ, 2 ≤ n → IsUnbalancedL21StepN M α h m ε κ β t F f V φ φhat R n

/-- Logical characterization of `IsUnbalancedL21SESAVScheme`. -/
@[simp, grind =] theorem isUnbalancedL21SESAVScheme_iff (M : ℕ) [NeZero M] (α h m ε κ β : ℝ)
    (t : ℕ → ℝ) (F f V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) :
    IsUnbalancedL21SESAVScheme M α h m ε κ β t F f V φ φhat R ↔
      φhat 0 = φ 0 ∧
        IsL21PredSolution M α h m ε t f (φ 0) (φhat 1) ∧
        IsUnbalancedL21Step1 M α h m ε κ t F f V φ φhat R ∧
        ∀ n : ℕ, 2 ≤ n → IsUnbalancedL21StepN M α h m ε κ β t F f V φ φhat R n :=
  Iff.rfl

/-- Penalty functional $\mathcal{P}^n = \kappa m (V^{n-\varsigma} - 1)\beta$ appearing in the
unbalanced $L2$-$1_\sigma$-sESAV MBP analysis (`thm:MBP_un_L21` and `rem:MBP`). -/
noncomputable def unbalancedPenalty (M : ℕ) [NeZero M] (α h m κ β : ℝ) (F V : ℝ → ℝ)
    (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  let φhatnσ := (1 - l21Sigma α) • φhat n + l21Sigma α • φ (n - 1)
  κ * m * (V (esavRatio M h F φhatnσ (R (n - 1))) - 1) * β

/-- Unfolding identity for `unbalancedPenalty`. -/
@[simp, grind =] theorem unbalancedPenalty_def (M : ℕ) [NeZero M] (α h m κ β : ℝ)
    (F V : ℝ → ℝ) (φ φhat : ℕ → ZMod M × ZMod M → ℝ) (R : ℕ → ℝ) (n : ℕ) :
    unbalancedPenalty M α h m κ β F V φ φhat R n =
      κ * m * (V (esavRatio M h F ((1 - l21Sigma α) • φhat n +
        l21Sigma α • φ (n - 1)) (R (n - 1))) - 1) * β :=
  (rfl)

end L21SchemeSpecs

/-! ### 4. Core Discrete MBP Lemmas (`lem:MBP_left`, `lem:MBP_right`) and Diagonal Dominance -/

section CoreMBPLemmas

/-- **Lemma 2.3 (`lem:MBP_left`, Tang–Yang 2016)**: for any $\lambda > 0$ and $c \ge 0$ with
$h \neq 0$, the implicit periodic resolvent satisfies
$\|(\lambda I - c \Delta_h)^{-1} g\|_\infty \le \lambda^{-1} \|g\|_\infty$. -/
theorem lem_MBP_left (M : ℕ) [NeZero M] {lam c h : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hh : h ≠ 0) (g : ZMod M × ZMod M → ℝ) :
    gridSupNorm M (((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • periodicLaplacian2DMatrix M h)⁻¹) *ᵥ g) ≤ lam⁻¹ * gridSupNorm M g := by
  rw [gridSupNorm_le_iff]
  intro p
  simpa only [one_div, gridSupNorm_def] using
    abs_inv_mulVec_scalar_sub_smul_periodicLaplacian2DMatrix_le M hlam hc hh g p

/-- Coercive variant of **Lemma 2.3** without matrix inversion: for `0 ≤ lam`, `0 ≤ c`, and
`h ≠ 0`, `lam * ‖u‖_∞ ≤ ‖(lam I - c Δ_h) u‖_∞`. -/
theorem mul_gridSupNorm_le_gridSupNorm_sub_smul (M : ℕ) [NeZero M] {lam c h : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hh : h ≠ 0) (u : ZMod M × ZMod M → ℝ) :
    lam * gridSupNorm M u ≤
      gridSupNorm M ((lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • periodicLaplacian2DMatrix M h) *ᵥ u) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun q ↦ |u q|) Finset.univ_nonempty
  have hsup : gridSupNorm M u = |u p| := by
    rw [gridSupNorm_def]
    exact le_antisymm (Finset.sup'_le _ _ fun q _ ↦ hp q (Finset.mem_univ q))
      (Finset.le_sup' (fun q ↦ |u q|) (Finset.mem_univ p))
  rw [hsup]
  simpa only [gridSupNorm_def] using
    mul_abs_le_sup_norm_scalar_sub_smul_periodicLaplacian2DMatrix M hlam hc hh u p

/-- **Lemma 2.4 (`lem:MBP_right`, Du–Ju–Li–Qiao 2021)**: if $f$ is differentiable on
$[-\beta, \beta]$, $|f'(\xi)| \le \kappa$ on $[-\beta, \beta]$, $f(\beta) \le 0$, and
$0 \le f(-\beta)$, then $|f(\xi) + \kappa \xi| \le \kappa \beta$ for every
$\xi \in [-\beta, \beta]$. -/
theorem lem_MBP_right {f : ℝ → ℝ} {κ β : ℝ}
    (hf_neg : 0 ≤ f (-β)) (hf_pos : f β ≤ 0)
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {ξ : ℝ} (hξ : ξ ∈ Icc (-β) β) :
    |f ξ + κ * ξ| ≤ κ * β := by
  let g : ℝ → ℝ := fun x ↦ f x + κ * x
  have hg_cont : ContinuousOn g (Icc (-β) β) :=
    ContinuousOn.add (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (continuous_const.mul continuous_id).continuousOn
  have hg_deriv : ∀ x ∈ interior (Icc (-β) β),
      HasDerivWithinAt g (deriv f x + κ) (interior (Icc (-β) β)) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact ((hdiff x ⟨hx.1.le, hx.2.le⟩).add
      (((hasDerivAt_id' x).const_mul κ).congr_deriv (mul_one κ))).hasDerivWithinAt
  have hg_nn : ∀ x ∈ interior (Icc (-β) β), 0 ≤ deriv f x + κ := by
    intro x hx
    rw [interior_Icc] at hx
    have hbd := (abs_le.mp (hκ x ⟨hx.1.le, hx.2.le⟩)).1
    linarith
  have hg_mono : MonotoneOn g (Icc (-β) β) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-β) β) hg_cont hg_deriv hg_nn
  have hlow : -κ * β ≤ g ξ := by
    have h1 := hg_mono ⟨le_rfl, hξ.1.trans hξ.2⟩ hξ hξ.1
    dsimp [g] at h1
    linarith
  have hhigh : g ξ ≤ κ * β := by
    have h2 := hg_mono hξ ⟨hξ.1.trans hξ.2, le_rfl⟩ hξ.2
    dsimp [g] at h2
    linarith
  exact abs_le.mpr ⟨by linarith, hhigh⟩

/-- Lipschitz companion bound for Lemma 2.4 (used inside contraction estimates of Theorems 2.5
and 4.3): if $|f'(\xi)| \le \kappa$ for all $\xi \in [-\beta, \beta]$ and $f$ is differentiable on
$[-\beta, \beta]$, then $|f(\xi_1) - f(\xi_2)| \le \kappa |\xi_1 - \xi_2|$ for all
$\xi_1, \xi_2 \in [-\beta, \beta]$. -/
theorem lem_MBP_right_lipschitz {f : ℝ → ℝ} {κ β : ℝ}
    (hdiff : ∀ ξ ∈ Icc (-β) β, HasDerivAt f (deriv f ξ) ξ)
    (hκ : ∀ ξ ∈ Icc (-β) β, |deriv f ξ| ≤ κ)
    {ξ₁ ξ₂ : ℝ} (h₁ : ξ₁ ∈ Icc (-β) β) (h₂ : ξ₂ ∈ Icc (-β) β) :
    |f ξ₁ - f ξ₂| ≤ κ * |ξ₁ - ξ₂| := by
  have hlip : ∀ a b, a ∈ Icc (-β) β → b ∈ Icc (-β) β → a ≤ b → |f b - f a| ≤ κ * (b - a) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hsub : Icc a b ⊆ Icc (-β) β := Icc_subset_Icc ha.1 hb.2
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
        (fun x hx ↦ (hdiff x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hdiff x (hsub ⟨hx.1.le, hx.2.le⟩))
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [eq_div_iff hba.ne'] at hce
      rw [← hce, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right (hκ c (hsub ⟨hc.1.le, hc.2.le⟩)) hba.le
  rcases le_total ξ₁ ξ₂ with h12 | h21
  · rw [abs_sub_comm, abs_sub_comm ξ₁ ξ₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hlip ξ₁ ξ₂ h₁ h₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hlip ξ₂ ξ₁ h₂ h₁ h21

/-- Strict diagonal dominance of `A = lam • 1 - c • periodicLaplacian2DMatrix M h` when
`0 < lam`, `0 ≤ c`, and `h ≠ 0` (Remark 6, L1504): for every row $p$,
$|A_{pp}| - \sum_{q \neq p} |A_{pq}| = \lambda > 0$. -/
theorem strictDiagDom_scalar_sub_smul_periodicLaplacian2DMatrix (M : ℕ) [NeZero M]
    {lam c h : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (hh : h ≠ 0) (p : ZMod M × ZMod M) :
    let A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
      lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • periodicLaplacian2DMatrix M h
    ∑ q ∈ Finset.univ.erase p, |A p q| < |A p p| := by
  intro A
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hdiag_val : A p p = lam + (c / h ^ 2) * periodicLaplacian2D M p p := by
    change (lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • periodicLaplacian2DMatrix M h) p p = _
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, smul_eq_mul, mul_one, periodicLaplacian2DMatrix_apply]
    ring
  have hoff_val : ∀ q, q ≠ p →
      A p q = -((c / h ^ 2) * (-periodicLaplacian2D M p q)) := fun q hqp ↦ by
    change (lam • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • periodicLaplacian2DMatrix M h) p q = _
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hqp.symm,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_sub, periodicLaplacian2DMatrix_apply]
    ring
  have hdiag_L : 0 ≤ periodicLaplacian2D M p p := by
    have hL : periodicLaplacian2D M p p =
        ((periodicDiffX M)ᵀ * periodicDiffX M) p p +
          ((periodicDiffY M)ᵀ * periodicDiffY M) p p := by
      rw [periodicLaplacian2D_def, Matrix.add_apply]
    rw [hL]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hL_row : (∑ q : ZMod M × ZMod M, periodicLaplacian2D M p q) = 0 := by
    have hone : (periodicLaplacian2D M *ᵥ (fun _ ↦ (1 : ℝ))) p = 0 := by
      rw [periodicLaplacian2D_mulVec]; ring
    simpa only [Matrix.mulVec, dotProduct, mul_one] using hone
  have hL_off_nonpos : ∀ q, q ≠ p → periodicLaplacian2D M p q ≤ 0 := by
    intro q hqp
    have hrow : periodicLaplacian2D M *ᵥ (fun r ↦ if r = q then (1 : ℝ) else 0) =
        fun r ↦ periodicLaplacian2D M r q := by
      ext r
      simp [Matrix.mulVec, dotProduct]
    have hmul := congrFun hrow p
    rw [periodicLaplacian2D_mulVec] at hmul
    rcases p with ⟨ip, jp⟩
    have hneq1 : (ip, jp) ≠ q := hqp.symm
    simp only [hneq1, ↓reduceIte, mul_zero] at hmul
    rw [← hmul]
    linarith [show (0 : ℝ) ≤ (if (ip + 1, jp) = q then 1 else 0) +
        (if (ip - 1, jp) = q then 1 else 0) +
        (if (ip, jp + 1) = q then 1 else 0) +
        (if (ip, jp - 1) = q then 1 else 0) by split_ifs <;> norm_num]
  have hoff_sum :
      (∑ q ∈ Finset.univ.erase p, |A p q|) =
        (c / h ^ 2) * ∑ q ∈ Finset.univ.erase p, (-periodicLaplacian2D M p q) := by
    calc (∑ q ∈ Finset.univ.erase p, |A p q|)
        = ∑ q ∈ Finset.univ.erase p,
            |-((c / h ^ 2) * (-periodicLaplacian2D M p q))| := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [hoff_val q (Finset.ne_of_mem_erase hq)]
      _ = ∑ q ∈ Finset.univ.erase p, (c / h ^ 2) * (-periodicLaplacian2D M p q) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [abs_neg, abs_of_nonneg]
            exact mul_nonneg (div_nonneg hc hh2.le)
              (neg_nonneg.mpr (hL_off_nonpos q (Finset.ne_of_mem_erase hq)))
      _ = (c / h ^ 2) * ∑ q ∈ Finset.univ.erase p, (-periodicLaplacian2D M p q) := by
            rw [Finset.mul_sum]
  have hsum_L_off : (∑ q ∈ Finset.univ.erase p, (-periodicLaplacian2D M p q)) =
      periodicLaplacian2D M p p := by
    have hsp := Finset.add_sum_erase Finset.univ (fun q ↦ periodicLaplacian2D M p q)
      (Finset.mem_univ p)
    rw [hL_row] at hsp
    simp only [Finset.sum_neg_distrib]
    linarith
  have hdiag_pos : 0 < A p p := by
    rw [hdiag_val]
    exact add_pos_of_pos_of_nonneg hlam (mul_nonneg (div_nonneg hc hh2.le) hdiag_L)
  rw [hoff_sum, hsum_L_off, abs_of_pos hdiag_pos, hdiag_val]
  linarith

end CoreMBPLemmas

end Papers.arxiv_2508_19965
