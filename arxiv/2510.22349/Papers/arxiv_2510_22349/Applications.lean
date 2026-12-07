module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.DelayedCharacteristic
public import Papers.arxiv_2510_22349.PiecewiseBootstrap

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 4: Applications — Delayed Logistic Nonclassical Model

Formalization of Section 4 (*Applications*, lines 1755–1988) of Barker, Dong, Luong, and Toan,
"Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`), establishing existence
of monotone traveling-wave profiles for
$c\phi'''(\xi) + D\phi''(\xi) - c\phi'(\xi) + \phi(\xi - r)(1 - \phi(\xi)) = 0$ (Eq. (4.2))
for all sufficiently small delays $r \ge 0$ whenever $c, D > 0$ and $\Delta_0(\lambda_*) < 0$ for
some $\lambda_* > 0$.

## Main declarations

* Model, `(C1)`–`(C3)`, and cubic roots: `delayedLogisticReaction`, `delayedLogisticProfileODE`,
  `delayedLogisticProfileODE_iff_profileODE`, `delayedLogistic_condC1`,
  `delayedLogisticReaction_lipschitzOn_Icc`, `delayedLogisticReaction_quasimonotone`,
  `delayedLogisticReactionClamped`, `delayedLogisticClamped_condC1`,
  `delayedLogisticClamped_condC2`, `delayedLogisticClamped_condC3`,
  `charPoly_beta_one_three_roots`.
* Quasi upper-solution (Lemma 4.5): `delayedLogisticUpper`,
  `delayedLogisticUpper_mem_gamma`, `delayedLogisticUpper_isQuasiUpperSolution`.
* Quasi lower-solution (Lemma 4.6): `delayedLogisticEps`, `delayedLogisticQ`, `xi1`,
  `delayedLogisticLower`, `delayedLogisticLower_nonneg`, `delayedLogisticLower_bounds`,
  `delayedLogisticLower_continuous`, `delayedLogisticLower_properties`.
* Traveling-wave existence (Corollary 4.7): `delayedLogistic_exists_travelingWave`,
  `delayedLogistic_exists_travelingWave_c4_D1`.

## Source correspondence

* Eq. (4.2) and `(C1)`–`(C3)` (lines 1766–1770, 1828–1839):
  `delayedLogisticReaction`, `delayedLogisticProfileODE`,
  `delayedLogisticProfileODE_iff_profileODE`, `delayedLogistic_condC1`,
  `delayedLogisticReaction_quasimonotone`, `delayedLogisticClamped_condC1`–`_condC3`.
* Lemma 4.5 (lines 1843–1919): `delayedLogisticUpper`,
  `delayedLogisticUpper_mem_gamma`, `delayedLogisticUpper_isQuasiUpperSolution`.
* Lemma 4.6 (lines 1921–1974): `xi1`, `delayedLogisticLower`,
  `delayedLogisticLower_properties`.
* Corollary 4.7 (lines 1978–1984): `delayedLogistic_exists_travelingWave`,
  `delayedLogistic_exists_travelingWave_c4_D1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 1. Delayed Logistic Reaction, `(C1)`–`(C3)`, and Cubic Roots for `β = 1` -/

section DelayedLogisticModel

/-- Delayed logistic reaction functional $f(\psi) = \psi(-\tau)(1 - \psi(0))$ on
$C([-\tau, 0], \mathbb{R})$. -/
@[expose] def delayedLogisticReaction (τ : ℝ) (hτ : 0 ≤ τ) (ψ : HistorySpace τ) : ℝ :=
  ψ ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩ * (1 - ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩)

/-- Definitional expansion of `delayedLogisticReaction`. -/
theorem delayedLogisticReaction_def (τ : ℝ) (hτ : 0 ≤ τ) (ψ : HistorySpace τ) :
    delayedLogisticReaction τ hτ ψ =
      ψ ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩ * (1 - ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩) :=
  rfl

/-- Pointwise evaluation of `delayedLogisticReaction`. -/
@[simp, grind =]
theorem delayedLogisticReaction_apply (τ : ℝ) (hτ : 0 ≤ τ) (ψ : HistorySpace τ) :
    delayedLogisticReaction τ hτ ψ =
      ψ ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩ * (1 - ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩) :=
  rfl

/-- Rescaled reaction of `delayedLogisticReaction` along a history segment evaluates to
$\phi(\xi - c\tau)(1 - \phi(\xi))$. -/
theorem scaledReaction_delayedLogisticReaction {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ξ : ℝ) :
    scaledReaction c hc hτ (delayedLogisticReaction τ hτ)
      (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) =
      ϕ (ξ - c * τ) * (1 - ϕ ξ) := by
  simp only [scaledReaction_apply, delayedLogisticReaction_apply, scaledHistory_apply,
    historySegment_apply, mul_zero, add_zero, mul_neg, sub_eq_add_neg]

/-- Traveling-wave profile ODE (Eq. (4.2)) for the delayed logistic model:
$c\phi'''(\xi) + D\phi''(\xi) - c\phi'(\xi) + \phi(\xi - r)(1 - \phi(\xi)) = 0$. -/
@[expose] def delayedLogisticProfileODE (c D r : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
    ϕ (ξ - r) * (1 - ϕ ξ) = 0

/-- Definitional expansion of `delayedLogisticProfileODE`. -/
theorem delayedLogisticProfileODE_def (c D r : ℝ) (ϕ : ℝ → ℝ) :
    delayedLogisticProfileODE c D r ϕ =
      (∀ ξ : ℝ, c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        ϕ (ξ - r) * (1 - ϕ ξ) = 0) :=
  rfl

/-- Pointwise evaluation of `delayedLogisticProfileODE`. -/
@[simp, grind =]
theorem delayedLogisticProfileODE_apply (c D r : ℝ) (ϕ : ℝ → ℝ) :
    delayedLogisticProfileODE c D r ϕ ↔
      ∀ ξ : ℝ, c * iteratedDeriv 3 ϕ ξ + D * iteratedDeriv 2 ϕ ξ - c * deriv ϕ ξ +
        ϕ (ξ - r) * (1 - ϕ ξ) = 0 :=
  Iff.rfl

/-- For $r = c\tau$ ($c > 0$, $\tau \ge 0$), `delayedLogisticProfileODE c D (c * τ) ϕ` is
equivalent to the abstract profile equation `profileODE` with `delayedLogisticReaction τ hτ`. -/
theorem delayedLogisticProfileODE_iff_profileODE {c D τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) :
    delayedLogisticProfileODE c D (c * τ) ϕ ↔
      profileODE c D hc hτ (delayedLogisticReaction τ hτ) ϕ hϕ := by
  rw [delayedLogisticProfileODE_apply, profileODE_iff]
  refine forall_congr' fun ξ ↦ ?_
  rw [scaledReaction_delayedLogisticReaction hc hτ ϕ hϕ ξ]

/-- Condition `(C1)` holds for `delayedLogisticReaction` with carrying capacity $K = 1$. -/
theorem delayedLogistic_condC1 {τ : ℝ} (hτ : 0 ≤ τ) :
    CondC1 hτ 1 (delayedLogisticReaction τ hτ) := by
  refine ⟨zero_lt_one, ?_, ?_, fun u hu0 hu1 ↦ ?_⟩
  · simp [delayedLogisticReaction]
  · simp [delayedLogisticReaction]
  · simp only [delayedLogisticReaction, ContinuousMap.const_apply]
    exact mul_pos hu0 (sub_pos.mpr hu1)

private lemma abs_logistic_sub_le (a₁ b₁ a₂ b₂ : ℝ)
    (hb₁ : 0 ≤ b₁ ∧ b₁ ≤ 1) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ 1) :
    |a₁ * (1 - b₁) - a₂ * (1 - b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hid : a₁ * (1 - b₁) - a₂ * (1 - b₂) = (a₁ - a₂) * (1 - b₁) - a₂ * (b₁ - b₂) := by ring
  have h1 : |1 - b₁| ≤ 1 := abs_le.2 ⟨by linarith [hb₁.2], by linarith [hb₁.1]⟩
  have h2 : |a₂| ≤ 1 := abs_le.2 ⟨by linarith [ha₂.1], ha₂.2⟩
  rw [hid]
  calc |(a₁ - a₂) * (1 - b₁) - a₂ * (b₁ - b₂)|
      ≤ |(a₁ - a₂) * (1 - b₁)| + |a₂ * (b₁ - b₂)| := abs_sub _ _
    _ = |a₁ - a₂| * |1 - b₁| + |a₂| * |b₁ - b₂| := by simp only [abs_mul]
    _ ≤ |a₁ - a₂| * 1 + 1 * |b₁ - b₂| := by gcongr
    _ = |a₁ - a₂| + |b₁ - b₂| := by ring

/-- `delayedLogisticReaction τ hτ` is Lipschitz with constant `2` on $C([-\tau, 0], [0, 1])$. -/
theorem delayedLogisticReaction_lipschitzOn_Icc {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ₁ ψ₂ : HistorySpace τ}
    (h₁ : ∀ s : Set.Icc (-τ) 0, 0 ≤ ψ₁ s ∧ ψ₁ s ≤ 1)
    (h₂ : ∀ s : Set.Icc (-τ) 0, 0 ≤ ψ₂ s ∧ ψ₂ s ≤ 1) :
    |delayedLogisticReaction τ hτ ψ₁ - delayedLogisticReaction τ hτ ψ₂| ≤ 2 * dist ψ₁ ψ₂ := by
  let sL : Set.Icc (-τ) 0 := ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩
  let sR : Set.Icc (-τ) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩
  have hd : ∀ s, |ψ₁ s - ψ₂ s| ≤ dist ψ₁ ψ₂ := fun s ↦ by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist s (f := ψ₁) (g := ψ₂)
  calc |delayedLogisticReaction τ hτ ψ₁ - delayedLogisticReaction τ hτ ψ₂|
      ≤ |ψ₁ sL - ψ₂ sL| + |ψ₁ sR - ψ₂ sR| :=
        abs_logistic_sub_le (ψ₁ sL) (ψ₁ sR) (ψ₂ sL) (ψ₂ sR) (h₁ sR) (h₂ sL)
    _ ≤ dist ψ₁ ψ₂ + dist ψ₁ ψ₂ := add_le_add (hd sL) (hd sR)
    _ = 2 * dist ψ₁ ψ₂ := by ring

/-- Quasi-monotonicity inequality of `(C2)` holds for `delayedLogisticReaction` for every
$\beta \ge 1$ (lines 1831–1839). -/
theorem delayedLogisticReaction_quasimonotone {c τ β : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    (hβ : 1 ≤ β) (φ ψ : HistorySpace (c * τ))
    (hord : ∀ s : Set.Icc (-(c * τ)) 0, 0 ≤ ψ s ∧ ψ s ≤ φ s ∧ φ s ≤ 1) :
    0 ≤ scaledReaction c hc hτ (delayedLogisticReaction τ hτ) φ -
      scaledReaction c hc hτ (delayedLogisticReaction τ hτ) ψ +
      β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
        ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩) := by
  let sL : Set.Icc (-(c * τ)) 0 := ⟨c * (-τ), ⟨by nlinarith, by nlinarith⟩⟩
  let sR : Set.Icc (-(c * τ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩
  have hL := hord sL
  have hR := hord sR
  have hid :
      scaledReaction c hc hτ (delayedLogisticReaction τ hτ) φ -
        scaledReaction c hc hτ (delayedLogisticReaction τ hτ) ψ +
        β * (φ sR - ψ sR) =
        (φ sL - ψ sL) * (1 - φ sR) + (β - ψ sL) * (φ sR - ψ sR) := by
    simp only [scaledReaction_apply, delayedLogisticReaction_apply, scaledHistory_apply, mul_zero,
      sL, sR]
    ring
  rw [hid]
  exact add_nonneg (mul_nonneg (by linarith [hL.2.1]) (by linarith [hR.2.2]))
    (mul_nonneg (by linarith [hL.2.1, hL.2.2, hβ]) (by linarith [hR.2.1]))

private lemma clamp_mem (x : ℝ) : 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clamp_of_mem {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : max 0 (min 1 x) = x := by
  simp [min_eq_right hx.2, hx.1]

private lemma abs_clamp_sub_le (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  rcases le_total x 1 with hx1 | hx1 <;> rcases le_total y 1 with hy1 | hy1 <;>
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hx1, hy1, hx0, hy0,
      show (0 : ℝ) ≤ 1 by norm_num] <;>
    rw [abs_le] <;> constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]

/-- Globally Lipschitz $[0, 1]$-clamped extension of `delayedLogisticReaction` agreeing with it on
all $[0, 1]$-valued histories. -/
@[expose] def delayedLogisticReactionClamped (τ : ℝ) (hτ : 0 ≤ τ) (ψ : HistorySpace τ) : ℝ :=
  max 0 (min 1 (ψ ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩)) *
    (1 - max 0 (min 1 (ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩)))

/-- Definitional expansion of `delayedLogisticReactionClamped`. -/
theorem delayedLogisticReactionClamped_def (τ : ℝ) (hτ : 0 ≤ τ) (ψ : HistorySpace τ) :
    delayedLogisticReactionClamped τ hτ ψ =
      max 0 (min 1 (ψ ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩)) *
        (1 - max 0 (min 1 (ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩))) :=
  rfl

/-- Pointwise evaluation of `delayedLogisticReactionClamped`. -/
@[simp, grind =]
theorem delayedLogisticReactionClamped_apply (τ : ℝ) (hτ : 0 ≤ τ) (ψ : HistorySpace τ) :
    delayedLogisticReactionClamped τ hτ ψ =
      max 0 (min 1 (ψ ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩)) *
        (1 - max 0 (min 1 (ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩))) :=
  rfl

/-- `delayedLogisticReactionClamped` agrees with `delayedLogisticReaction` on $[0, 1]$-valued
histories. -/
theorem delayedLogisticReactionClamped_eq_of_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ)
    {ψ : HistorySpace τ} (hψ : ∀ s : Set.Icc (-τ) 0, 0 ≤ ψ s ∧ ψ s ≤ 1) :
    delayedLogisticReactionClamped τ hτ ψ = delayedLogisticReaction τ hτ ψ := by
  simp only [delayedLogisticReactionClamped, delayedLogisticReaction, clamp_of_mem (hψ _)]

private lemma scaledReaction_clamped_eq_of_bounds {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) (hbd : ∀ x : ℝ, 0 ≤ ϕ x ∧ ϕ x ≤ 1) (ξ : ℝ) :
    scaledReaction c hc hτ (delayedLogisticReactionClamped τ hτ)
      (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) =
      scaledReaction c hc hτ (delayedLogisticReaction τ hτ)
        (historySegment (c * τ) (mul_nonneg hc.le hτ) ϕ hϕ ξ) :=
  delayedLogisticReactionClamped_eq_of_mem_Icc hτ fun _ ↦ hbd _

/-- Condition `(C1)` holds for `delayedLogisticReactionClamped` with $K = 1$. -/
theorem delayedLogisticClamped_condC1 {τ : ℝ} (hτ : 0 ≤ τ) :
    CondC1 hτ 1 (delayedLogisticReactionClamped τ hτ) := by
  refine ⟨zero_lt_one, by simp [delayedLogisticReactionClamped],
    by simp [delayedLogisticReactionClamped], fun u hu0 hu1 ↦ ?_⟩
  rw [delayedLogisticReactionClamped_eq_of_mem_Icc hτ (fun _ ↦ ⟨hu0.le, hu1.le⟩)]
  exact (delayedLogistic_condC1 hτ).2.2.2 u hu0 hu1

/-- Condition `(C2)` holds for `delayedLogisticReactionClamped` with $K = 1$ and every
$\beta \ge 1$. -/
theorem delayedLogisticClamped_condC2 {c τ β : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hβ : 1 ≤ β) :
    CondC2 c hc hτ 1 β (delayedLogisticReactionClamped τ hτ) := by
  refine ⟨⟨2, by norm_num, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩,
    zero_lt_one.trans_le hβ, fun φ ψ hord ↦ ?_⟩
  · let sL : Set.Icc (-τ) 0 := ⟨-τ, left_mem_Icc.2 (neg_nonpos.2 hτ)⟩
    let sR : Set.Icc (-τ) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 hτ)⟩
    have hp : ∀ s, |max 0 (min 1 (ψ₁ s)) - max 0 (min 1 (ψ₂ s))| ≤ dist ψ₁ ψ₂ := fun s ↦
      (abs_clamp_sub_le _ _).trans
        (by simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist s (f := ψ₁) (g := ψ₂))
    have hsub := (abs_logistic_sub_le _ _ _ _ (clamp_mem (ψ₁ sR)) (clamp_mem (ψ₂ sL))).trans
      (add_le_add (hp sL) (hp sR))
    simpa [Real.dist_eq, delayedLogisticReactionClamped, sL, sR, two_mul] using hsub
  · have hφ : ∀ s : Set.Icc (-τ) 0,
        0 ≤ scaledHistory c hc φ s ∧ scaledHistory c hc φ s ≤ 1 := fun s ↦
      ⟨(hord _).1.trans (hord _).2.1, (hord _).2.2⟩
    have hψ : ∀ s : Set.Icc (-τ) 0,
        0 ≤ scaledHistory c hc ψ s ∧ scaledHistory c hc ψ s ≤ 1 := fun s ↦
      ⟨(hord _).1, (hord _).2.1.trans (hord _).2.2⟩
    have h1 := delayedLogisticReactionClamped_eq_of_mem_Icc hτ hφ
    have h2 := delayedLogisticReactionClamped_eq_of_mem_Icc hτ hψ
    have hqm := delayedLogisticReaction_quasimonotone hc hτ hβ φ ψ hord
    rw [scaledReaction_apply, scaledReaction_apply]
    dsimp [delayedLogisticReactionClamped, delayedLogisticReaction] at h1 h2 ⊢
    rw [h1, h2]
    exact hqm

/-- Condition `(C3)` holds for `delayedLogisticReactionClamped` with $K = 1$ and every
$\beta \ge 1$. -/
theorem delayedLogisticClamped_condC3 {c τ β : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hβ : 1 ≤ β) :
    CondC3 c hc hτ 1 β (delayedLogisticReactionClamped τ hτ) :=
  condC3_of_condC1_condC2 hc hτ (delayedLogisticClamped_condC1 hτ)
    (delayedLogisticClamped_condC2 hc hτ hβ)

/-- For $\beta = 1$, whenever $c > 0$, $D > 0$, and $\Delta_0(\lambda_*) < 0$ for some
$\lambda_* > 0$, the characteristic polynomial $\Delta(\lambda) = c\lambda^3 + D\lambda^2 -
c\lambda - 1$ admits three distinct real roots $\lambda_1 < \lambda_2 < 0 < \lambda_3$. -/
theorem charPoly_beta_one_three_roots {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ lam₁ lam₂ lam₃ : ℝ,
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D 1 (lam₁ : ℂ) = 0 ∧
      charPoly c D 1 (lam₂ : ℂ) = 0 ∧
      charPoly c D 1 (lam₃ : ℂ) = 0 := by
  let s : ℝ := Real.sqrt (D ^ 2 + 3 * c ^ 2)
  let μ_pos : ℝ := (-D + s) / (3 * c)
  let μ_neg : ℝ := (-D - s) / (3 * c)
  have hs_sq : s ^ 2 = D ^ 2 + 3 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hμ_neg : μ_neg < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hmin_neg : charPolyZeroReal c D μ_pos < 0 :=
    (charPolyZero_has_neg_at_min_iff hc hD).mp hneg
  have hsum1 : μ_neg + μ_pos = -2 * D / (3 * c) := by dsimp [μ_neg, μ_pos]; ring
  have hprod1 : μ_neg * μ_pos = -1 / 3 := by
    have h : μ_neg * μ_pos = (D ^ 2 - s ^ 2) / (9 * c ^ 2) := by dsimp [μ_neg, μ_pos]; ring
    rw [h, hs_sq]; have hc0 : c ≠ 0 := hc.ne'; field_simp; ring
  have hsum_id : charPolyReal c D 1 μ_neg + charPolyZeroReal c D μ_pos =
      (4 * D ^ 3 + 18 * c ^ 2 * D) / (27 * c ^ 2) := by
    have hpoly : charPolyReal c D 1 μ_neg + charPolyZeroReal c D μ_pos =
        c * ((μ_neg + μ_pos) * ((μ_neg + μ_pos) ^ 2 - 3 * (μ_neg * μ_pos))) +
          D * ((μ_neg + μ_pos) ^ 2 - 2 * (μ_neg * μ_pos)) - c * (μ_neg + μ_pos) := by
      rw [charPolyReal_apply, charPolyZeroReal_apply]; ring
    rw [hpoly, hsum1, hprod1]; have hc0 : c ≠ 0 := hc.ne'; field_simp; ring
  have hμ_neg_pos : 0 < charPolyReal c D 1 μ_neg := by
    have : 0 < charPolyReal c D 1 μ_neg + charPolyZeroReal c D μ_pos := by rw [hsum_id]; positivity
    linarith
  have h0_neg : charPolyReal c D 1 0 < 0 := by rw [charPolyReal_apply]; norm_num
  have hcont : Continuous (charPolyReal c D 1) := by
    rw [show charPolyReal c D 1 = fun x : ℝ ↦ c * x ^ 3 + D * x ^ 2 - c * x - 1 from
      funext (charPolyReal_apply c D 1)]
    fun_prop
  obtain ⟨L, hL_lt, hL_neg⟩ : ∃ L : ℝ, L < μ_neg ∧ charPolyReal c D 1 L < 0 := by
    let L : ℝ := -(2 + 2 * D / c + 1 / c)
    have hs_lt : s < D + 2 * c := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ D + 2 * c)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hcL : c * L = -(2 * c + 2 * D + 1) := by dsimp [L]; field_simp
    have hL2 : (2 : ℝ) ≤ -L := by
      have : 0 ≤ 2 * D / c + 1 / c := by positivity
      dsimp [L]; linarith
    have hprod : L ^ 2 * (c * L + D) ≤ 4 * (c * L + D) :=
      mul_le_mul_of_nonpos_right (by nlinarith) (by linarith)
    refine ⟨L, ?_, ?_⟩
    · dsimp [μ_neg]; rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [charPolyReal_apply]; linarith
  obtain ⟨R, hR_pos, hR_pos_val⟩ : ∃ R : ℝ, 0 < R ∧ 0 < charPolyReal c D 1 R := by
    let R : ℝ := max 2 ((D + c + 1) / c + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hRc : D + c + 1 < c * R :=
      (div_lt_iff₀' hc).1 (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    have hsq3 : 3 ≤ R ^ 2 - 1 := by nlinarith
    refine ⟨R, by linarith, ?_⟩
    have : 3 * (D + c + 1) ≤ c * R * (R ^ 2 - 1) := by nlinarith
    have : 0 ≤ D * R ^ 2 := by positivity
    rw [charPolyReal_apply]; linarith
  obtain ⟨lam₁, h1, hr1⟩ :=
    intermediate_value_Ioo hL_lt.le hcont.continuousOn ⟨hL_neg, hμ_neg_pos⟩
  obtain ⟨lam₂, h2, hr2⟩ :=
    intermediate_value_Ioo' hμ_neg.le hcont.continuousOn ⟨h0_neg, hμ_neg_pos⟩
  obtain ⟨lam₃, h3, hr3⟩ :=
    intermediate_value_Ioo hR_pos.le hcont.continuousOn ⟨h0_neg, hR_pos_val⟩
  exact ⟨lam₁, lam₂, lam₃, h1.2.trans h2.1, h2.2, h3.1,
    by rw [charPoly_ofReal, hr1, Complex.ofReal_zero],
    by rw [charPoly_ofReal, hr2, Complex.ofReal_zero],
    by rw [charPoly_ofReal, hr3, Complex.ofReal_zero]⟩

end DelayedLogisticModel

/-! ### 2. Piecewise Single-Corner Helper and Quasi Upper-Solution (Lemma 4.5) -/

section QuasiUpperSolution

private lemma exp_add_split (a b x : ℝ) :
    Real.exp ((a + b) * x) = Real.exp (b * x) * Real.exp (a * x) := by
  rw [← Real.exp_add]; ring_nf

private lemma exp_mul_sub (a x r : ℝ) :
    Real.exp (a * (x - r)) = Real.exp (a * x) * Real.exp (-a * r) := by
  rw [← Real.exp_add]; ring_nf

private lemma iteratedDeriv_exp_const_mul (α : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (α * t)) x = α ^ n * Real.exp (α * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun t : ℝ ↦ Real.exp (α * t)) = fun t ↦ α * Real.exp (α * t) :=
      funext fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp.deriv
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih]; ring

private lemma contDiff_exp_const_mul (α : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ Real.exp (α * t)) :=
  ContDiff.exp (contDiff_const.mul contDiff_id)

private lemma acOnInterval_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  hf.continuous.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (contDiff_one_iff_deriv.mp hf).2.continuousOn.intervalIntegrable

private lemma bddAbove_abs_of_le {ι : Type*} (g : ι → ℝ) (C : ℝ)
    (h : ∀ i : ι, |g i| ≤ C) : BddAbove (Set.range fun i : ι ↦ ‖g i‖) :=
  ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using h i⟩

private lemma iteratedDeriv_eq_on_open {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ s, f x = g x) (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  induction n generalizing f g with
  | zero => simpa using hfg x hx
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact @ih (deriv f) (deriv g) fun y hy ↦
      Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (hs.mem_nhds hy) fun z hz ↦ hfg z hz)

private lemma contDiff_iteratedDeriv_of_contDiff4 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 2 (iteratedDeriv 2 f) ∧ ContDiff ℝ 1 (iteratedDeriv 3 f) := by
  have h2 : ContDiff ℝ 2 (iteratedDeriv 2 f) := by
    have h := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp
      ((contDiff_succ_iff_deriv (n := (3 : ℕ))).mp hf).2.2).2.2
    have hfn : deriv (deriv f) = iteratedDeriv 2 f := funext fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [hfn] at h
  have h3 : ContDiff ℝ 1 (iteratedDeriv 3 f) := by
    have h := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp h2).2.2
    rwa [← iteratedDeriv_succ (n := 2)] at h
  exact ⟨h2, h3⟩

private abbrev SingleCornerData (ϕ : ℝ → ℝ) (t₀ ddL ddR : ℝ) : Prop :=
  let t : Fin 1 → ℝ := ![t₀]
  MemBCk 1 ϕ ∧
    StrictMono t ∧
    ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ Set.range t} ∧
    (∀ a b : ℝ, Disjoint (uIcc a b) (Set.range t) →
      AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b) ∧
    BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 2 ϕ x.1‖) ∧
    BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range t} ↦ ‖iteratedDeriv 3 ϕ x.1‖) ∧
    (∀ i : Fin 1, Filter.Tendsto (iteratedDeriv 2 ϕ)
      (nhdsWithin (t i) (Set.Iio (t i))) (nhds ((fun _ : Fin 1 ↦ ddL) i))) ∧
    (∀ i : Fin 1, Filter.Tendsto (iteratedDeriv 2 ϕ)
      (nhdsWithin (t i) (Set.Ioi (t i))) (nhds ((fun _ : Fin 1 ↦ ddR) i)))

private lemma singleCorner_piecewise_props {t₀ : ℝ} {fL fR : ℝ → ℝ}
    (hcdL : ContDiff ℝ 4 fL) (hcdR : ContDiff ℝ 4 fR)
    (hval0 : fL t₀ = fR t₀) (hder0 : deriv fL t₀ = deriv fR t₀)
    {C0 C1 C2 C3 : ℝ}
    (hb0 : ∀ x : ℝ, |(if x < t₀ then fL x else fR x)| ≤ C0)
    (hb1 : ∀ x : ℝ, |(if x < t₀ then deriv fL x else deriv fR x)| ≤ C1)
    (hb2L : ∀ x : ℝ, x < t₀ → |iteratedDeriv 2 fL x| ≤ C2)
    (hb2R : ∀ x : ℝ, t₀ < x → |iteratedDeriv 2 fR x| ≤ C2)
    (hb3L : ∀ x : ℝ, x < t₀ → |iteratedDeriv 3 fL x| ≤ C3)
    (hb3R : ∀ x : ℝ, t₀ < x → |iteratedDeriv 3 fR x| ≤ C3) :
    let ϕ : ℝ → ℝ := fun x ↦ if x < t₀ then fL x else fR x
    (∀ x : ℝ, HasDerivAt ϕ (if x < t₀ then deriv fL x else deriv fR x) x) ∧
      SingleCornerData ϕ t₀ (iteratedDeriv 2 fL t₀) (iteratedDeriv 2 fR t₀) := by
  intro ϕ
  have hrange : Set.range (![t₀] : Fin 1 → ℝ) = {t₀} := by ext x; simp
  have hEqL : ∀ y ∈ Set.Iio t₀, ϕ y = fL y := fun y hy ↦ by simp [ϕ, Set.mem_Iio.mp hy]
  have hEqR : ∀ y ∈ Set.Ioi t₀, ϕ y = fR y := fun y hy ↦ by
    simp [ϕ, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy))]
  have hdL : ∀ x : ℝ, HasDerivAt fL (deriv fL x) x := fun x ↦
    (hcdL.differentiable (by norm_num) x).hasDerivAt
  have hdR : ∀ x : ℝ, HasDerivAt fR (deriv fR x) x := fun x ↦
    (hcdR.differentiable (by norm_num) x).hasDerivAt
  have hhas : ∀ x : ℝ, HasDerivAt ϕ (if x < t₀ then deriv fL x else deriv fR x) x := by
    intro x
    rcases lt_trichotomy x t₀ with hlt | rfl | hgt
    · rw [ite_eq_left hlt]
      exact (hdL x).congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hlt) hEqL)
    · rw [ite_eq_right (lt_irrefl x)]
      have hL0 : HasDerivWithinAt ϕ (deriv fR x) (Set.Iio x) x := by
        rw [← hder0]
        exact (hdL x).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.Eventually.mono self_mem_nhdsWithin hEqL) (by dsimp [ϕ]; simp [hval0])
      have hR0 : HasDerivWithinAt ϕ (deriv fR x) (Set.Ici x) x :=
        (hdR x).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.Eventually.mono self_mem_nhdsWithin fun y hy ↦ by
            simp [ϕ, not_lt.mpr (Set.mem_Ici.mp hy)]) (by dsimp [ϕ]; simp)
      simpa [Set.Iio_union_Ici, hasDerivWithinAt_univ] using hL0.union hR0
    · rw [ite_eq_right (not_lt.mpr hgt.le)]
      exact (hdR x).congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hgt) hEqR)
  have hderiv_eq : deriv ϕ = fun x : ℝ ↦ if x < t₀ then deriv fL x else deriv fR x :=
    funext fun x ↦ (hhas x).deriv
  have hd_cont : Continuous (deriv ϕ) := by
    rw [hderiv_eq]
    refine Continuous.if (fun x hx ↦ ?_) (contDiff_one_iff_deriv.mp (hcdL.of_le (by norm_num))).2
      (contDiff_one_iff_deriv.mp (hcdR.of_le (by norm_num))).2
    change x ∈ frontier (Set.Iio t₀) at hx
    rw [frontier_Iio, Set.mem_singleton_iff] at hx; subst hx; exact hder0
  have h1 : MemBCk 1 ϕ := by
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hhas x).differentiableAt, hd_cont⟩, fun j hj ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact bddAbove_abs_of_le _ C0 fun x ↦ by simpa [iteratedDeriv_zero] using hb0 x
    · exact bddAbove_abs_of_le _ C1 fun x ↦ by simpa [iteratedDeriv_one, hderiv_eq] using hb1 x
  have hcd3 : ContDiffOn ℝ 3 ϕ {x : ℝ | x ∉ Set.range (![t₀] : Fin 1 → ℝ)} := by
    intro x hx
    rcases lt_or_gt_of_ne (by simpa [hrange] using hx : x ≠ t₀) with hlt | hgt
    · exact ((hcdL.of_le (by norm_num)).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hlt) hEqL)).contDiffWithinAt
    · exact ((hcdR.of_le (by norm_num)).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) hEqR)).contDiffWithinAt
  obtain ⟨hcd2L, hcd3L⟩ := contDiff_iteratedDeriv_of_contDiff4 hcdL
  obtain ⟨hcd2R, hcd3R⟩ := contDiff_iteratedDeriv_of_contDiff4 hcdR
  have hac : ∀ a b : ℝ, Disjoint (uIcc a b) (Set.range (![t₀] : Fin 1 → ℝ)) →
      AbsolutelyContinuousOnInterval (iteratedDeriv 2 ϕ) a b ∧
        AbsolutelyContinuousOnInterval (iteratedDeriv 3 ϕ) a b := by
    intro a b hdisj
    rw [hrange, Set.disjoint_singleton_right] at hdisj
    have hcases : (∀ x ∈ uIcc a b, x < t₀) ∨ (∀ x ∈ uIcc a b, t₀ < x) := by
      rcases lt_or_gt_of_ne (fun h : min a b = t₀ ↦ hdisj (h ▸ ⟨le_rfl, min_le_max⟩)) with
        hmin | hmin
      · left; intro x hx; by_contra hge; push Not at hge; exact hdisj ⟨hmin.le, hge.trans hx.2⟩
      · right; intro x hx; exact hmin.trans_le hx.1
    rcases hcases with hL | hR
    · exact ⟨(acOnInterval_of_contDiff (hcd2L.of_le (by norm_num)) a b).congr fun x hx ↦
          (iteratedDeriv_eq_on_open isOpen_Iio hEqL 2 (hL x hx)).symm,
        (acOnInterval_of_contDiff hcd3L a b).congr fun x hx ↦
          (iteratedDeriv_eq_on_open isOpen_Iio hEqL 3 (hL x hx)).symm⟩
    · exact ⟨(acOnInterval_of_contDiff (hcd2R.of_le (by norm_num)) a b).congr fun x hx ↦
          (iteratedDeriv_eq_on_open isOpen_Ioi hEqR 2 (hR x hx)).symm,
        (acOnInterval_of_contDiff hcd3R a b).congr fun x hx ↦
          (iteratedDeriv_eq_on_open isOpen_Ioi hEqR 3 (hR x hx)).symm⟩
  have hbdd : ∀ (n : ℕ) (C : ℝ), (∀ x : ℝ, x < t₀ → |iteratedDeriv n fL x| ≤ C) →
      (∀ x : ℝ, t₀ < x → |iteratedDeriv n fR x| ≤ C) →
      BddAbove (Set.range fun x : {x : ℝ // x ∉ Set.range (![t₀] : Fin 1 → ℝ)} ↦
        ‖iteratedDeriv n ϕ x.1‖) := by
    intro n C hL hR
    refine bddAbove_abs_of_le _ C fun x ↦ ?_
    rcases lt_or_gt_of_ne (by simpa [hrange] using x.2 : x.1 ≠ t₀) with hlt | hgt
    · rw [iteratedDeriv_eq_on_open isOpen_Iio hEqL n hlt]; exact hL x.1 hlt
    · rw [iteratedDeriv_eq_on_open isOpen_Ioi hEqR n hgt]; exact hR x.1 hgt
  refine ⟨hhas, h1, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne, hcd3, hac,
    hbdd 2 C2 hb2L hb2R, hbdd 3 C3 hb3L hb3R, ?_, ?_⟩
  · intro i; fin_cases i
    exact Filter.Tendsto.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦
      (iteratedDeriv_eq_on_open isOpen_Iio hEqL 2 hx).symm) hcd2L.continuous.continuousWithinAt
  · intro i; fin_cases i
    exact Filter.Tendsto.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦
      (iteratedDeriv_eq_on_open isOpen_Ioi hEqR 2 hx).symm) hcd2R.continuous.continuousWithinAt

/-- Quasi upper-solution $\overline{\phi}(\xi)$ for the delayed logistic model:
$\overline{\phi}(\xi) = \frac{1}{2}e^{\eta_1\xi}$ for $\xi < 0$ and
$\overline{\phi}(\xi) = 1 - \frac{1}{2}e^{-\eta_1\xi}$ for $\xi \ge 0$, where
$\eta_1 = \mathrm{delayRootPos}_1(c, D, r)$. -/
@[expose] def delayedLogisticUpper (c D r : ℝ) (ξ : ℝ) : ℝ :=
  if ξ < 0 then (1 / 2) * Real.exp (delayRootPos₁ c D r * ξ)
  else 1 - (1 / 2) * Real.exp (-delayRootPos₁ c D r * ξ)

/-- Definitional expansion of `delayedLogisticUpper`. -/
theorem delayedLogisticUpper_def (c D r : ℝ) (ξ : ℝ) :
    delayedLogisticUpper c D r ξ =
      if ξ < 0 then (1 / 2) * Real.exp (delayRootPos₁ c D r * ξ)
      else 1 - (1 / 2) * Real.exp (-delayRootPos₁ c D r * ξ) :=
  rfl

/-- Pointwise evaluation of `delayedLogisticUpper`. -/
@[simp, grind =]
theorem delayedLogisticUpper_apply (c D r : ℝ) (ξ : ℝ) :
    delayedLogisticUpper c D r ξ =
      if ξ < 0 then (1 / 2) * Real.exp (delayRootPos₁ c D r * ξ)
      else 1 - (1 / 2) * Real.exp (-delayRootPos₁ c D r * ξ) :=
  rfl

private lemma upper_branch_derivs (η : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (1 / 2) * Real.exp (η * t)) x =
      (1 / 2) * η ^ n * Real.exp (η * x) ∧
    iteratedDeriv n (fun t : ℝ ↦ 1 - (1 / 2) * Real.exp (-η * t)) x =
      -(1 / 2) * (-η) ^ n * Real.exp (-η * x) := by
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]; ring
  · have hsub : (fun t : ℝ ↦ 1 - (1 / 2) * Real.exp (-η * t)) =
        (fun _ : ℝ ↦ (1 : ℝ)) - fun t : ℝ ↦ (1 / 2) * Real.exp (-η * t) := rfl
    have hc0 : iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
      cases n with | zero => omega | succ k => simp [iteratedDeriv_succ']
    rw [hsub, iteratedDeriv_sub contDiff_const.contDiffAt
      (contDiff_const.mul (contDiff_exp_const_mul (-η) n)).contDiffAt,
      hc0, zero_sub, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]; ring

private lemma delayedLogisticUpper_cornerData {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    let η : ℝ := delayRootPos₁ c D r
    (∀ x : ℝ, HasDerivAt (delayedLogisticUpper c D r)
      (if x < 0 then (1 / 2) * η * Real.exp (η * x) else (1 / 2) * η * Real.exp (-η * x)) x) ∧
      SingleCornerData (delayedLogisticUpper c D r) 0 ((1 / 2) * η ^ 2) (-(1 / 2) * η ^ 2) ∧
      (∀ i : Fin 1,
        (fun _ : Fin 1 ↦ -(1 / 2) * η ^ 2) i ≤ (fun _ : Fin 1 ↦ (1 / 2) * η ^ 2) i) := by
  let η : ℝ := delayRootPos₁ c D r
  have hη : 0 < η := (charDelay_pos_roots_spec hc hD hr hneg).1
  let fL : ℝ → ℝ := fun x ↦ (1 / 2) * Real.exp (η * x)
  let fR : ℝ → ℝ := fun x ↦ 1 - (1 / 2) * Real.exp (-η * x)
  have hd1L : ∀ x : ℝ, deriv fL x = (1 / 2) * η * Real.exp (η * x) := fun x ↦ by
    dsimp [fL]; rw [← iteratedDeriv_one]; simpa [pow_one] using (upper_branch_derivs η 1 le_rfl x).1
  have hd1R : ∀ x : ℝ, deriv fR x = (1 / 2) * η * Real.exp (-η * x) := fun x ↦ by
    dsimp [fR]; rw [← iteratedDeriv_one]
    simpa [pow_one, mul_neg, neg_mul, neg_neg] using (upper_branch_derivs η 1 le_rfl x).2
  have hexpL : ∀ x : ℝ, x < 0 → Real.exp (η * x) ≤ 1 := fun x hx ↦
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexpR : ∀ x : ℝ, 0 ≤ x → Real.exp (-η * x) ≤ 1 := fun x hx ↦
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hsc := singleCorner_piecewise_props (t₀ := 0) (fL := fL) (fR := fR)
    (C0 := 1) (C1 := (1 / 2) * η) (C2 := (1 / 2) * η ^ 2) (C3 := (1 / 2) * η ^ 3)
    (contDiff_const.mul (contDiff_exp_const_mul η 4))
    (contDiff_const.sub (contDiff_const.mul (contDiff_exp_const_mul (-η) 4)))
    (by simp [fL, fR]; ring) (by rw [hd1L, hd1R]; simp)
    (fun x ↦ by
      split_ifs with hx
      · have := hexpL x hx; dsimp [fL]; rw [abs_of_nonneg (by positivity)]; linarith
      · push Not at hx; have := Real.exp_pos (-η * x); have := hexpR x hx
        dsimp [fR]; rw [abs_of_nonneg (by linarith)]; linarith)
    (fun x ↦ by
      rw [hd1L, hd1R]; split_ifs with hx
      · have := hexpL x hx; rw [abs_of_nonneg (by positivity)]; nlinarith
      · push Not at hx; have := hexpR x hx; rw [abs_of_nonneg (by positivity)]; nlinarith)
    (fun x hlt ↦ by
      dsimp [fL]; rw [(upper_branch_derivs η 2 (by norm_num) x).1]
      have := hexpL x hlt; rw [abs_of_nonneg (by positivity)]; nlinarith)
    (fun x hgt ↦ by
      dsimp [fR]; rw [(upper_branch_derivs η 2 (by norm_num) x).2]
      have := hexpR x hgt.le; rw [abs_of_nonpos (by nlinarith [Real.exp_pos (-η * x)])]; nlinarith)
    (fun x hlt ↦ by
      dsimp [fL]; rw [(upper_branch_derivs η 3 (by norm_num) x).1]
      have := hexpL x hlt; rw [abs_of_nonneg (by positivity)]; nlinarith [pow_pos hη 3])
    (fun x hgt ↦ by
      dsimp [fR]; rw [(upper_branch_derivs η 3 (by norm_num) x).2]
      have := hexpR x hgt.le
      have hid : -(1 / 2) * (-η) ^ 3 * Real.exp (-η * x) =
          (1 / 2) * η ^ 3 * Real.exp (-η * x) := by ring
      rw [hid, abs_of_nonneg (by positivity)]; nlinarith [pow_pos hη 3])
  have hddL0 : iteratedDeriv 2 fL 0 = (1 / 2) * η ^ 2 := by
    dsimp [fL]; rw [(upper_branch_derivs η 2 (by norm_num) 0).1]; simp
  have hddR0 : iteratedDeriv 2 fR 0 = -(1 / 2) * η ^ 2 := by
    dsimp [fR]; rw [(upper_branch_derivs η 2 (by norm_num) 0).2]; simp
  have hup_eq : (fun x : ℝ ↦ if x < 0 then fL x else fR x) = delayedLogisticUpper c D r :=
    funext fun x ↦ by simp [delayedLogisticUpper, fL, fR, η]
  rw [hddL0, hddR0] at hsc
  exact ⟨fun x ↦ by rw [← hup_eq]; simpa [hd1L, hd1R, η] using hsc.1 x, hup_eq ▸ hsc.2,
    fun i ↦ by fin_cases i; dsimp; nlinarith [sq_nonneg η]⟩

/-- Membership of the quasi upper-solution $\overline{\phi}$ in $\Gamma$:
`delayedLogisticUpper c D r ∈ Gamma 1`. -/
theorem delayedLogisticUpper_mem_gamma {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    delayedLogisticUpper c D r ∈ Gamma 1 := by
  let η : ℝ := delayRootPos₁ c D r
  have hη : 0 < η := (charDelay_pos_roots_spec hc hD hr hneg).1
  obtain ⟨hhas, h1, _⟩ := delayedLogisticUpper_cornerData hc hD hr hneg
  refine ⟨h1.1.1.continuous,
    monotone_of_deriv_nonneg (h1.1.1.differentiable one_ne_zero) fun ξ ↦ ?_, ?_, ?_⟩
  · rw [(hhas ξ).deriv]; split_ifs <;> positivity
  · refine Filter.Tendsto.congr' (f₁ := fun ξ : ℝ ↦ (1 / 2) * Real.exp (η * ξ))
      (Filter.eventually_of_mem (eventually_lt_atBot (0 : ℝ)) fun ξ (hξ : ξ < 0) ↦ by
        simp only [delayedLogisticUpper, hξ, ↓reduceIte, η]) ?_
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hη)).const_mul (1 / 2 : ℝ)
  · refine Filter.Tendsto.congr' (f₁ := fun ξ : ℝ ↦ 1 - (1 / 2) * Real.exp (-η * ξ))
      (Filter.eventually_of_mem (eventually_ge_atTop (0 : ℝ)) fun ξ (hξ : 0 ≤ ξ) ↦ by
        simp only [delayedLogisticUpper, not_lt.mpr hξ, ↓reduceIte, η]) ?_
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hη))
    simpa using tendsto_const_nhds.sub (hexp.const_mul (1 / 2 : ℝ))

private lemma delayedLogisticUpper_ineq {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0)
    (hg_le : 1 - 2 * D * delayRootPos₁ c D r ^ 2 - Real.exp (-delayRootPos₁ c D r * r) ≤ 0)
    (ξ : ℝ) (hξ : ξ ∉ Set.range (![0] : Fin 1 → ℝ)) :
    c * iteratedDeriv 3 (delayedLogisticUpper c D r) ξ +
      D * iteratedDeriv 2 (delayedLogisticUpper c D r) ξ -
      c * deriv (delayedLogisticUpper c D r) ξ +
      delayedLogisticUpper c D r (ξ - r) * (1 - delayedLogisticUpper c D r ξ) ≤ 0 := by
  have hspec := charDelay_pos_roots_spec hc hD hr hneg
  let η : ℝ := delayRootPos₁ c D r
  have hη : 0 < η := hspec.1
  have hroot : c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r) = 0 := hspec.2.2.2.1
  have hgam := delayedLogisticUpper_mem_gamma hc hD hr hneg
  obtain ⟨hhas, _⟩ := delayedLogisticUpper_cornerData hc hD hr hneg
  rcases lt_or_gt_of_ne (by simpa using hξ : ξ ≠ 0) with hlt | hgt
  · have hξr : ξ - r < 0 := by linarith
    have hevL : ∀ y ∈ Set.Iio (0 : ℝ),
        delayedLogisticUpper c D r y = (1 / 2) * Real.exp (η * y) := fun y hy ↦ by
      simp [delayedLogisticUpper, Set.mem_Iio.mp hy, η]
    rw [iteratedDeriv_eq_on_open isOpen_Iio hevL 3 hlt,
      iteratedDeriv_eq_on_open isOpen_Iio hevL 2 hlt,
      (upper_branch_derivs η 3 (by norm_num) ξ).1, (upper_branch_derivs η 2 (by norm_num) ξ).1,
      (hhas ξ).deriv]
    simp only [hξr, hlt, ↓reduceIte, delayedLogisticUpper_apply, exp_mul_sub]
    have hid :
        c * ((1 / 2) * η ^ 3 * Real.exp (η * ξ)) +
          D * ((1 / 2) * η ^ 2 * Real.exp (η * ξ)) -
          c * ((1 / 2) * η * Real.exp (η * ξ)) +
          (1 / 2) * (Real.exp (η * ξ) * Real.exp (-η * r)) *
            (1 - (1 / 2) * Real.exp (delayRootPos₁ c D r * ξ)) =
          (1 / 2) * Real.exp (η * ξ) *
            (c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r)) -
            (1 / 4) * Real.exp (η * ξ) ^ 2 * Real.exp (-η * r) := by dsimp [η]; ring
    rw [hid, hroot, mul_zero, zero_sub]
    exact neg_nonpos.2 (by positivity)
  · have h1u : 1 - delayedLogisticUpper c D r ξ = (1 / 2) * Real.exp (-η * ξ) := by
      simp [delayedLogisticUpper, not_lt.mpr hgt.le, η]
    have hreact : delayedLogisticUpper c D r (ξ - r) * (1 - delayedLogisticUpper c D r ξ) ≤
        (1 / 2) * Real.exp (-η * ξ) := by
      rw [h1u]; exact mul_le_of_le_one_left (by positivity) (mem_gamma_bounds hgam (ξ - r)).2
    have hevR : ∀ y ∈ Set.Ioi (0 : ℝ),
        delayedLogisticUpper c D r y = 1 - (1 / 2) * Real.exp (-η * y) := fun y hy ↦ by
      simp [delayedLogisticUpper, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy)), η]
    rw [iteratedDeriv_eq_on_open isOpen_Ioi hevR 3 hgt,
      iteratedDeriv_eq_on_open isOpen_Ioi hevR 2 hgt,
      (upper_branch_derivs η 3 (by norm_num) ξ).2, (upper_branch_derivs η 2 (by norm_num) ξ).2,
      (hhas ξ).deriv]
    simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hid :
        c * (-(1 / 2) * (-η) ^ 3 * Real.exp (-η * ξ)) +
          D * (-(1 / 2) * (-η) ^ 2 * Real.exp (-η * ξ)) -
          c * ((1 / 2) * η * Real.exp (-η * ξ)) +
          (1 / 2) * Real.exp (-η * ξ) =
          (1 / 2) * Real.exp (-η * ξ) *
            ((c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r)) +
              (1 - 2 * D * η ^ 2 - Real.exp (-η * r))) := by ring
    have hlin_le : c * (-(1 / 2) * (-η) ^ 3 * Real.exp (-η * ξ)) +
        D * (-(1 / 2) * (-η) ^ 2 * Real.exp (-η * ξ)) -
        c * ((1 / 2) * η * Real.exp (-η * ξ)) +
        delayedLogisticUpper c D r (ξ - r) * (1 - delayedLogisticUpper c D r ξ) ≤
        (1 / 2) * Real.exp (-η * ξ) *
          ((c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r)) +
            (1 - 2 * D * η ^ 2 - Real.exp (-η * r))) := by linarith
    rw [hroot, zero_add] at hlin_le
    exact hlin_le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg_le)

end QuasiUpperSolution

/-! ### 3. Quasi Lower-Solution and Lemma 4.6 -/

section QuasiLowerSolution

/-- Spectral shift $\varepsilon = \min(\lambda_1 / 2, (\lambda_2 - \lambda_1) / 2)$ used in the
quasi lower-solution $\underline{\phi}$. -/
@[expose] def delayedLogisticEps (c D : ℝ) : ℝ :=
  min (nonDelayRootPos₁ c D / 2) ((nonDelayRootPos₂ c D - nonDelayRootPos₁ c D) / 2)

/-- Amplitude parameter $q = \max(1, -1 / \Delta_0(\lambda_1 + \varepsilon))$ used in the quasi
lower-solution $\underline{\phi}$. -/
@[expose] def delayedLogisticQ (c D : ℝ) : ℝ :=
  max 1 (-1 / charPolyZeroReal c D (nonDelayRootPos₁ c D + delayedLogisticEps c D))

/-- Truncation point $\xi_1(r) = \frac{1}{\varepsilon}\ln\frac{\eta_1(r)}{q(\eta_1(r) +
\varepsilon)} < 0$ where the quasi lower-solution $\underline{\phi}$ attains slope $0$. -/
@[expose] def xi1 (c D r : ℝ) : ℝ :=
  (1 / delayedLogisticEps c D) *
    Real.log (delayRootPos₁ c D r /
      (delayedLogisticQ c D * (delayRootPos₁ c D r + delayedLogisticEps c D)))

/-- Quasi lower-solution $\underline{\phi}(\xi)$ for the delayed logistic model:
$\underline{\phi}(\xi) = \frac{1}{2}(1 - q e^{\varepsilon\xi})e^{\eta_1\xi}$ for $\xi < \xi_1$
and constant $d_1 := \underline{\phi}(\xi_1)$ for $\xi \ge \xi_1$. -/
@[expose] def delayedLogisticLower (c D r : ℝ) (ξ : ℝ) : ℝ :=
  if ξ < xi1 c D r then
    (1 / 2) * (1 - delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * ξ)) *
      Real.exp (delayRootPos₁ c D r * ξ)
  else
    (1 / 2) * (1 - delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * xi1 c D r)) *
      Real.exp (delayRootPos₁ c D r * xi1 c D r)

/-- Definitional expansion of `delayedLogisticLower`. -/
theorem delayedLogisticLower_def (c D r : ℝ) (ξ : ℝ) :
    delayedLogisticLower c D r ξ =
      if ξ < xi1 c D r then
        (1 / 2) * (1 - delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * ξ)) *
          Real.exp (delayRootPos₁ c D r * ξ)
      else
        (1 / 2) * (1 - delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * xi1 c D r)) *
          Real.exp (delayRootPos₁ c D r * xi1 c D r) :=
  rfl

/-- Pointwise evaluation of `delayedLogisticLower`. -/
@[simp, grind =]
theorem delayedLogisticLower_apply (c D r : ℝ) (ξ : ℝ) :
    delayedLogisticLower c D r ξ =
      if ξ < xi1 c D r then
        (1 / 2) * (1 - delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * ξ)) *
          Real.exp (delayRootPos₁ c D r * ξ)
      else
        (1 / 2) * (1 - delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * xi1 c D r)) *
          Real.exp (delayRootPos₁ c D r * xi1 c D r) :=
  rfl

private lemma delayedLogisticEps_spec {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    0 < delayedLogisticEps c D ∧
      delayedLogisticEps c D < nonDelayRootPos₁ c D ∧
      nonDelayRootPos₁ c D + delayedLogisticEps c D < nonDelayRootPos₂ c D ∧
      charPolyZeroReal c D (nonDelayRootPos₁ c D + delayedLogisticEps c D) < 0 := by
  have hn1 := nonDelayRootPos₁_pos hc hD hneg
  have hn12 := nonDelayRootPos₁_lt_pos₂ hc hD hneg
  have hε_pos : 0 < delayedLogisticEps c D := lt_min (by linarith) (by linarith)
  have hε_lt1 : delayedLogisticEps c D < nonDelayRootPos₁ c D :=
    (min_le_left _ _).trans_lt (by linarith)
  have hε_lt2 : nonDelayRootPos₁ c D + delayedLogisticEps c D < nonDelayRootPos₂ c D := by
    have := min_le_right (nonDelayRootPos₁ c D / 2)
      ((nonDelayRootPos₂ c D - nonDelayRootPos₁ c D) / 2)
    dsimp [delayedLogisticEps] at *; linarith
  exact ⟨hε_pos, hε_lt1, hε_lt2,
    charPolyZeroReal_neg_between_roots hc hD hneg (by linarith) hε_lt2⟩

private lemma delayedLogistic_smallDelay_exists {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      1 - 2 * D * delayRootPos₁ c D r ^ 2 - Real.exp (-delayRootPos₁ c D r * r) < 0 ∧
      delayedLogisticEps c D < delayRootPos₁ c D r ∧
      charDelayReal c D r (delayRootPos₁ c D r + delayedLogisticEps c D) <
        charPolyZeroReal c D (nonDelayRootPos₁ c D + delayedLogisticEps c D) / 2 := by
  let g : ℝ → ℝ := fun r ↦ 1 - 2 * D * delayRootPos₁ c D r ^ 2 -
    Real.exp (-delayRootPos₁ c D r * r)
  have hlim_g : Filter.Tendsto g (nhdsWithin 0 (Set.Ici 0))
      (nhds (1 - 2 * D * nonDelayRootPos₁ c D ^ 2 - Real.exp (-nonDelayRootPos₁ c D * 0))) :=
    (tendsto_const_nhds.sub (((tendsto_delayRootPos₁ hc hD hneg).pow 2).const_mul (2 * D))).sub
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_delayRootPos₁ hc hD hneg).neg.mul
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))
  have hlim_g_neg : 1 - 2 * D * nonDelayRootPos₁ c D ^ 2 -
      Real.exp (-nonDelayRootPos₁ c D * 0) < 0 := by
    have hn1 := nonDelayRootPos₁_pos hc hD hneg
    simp only [mul_zero, Real.exp_zero]; nlinarith [sq_pos_of_pos hn1]
  obtain ⟨_, hε_lt1, _, hΔ0_neg⟩ := delayedLogisticEps_spec hc hD hneg
  let ε : ℝ := delayedLogisticEps c D
  have hev_all := (hlim_g.eventually_lt tendsto_const_nhds hlim_g_neg).and
    ((tendsto_const_nhds.eventually_lt (tendsto_delayRootPos₁ hc hD hneg) hε_lt1).and
      ((tendsto_charDelayReal_between_roots hc hD hneg ε).eventually_lt
        (tendsto_const_nhds (x := charPolyZeroReal c D (nonDelayRootPos₁ c D + ε) / 2))
        (by linarith)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev_all
  exact ⟨δ / 2, half_pos hδ_pos, fun r hr ↦
    hδ_ball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2]) hr.1⟩

/-- Lemma 4.5: for $c > 0$, $D > 0$, and $\Delta_0(\lambda_*) < 0$ for some
$\lambda_* > 0$, there exists $r_{\sup} > 0$ such that for all $r \in [0, r_{\sup}]$,
`delayedLogisticUpper c D r` is a quasi upper-solution with single corner $t = [0]$, positive
second-derivative jump $\overline{\phi}''(0^-) - \overline{\phi}''(0^+) = \eta_1(r)^2 > 0$, and
$F(\overline{\phi}) \le \overline{\phi}$ on $\mathbb{R}$. -/
theorem delayedLogisticUpper_isQuasiUpperSolution {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ r_sup > (0 : ℝ), ∀ r (hr : r ∈ Set.Icc (0 : ℝ) r_sup),
      let hτ : 0 ≤ r / c := div_nonneg hr.1 hc.le
      let hC3 := delayedLogisticClamped_condC3 hc hτ le_rfl
      IsQuasiUpperSolution c D hc hτ (delayedLogisticReaction (r / c) hτ)
        (delayedLogisticUpper c D r) ∧
      IsQuasiUpperSolution c D hc hτ (delayedLogisticReactionClamped (r / c) hτ)
        (delayedLogisticUpper c D r) ∧
      (∀ ξ : ℝ,
        F_op c D 1 hc hD zero_lt_one hτ 1 (delayedLogisticReactionClamped (r / c) hτ) hC3
          (delayedLogisticUpper c D r) (delayedLogisticUpper_mem_gamma hc hD hr.1 hneg).1
          (mem_gamma_bounds (delayedLogisticUpper_mem_gamma hc hD hr.1 hneg)) ξ ≤
          delayedLogisticUpper c D r ξ) := by
  obtain ⟨r_sup, hr_sup, hsmall⟩ := delayedLogistic_smallDelay_exists hc hD hneg
  obtain ⟨lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ :=
    charPoly_beta_one_three_roots hc hD hneg
  refine ⟨r_sup, hr_sup, fun r hr ↦ ?_⟩
  obtain ⟨hg_neg, _, _⟩ := hsmall r hr
  have hτ : 0 ≤ r / c := div_nonneg hr.1 hc.le
  have hcr : c * (r / c) = r := mul_div_cancel₀ r hc.ne'
  have hgam := delayedLogisticUpper_mem_gamma hc hD hr.1 hneg
  obtain ⟨_, ⟨h1, ht, hcd, hac, hb2, hb3, hddL, hddR⟩, hjump⟩ :=
    delayedLogisticUpper_cornerData hc hD hr.1 hneg
  have hineq_un : ∀ ξ : ℝ, ξ ∉ Set.range (![0] : Fin 1 → ℝ) →
      c * iteratedDeriv 3 (delayedLogisticUpper c D r) ξ +
        D * iteratedDeriv 2 (delayedLogisticUpper c D r) ξ -
        c * deriv (delayedLogisticUpper c D r) ξ +
        scaledReaction c hc hτ (delayedLogisticReaction (r / c) hτ)
          (historySegment (c * (r / c)) (mul_nonneg hc.le hτ)
            (delayedLogisticUpper c D r) hgam.1 ξ) ≤ 0 := fun ξ hξ ↦ by
    rw [scaledReaction_delayedLogisticReaction, hcr]
    exact delayedLogisticUpper_ineq hc hD hr.1 hneg hg_neg.le ξ hξ
  have hineq_cl : ∀ ξ : ℝ, ξ ∉ Set.range (![0] : Fin 1 → ℝ) →
      c * iteratedDeriv 3 (delayedLogisticUpper c D r) ξ +
        D * iteratedDeriv 2 (delayedLogisticUpper c D r) ξ -
        c * deriv (delayedLogisticUpper c D r) ξ +
        scaledReaction c hc hτ (delayedLogisticReactionClamped (r / c) hτ)
          (historySegment (c * (r / c)) (mul_nonneg hc.le hτ)
            (delayedLogisticUpper c D r) hgam.1 ξ) ≤ 0 := fun ξ hξ ↦ by
    rw [scaledReaction_clamped_eq_of_bounds hc hτ hgam.1 (mem_gamma_bounds hgam)]
    exact hineq_un ξ hξ
  exact ⟨⟨h1, 1, ![0], ht, hcd, hac, hb2, hb3, hineq_un⟩,
    ⟨h1, 1, ![0], ht, hcd, hac, hb2, hb3, hineq_cl⟩,
    quasiUpperSolution_imp_F_le hc hD zero_lt_one hτ
      (delayedLogisticClamped_condC2 hc hτ le_rfl) (delayedLogisticClamped_condC3 hc hτ le_rfl)
      h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ h1 (mem_gamma_bounds hgam) ht hcd hb2 hb3 hddL hddR hjump hineq_cl⟩

private lemma xi1_props {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    xi1 c D r < 0 ∧
      delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * xi1 c D r) =
        delayRootPos₁ c D r / (delayRootPos₁ c D r + delayedLogisticEps c D) ∧
      delayedLogisticQ c D * (delayRootPos₁ c D r + delayedLogisticEps c D) *
        Real.exp (delayedLogisticEps c D * xi1 c D r) = delayRootPos₁ c D r := by
  obtain ⟨hε_pos, _, _, _⟩ := delayedLogisticEps_spec hc hD hneg
  have hη : 0 < delayRootPos₁ c D r := (charDelay_pos_roots_spec hc hD hr hneg).1
  have hq : 1 ≤ delayedLogisticQ c D := le_max_left _ _
  let arg : ℝ := delayRootPos₁ c D r /
    (delayedLogisticQ c D * (delayRootPos₁ c D r + delayedLogisticEps c D))
  have hden_pos : 0 < delayedLogisticQ c D * (delayRootPos₁ c D r + delayedLogisticEps c D) := by
    positivity
  have harg_pos : 0 < arg := div_pos hη hden_pos
  have hxi_neg : xi1 c D r < 0 := mul_neg_of_pos_of_neg (div_pos one_pos hε_pos)
    (Real.log_neg harg_pos (by rw [div_lt_one hden_pos]; nlinarith))
  have hexp_eq : Real.exp (delayedLogisticEps c D * xi1 c D r) = arg := by
    rw [show delayedLogisticEps c D * xi1 c D r = Real.log arg by
      dsimp [xi1, arg]; field_simp [hε_pos.ne'], Real.exp_log harg_pos]
  have hq_eq : delayedLogisticQ c D * Real.exp (delayedLogisticEps c D * xi1 c D r) =
      delayRootPos₁ c D r / (delayRootPos₁ c D r + delayedLogisticEps c D) := by
    rw [hexp_eq]; dsimp [arg]
    field_simp [(by positivity : delayedLogisticQ c D ≠ 0),
      (by positivity : delayRootPos₁ c D r + delayedLogisticEps c D ≠ 0)]
  refine ⟨hxi_neg, hq_eq, ?_⟩
  rw [mul_right_comm, hq_eq, div_mul_cancel₀ _ (by positivity)]

private lemma lower_branch_derivs (η ε q : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (1 / 2) * Real.exp (η * t) - (q / 2) * Real.exp ((η + ε) * t)) x =
      (1 / 2) * η ^ n * Real.exp (η * x) -
        (q / 2) * (η + ε) ^ n * Real.exp ((η + ε) * x) := by
  have hsub :
      (fun t : ℝ ↦ (1 / 2) * Real.exp (η * t) - (q / 2) * Real.exp ((η + ε) * t)) =
        (fun t : ℝ ↦ (1 / 2) * Real.exp (η * t)) -
          fun t : ℝ ↦ (q / 2) * Real.exp ((η + ε) * t) := rfl
  rw [hsub, iteratedDeriv_sub (contDiff_const.mul (contDiff_exp_const_mul η n)).contDiffAt
    (contDiff_const.mul (contDiff_exp_const_mul (η + ε) n)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_const_mul, iteratedDeriv_exp_const_mul]; ring

private lemma abs_sub_exp_le {A B α β x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : x < 0) :
    |A * Real.exp (α * x) - B * Real.exp (β * x)| ≤ A + B := by
  have h1 : Real.exp (α * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (β * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc |A * Real.exp (α * x) - B * Real.exp (β * x)|
      ≤ |A * Real.exp (α * x)| + |B * Real.exp (β * x)| := abs_sub _ _
    _ = A * Real.exp (α * x) + B * Real.exp (β * x) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ A * 1 + B * 1 := by gcongr
    _ = A + B := by ring

private lemma delayedLogisticLower_cornerData {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    let η : ℝ := delayRootPos₁ c D r
    let ε : ℝ := delayedLogisticEps c D
    let q : ℝ := delayedLogisticQ c D
    (∀ x : ℝ, HasDerivAt (delayedLogisticLower c D r)
      (if x < xi1 c D r then
        (1 / 2) * Real.exp (η * x) * (η - q * (η + ε) * Real.exp (ε * x))
       else 0) x) ∧
      SingleCornerData (delayedLogisticLower c D r) (xi1 c D r)
        (-(1 / 2) * ε * η * Real.exp (η * xi1 c D r)) 0 ∧
      (∀ i : Fin 1,
        (fun _ : Fin 1 ↦ -(1 / 2) * ε * η * Real.exp (η * xi1 c D r)) i ≤
          (fun _ : Fin 1 ↦ (0 : ℝ)) i) ∧
      (∃ d₁ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 / 2 ∧
        (∀ x : ℝ, 0 ≤ delayedLogisticLower c D r x ∧ delayedLogisticLower c D r x ≤ d₁) ∧
        (∀ x : ℝ, delayedLogisticLower c D r x ≤ delayedLogisticUpper c D r x) ∧
        Filter.Tendsto (delayedLogisticLower c D r) Filter.atTop (nhds d₁)) := by
  obtain ⟨hε_pos, _, _, _⟩ := delayedLogisticEps_spec hc hD hneg
  obtain ⟨hxi_neg, hq_eq, hq_mul⟩ := xi1_props hc hD hr hneg
  let η : ℝ := delayRootPos₁ c D r
  let ε : ℝ := delayedLogisticEps c D
  let q : ℝ := delayedLogisticQ c D
  have hη : 0 < η := (charDelay_pos_roots_spec hc hD hr hneg).1
  have hε : 0 < ε := hε_pos
  have hq : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  let d₁ : ℝ := (1 / 2) * (1 - q * Real.exp (ε * xi1 c D r)) * Real.exp (η * xi1 c D r)
  have hd₁_eq : d₁ = (1 / 2) * (ε / (η + ε)) * Real.exp (η * xi1 c D r) := by
    have h1 : q * Real.exp (ε * xi1 c D r) = η / (η + ε) := hq_eq
    dsimp [d₁]; rw [h1]; field_simp [(by positivity : η + ε ≠ 0)]; ring
  have hd₁_pos : 0 < d₁ := by rw [hd₁_eq]; positivity
  have hd₁_half : d₁ ≤ 1 / 2 := by
    rw [hd₁_eq]
    have : ε / (η + ε) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have : Real.exp (η * xi1 c D r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (η * xi1 c D r)]
  let fL : ℝ → ℝ := fun x ↦ (1 / 2) * Real.exp (η * x) - (q / 2) * Real.exp ((η + ε) * x)
  let fR : ℝ → ℝ := fun _ ↦ d₁
  have hfL_eq : ∀ x : ℝ, (1 / 2) * (1 - q * Real.exp (ε * x)) * Real.exp (η * x) = fL x :=
    fun x ↦ by dsimp [fL]; rw [exp_add_split]; ring
  have hlow_eq : delayedLogisticLower c D r = fun x : ℝ ↦ if x < xi1 c D r then fL x else fR x :=
    funext fun x ↦ by
      dsimp [delayedLogisticLower, fR, d₁]; split_ifs with hx
      · exact hfL_eq x
      · rfl
  have hd1L : ∀ x : ℝ, deriv fL x =
      (1 / 2) * Real.exp (η * x) * (η - q * (η + ε) * Real.exp (ε * x)) := fun x ↦ by
    have h1 := lower_branch_derivs η ε q 1 x
    rw [iteratedDeriv_one, exp_add_split] at h1; rw [h1]; ring
  have hd1R : ∀ x : ℝ, deriv fR x = 0 := fun _ ↦ deriv_const _ _
  have hcdL : ContDiff ℝ 4 fL :=
    (contDiff_const.mul (contDiff_exp_const_mul η 4)).sub
      (contDiff_const.mul (contDiff_exp_const_mul (η + ε) 4))
  have hfac_nonneg : ∀ y : ℝ, y ≤ xi1 c D r → 0 ≤ η - q * (η + ε) * Real.exp (ε * y) := by
    intro y hy
    have : Real.exp (ε * y) ≤ Real.exp (ε * xi1 c D r) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [hq_mul, show 0 ≤ q * (η + ε) by positivity]
  have hd_nonneg : ∀ x : ℝ, 0 ≤ (if x < xi1 c D r then deriv fL x else deriv fR x) := by
    intro x; rw [hd1L, hd1R]; split_ifs with hx
    · have := hfac_nonneg x hx.le; positivity
    · exact le_rfl
  have hval_bounds : ∀ x : ℝ,
      0 ≤ (if x < xi1 c D r then fL x else fR x) ∧
        (if x < xi1 c D r then fL x else fR x) ≤ d₁ := by
    intro x; have h1 : q * Real.exp (ε * xi1 c D r) = η / (η + ε) := hq_eq
    have : η / (η + ε) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    split_ifs with hx
    · refine ⟨?_, ?_⟩
      · rw [← hfL_eq]
        have : q * Real.exp (ε * x) ≤ q * Real.exp (ε * xi1 c D r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        have : 0 ≤ 1 - q * Real.exp (ε * x) := by linarith
        positivity
      · have hmonoOn : MonotoneOn fL (Set.Iic (xi1 c D r)) :=
          monotoneOn_of_deriv_nonneg (convex_Iic _) hcdL.continuous.continuousOn
            (fun y _ ↦ (hcdL.differentiable (by norm_num) y).differentiableWithinAt) fun y hy ↦ by
              rw [interior_Iic] at hy; rw [hd1L]; have := hfac_nonneg y hy.le; positivity
        exact (hmonoOn hx.le (le_refl _) hx.le).trans_eq (hfL_eq _).symm
    · exact ⟨hd₁_pos.le, le_refl _⟩
  have hderivB : ∀ (n : ℕ) (x : ℝ), x < xi1 c D r →
      |iteratedDeriv n fL x| ≤ (1 / 2) * η ^ n + (q / 2) * (η + ε) ^ n := fun n x hlt ↦ by
    dsimp [fL]; rw [lower_branch_derivs]
    exact abs_sub_exp_le (by positivity) (by positivity) hη.le (by positivity) (hlt.trans hxi_neg)
  have hsc := singleCorner_piecewise_props (t₀ := xi1 c D r) (fL := fL) (fR := fR)
    (C0 := 1) (C1 := η / 2)
    (C2 := (1 / 2) * η ^ 2 + (q / 2) * (η + ε) ^ 2)
    (C3 := (1 / 2) * η ^ 3 + (q / 2) * (η + ε) ^ 3)
    hcdL contDiff_const
    (by rw [← hfL_eq]) (by rw [hd1L, hd1R]; simp; linarith [hq_mul])
    (fun x ↦ by
      rw [abs_of_nonneg (hval_bounds x).1]
      exact (hval_bounds x).2.trans (hd₁_half.trans (by norm_num)))
    (fun x ↦ by
      rw [abs_of_nonneg (hd_nonneg x), hd1L, hd1R]; split_ifs with hx
      · have : Real.exp (η * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.trans hxi_neg])
        have : η - q * (η + ε) * Real.exp (ε * x) ≤ η := by
          have : 0 ≤ q * (η + ε) * Real.exp (ε * x) := by positivity
          linarith
        nlinarith [Real.exp_pos (η * x)]
      · positivity)
    (hderivB 2) (fun _ _ ↦ by
      dsimp [fR]; simp only [iteratedDeriv_succ', deriv_const', iteratedDeriv_zero, abs_zero]
      positivity)
    (hderivB 3) (fun _ _ ↦ by
      dsimp [fR]; simp only [iteratedDeriv_succ', deriv_const', iteratedDeriv_zero, abs_zero]
      positivity)
  have hddL_val : iteratedDeriv 2 fL (xi1 c D r) = -(1 / 2) * ε * η * Real.exp (η * xi1 c D r) := by
    dsimp [fL]; rw [lower_branch_derivs, exp_add_split]
    calc (1 / 2) * η ^ 2 * Real.exp (η * xi1 c D r) -
            (q / 2) * (η + ε) ^ 2 * (Real.exp (ε * xi1 c D r) * Real.exp (η * xi1 c D r))
        = (1 / 2) * η ^ 2 * Real.exp (η * xi1 c D r) -
            (1 / 2) * (q * (η + ε) * Real.exp (ε * xi1 c D r)) * (η + ε) *
              Real.exp (η * xi1 c D r) := by ring
      _ = -(1 / 2) * ε * η * Real.exp (η * xi1 c D r) := by rw [hq_mul]; ring
  have hddR_val : iteratedDeriv 2 fR (xi1 c D r) = 0 := by dsimp [fR]; simp [iteratedDeriv_succ']
  rw [hddL_val, hddR_val, ← hlow_eq] at hsc
  simp only [← congrFun hlow_eq] at hval_bounds
  have hle_up : ∀ x : ℝ, delayedLogisticLower c D r x ≤ delayedLogisticUpper c D r x := by
    intro x
    by_cases hx1 : x < xi1 c D r
    · simp only [delayedLogisticLower, delayedLogisticUpper, hx1, hx1.trans hxi_neg, ↓reduceIte]
      have : 0 ≤ q * Real.exp (ε * x) := by positivity
      nlinarith [Real.exp_pos (η * x)]
    · by_cases hx0 : x < 0
      · have hd₁_b : d₁ ≤ (1 / 2) * Real.exp (η * xi1 c D r) := by
          rw [hd₁_eq]; have : ε / (η + ε) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          nlinarith [Real.exp_pos (η * xi1 c D r)]
        have hexp_m : (1 / 2) * Real.exp (η * xi1 c D r) ≤ (1 / 2) * Real.exp (η * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [not_lt.mp hx1]))
            (by norm_num)
        simp only [delayedLogisticUpper, hx0, ↓reduceIte]
        exact (hval_bounds x).2.trans (hd₁_b.trans hexp_m)
      · simp only [delayedLogisticUpper, hx0, ↓reduceIte]
        have : Real.exp (-η * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [not_lt.mp hx0])
        exact (hval_bounds x).2.trans (by linarith)
  have hlim : Filter.Tendsto (delayedLogisticLower c D r) Filter.atTop (nhds d₁) := by
    have hev : delayedLogisticLower c D r =ᶠ[Filter.atTop] fun _ : ℝ ↦ d₁ :=
      Filter.Eventually.mono (eventually_ge_atTop (xi1 c D r)) fun x hx ↦ by
        dsimp [delayedLogisticLower, d₁, η, ε, q]; exact ite_eq_right (not_lt.mpr hx)
    exact Filter.Tendsto.congr' hev.symm tendsto_const_nhds
  refine ⟨fun x ↦ by simpa [delayedLogisticLower, hd1L, hd1R, η, ε, q] using hsc.1 x, hsc.2, ?_,
    d₁, hd₁_pos, hd₁_half, hval_bounds, hle_up, hlim⟩
  intro i; fin_cases i; dsimp only
  have hpos : 0 < (1 / 2) * ε * η * Real.exp (η * xi1 c D r) := by positivity
  linarith

/-- Nonnegativity `0 ≤ delayedLogisticLower c D r ξ` for `r ≥ 0`. -/
theorem delayedLogisticLower_nonneg {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) (ξ : ℝ) :
    0 ≤ delayedLogisticLower c D r ξ := by
  obtain ⟨_, _, _, _, _, _, hbd, _⟩ := delayedLogisticLower_cornerData hc hD hr hneg
  exact (hbd ξ).1

/-- Pointwise bounds `0 ≤ delayedLogisticLower c D r ξ ≤ 1` for `r ≥ 0`. -/
theorem delayedLogisticLower_bounds {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) (ξ : ℝ) :
    0 ≤ delayedLogisticLower c D r ξ ∧ delayedLogisticLower c D r ξ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, hbd, hle_up, _⟩ := delayedLogisticLower_cornerData hc hD hr hneg
  exact ⟨(hbd ξ).1,
    (hle_up ξ).trans (mem_gamma_bounds (delayedLogisticUpper_mem_gamma hc hD hr hneg) ξ).2⟩

/-- Continuity of `delayedLogisticLower c D r` for `r ≥ 0`. -/
theorem delayedLogisticLower_continuous {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    Continuous (delayedLogisticLower c D r) :=
  (delayedLogisticLower_cornerData hc hD hr hneg).2.1.1.1.continuous

private lemma delayedLogisticLower_ineq {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0)
    (hε_le : delayedLogisticEps c D ≤ delayRootPos₁ c D r)
    (hneg_delay : charDelayReal c D r (delayRootPos₁ c D r + delayedLogisticEps c D) ≤
      charPolyZeroReal c D (nonDelayRootPos₁ c D + delayedLogisticEps c D) / 2)
    (ξ : ℝ) (hξ : ξ ∉ Set.range (![xi1 c D r] : Fin 1 → ℝ)) :
    0 ≤ c * iteratedDeriv 3 (delayedLogisticLower c D r) ξ +
      D * iteratedDeriv 2 (delayedLogisticLower c D r) ξ -
      c * deriv (delayedLogisticLower c D r) ξ +
      delayedLogisticLower c D r (ξ - r) * (1 - delayedLogisticLower c D r ξ) := by
  obtain ⟨hε_pos, _, _, hΔ0_neg⟩ := delayedLogisticEps_spec hc hD hneg
  obtain ⟨hxi_neg, _, hq_mul⟩ := xi1_props hc hD hr hneg
  have hspec := charDelay_pos_roots_spec hc hD hr hneg
  let η : ℝ := delayRootPos₁ c D r
  let ε : ℝ := delayedLogisticEps c D
  let q : ℝ := delayedLogisticQ c D
  have hη : 0 < η := hspec.1
  have hε : 0 < ε := hε_pos
  have hq : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  have hroot : c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r) = 0 := hspec.2.2.2.1
  have hq_ge : -1 / charPolyZeroReal c D (nonDelayRootPos₁ c D + ε) ≤ q := le_max_right _ _
  obtain ⟨hhas, h1, _⟩ := delayedLogisticLower_cornerData hc hD hr hneg
  have hmono : Monotone (delayedLogisticLower c D r) :=
    monotone_of_deriv_nonneg (h1.1.1.differentiable one_ne_zero) fun x ↦ by
      rw [(hhas x).deriv]; split_ifs with hx
      · have : Real.exp (ε * x) ≤ Real.exp (ε * xi1 c D r) := Real.exp_le_exp.mpr (by nlinarith)
        have : 0 ≤ η - q * (η + ε) * Real.exp (ε * x) := by
          nlinarith [hq_mul, show 0 ≤ q * (η + ε) by positivity]
        positivity
      · exact le_rfl
  rcases lt_or_gt_of_ne (by simpa using hξ : ξ ≠ xi1 c D r) with hlt | hgt
  · have hξr : ξ - r < xi1 c D r := by linarith
    have hexp_fn : ∀ x : ℝ, (1 / 2) * (1 - q * Real.exp (ε * x)) * Real.exp (η * x) =
        (1 / 2) * Real.exp (η * x) - (q / 2) * Real.exp ((η + ε) * x) :=
      fun x ↦ by rw [exp_add_split]; ring
    have hv_ξ : delayedLogisticLower c D r ξ =
        (1 / 2) * Real.exp (η * ξ) - (q / 2) * Real.exp ((η + ε) * ξ) := by
      simp only [delayedLogisticLower, hlt, ↓reduceIte, η, ε, q]; exact hexp_fn ξ
    have hv_ξr : delayedLogisticLower c D r (ξ - r) =
        (1 / 2) * Real.exp (η * ξ) * Real.exp (-η * r) -
          (q / 2) * Real.exp ((η + ε) * ξ) * Real.exp (-(η + ε) * r) := by
      simp only [delayedLogisticLower, hξr, ↓reduceIte, η, ε, q]
      rw [hexp_fn (ξ - r), exp_mul_sub, exp_mul_sub]; ring
    have hξ_neg : ξ < 0 := hlt.trans hxi_neg
    have hv_nonneg : 0 ≤ delayedLogisticLower c D r ξ :=
      delayedLogisticLower_nonneg hc hD hr hneg ξ
    have hv_sq_le : delayedLogisticLower c D r ξ ^ 2 ≤ (1 / 4) * Real.exp ((η + ε) * ξ) := by
      have hle : delayedLogisticLower c D r ξ ≤ (1 / 2) * Real.exp (η * ξ) := by
        rw [hv_ξ]; exact sub_le_self _ (by positivity)
      have hexp_le : Real.exp (2 * η * ξ) ≤ Real.exp ((η + ε) * ξ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc delayedLogisticLower c D r ξ ^ 2 ≤ ((1 / 2) * Real.exp (η * ξ)) ^ 2 :=
            pow_le_pow_left₀ hv_nonneg hle 2
        _ = (1 / 4) * Real.exp (2 * η * ξ) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 / 4) * Real.exp ((η + ε) * ξ) := by gcongr
    have hmono_prod : delayedLogisticLower c D r (ξ - r) * delayedLogisticLower c D r ξ ≤
        delayedLogisticLower c D r ξ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hmono (sub_le_self ξ hr)) hv_nonneg
    have hprod_le : delayedLogisticLower c D r (ξ - r) * delayedLogisticLower c D r ξ ≤
        (1 / 4) * Real.exp ((η + ε) * ξ) := hmono_prod.trans hv_sq_le
    have hevL : ∀ y ∈ Set.Iio (xi1 c D r), delayedLogisticLower c D r y =
        (1 / 2) * Real.exp (η * y) - (q / 2) * Real.exp ((η + ε) * y) := fun y hy ↦ by
      simp only [delayedLogisticLower, Set.mem_Iio.mp hy, ↓reduceIte, η, ε, q]; exact hexp_fn y
    rw [iteratedDeriv_eq_on_open isOpen_Iio hevL 3 hlt,
      iteratedDeriv_eq_on_open isOpen_Iio hevL 2 hlt,
      lower_branch_derivs η ε q 3 ξ, lower_branch_derivs η ε q 2 ξ, (hhas ξ).deriv]
    simp only [hlt, ↓reduceIte, exp_add_split]
    have hlin_id :
        c * ((1 / 2) * η ^ 3 * Real.exp (η * ξ) -
          (q / 2) * (η + ε) ^ 3 * (Real.exp (ε * ξ) * Real.exp (η * ξ))) +
        D * ((1 / 2) * η ^ 2 * Real.exp (η * ξ) -
          (q / 2) * (η + ε) ^ 2 * (Real.exp (ε * ξ) * Real.exp (η * ξ))) -
        c * ((1 / 2) * Real.exp (η * ξ) * (η - q * (η + ε) * Real.exp (ε * ξ))) +
        delayedLogisticLower c D r (ξ - r) - (1 / 4) * (Real.exp (ε * ξ) * Real.exp (η * ξ)) =
        (1 / 2) * Real.exp (η * ξ) * (c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r)) +
          (1 / 2) * Real.exp ((η + ε) * ξ) *
            (-q * charDelayReal c D r (η + ε) - 1 / 2) := by
      rw [hv_ξr, exp_add_split, charDelayReal_apply]; dsimp only [η, ε, q]; ring
    have hq_sign : 0 ≤ -q * charDelayReal c D r (η + ε) - 1 / 2 := by
      have hΔ0_pos : 0 < -charPolyZeroReal c D (nonDelayRootPos₁ c D + ε) := neg_pos.mpr hΔ0_neg
      have hq_prod : 1 ≤ q * (-charPolyZeroReal c D (nonDelayRootPos₁ c D + ε)) := by
        rw [show -1 / charPolyZeroReal c D (nonDelayRootPos₁ c D + ε) =
            1 / (-charPolyZeroReal c D (nonDelayRootPos₁ c D + ε)) by ring] at hq_ge
        exact (div_le_iff₀ hΔ0_pos).1 hq_ge
      have hmul : q * (-charPolyZeroReal c D (nonDelayRootPos₁ c D + ε) / 2) ≤
          q * (-charDelayReal c D r (η + ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hterm1 : (1 / 2) * Real.exp (η * ξ) *
        (c * η ^ 3 + D * η ^ 2 - c * η + Real.exp (-η * r)) = 0 := by rw [hroot, mul_zero]
    have hterm2 : 0 ≤ (1 / 2) * Real.exp ((η + ε) * ξ) *
        (-q * charDelayReal c D r (η + ε) - 1 / 2) := mul_nonneg (by positivity) hq_sign
    have hreact_eq : delayedLogisticLower c D r (ξ - r) * (1 - delayedLogisticLower c D r ξ) =
        delayedLogisticLower c D r (ξ - r) -
          delayedLogisticLower c D r (ξ - r) * delayedLogisticLower c D r ξ := by ring
    rw [hreact_eq]
    dsimp only [η, ε, q] at hlin_id hterm1 hterm2 hprod_le ⊢
    rw [exp_add_split] at hlin_id hprod_le hterm2
    linarith
  · have hevR : ∀ y ∈ Set.Ioi (xi1 c D r), delayedLogisticLower c D r y =
        delayedLogisticLower c D r (xi1 c D r) := fun y hy ↦ by
      simp [delayedLogisticLower, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy))]
    rw [iteratedDeriv_eq_on_open isOpen_Ioi hevR 3 hgt,
      iteratedDeriv_eq_on_open isOpen_Ioi hevR 2 hgt, (hhas ξ).deriv]
    simp only [not_lt.mpr hgt.le, ↓reduceIte, iteratedDeriv_succ', deriv_const',
      iteratedDeriv_zero, mul_zero, sub_self, zero_add]
    exact mul_nonneg (delayedLogisticLower_bounds hc hD hr hneg (ξ - r)).1
      (by linarith [(delayedLogisticLower_bounds hc hD hr hneg ξ).2])

/-- Lemma 4.6: for $c > 0$, $D > 0$, and $\Delta_0(\lambda_*) < 0$ for some
$\lambda_* > 0$, there exists $r_{\mathrm{sub}} > 0$ such that for all
$r \in [0, r_{\mathrm{sub}}]$:
1. $0 \le \underline{\phi}(\xi) \le \overline{\phi}(\xi)$ for all $\xi \in \mathbb{R}$,
2. $\lim_{\xi \to +\infty} \underline{\phi}(\xi) = d_1 \in (0, 1]$,
3. $\underline{\phi}$ is a quasi lower-solution with single corner $t = [\xi_1(r)]$ and
   second-derivative jump $\underline{\phi}''(\xi_1^-) - \underline{\phi}''(\xi_1^+) \le 0$,
4. $\underline{\phi}(\xi) \le F(\underline{\phi})(\xi)$ for all $\xi \in \mathbb{R}$. -/
theorem delayedLogisticLower_properties {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ r_sub > (0 : ℝ), ∀ r (hr : r ∈ Set.Icc (0 : ℝ) r_sub),
      let hτ : 0 ≤ r / c := div_nonneg hr.1 hc.le
      let hC3 := delayedLogisticClamped_condC3 hc hτ le_rfl
      (∀ ξ : ℝ, 0 ≤ delayedLogisticLower c D r ξ ∧
        delayedLogisticLower c D r ξ ≤ delayedLogisticUpper c D r ξ) ∧
      (∃ d₁ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 ∧
        Filter.Tendsto (delayedLogisticLower c D r) Filter.atTop (nhds d₁)) ∧
      IsQuasiLowerSolution c D hc hτ (delayedLogisticReaction (r / c) hτ)
        (delayedLogisticLower c D r) ∧
      IsQuasiLowerSolution c D hc hτ (delayedLogisticReactionClamped (r / c) hτ)
        (delayedLogisticLower c D r) ∧
      (∀ ξ : ℝ, delayedLogisticLower c D r ξ ≤
        F_op c D 1 hc hD zero_lt_one hτ 1 (delayedLogisticReactionClamped (r / c) hτ) hC3
          (delayedLogisticLower c D r)
          (delayedLogisticLower_continuous hc hD hr.1 hneg)
          (delayedLogisticLower_bounds hc hD hr.1 hneg) ξ) := by
  obtain ⟨r₀, hr₀, hsmall⟩ := delayedLogistic_smallDelay_exists hc hD hneg
  obtain ⟨lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ :=
    charPoly_beta_one_three_roots hc hD hneg
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  obtain ⟨_, hε_lt_η, hneg_delay⟩ := hsmall r hr
  have hτ : 0 ≤ r / c := div_nonneg hr.1 hc.le
  have hcr : c * (r / c) = r := mul_div_cancel₀ r hc.ne'
  have hcont := delayedLogisticLower_continuous hc hD hr.1 hneg
  obtain ⟨_, ⟨h1, ht, hcd, hac, hb2, hb3, hddL, hddR⟩, hjump, d₁, hd₁_pos, hd₁_half,
    _, hle_up, hlim⟩ := delayedLogisticLower_cornerData hc hD hr.1 hneg
  have hineq_un : ∀ ξ : ℝ, ξ ∉ Set.range (![xi1 c D r] : Fin 1 → ℝ) →
      0 ≤ c * iteratedDeriv 3 (delayedLogisticLower c D r) ξ +
        D * iteratedDeriv 2 (delayedLogisticLower c D r) ξ -
        c * deriv (delayedLogisticLower c D r) ξ +
        scaledReaction c hc hτ (delayedLogisticReaction (r / c) hτ)
          (historySegment (c * (r / c)) (mul_nonneg hc.le hτ)
            (delayedLogisticLower c D r) hcont ξ) := fun ξ hξ ↦ by
    rw [scaledReaction_delayedLogisticReaction, hcr]
    exact delayedLogisticLower_ineq hc hD hr.1 hneg hε_lt_η.le hneg_delay.le ξ hξ
  have hineq_cl : ∀ ξ : ℝ, ξ ∉ Set.range (![xi1 c D r] : Fin 1 → ℝ) →
      0 ≤ c * iteratedDeriv 3 (delayedLogisticLower c D r) ξ +
        D * iteratedDeriv 2 (delayedLogisticLower c D r) ξ -
        c * deriv (delayedLogisticLower c D r) ξ +
        scaledReaction c hc hτ (delayedLogisticReactionClamped (r / c) hτ)
          (historySegment (c * (r / c)) (mul_nonneg hc.le hτ)
            (delayedLogisticLower c D r) hcont ξ) := fun ξ hξ ↦ by
    rw [scaledReaction_clamped_eq_of_bounds hc hτ hcont
      (delayedLogisticLower_bounds hc hD hr.1 hneg)]
    exact hineq_un ξ hξ
  exact ⟨fun ξ ↦ ⟨delayedLogisticLower_nonneg hc hD hr.1 hneg ξ, hle_up ξ⟩,
    ⟨d₁, hd₁_pos, by linarith, hlim⟩,
    ⟨h1, 1, ![xi1 c D r], ht, hcd, hac, hb2, hb3, hineq_un⟩,
    ⟨h1, 1, ![xi1 c D r], ht, hcd, hac, hb2, hb3, hineq_cl⟩,
    quasiLowerSolution_imp_le_F hc hD zero_lt_one hτ
      (delayedLogisticClamped_condC2 hc hτ le_rfl) (delayedLogisticClamped_condC3 hc hτ le_rfl)
      h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ h1 (delayedLogisticLower_bounds hc hD hr.1 hneg) ht hcd hb2 hb3
      hddL hddR hjump hineq_cl⟩

end QuasiLowerSolution

/-! ### 4. Traveling-Wave Existence (Corollary 4.7) and Concrete Witness -/

section TravelingWaveExistence

/-- Corollary 4.7: for $c > 0$, $D > 0$ such that $\Delta_0(\lambda_*) < 0$
for some $\lambda_* > 0$, there exists $r_0 > 0$ such that for every delay $r \in [0, r_0]$,
there exists a monotone traveling-wave profile $\phi \in \Gamma \cap BC^3(\mathbb{R}, \mathbb{R})$
solving Eq. (4.2) with $\underline{\phi}(\xi) \le \phi(\xi) \le \overline{\phi}(\xi)$
for all $\xi \in \mathbb{R}$. -/
theorem delayedLogistic_exists_travelingWave {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      ∃ (ϕ : ℝ → ℝ) (_ : MemBCk 3 ϕ),
        ϕ ∈ Gamma 1 ∧
        delayedLogisticProfileODE c D r ϕ ∧
        ∀ ξ : ℝ, delayedLogisticLower c D r ξ ≤ ϕ ξ ∧ ϕ ξ ≤ delayedLogisticUpper c D r ξ := by
  obtain ⟨r₀, hr₀, hsmall⟩ := delayedLogistic_smallDelay_exists hc hD hneg
  obtain ⟨lam₁, lam₂, lam₃, h₁₂, h₂₀, h₀₃, hr₁, hr₂, hr₃⟩ :=
    charPoly_beta_one_three_roots hc hD hneg
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  obtain ⟨hg_neg, hε_lt_η, hneg_delay⟩ := hsmall r hr
  have hτ : 0 ≤ r / c := div_nonneg hr.1 hc.le
  have hcr : c * (r / c) = r := mul_div_cancel₀ r hc.ne'
  have hgam_up := delayedLogisticUpper_mem_gamma hc hD hr.1 hneg
  have hcont_lo := delayedLogisticLower_continuous hc hD hr.1 hneg
  obtain ⟨_, ⟨hover1, ht₁, hcd₁, _, hb2₁, hb3₁, hddL₁, hddR₁⟩, hjump₁⟩ :=
    delayedLogisticUpper_cornerData hc hD hr.1 hneg
  obtain ⟨_, ⟨hunder1, ht₂, hcd₂, _, hb2₂, hb3₂, hddL₂, hddR₂⟩, hjump₂,
    d₁, hd₁_pos, hd₁_half, _, hle_up, hlim_low⟩ :=
    delayedLogisticLower_cornerData hc hD hr.1 hneg
  have hineq₁ : ∀ ξ : ℝ, ξ ∉ Set.range (![0] : Fin 1 → ℝ) →
      c * iteratedDeriv 3 (delayedLogisticUpper c D r) ξ +
        D * iteratedDeriv 2 (delayedLogisticUpper c D r) ξ -
        c * deriv (delayedLogisticUpper c D r) ξ +
        scaledReaction c hc hτ (delayedLogisticReactionClamped (r / c) hτ)
          (historySegment (c * (r / c)) (mul_nonneg hc.le hτ)
            (delayedLogisticUpper c D r) hgam_up.1 ξ) ≤ 0 := fun ξ hξ ↦ by
    rw [scaledReaction_clamped_eq_of_bounds hc hτ hgam_up.1 (mem_gamma_bounds hgam_up),
      scaledReaction_delayedLogisticReaction, hcr]
    exact delayedLogisticUpper_ineq hc hD hr.1 hneg hg_neg.le ξ hξ
  have hineq₂ : ∀ ξ : ℝ, ξ ∉ Set.range (![xi1 c D r] : Fin 1 → ℝ) →
      0 ≤ c * iteratedDeriv 3 (delayedLogisticLower c D r) ξ +
        D * iteratedDeriv 2 (delayedLogisticLower c D r) ξ -
        c * deriv (delayedLogisticLower c D r) ξ +
        scaledReaction c hc hτ (delayedLogisticReactionClamped (r / c) hτ)
          (historySegment (c * (r / c)) (mul_nonneg hc.le hτ)
            (delayedLogisticLower c D r) hcont_lo ξ) := fun ξ hξ ↦ by
    rw [scaledReaction_clamped_eq_of_bounds hc hτ hcont_lo
      (delayedLogisticLower_bounds hc hD hr.1 hneg), scaledReaction_delayedLogisticReaction, hcr]
    exact delayedLogisticLower_ineq hc hD hr.1 hneg hε_lt_η.le hneg_delay.le ξ hξ
  obtain ⟨ϕ, hmem, hgam, hode_clamped, hbtw⟩ :=
    exists_travelingWave_of_quasiLowerSolution_limit_pos hc hD zero_lt_one hτ
      (delayedLogisticClamped_condC1 hτ) (delayedLogisticClamped_condC2 hc hτ le_rfl)
      (delayedLogisticClamped_condC3 hc hτ le_rfl) h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃
      hgam_up hover1 hunder1 ht₁ ht₂ hcd₁ hcd₂ hb2₁ hb3₁ hb2₂ hb3₂
      hddL₁ hddR₁ hddL₂ hddR₂ hjump₁ hjump₂ hineq₁ hineq₂
      (fun ξ ↦ ⟨delayedLogisticLower_nonneg hc hD hr.1 hneg ξ, hle_up ξ⟩)
      ⟨hd₁_pos, by linarith⟩ hlim_low
  refine ⟨ϕ, hmem, hgam, ?_, hbtw⟩
  have hcont : Continuous ϕ := (mem_gamma_iff.mp hgam).1
  rw [← hcr]
  refine (delayedLogisticProfileODE_iff_profileODE hc hτ ϕ hcont).2 fun ξ ↦ ?_
  have h0 := hode_clamped ξ
  rwa [scaledReaction_clamped_eq_of_bounds hc hτ hcont (mem_gamma_bounds hgam)] at h0

/-- Concrete traveling-wave existence for the delayed logistic nonclassical diffusion model at
$(c, D) = (4, 1)$. -/
theorem delayedLogistic_exists_travelingWave_c4_D1 :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      ∃ (ϕ : ℝ → ℝ) (_ : MemBCk 3 ϕ),
        ϕ ∈ Gamma 1 ∧
        delayedLogisticProfileODE 4 1 r ϕ ∧
        ∀ ξ : ℝ, delayedLogisticLower 4 1 r ξ ≤ ϕ ξ ∧ ϕ ξ ≤ delayedLogisticUpper 4 1 r ξ :=
  delayedLogistic_exists_travelingWave (by norm_num) (by norm_num) charPolyZero_witness_c4_D1

end TravelingWaveExistence

end Papers.arxiv_2510_22349

end
