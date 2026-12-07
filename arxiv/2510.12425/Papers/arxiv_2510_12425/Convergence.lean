module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12425.Operators
public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Analysis.FormalizedPaper.FejerMonotone

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Davis–Yin Splitting Algorithm, Extended Stepsize Range, and Weak Convergence

Formalizes Algorithm 1, the extended stepsize strictly pseudo-contractive
analysis of the Davis–Yin splitting (DYS) operator $\mathrm{T}$ (Eq. (12)), and the
general Hilbert-space weak convergence theorem of `arXiv:2510.12425v2`:
* The three iterate sequences `dysZ`, `dysXB`, `dysXA` of Algorithm 1 (with 0-based indexing so
  `dysXB ... t` and `dysXA ... t` denote $x_{t+1}^{\mathrm{B}}$ and $x_{t+1}^{\mathrm{A}}$) and
  the equivalence of the Krasnosel'skii–Mann update with
  $z_{t+1} = z_t + \lambda_t (x_{t+1}^{\mathrm{A}} - x_{t+1}^{\mathrm{B}})$.
* Extended stepsize regime $\tau \in (0, 4\beta)$: $(1 - \tau / (4\beta))$-cocoercivity of
  $\mathrm{Id} - \mathrm{T}$, nonexpansiveness for $\tau \in (0, 2\beta]$, and strict
  pseudo-contractivity for $\tau \in (2\beta, 4\beta)$ (and uniformly on $(0, 4\beta)$).
* General weak convergence theorem (`dys_convergence`, `dys_convergence_of_tendsto_sum`): under
  maximal monotonicity of $A, B$, $\beta$-cocoercivity of $C$ ($\beta > 0$), $\tau \in (0, 4\beta)$,
  nonemptiness of $\mathrm{zer}(A + B + C)$, and $\lambda_t \in [0, 1]$ with
  $\sum_{t=0}^\infty \lambda_t = \infty$ and $\sum_{t=0}^\infty \lambda_t^2 < \infty$, the iterates
  $z_t$ converge weakly to a fixed point $z^*$ of $\mathrm{T}$, while $x_{t+1}^{\mathrm{B}}$ and
  $x_{t+1}^{\mathrm{A}}$ converge weakly to the solution $x^* = \mathrm{J}_{\tau B}(z^*) \in
  \mathrm{zer}(A + B + C)$, with strong convergence $\|z_t - \mathrm{T} z_t\| \to 0$ and
  $C(x_{t+1}^{\mathrm{B}}) \to C(x^*)$.

## Main declarations

* `dysZ`, `dysXB`, `dysXA`, `dysZ_zero`, `dysZ_succ_eq_km`, `dysZ_succ_eq_add_sub`,
  `davisYinOp_sub_self_eq`, `sub_davisYinOp_eq`, `dysZ_sub_davisYinOp_eq`: Algorithm 1 iterates
  and algebraic update identities.
* `isCocoercive_id_sub_davisYinOp_pos`, `lipschitzWith_one_davisYinOp_of_le`,
  `isPseudoContractive_davisYinOp_of_le`, `isStrictlyPseudoContractive_davisYinOp_of_gt`,
  `isPseudoContractive_davisYinOp_of_range`, `exists_isStrictlyPseudoContractive_davisYinOp`:
  pseudo-contractivity of the DYS operator on the extended stepsize range $\tau \in (0, 4\beta)$.
* `dys_residual_cocoercivity_ineq`, `tendsto_norm_dysZ_sub_davisYinOp_zero`,
  `tendsto_apply_dysXB_of_tendsto_dysZ`: quantitative residual estimate, vanishing fixed-point
  residual, and strong convergence of $C(x_{t+1}^{\mathrm{B}})$.
* `dys_convergence`, `dys_convergence_of_tendsto_sum`: Theorem 7 (`main.tex` L555–561).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Eq. (12) and Algorithm 1 (`main.tex` L414–436).
* Section 3.5 and Theorem 7 (`main.tex` L552–561).

## Formalization Notes

Theorem 7 (`main.tex` L555–561) omits the hypothesis that the monotone
inclusion problem Eq. (6) admits a solution, i.e.
$\mathrm{zer}(A + B + C) \neq \emptyset$; without this hypothesis the operator $\mathrm{T}$ has
no fixed points and the iterates diverge (e.g., $A = B = 0$, $C \equiv 1$ on $\mathbb{R}$). We
include `(hsol : (zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty)` explicitly; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12425

open Filter Topology MonotoneOperator
open scoped InnerProductSpace NNReal

/-! ### 1. Davis–Yin Splitting Algorithm (Algorithm 1, Eq. (12)) -/

section Algorithm1

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Main Krasnosel'skii–Mann iterate sequence $\{z_t\}_{t \ge 0}$ of Algorithm 1: $z_{t+1} = (1
- \lambda_t) z_t + \lambda_t \mathrm{T} z_t$, where
$\mathrm{T} = \mathrm{davisYinOp}\ A\ B\ C\ \tau$ is Eq. (12). -/
noncomputable def dysZ (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) : ℕ → H :=
  krasnoselskiiMann (davisYinOp A B C τ) lam z₀

theorem dysZ_def (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) :
    dysZ A B C τ lam z₀ = krasnoselskiiMann (davisYinOp A B C τ) lam z₀ := by rfl

/-- Initial value of the DYS sequence: $z_0$. -/
@[simp]
theorem dysZ_zero (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) :
    dysZ A B C τ lam z₀ 0 = z₀ :=
  krasnoselskiiMann_zero (davisYinOp A B C τ) lam z₀

/-- Krasnosel'skii–Mann recurrence step of Algorithm 1:
$z_{t+1} = (1 - \lambda_t) z_t + \lambda_t \mathrm{T} z_t$. -/
theorem dysZ_succ_eq_km (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) (t : ℕ) :
    dysZ A B C τ lam z₀ (t + 1) =
      (1 - lam t) • dysZ A B C τ lam z₀ t +
        lam t • davisYinOp A B C τ (dysZ A B C τ lam z₀ t) :=
  krasnoselskiiMann_succ (davisYinOp A B C τ) lam z₀ t

/-- The $B$-resolvent iterate sequence of Algorithm 1: in 0-based indexing,
`dysXB ... t` is $x_{t+1}^{\mathrm{B}} = \mathrm{J}_{\tau B}(z_t)$. -/
noncomputable def dysXB (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) (t : ℕ) :
    H :=
  resolvent B τ (dysZ A B C τ lam z₀ t)

theorem dysXB_def (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) :
    dysXB A B C τ lam z₀ = fun t ↦ resolvent B τ (dysZ A B C τ lam z₀ t) := by rfl

@[simp]
theorem dysXB_apply (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) (t : ℕ) :
    dysXB A B C τ lam z₀ t = resolvent B τ (dysZ A B C τ lam z₀ t) := by rfl

/-- The $A$-resolvent iterate sequence of Algorithm 1: in 0-based indexing,
`dysXA ... t` is $x_{t+1}^{\mathrm{A}} = \mathrm{J}_{\tau A}(2 x_{t+1}^{\mathrm{B}} - z_t -
\tau C(x_{t+1}^{\mathrm{B}}))$. -/
noncomputable def dysXA (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) (t : ℕ) :
    H :=
  resolvent A τ
    ((2 : ℝ) • dysXB A B C τ lam z₀ t - dysZ A B C τ lam z₀ t -
      τ • C (dysXB A B C τ lam z₀ t))

theorem dysXA_def (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) :
    dysXA A B C τ lam z₀ = fun t ↦
      resolvent A τ
        ((2 : ℝ) • dysXB A B C τ lam z₀ t - dysZ A B C τ lam z₀ t -
          τ • C (dysXB A B C τ lam z₀ t)) := by rfl

@[simp]
theorem dysXA_apply (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H) (t : ℕ) :
    dysXA A B C τ lam z₀ t =
      resolvent A τ
        ((2 : ℝ) • dysXB A B C τ lam z₀ t - dysZ A B C τ lam z₀ t -
          τ • C (dysXB A B C τ lam z₀ t)) := by rfl

/-- Displacement identity for the DYS operator Eq. (12):
$\mathrm{T} z - z = \mathrm{J}_{\tau A}(2 \mathrm{J}_{\tau B}(z) - z -
\tau C(\mathrm{J}_{\tau B}(z))) - \mathrm{J}_{\tau B}(z)$. -/
theorem davisYinOp_sub_self_eq (A B : H → Set H) (C : H → H) (τ : ℝ) (z : H) :
    davisYinOp A B C τ z - z =
      resolvent A τ ((2 : ℝ) • resolvent B τ z - z - τ • C (resolvent B τ z)) -
        resolvent B τ z := by
  simp only [davisYinOp_apply]; abel

/-- Negated displacement identity:
$z - \mathrm{T} z = \mathrm{J}_{\tau B}(z) - \mathrm{J}_{\tau A}(2 \mathrm{J}_{\tau B}(z) - z -
\tau C(\mathrm{J}_{\tau B}(z)))$. -/
theorem sub_davisYinOp_eq (A B : H → Set H) (C : H → H) (τ : ℝ) (z : H) :
    z - davisYinOp A B C τ z =
      resolvent B τ z -
        resolvent A τ ((2 : ℝ) • resolvent B τ z - z - τ • C (resolvent B τ z)) := by
  simp only [davisYinOp_apply]; abel

/-- Along Algorithm 1, the fixed-point residual $z_t - \mathrm{T} z_t$ equals the splitting gap
$x_{t+1}^{\mathrm{B}} - x_{t+1}^{\mathrm{A}}$. -/
theorem dysZ_sub_davisYinOp_eq (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H)
    (t : ℕ) :
    dysZ A B C τ lam z₀ t - davisYinOp A B C τ (dysZ A B C τ lam z₀ t) =
      dysXB A B C τ lam z₀ t - dysXA A B C τ lam z₀ t := by
  rw [sub_davisYinOp_eq, dysXA_apply, dysXB_apply]

/-- Equivalence between the Krasnosel'skii–Mann step and the Algorithm 1 update:
$z_{t+1} = z_t + \lambda_t (x_{t+1}^{\mathrm{A}} - x_{t+1}^{\mathrm{B}})$. -/
theorem dysZ_succ_eq_add_sub (A B : H → Set H) (C : H → H) (τ : ℝ) (lam : ℕ → ℝ) (z₀ : H)
    (t : ℕ) :
    dysZ A B C τ lam z₀ (t + 1) =
      dysZ A B C τ lam z₀ t + lam t • (dysXA A B C τ lam z₀ t - dysXB A B C τ lam z₀ t) := by
  rw [dysZ_succ_eq_km, dysXA_apply, dysXB_apply,
    ← davisYinOp_sub_self_eq A B C τ (dysZ A B C τ lam z₀ t), sub_smul, one_smul, smul_sub]
  abel

end Algorithm1

/-! ### 2. Extended Stepsize Range: Strictly Pseudo-Contractive DYS Operator -/

section ExtendedStepsizeSPC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isCocoercive_mono {β₁ β₂ : ℝ} {F : H → H} (hF : IsCocoercive β₂ F)
    (hβ : β₁ ≤ β₂) : IsCocoercive β₁ F :=
  isCocoercive_iff.mpr fun x y ↦
    (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)).trans (isCocoercive_iff.mp hF x y)

/-- On the extended stepsize range $\tau \in (0, 4\beta)$, the DYS residual
$\mathrm{Id} - \mathrm{T}$ is $\eta$-cocoercive with $\eta = 1 - \tau / (4\beta) > 0$. -/
theorem isCocoercive_id_sub_davisYinOp_pos {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β) :
    0 < 1 - τ / (4 * β) ∧
      IsCocoercive (1 - τ / (4 * β)) (fun z ↦ z - davisYinOp A B C τ z) :=
  ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hτ1),
    isCocoercive_id_sub_davisYinOp hA hB hC hβ hτ0⟩

/-- For $\tau \in (0, 2\beta]$, the DYS operator $\mathrm{T}$ is nonexpansive
(`LipschitzWith 1`). -/
theorem lipschitzWith_one_davisYinOp_of_le {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ ≤ 2 * β) :
    LipschitzWith 1 (davisYinOp A B C τ) :=
  (isAveragedIoc_davisYinOp hA hB hC hβ hτ0 hτ1).lipschitzWith_one

/-- For $\tau \in (0, 2\beta]$, the DYS operator $\mathrm{T}$ is $k$-pseudo-contractive for
every $k \in [0, 1]$ (in particular $0$-pseudo-contractive, i.e. nonexpansive). -/
theorem isPseudoContractive_davisYinOp_of_le {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ k : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ ≤ 2 * β)
    (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    IsPseudoContractive k (davisYinOp A B C τ) :=
  isPseudoContractive_of_lipschitzWith_one
    (lipschitzWith_one_davisYinOp_of_le hA hB hC hβ hτ0 hτ1) hk

/-- For $\tau \in (2\beta, 4\beta)$, the DYS operator $\mathrm{T}$ is
$(\tau / (2\beta) - 1)$-strictly pseudo-contractive. -/
theorem isStrictlyPseudoContractive_davisYinOp_of_gt {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 2 * β < τ) (hτ1 : τ < 4 * β) :
    IsStrictlyPseudoContractive (τ / (2 * β) - 1) (davisYinOp A B C τ) := by
  have hk0 : 0 < τ / (2 * β) - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hτ0)
  have hk1 : τ / (2 * β) - 1 < 1 := by
    have h2 : τ / (2 * β) < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hcoc := isCocoercive_id_sub_davisYinOp hA hB hC hβ (by linarith : 0 < τ)
  have heq : (1 - (τ / (2 * β) - 1)) / 2 = 1 - τ / (4 * β) := by field_simp [hβ.ne']; ring
  have hpc : IsPseudoContractive (τ / (2 * β) - 1) (davisYinOp A B C τ) :=
    (isPseudoContractive_iff_isCocoercive_id_sub ⟨hk0.le, hk1.le⟩).mpr (heq.symm ▸ hcoc)
  exact isStrictlyPseudoContractive_iff.mpr ⟨⟨hk0, hk1⟩, (isPseudoContractive_iff.mp hpc).2⟩

/-- Unified pseudo-contractivity on the full extended range $\tau \in (0, 4\beta)$:
with $k = \max(0, \tau / (2\beta) - 1) \in [0, 1)$, the DYS operator $\mathrm{T}$ is
$k$-pseudo-contractive (nonexpansive on $(0, 2\beta]$ and strictly pseudo-contractive on
$(2\beta, 4\beta)$). -/
theorem isPseudoContractive_davisYinOp_of_range {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β) :
    max 0 (τ / (2 * β) - 1) ∈ Set.Ico (0 : ℝ) 1 ∧
      IsPseudoContractive (max 0 (τ / (2 * β) - 1)) (davisYinOp A B C τ) := by
  have h2 : τ / (2 * β) < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hk_lt_one : max 0 (τ / (2 * β) - 1) < 1 := max_lt zero_lt_one (by linarith)
  refine ⟨⟨le_max_left _ _, hk_lt_one⟩, ?_⟩
  rcases le_or_gt τ (2 * β) with hle | hgt
  · rw [max_eq_left (sub_nonpos.mpr ((div_le_one (by positivity)).mpr hle))]
    exact isPseudoContractive_davisYinOp_of_le hA hB hC hβ hτ0 hle ⟨le_rfl, zero_le_one⟩
  · rw [max_eq_right (sub_nonneg.mpr ((one_lt_div (by positivity)).mpr hgt).le)]
    exact (isStrictlyPseudoContractive_davisYinOp_of_gt hA hB hC hβ hgt hτ1).isPseudoContractive

/-- For every $\tau \in (0, 4\beta)$, the DYS operator $\mathrm{T}$ is $k$-strictly
pseudo-contractive for some $k \in (0, 1)$ (specifically $k = \tau / (4\beta)$). -/
theorem exists_isStrictlyPseudoContractive_davisYinOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β) :
    ∃ k : ℝ, IsStrictlyPseudoContractive k (davisYinOp A B C τ) := by
  refine ⟨τ / (4 * β), ?_⟩
  have hk0 : 0 < τ / (4 * β) := by positivity
  have hk1 : τ / (4 * β) < 1 := (div_lt_one (by positivity)).mpr hτ1
  have hpc : IsPseudoContractive (τ / (4 * β)) (davisYinOp A B C τ) :=
    (isPseudoContractive_iff_isCocoercive_id_sub ⟨hk0.le, hk1.le⟩).mpr
      (isCocoercive_mono (isCocoercive_id_sub_davisYinOp hA hB hC hβ hτ0) (by linarith))
  exact isStrictlyPseudoContractive_iff.mpr ⟨⟨hk0, hk1⟩, (isPseudoContractive_iff.mp hpc).2⟩

end ExtendedStepsizeSPC

/-! ### 3. General Convergence Helpers for Cocoercive-Displacement KM Iterations -/

section ConvergenceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eventually_le_of_summable_sq {lam : ℕ → ℝ}
    (hlam_sq : Summable (fun t ↦ lam t ^ 2)) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ t ≥ N₀, lam t ≤ η := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    hlam_sq.tendsto_atTop_zero.eventually (Iio_mem_nhds (sq_pos_of_pos hη))
  exact ⟨N₀, fun t ht ↦ by nlinarith [hN₀ t ht]⟩

private lemma norm_km_succ_sub_sq_le_of_isCocoercive_id_sub {T : H → H} {η : ℝ}
    (hF : IsCocoercive η (fun z ↦ z - T z)) {lam : ℕ → ℝ} (z₀ : H)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints T) {t : ℕ} (hlam0 : 0 ≤ lam t) :
    ‖krasnoselskiiMann T lam z₀ (t + 1) - zStar‖ ^ 2 +
        lam t * (2 * η - lam t) *
          ‖krasnoselskiiMann T lam z₀ t - T (krasnoselskiiMann T lam z₀ t)‖ ^ 2 ≤
      ‖krasnoselskiiMann T lam z₀ t - zStar‖ ^ 2 := by
  set zt := krasnoselskiiMann T lam z₀ t
  set ft := zt - T zt
  have hstep : krasnoselskiiMann T lam z₀ (t + 1) - zStar = (zt - zStar) - lam t • ft := by
    rw [krasnoselskiiMann_succ]
    change (1 - lam t) • zt + lam t • T zt - zStar = (zt - zStar) - lam t • (zt - T zt)
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcoc := hF zt zStar
  dsimp only at hcoc
  rw [Function.mem_fixedPoints_iff.mp hzStar, sub_self, sub_zero, real_inner_comm] at hcoc
  have hinner : 2 * lam t * (η * ‖ft‖ ^ 2) ≤ 2 * lam t * ⟪zt - zStar, ft⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoc (by linarith)
  rw [hstep, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  linarith

private lemma norm_id_sub_km_succ_le_of_isCocoercive_id_sub {T : H → H} {η : ℝ}
    (hF : IsCocoercive η (fun z ↦ z - T z)) (hη : 0 < η) {lam : ℕ → ℝ} (z₀ : H) {t : ℕ}
    (hlam0 : 0 ≤ lam t) (hlam_le : lam t ≤ η) :
    ‖krasnoselskiiMann T lam z₀ (t + 1) - T (krasnoselskiiMann T lam z₀ (t + 1))‖ ≤
      ‖krasnoselskiiMann T lam z₀ t - T (krasnoselskiiMann T lam z₀ t)‖ := by
  set zt := krasnoselskiiMann T lam z₀ t
  set z1 := krasnoselskiiMann T lam z₀ (t + 1)
  set ft := zt - T zt
  set f1 := z1 - T z1
  rcases eq_or_lt_of_le hlam0 with hzero | hpos
  · have hz1 : z1 = zt := by
      simp only [z1, zt, krasnoselskiiMann_succ, ← hzero, sub_zero, one_smul, zero_smul, add_zero]
    simp [f1, ft, hz1]
  · have hdiff : zt - z1 = lam t • ft := by
      simp only [z1, zt, ft, krasnoselskiiMann_succ, sub_smul, one_smul, smul_sub]; abel
    have hcoc := hF zt z1
    dsimp only at hcoc
    change η * ‖ft - f1‖ ^ 2 ≤ ⟪ft - f1, zt - z1⟫_ℝ at hcoc
    rw [hdiff, real_inner_smul_right] at hcoc
    have hid : ‖f1‖ ^ 2 = ‖ft‖ ^ 2 - 2 * ⟪ft - f1, ft⟫_ℝ + ‖ft - f1‖ ^ 2 := by
      have hrew : ‖f1‖ ^ 2 = ‖ft - (ft - f1)‖ ^ 2 :=
        congrArg (fun x : H ↦ ‖x‖ ^ 2) (by abel)
      rw [hrew, norm_sub_sq_real, real_inner_comm ft (ft - f1)]
    have hmul : (2 * η - lam t) * ‖ft - f1‖ ^ 2 ≤ lam t * (‖ft‖ ^ 2 - ‖f1‖ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hcoc (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    have hsub_nonneg : 0 ≤ ‖ft‖ ^ 2 - ‖f1‖ ^ 2 :=
      nonneg_of_mul_nonneg_right ((mul_nonneg (by linarith) (sq_nonneg _)).trans hmul) hpos
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma exists_fejerMonotone_tail_and_tendsto_norm_zero {T : H → H} {η : ℝ}
    (hF : IsCocoercive η (fun z ↦ z - T z)) (hη : 0 < η)
    (hfix : (Function.fixedPoints T).Nonempty) {lam : ℕ → ℝ} (hlam0 : ∀ t, 0 ≤ lam t)
    (hlam_sum : ¬ Summable lam) (hlam_sq : Summable (fun t ↦ lam t ^ 2)) (z₀ : H) :
    (∃ N₀ : ℕ, Metric.IsFejerMonotone (Function.fixedPoints T)
        (fun k ↦ krasnoselskiiMann T lam z₀ (k + N₀))) ∧
      Tendsto (fun t ↦ ‖krasnoselskiiMann T lam z₀ t - T (krasnoselskiiMann T lam z₀ t)‖)
        atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_le_of_summable_sq hlam_sq hη
  let z : ℕ → H := krasnoselskiiMann T lam z₀
  let r : ℕ → ℝ := fun t ↦ ‖z t - T (z t)‖
  have hstep : ∀ zStar ∈ Function.fixedPoints T, ∀ k : ℕ,
      ‖z (k + 1 + N₀) - zStar‖ ^ 2 + η * lam (k + N₀) * r (k + N₀) ^ 2 ≤
        ‖z (k + N₀) - zStar‖ ^ 2 := by
    intro zStar hzStar k
    have hle := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have h0 := hlam0 (k + N₀)
    have hdesc := norm_km_succ_sub_sq_le_of_isCocoercive_id_sub hF z₀ hzStar h0
    rw [show k + 1 + N₀ = k + N₀ + 1 by omega]
    have hterm : η * lam (k + N₀) * r (k + N₀) ^ 2 ≤
        lam (k + N₀) * (2 * η - lam (k + N₀)) * r (k + N₀) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hfejer : Metric.IsFejerMonotone (Function.fixedPoints T) (fun k ↦ z (k + N₀)) := by
    rw [Metric.isFejerMonotone_iff]
    intro zStar hzStar k
    rw [dist_eq_norm, dist_eq_norm]
    have hst := hstep zStar hzStar k
    have hnn : 0 ≤ η * lam (k + N₀) * r (k + N₀) ^ 2 :=
      mul_nonneg (mul_nonneg hη.le (hlam0 _)) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  refine ⟨⟨N₀, hfejer⟩, ?_⟩
  obtain ⟨zStar, hzStar⟩ := hfix
  have hsum_weighted : Summable (fun k ↦ lam (k + N₀) * r (k + N₀) ^ 2) := by
    have hsum_η : Summable (fun k ↦ η * (lam (k + N₀) * r (k + N₀) ^ 2)) := by
      refine summable_of_sum_range_le
        (fun k ↦ mul_nonneg hη.le (mul_nonneg (hlam0 _) (sq_nonneg _)))
        (c := ‖z N₀ - zStar‖ ^ 2) fun m ↦ ?_
      calc ∑ k ∈ Finset.range m, η * (lam (k + N₀) * r (k + N₀) ^ 2)
          ≤ ∑ k ∈ Finset.range m, (‖z (k + N₀) - zStar‖ ^ 2 - ‖z (k + 1 + N₀) - zStar‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hstep zStar hzStar k]
        _ = ‖z (0 + N₀) - zStar‖ ^ 2 - ‖z (m + N₀) - zStar‖ ^ 2 :=
            Finset.sum_range_sub' (fun k ↦ ‖z (k + N₀) - zStar‖ ^ 2) m
        _ ≤ ‖z N₀ - zStar‖ ^ 2 := by rw [zero_add]; linarith [sq_nonneg ‖z (m + N₀) - zStar‖]
    exact (summable_mul_left_iff hη.ne').mp hsum_η
  have hanti : Antitone (fun k ↦ r (k + N₀)) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [show k + 1 + N₀ = k + N₀ + 1 by omega]
      exact norm_id_sub_km_succ_le_of_isCocoercive_id_sub hF hη z₀ (hlam0 _)
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
  have hbdd : BddBelow (Set.range (fun k ↦ r (k + N₀))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  set L : ℝ := ⨅ k, r (k + N₀)
  have htend_tail : Tendsto (fun k ↦ r (k + N₀)) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun k ↦ norm_nonneg _
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hsum_L : Summable (fun k ↦ L ^ 2 * lam (k + N₀)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (hlam0 _)) (fun k ↦ ?_)
        hsum_weighted
      have hmul := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL_nonneg (ciInf_le hbdd k) 2) (hlam0 (k + N₀))
      linarith
    exact hlam_sum ((summable_nat_add_iff N₀).mp
      ((summable_mul_left_iff (pow_ne_zero 2 hL_pos.ne')).mp hsum_L))
  rw [hL_zero] at htend_tail
  exact (tendsto_add_atTop_iff_nat N₀).mp htend_tail

private lemma tendsto_toWeakSpace_of_tendsto {u : ℕ → H} {x₀ : H}
    (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x₀)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
    (f.continuous.tendsto x₀).comp hu

private lemma tendsto_toWeakSpace_sub {a b : ℕ → H} {a₀ b₀ : H}
    (ha : Tendsto (fun k ↦ toWeakSpace ℝ H (a k)) atTop (𝓝 (toWeakSpace ℝ H a₀)))
    (hb : Tendsto (fun k ↦ toWeakSpace ℝ H (b k)) atTop (𝓝 (toWeakSpace ℝ H b₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (a k - b k)) atTop (𝓝 (toWeakSpace ℝ H (a₀ - b₀))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
    simpa only [map_sub] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ha) f).sub
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hb) f)

private lemma tendsto_toWeakSpace_smul {c : ℝ} {a : ℕ → H} {a₀ : H}
    (ha : Tendsto (fun k ↦ toWeakSpace ℝ H (a k)) atTop (𝓝 (toWeakSpace ℝ H a₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (c • a k)) atTop (𝓝 (toWeakSpace ℝ H (c • a₀))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ by
    simpa only [map_smul, smul_eq_mul] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ha) f).const_mul c

private lemma exists_norm_sub_le_of_tendsto_toWeakSpace {u : ℕ → H} {x₀ : H}
    (hu : Tendsto (fun t ↦ toWeakSpace ℝ H (u t)) atTop (𝓝 (toWeakSpace ℝ H x₀))) :
    ∃ M : ℝ, ∀ t : ℕ, ‖u t - x₀‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  exact ⟨M₀ + ‖x₀‖, fun t ↦
    (norm_sub_le (u t) x₀).trans (add_le_add_left (hM₀ (u t) (Set.mem_range_self t)) _)⟩

private lemma tendsto_inner_of_tendsto_toWeakSpace_of_tendsto {a b : ℕ → H} {a₀ b₀ : H}
    (ha : Tendsto (fun k ↦ toWeakSpace ℝ H (a k)) atTop (𝓝 (toWeakSpace ℝ H a₀)))
    (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun k ↦ ⟪a k, b k⟫_ℝ) atTop (𝓝 ⟪a₀, b₀⟫_ℝ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp ha.isBounded_range_of_toWeakSpace
  have hnorm_b : Tendsto (fun k ↦ ‖b k - b₀‖) atTop (𝓝 0) := by
    simpa using (hb.sub (tendsto_const_nhds (x := b₀))).norm
  have h1 : Tendsto (fun k ↦ ⟪a k, b k - b₀⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun k ↦ C * ‖b k - b₀‖)
      (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC (a k) (Set.mem_range_self k)) (norm_nonneg _)))
      (by simpa using hnorm_b.const_mul C)
  have h2 : Tendsto (fun k ↦ ⟪a k, b₀⟫_ℝ) atTop (𝓝 ⟪a₀, b₀⟫_ℝ) := by
    simpa only [innerSL_apply_apply, real_inner_comm b₀] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ha) (innerSL ℝ b₀)
  have hadd := h1.add h2
  rw [zero_add] at hadd
  exact hadd.congr fun k ↦ by rw [← inner_add_right, sub_add_cancel]

private lemma tendsto_toWeakSpace_of_isBounded_of_subseq_eq [CompleteSpace H]
    {u : ℕ → H} {xStar : H} (hbdd : Bornology.IsBounded (Set.range u))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) →
      w = xStar) :
    Tendsto (fun t ↦ toWeakSpace ℝ H (u t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨w, τ', hτ', hlim_w⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ u (ν (σ k))) fun k ↦ Set.mem_range_self _
  have hw : w = xStar := hcluster (fun k ↦ ν (σ (τ' k))) (hνσ.comp hτ') w hlim_w
  exact ⟨fun k ↦ σ (τ' k), hw ▸ hlim_w⟩

/-- Coupled maximal-monotonicity criterion via the Minty resolvent argument for $B \times A$. -/
private lemma mem_left_of_forall_add_inner_nonneg [CompleteSpace H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {xBar uBar vBar : H}
    (hmono : ∀ ⦃y w : H⦄, w ∈ B y → ∀ ⦃y' w' : H⦄, w' ∈ A y' →
      0 ≤ ⟪xBar - y, uBar - w⟫_ℝ + ⟪xBar - y', vBar - w'⟫_ℝ) :
    uBar ∈ B xBar := by
  let y : H := resolvent B 1 (xBar + uBar)
  let w : H := (1 : ℝ)⁻¹ • (xBar + uBar - y)
  let y' : H := resolvent A 1 (xBar + vBar)
  let w' : H := (1 : ℝ)⁻¹ • (xBar + vBar - y')
  have hineq := hmono (hB.sub_resolvent_mem zero_lt_one (xBar + uBar))
    (hA.sub_resolvent_mem zero_lt_one (xBar + vBar))
  have huw : uBar - w = -(xBar - y) := by simp only [w, inv_one, one_smul]; abel
  have hvw : vBar - w' = -(xBar - y') := by simp only [w', inv_one, one_smul]; abel
  rw [huw, hvw, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hineq
  have hxy : xBar = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg ‖xBar - y‖, sq_nonneg ‖xBar - y'‖])))
  have hu_eq : uBar = w := by simp only [w, inv_one, one_smul, ← hxy]; abel
  rw [hxy, hu_eq]
  exact hB.sub_resolvent_mem zero_lt_one (xBar + uBar)

end ConvergenceHelpers

/-! ### 4. General Weak Convergence Theorem for DYS (Theorem 7, `main.tex` L555–561) -/

section DYSConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Quantitative completed-square residual-cocoercivity inequality for Davis–Yin splitting at any
fixed point $z^* \in \mathrm{Fix}(\mathrm{T})$:
$$(1 - \tfrac{\tau}{4\beta}) \|z - \mathrm{T} z\|^2 +
  \tau \beta \|(C(\mathrm{J}_{\tau B} z) - C(\mathrm{J}_{\tau B} z^*)) -
    \tfrac{1}{2\beta}(z - \mathrm{T} z)\|^2 \le \langle z - \mathrm{T} z, z - z^* \rangle.$$ -/
theorem dys_residual_cocoercivity_ineq {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C τ)) (z : H) :
    (1 - τ / (4 * β)) * ‖z - davisYinOp A B C τ z‖ ^ 2 +
        τ * β * ‖(C (resolvent B τ z) - C (resolvent B τ zStar)) -
          (1 / (2 * β)) • (z - davisYinOp A B C τ z)‖ ^ 2 ≤
      ⟪z - davisYinOp A B C τ z, z - zStar⟫_ℝ := by
  set xB : H := resolvent B τ z
  set xA : H := resolvent A τ ((2 : ℝ) • xB - z - τ • C xB)
  set xStar : H := resolvent B τ zStar
  have hxA_star : xStar = resolvent A τ ((2 : ℝ) • xStar - zStar - τ • C xStar) := by
    have hfix : resolvent A τ ((2 : ℝ) • xStar - zStar - τ • C xStar) + zStar - xStar = zStar :=
      Function.mem_fixedPoints_iff.mp hzStar
    exact (sub_eq_zero.mp (by
      calc resolvent A τ ((2 : ℝ) • xStar - zStar - τ • C xStar) - xStar
          = (resolvent A τ ((2 : ℝ) • xStar - zStar - τ • C xStar) + zStar - xStar) - zStar := by
              abel
        _ = 0 := by rw [hfix, sub_self])).symm
  have hB_mono := hB.isSetMonotone (hB.sub_resolvent_mem hτ0 z) (hB.sub_resolvent_mem hτ0 zStar)
  rw [show τ⁻¹ • (z - xB) - τ⁻¹ • (zStar - xStar) = τ⁻¹ • ((z - zStar) - (xB - xStar)) by
      rw [← smul_sub]; congr 1; abel,
    real_inner_smul_right] at hB_mono
  have hB_nn := nonneg_of_mul_nonneg_right hB_mono (inv_pos.mpr hτ0)
  have hA_mono := hA.isSetMonotone
    (hA.sub_resolvent_mem hτ0 ((2 : ℝ) • xB - z - τ • C xB))
    ((hA.eq_resolvent_iff_mem hτ0).mp hxA_star)
  rw [show τ⁻¹ • ((2 : ℝ) • xB - z - τ • C xB - xA) -
        τ⁻¹ • ((2 : ℝ) • xStar - zStar - τ • C xStar - xStar) =
      τ⁻¹ • ((2 : ℝ) • (xB - xStar) - (z - zStar) - τ • (C xB - C xStar) - (xA - xStar)) by
      rw [← smul_sub]; congr 1; rw [smul_sub, smul_sub]; abel,
    real_inner_smul_right] at hA_mono
  have hA_nn := nonneg_of_mul_nonneg_right hA_mono (inv_pos.mpr hτ0)
  have hB_exp : 0 ≤ ⟪xB - xStar, z - zStar⟫_ℝ - ‖xB - xStar‖ ^ 2 := by
    rwa [inner_sub_right, real_inner_self_eq_norm_sq] at hB_nn
  have hA_exp : 0 ≤ 2 * ⟪xA - xStar, xB - xStar⟫_ℝ - ⟪xA - xStar, z - zStar⟫_ℝ -
      τ * ⟪xA - xStar, C xB - C xStar⟫_ℝ - ‖xA - xStar‖ ^ 2 := by
    rwa [inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hA_nn
  set u : H := z - davisYinOp A B C τ z
  set v : H := C xB - C xStar
  have hu_eq : u = (xB - xStar) - (xA - xStar) := by
    rw [show u = xB - xA from sub_davisYinOp_eq A B C τ z]; abel
  have hpair : ‖u‖ ^ 2 + τ * ⟪xA - xStar, v⟫_ℝ ≤ ⟪u, z - zStar⟫_ℝ := by
    rw [hu_eq, norm_sub_sq_real, inner_sub_left (xB - xStar) (xA - xStar) (z - zStar),
      real_inner_comm (xA - xStar) (xB - xStar)]
    linarith
  have hv_split : ⟪xA - xStar, v⟫_ℝ = ⟪xB - xStar, v⟫_ℝ - ⟪u, v⟫_ℝ := by
    rw [hu_eq, inner_sub_left (xB - xStar) (xA - xStar) v]; ring
  have hC_ineq : β * ‖v‖ ^ 2 ≤ ⟪xB - xStar, v⟫_ℝ := by rw [real_inner_comm]; exact hC xB xStar
  have hsq_id : β * ‖v - (1 / (2 * β)) • u‖ ^ 2 - (1 / (4 * β)) * ‖u‖ ^ 2 =
      β * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, real_inner_comm v u]
    field_simp [hβ.ne']; ring
  have hτ_ineq : τ * (β * ‖v - (1 / (2 * β)) • u‖ ^ 2 - (1 / (4 * β)) * ‖u‖ ^ 2) ≤
      τ * ⟪xA - xStar, v⟫_ℝ := by
    rw [hsq_id, hv_split]
    exact mul_le_mul_of_nonneg_left (by linarith) hτ0.le
  have hring : (1 - τ / (4 * β)) * ‖u‖ ^ 2 + τ * β * ‖v - (1 / (2 * β)) • u‖ ^ 2 =
      ‖u‖ ^ 2 + τ * (β * ‖v - (1 / (2 * β)) • u‖ ^ 2 - (1 / (4 * β)) * ‖u‖ ^ 2) := by ring
  linarith

/-- Vanishing of the DYS fixed-point residual $\|z_t - \mathrm{T} z_t\| \to 0$ along Algorithm 1
for $\tau \in (0, 4\beta)$. -/
theorem tendsto_norm_dysZ_sub_davisYinOp_zero {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β)
    (hsol : (zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_sum : ¬ Summable lam) (hlam_sq : Summable (fun t ↦ lam t ^ 2))
    (z₀ : H) :
    Tendsto (fun t ↦ ‖dysZ A B C τ lam z₀ t - davisYinOp A B C τ (dysZ A B C τ lam z₀ t)‖)
      atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := hsol
  obtain ⟨z₀Star, hz₀Star, -⟩ := exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd hA hB C hτ0 hx₀
  obtain ⟨hη, hF⟩ := isCocoercive_id_sub_davisYinOp_pos hA hB hC hβ hτ0 hτ1
  exact (exists_fejerMonotone_tail_and_tendsto_norm_zero hF hη ⟨z₀Star, hz₀Star⟩
    (fun t ↦ (hlam_mem t).1) hlam_sum hlam_sq z₀).2

/-- Strong convergence $C(x_{t+1}^{\mathrm{B}}) \to C(x^*)$ once $z_t \rightharpoonup z^*$ weakly
and $\|z_t - \mathrm{T} z_t\| \to 0$. -/
theorem tendsto_apply_dysXB_of_tendsto_dysZ {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β)
    {lam : ℕ → ℝ} {z₀ zStar : H}
    (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C τ))
    (hz_weak : Tendsto (fun t ↦ toWeakSpace ℝ H (dysZ A B C τ lam z₀ t)) atTop
      (𝓝 (toWeakSpace ℝ H zStar)))
    (hres_norm : Tendsto
      (fun t ↦ ‖dysZ A B C τ lam z₀ t - davisYinOp A B C τ (dysZ A B C τ lam z₀ t)‖)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ C (dysXB A B C τ lam z₀ t)) atTop (𝓝 (C (resolvent B τ zStar))) := by
  set T := davisYinOp A B C τ
  set z := dysZ A B C τ lam z₀
  set xB := dysXB A B C τ lam z₀
  set xStar := resolvent B τ zStar
  have hη : 0 < 1 - τ / (4 * β) := (isCocoercive_id_sub_davisYinOp_pos hA hB hC hβ hτ0 hτ1).1
  obtain ⟨M, hz_bdd⟩ := exists_norm_sub_le_of_tendsto_toWeakSpace hz_weak
  let w : ℕ → H := fun t ↦ (C (xB t) - C xStar) - (1 / (2 * β)) • (z t - T (z t))
  have hw_sq_le : ∀ t : ℕ, ‖w t‖ ^ 2 ≤ (τ * β)⁻¹ * (M * ‖z t - T (z t)‖) := fun t ↦ by
    have hineq := dys_residual_cocoercivity_ineq hA hB hC hβ hτ0 hzStar (z t)
    have hnn : 0 ≤ (1 - τ / (4 * β)) * ‖z t - T (z t)‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
    have hcs : ⟪z t - T (z t), z t - zStar⟫_ℝ ≤ M * ‖z t - T (z t)‖ := by
      have h1 := real_inner_le_norm (z t - T (z t)) (z t - zStar)
      have h2 := mul_le_mul_of_nonneg_left (hz_bdd t) (norm_nonneg (z t - T (z t)))
      linarith
    have hmul : τ * β * ‖w t‖ ^ 2 ≤ M * ‖z t - T (z t)‖ := by
      change τ * β * ‖(C (resolvent B τ (z t)) - C xStar) -
        (1 / (2 * β)) • (z t - T (z t))‖ ^ 2 ≤ M * ‖z t - T (z t)‖
      linarith
    exact (le_inv_mul_iff₀ (mul_pos hτ0 hβ)).mpr hmul
  have hw_sq_tendsto : Tendsto (fun t ↦ ‖w t‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ sq_nonneg _) hw_sq_le
      (by simpa using (hres_norm.const_mul M).const_mul (τ * β)⁻¹)
  have hw_norm_tendsto : Tendsto (fun t ↦ ‖w t‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      hw_sq_tendsto.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [hN t ht, norm_nonneg (w t)]
  have hw_tendsto : Tendsto w atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hw_norm_tendsto
  have hscaled : Tendsto (fun t ↦ (1 / (2 * β)) • (z t - T (z t))) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hres_norm).const_smul (1 / (2 * β))
  have hsub : Tendsto (fun t ↦ C (xB t) - C xStar) atTop (𝓝 0) := by
    have hadd := hw_tendsto.add hscaled
    rw [add_zero] at hadd
    exact hadd.congr fun t ↦ by simp only [w, sub_add_cancel]
  exact tendsto_sub_nhds_zero_iff.mp hsub

/-- **Theorem 7** (`main.tex` L555–561): Let $A, B$ be maximally monotone and $C$ be
$\beta$-cocoercive ($\beta > 0$) on a real Hilbert space $H$, assume
$\mathrm{zer}(A + B + C) \neq \emptyset$, and take $\tau \in (0, 4\beta)$ and
$\lambda_t \in [0, 1]$ satisfying $\sum_{t=0}^\infty \lambda_t = \infty$ (`¬ Summable lam`) and
$\sum_{t=0}^\infty \lambda_t^2 < \infty$. Then from any initial point $z_0 \in H$, the
Krasnosel'skii–Mann DYS sequence $z_t$ (Algorithm 1) converges weakly to a fixed point $z^*$ of
$\mathrm{T}$, and both $x_{t+1}^{\mathrm{B}}$ and $x_{t+1}^{\mathrm{A}}$ converge weakly to the
solution $x^* = \mathrm{J}_{\tau B}(z^*) \in \mathrm{zer}(A + B + C)$. -/
theorem dys_convergence {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β)
    (hsol : (zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_sum : ¬ Summable lam) (hlam_sq : Summable (fun t ↦ lam t ^ 2))
    (z₀ : H) :
    ∃ zStar xStar : H,
      zStar ∈ Function.fixedPoints (davisYinOp A B C τ) ∧
      xStar = resolvent B τ zStar ∧
      xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (dysZ A B C τ lam z₀ t)) atTop
        (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (dysXB A B C τ lam z₀ t)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (dysXA A B C τ lam z₀ t)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  set T : H → H := davisYinOp A B C τ
  set F : H → H := fun z ↦ z - T z
  set z : ℕ → H := dysZ A B C τ lam z₀
  set xB : ℕ → H := dysXB A B C τ lam z₀
  set xA : ℕ → H := dysXA A B C τ lam z₀
  obtain ⟨x₀, hx₀⟩ := hsol
  obtain ⟨z₀Star, hz₀Star, -⟩ := exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd hA hB C hτ0 hx₀
  have hfix : (Function.fixedPoints T).Nonempty := ⟨z₀Star, hz₀Star⟩
  obtain ⟨hη, hF⟩ := isCocoercive_id_sub_davisYinOp_pos hA hB hC hβ hτ0 hτ1
  obtain ⟨⟨N₀, hfejer⟩, hres_norm⟩ :=
    exists_fejerMonotone_tail_and_tendsto_norm_zero hF hη hfix
      (fun t ↦ (hlam_mem t).1) hlam_sum hlam_sq z₀
  have hres_tendsto : Tendsto (fun t ↦ F (z t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hres_norm
  have hF_max : IsMaximalMonotone (ofFun F) := isMaximalMonotone_ofFun_of_isCocoercive hF hη
  obtain ⟨zStar, ⟨hzStar, hz_tail_weak⟩, -⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfix fun φ hφ w hw ↦ by
      have h0_mem : (0 : H) ∈ ofFun F w :=
        hF_max.mem_of_tendsto_toWeakSpace_of_tendsto hw
          (hres_tendsto.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)) (fun _ ↦ rfl)
      exact (sub_eq_zero.mp (mem_ofFun_iff.mp h0_mem).symm).symm
  have hz_weak : Tendsto (fun t ↦ toWeakSpace ℝ H (z t)) atTop (𝓝 (toWeakSpace ℝ H zStar)) :=
    (tendsto_add_atTop_iff_nat N₀).mp hz_tail_weak
  set xStar : H := resolvent B τ zStar
  have hxStar_sol : xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) :=
    mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hτ0 hzStar
  have hC_tendsto : Tendsto (fun t ↦ C (xB t)) atTop (𝓝 (C xStar)) :=
    tendsto_apply_dysXB_of_tendsto_dysZ hA hB hC hβ hτ0 hτ1 hzStar hz_weak hres_norm
  have hxA_eq_all : ∀ t : ℕ, xA t = xB t - F (z t) := fun t ↦ by
    have hgap : F (z t) = xB t - xA t := dysZ_sub_davisYinOp_eq A B C τ lam z₀ t
    rw [hgap]; abel
  have hxB_bdd : Bornology.IsBounded (Set.range xB) := by
    obtain ⟨M, hz_bdd⟩ := exists_norm_sub_le_of_tendsto_toWeakSpace hz_weak
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖xStar‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hlip := (hB.isFirmlyNonexpansive_resolvent hτ0).lipschitzWith_one.dist_le_mul (z t) zStar
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    change ‖xB t - xStar‖ ≤ ‖z t - zStar‖ at hlip
    linarith [norm_le_insert' (xB t) xStar, hz_bdd t]
  have hxB_weak : Tendsto (fun t ↦ toWeakSpace ℝ H (xB t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_toWeakSpace_of_isBounded_of_subseq_eq hxB_bdd fun φ hφ xBar hxB_φ ↦ ?_
    have hz_φ : Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k))) atTop (𝓝 (toWeakSpace ℝ H zStar)) :=
      hz_weak.comp hφ.tendsto_atTop
    have hF_φ : Tendsto (fun k ↦ F (z (φ k))) atTop (𝓝 0) :=
      hres_tendsto.comp hφ.tendsto_atTop
    have hC_φ : Tendsto (fun k ↦ C (xB (φ k))) atTop (𝓝 (C xStar)) :=
      hC_tendsto.comp hφ.tendsto_atTop
    have hxA_φ : Tendsto (fun k ↦ toWeakSpace ℝ H (xA (φ k))) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
      have hsub := tendsto_toWeakSpace_sub hxB_φ (tendsto_toWeakSpace_of_tendsto hF_φ)
      rw [sub_zero] at hsub
      exact hsub.congr fun k ↦ by rw [hxA_eq_all (φ k)]
    let u : ℕ → H := fun k ↦ τ⁻¹ • (z (φ k) - xB (φ k))
    let v : ℕ → H := fun k ↦
      τ⁻¹ • ((2 : ℝ) • xB (φ k) - z (φ k) - τ • C (xB (φ k)) - xA (φ k))
    let uBar : H := τ⁻¹ • (zStar - xBar)
    let vBar : H := -C xStar - uBar
    have hu_mem : ∀ k : ℕ, u k ∈ B (xB (φ k)) := fun k ↦ hB.sub_resolvent_mem hτ0 (z (φ k))
    have hv_mem : ∀ k : ℕ, v k ∈ A (xA (φ k)) := fun k ↦
      hA.sub_resolvent_mem hτ0 ((2 : ℝ) • xB (φ k) - z (φ k) - τ • C (xB (φ k)))
    have huv_eq : ∀ k : ℕ, u k + v k = τ⁻¹ • F (z (φ k)) - C (xB (φ k)) := fun k ↦ by
      have hgap : F (z (φ k)) = xB (φ k) - xA (φ k) := dysZ_sub_davisYinOp_eq A B C τ lam z₀ (φ k)
      simp only [u, v]
      rw [← smul_add, two_smul,
        show (z (φ k) - xB (φ k)) + (xB (φ k) + xB (φ k) - z (φ k) - τ • C (xB (φ k)) -
            xA (φ k)) = (xB (φ k) - xA (φ k)) - τ • C (xB (φ k)) by abel,
        smul_sub, inv_smul_smul₀ hτ0.ne', hgap]
    have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uBar)) :=
      tendsto_toWeakSpace_smul (tendsto_toWeakSpace_sub hz_φ hxB_φ)
    have huv_strong : Tendsto (fun k ↦ u k + v k) atTop (𝓝 (-C xStar)) := by
      have h1 : Tendsto (fun k ↦ τ⁻¹ • F (z (φ k))) atTop (𝓝 0) := by
        simpa using hF_φ.const_smul τ⁻¹
      have hsub := h1.sub hC_φ
      rw [zero_sub] at hsub
      exact hsub.congr fun k ↦ (huv_eq k).symm
    have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (v k)) atTop (𝓝 (toWeakSpace ℝ H vBar)) :=
      (tendsto_toWeakSpace_sub (tendsto_toWeakSpace_of_tendsto huv_strong) hu_weak).congr fun k ↦ by
        simp only [add_sub_cancel_left]
    have huBar_mem : uBar ∈ B xBar := by
      refine mem_left_of_forall_add_inner_nonneg hA hB (vBar := vBar) fun y w hw y' w' hw' ↦ ?_
      have h1 := tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hxB_φ huv_strong
      have h2 : Tendsto (fun k ↦ ⟪xA (φ k) - xB (φ k), v k⟫_ℝ) atTop (𝓝 0) := by
        have ht := tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hv_weak
          (show Tendsto (fun k ↦ -F (z (φ k))) atTop (𝓝 0) by simpa using hF_φ.neg)
        rw [inner_zero_right] at ht
        exact ht.congr fun k ↦ by rw [hxA_eq_all (φ k), sub_sub_cancel_left, real_inner_comm]
      have h3 := tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hxB_φ (tendsto_const_nhds (x := w))
      have h4 : Tendsto (fun k ↦ ⟪y, u k⟫_ℝ) atTop (𝓝 ⟪y, uBar⟫_ℝ) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (innerSL ℝ y)
      have h5 :=
        tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hxA_φ (tendsto_const_nhds (x := w'))
      have h6 : Tendsto (fun k ↦ ⟪y', v k⟫_ℝ) atTop (𝓝 ⟪y', vBar⟫_ℝ) :=
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_weak) (innerSL ℝ y')
      have hcomb := (((((h1.add h2).sub h3).sub h4).add
        (tendsto_const_nhds (x := ⟪y, w⟫_ℝ))).sub h5).sub h6 |>.add
        (tendsto_const_nhds (x := ⟪y', w'⟫_ℝ))
      have hlim_eq : ⟪xBar, -C xStar⟫_ℝ + 0 - ⟪xBar, w⟫_ℝ - ⟪y, uBar⟫_ℝ + ⟪y, w⟫_ℝ -
          ⟪xBar, w'⟫_ℝ - ⟪y', vBar⟫_ℝ + ⟪y', w'⟫_ℝ =
          ⟪xBar - y, uBar - w⟫_ℝ + ⟪xBar - y', vBar - w'⟫_ℝ := by
        have hsumBar : ⟪xBar, -C xStar⟫_ℝ = ⟪xBar, uBar⟫_ℝ + ⟪xBar, vBar⟫_ℝ := by
          rw [← inner_add_right]; congr 1; simp only [vBar]; abel
        rw [hsumBar, inner_sub_left xBar y, inner_sub_left xBar y', inner_sub_right xBar uBar,
          inner_sub_right y uBar, inner_sub_right xBar vBar, inner_sub_right y' vBar]
        ring
      rw [hlim_eq] at hcomb
      have hcongr : Tendsto (fun k ↦ ⟪xB (φ k) - y, u k - w⟫_ℝ + ⟪xA (φ k) - y', v k - w'⟫_ℝ)
          atTop (𝓝 (⟪xBar - y, uBar - w⟫_ℝ + ⟪xBar - y', vBar - w'⟫_ℝ)) :=
        hcomb.congr fun k ↦ by
          rw [inner_add_right (xB (φ k)) (u k) (v k), inner_sub_left (xA (φ k)) (xB (φ k)) (v k),
            inner_sub_left (xB (φ k)) y, inner_sub_left (xA (φ k)) y',
            inner_sub_right (xB (φ k)) (u k), inner_sub_right y (u k),
            inner_sub_right (xA (φ k)) (v k), inner_sub_right y' (v k)]
          ring
      exact ge_of_tendsto hcongr <| Eventually.of_forall fun k ↦
        add_nonneg (hB.isSetMonotone (hu_mem k) hw) (hA.isSetMonotone (hv_mem k) hw')
    exact (hB.eq_resolvent_iff_mem hτ0).mpr huBar_mem
  have hxA_weak : Tendsto (fun t ↦ toWeakSpace ℝ H (xA t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    have hsub := tendsto_toWeakSpace_sub hxB_weak (tendsto_toWeakSpace_of_tendsto hres_tendsto)
    rw [sub_zero] at hsub
    exact hsub.congr fun t ↦ by rw [hxA_eq_all t]
  exact ⟨zStar, xStar, hzStar, rfl, hxStar_sol, hz_weak, hxB_weak, hxA_weak⟩

/-- Equivalent formulation of **Theorem 7** (`main.tex` L555–561) stated with explicit divergence
of partial sums $\sum_{t=0}^{n-1} \lambda_t \to +\infty$ instead of `¬ Summable lam`. -/
theorem dys_convergence_of_tendsto_sum {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β τ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 4 * β)
    (hsol : (zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hlam_sum : Tendsto (fun n ↦ ∑ t ∈ Finset.range n, lam t) atTop atTop)
    (hlam_sq : Summable (fun t ↦ lam t ^ 2))
    (z₀ : H) :
    ∃ zStar xStar : H,
      zStar ∈ Function.fixedPoints (davisYinOp A B C τ) ∧
      xStar = resolvent B τ zStar ∧
      xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (dysZ A B C τ lam z₀ t)) atTop
        (𝓝 (toWeakSpace ℝ H zStar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (dysXB A B C τ lam z₀ t)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (dysXA A B C τ lam z₀ t)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hnot_sum : ¬ Summable lam := fun hsum ↦
    not_tendsto_atTop_of_tendsto_nhds hsum.hasSum.tendsto_sum_nat hlam_sum
  exact dys_convergence hA hB hC hβ hτ0 hτ1 hsol hlam_mem hnot_sum hlam_sq z₀

end DYSConvergence

end Papers.arxiv_2510_12425
