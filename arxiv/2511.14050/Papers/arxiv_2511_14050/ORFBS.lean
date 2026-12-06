module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Aviv Gibali, Cuijie Zhang,
   Yuchao Tang, "Nonlinear three-operator splitting algorithms with momentum for monotone
   inclusions", arXiv:2511.14050, https://arxiv.org/abs/2511.14050. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14050.WeightedSetting

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonlinear Outer Reflected Forward-Backward Splitting (ORFBS) with Momentum

Section 3.3 of *Nonlinear three-operator splitting algorithms with momentum for monotone
inclusions* (`arXiv:2511.14050v1`):

1. **Algorithm 3.3**: `IsORFBSSeq` and existence/uniqueness of iterates
   `exists_isORFBSSeq` via the warped resolvent $(M_k + A)^{-1}$.
2. **Lyapunov function and descent (Eq. (45), Lemma 3.3)**: `orfbsS`,
   `orfbsNu`, `orfbsS_succ_add_inner_le`, and `orfbsS_succ_le`.
3. **Weak convergence (Theorem 3.5, repaired)**: `orfbs_tendsto_toWeakSpace`
   under the consistent step-size condition $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$ and
   $\nu_k \ge \varepsilon > 0$, proved via Minty's trick on $B$ and weighted Opial uniqueness on
   $a_k = x_k + \gamma S^{-1} B x_{k-1}$.
4. **Specializations (Remark 3.3)**: classical ORFBS (`orfbs_classical_tendsto_toWeakSpace`) and
   the four-operator splitting scheme Eq. (57)
   (`fourOpORFBS_tendsto_toWeakSpace`).
5. **Linear convergence (Theorem 3.6, repaired)**:
   `orfbs_rlinear_of_stronglyMonotone_A` under strong monotonicity of $A$.

## Source correspondence

- `momentum.tex:911-931` (Algorithm 3.3): `IsORFBSSeq`, `exists_isORFBSSeq`.
- `momentum.tex:933-938` (Eq. (45)): `orfbsS`.
- `momentum.tex:941-1057` (Lemma 3.3, Eq. (46)):
  `orfbsS_succ_add_inner_le`, `orfbsS_succ_le`.
- `momentum.tex:1059-1148` (Theorem 3.5): `orfbs_tendsto_toWeakSpace`.
- `momentum.tex:1150-1180` (Remark 3.3): `orfbs_classical_tendsto_toWeakSpace`,
  `fourOpORFBS_tendsto_toWeakSpace`.
- `momentum.tex:1186-1293` (Theorem 3.6):
  `orfbs_rlinear_of_stronglyMonotone_A`.

## Formalization Notes

- Theorem 3.5: original conditions (i)–(iii) are mutually inconsistent when
  $\mu > 0$ and $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$, and fail at the equality boundary.
  Replaced with $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$ and $\nu_k \ge \varepsilon > 0$; the
  weak-limit identification step uses Minty's trick on $B$.
- Theorem 3.6: original lower bound on $\alpha$ and $\varepsilon_8$ contradict
  Theorem 3.5(i) and omit $L_k = 0$ guards in $\nu / (2 L_k)$; repaired with consistent bounds
  and a $k$-independent rate $r \in (0, 1)$. See `Errata.lean` and `README.md#formalization-notes`.
-/

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_14050

open MonotoneOperator

public section

section Algorithm33

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Algorithm 3.3**: sequence characterization of the nonlinear outer
reflected forward-backward splitting (ORFBS) algorithm with momentum and constant step size
$\gamma > 0$, using `seqPrev xPrev₀ x k` for $x_{k-1}$ ($x_{-1} = x_{\mathrm{prev},0}$). -/
@[nolint defsWithUnderscore, expose]
def IsORFBSSeq {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γ : ℝ) (xPrev₀ : H) (x y u : ℕ → H) : Prop :=
  ∀ k : ℕ,
    M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k) ∈ A (y k) ∧
    x (k + 1) =
      y k - γ • metricInv hS (B (x k)) + γ • metricInv hS (B (seqPrev xPrev₀ x k)) ∧
    u (k + 1) = (γ • M k (y k) - S (y k)) - (γ • M k (x k) - S (x k))

theorem isORFBSSeq_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γ : ℝ) (xPrev₀ : H) (x y u : ℕ → H) :
    IsORFBSSeq hS A B C M γ xPrev₀ x y u =
      ∀ k : ℕ,
        M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k) ∈ A (y k) ∧
        x (k + 1) =
          y k - γ • metricInv hS (B (x k)) + γ • metricInv hS (B (seqPrev xPrev₀ x k)) ∧
        u (k + 1) = (γ • M k (y k) - S (y k)) - (γ • M k (x k) - S (x k)) := rfl

@[simp, grind =]
theorem isORFBSSeq_iff {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γ : ℝ} {xPrev₀ : H} {x y u : ℕ → H} :
    IsORFBSSeq hS A B C M γ xPrev₀ x y u ↔
      ∀ k : ℕ,
        M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k) ∈ A (y k) ∧
        x (k + 1) =
          y k - γ • metricInv hS (B (x k)) + γ • metricInv hS (B (seqPrev xPrev₀ x k)) ∧
        u (k + 1) = (γ • M k (y k) - S (y k)) - (γ • M k (x k) - S (x k)) :=
  Iff.rfl

/-- **Existence and uniqueness of Algorithm 3.3 iterates**: for any maximally monotone $A$,
momentum kernels $M_k$ satisfying `MomentumKernelAssumption`, and initial points
$x_0, x_{-1}, u_0 \in H$, there exists a unique triple of sequences `(x, y, u)` satisfying
`IsORFBSSeq` with `x 0 = x₀` and `u 0 = u₀`. -/
theorem exists_isORFBSSeq {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    (B C : H → H) {M : ℕ → H → H} {γSeq : ℕ → ℝ} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M γSeq L γ) (x₀ xPrev₀ u₀ : H) :
    ∃! triple : (ℕ → H) × (ℕ → H) × (ℕ → H),
      triple.1 0 = x₀ ∧ triple.2.2 0 = u₀ ∧
        IsORFBSSeq hS A B C M γ xPrev₀ triple.1 triple.2.1 triple.2.2 := by
  classical
  let yStep : ℕ → H → H → H := fun k xk uk ↦
    (existsUnique_add_kernel_mem hA hM k (M k xk - (B xk + C xk) + γ⁻¹ • uk)).exists.choose
  have hyStep_spec : ∀ k xk uk,
      M k xk - (B xk + C xk) + γ⁻¹ • uk - M k (yStep k xk uk) ∈ A (yStep k xk uk) :=
    fun k xk uk ↦
      (existsUnique_add_kernel_mem hA hM k (M k xk - (B xk + C xk) + γ⁻¹ • uk)).exists.choose_spec
  let state : ℕ → H × H × H := Nat.rec (x₀, xPrev₀, u₀) fun k s ↦
    let yk := yStep k s.1 s.2.2
    let xNext := yk - γ • metricInv hS (B s.1) + γ • metricInv hS (B s.2.1)
    let uNext := (γ • M k yk - S yk) - (γ • M k s.1 - S s.1)
    (xNext, s.1, uNext)
  let x : ℕ → H := fun k ↦ (state k).1
  let u : ℕ → H := fun k ↦ (state k).2.2
  let y : ℕ → H := fun k ↦ yStep k (x k) (u k)
  have hprev : ∀ k, (state k).2.1 = seqPrev xPrev₀ x k := by
    intro k
    cases k <;> rfl
  refine ⟨(x, y, u), ⟨rfl, rfl, fun k ↦ ⟨hyStep_spec k (x k) (u k), ?_, rfl⟩⟩, ?_⟩
  · change (state (k + 1)).1 = _
    dsimp only [state]
    rw [hprev k]
  · rintro ⟨x', y', u'⟩ ⟨hx'0, hu'0, hseq'⟩
    dsimp only at hx'0 hu'0 hseq'
    have hy_of : ∀ k, x' k = x k → u' k = u k → y' k = y k := by
      intro k hxk huk
      obtain ⟨hmem_k, _, _⟩ := hseq' k
      obtain ⟨y0, _, hy0_uniq⟩ := existsUnique_add_kernel_mem hA hM k
        (M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k)
      have hmem' : M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y' k) ∈ A (y' k) := by
        rw [← hxk, ← huk]; exact hmem_k
      exact (hy0_uniq (y' k) hmem').trans (hy0_uniq (y k) (hyStep_spec k (x k) (u k))).symm
    have hinv : ∀ k, x' k = x k ∧ u' k = u k ∧ seqPrev xPrev₀ x' k = seqPrev xPrev₀ x k := by
      intro k
      induction k with
      | zero => exact ⟨hx'0, hu'0, rfl⟩
      | succ k ih =>
        obtain ⟨_, hx_k, hu_k⟩ := hseq' k
        have hy_eq : y' k = y k := hy_of k ih.1 ih.2.1
        refine ⟨?_, ?_, ?_⟩
        · rw [hx_k, hy_eq, ih.1, ih.2.2]
          change _ = (state (k + 1)).1
          dsimp only [state]
          rw [hprev k]
        · rw [hu_k, hy_eq, ih.1]
        · exact ih.1
    ext k
    · exact (hinv k).1
    · exact congr_fun (funext fun m ↦ hy_of m (hinv m).1 (hinv m).2.1) k
    · exact (hinv k).2.1

end Algorithm33

section LyapunovAndLemma33

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lyapunov function $S_k(x)$ (Eq. (45))**: energy functional for Algorithm 3.3. -/
@[nolint defsWithUnderscore, expose]
noncomputable def orfbsS {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (B : H → H)
    (μ γ ε₅ ε₆ α : ℝ) (L : ℕ → ℝ) (xPrev₀ : H)
    (x y u : ℕ → H) (k : ℕ) (xStar : H) : ℝ :=
  metricNorm S
      ((x k + γ • metricInv hS (B (seqPrev xPrev₀ x k))) -
        (γ • metricInv hS (B xStar) + xStar)) ^ 2 +
    2 * ⟪u k, x k - xStar⟫_ℝ +
    L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
    ((α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)) *
      metricNorm S (x k - seqPrev xPrev₀ x k) ^ 2

theorem orfbsS_def {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (B : H → H)
    (μ γ ε₅ ε₆ α : ℝ) (L : ℕ → ℝ) (xPrev₀ : H)
    (x y u : ℕ → H) (k : ℕ) (xStar : H) :
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar =
      metricNorm S
          ((x k + γ • metricInv hS (B (seqPrev xPrev₀ x k))) -
            (γ • metricInv hS (B xStar) + xStar)) ^ 2 +
        2 * ⟪u k, x k - xStar⟫_ℝ +
        L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
        ((α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)) *
          metricNorm S (x k - seqPrev xPrev₀ x k) ^ 2 := rfl

@[simp, grind =]
theorem orfbsS_apply {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (B : H → H)
    (μ γ ε₅ ε₆ α : ℝ) (L : ℕ → ℝ) (xPrev₀ : H)
    (x y u : ℕ → H) (k : ℕ) (xStar : H) :
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar =
      metricNorm S
          ((x k + γ • metricInv hS (B (seqPrev xPrev₀ x k))) -
            (γ • metricInv hS (B xStar) + xStar)) ^ 2 +
        2 * ⟪u k, x k - xStar⟫_ℝ +
        L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
        ((α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)) *
          metricNorm S (x k - seqPrev xPrev₀ x k) ^ 2 := rfl

/-- Step-size descent coefficient $\nu_k$ appearing in Lemma 3.3 (Eq. (46)), Theorem 3.5,
and Theorem 3.6. -/
@[nolint defsWithUnderscore, expose]
noncomputable def orfbsNu (μ β γ ε₅ ε₆ α : ℝ) (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - L (k - 1) - L k - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅ -
    ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)

theorem orfbsNu_def (μ β γ ε₅ ε₆ α : ℝ) (L : ℕ → ℝ) (k : ℕ) :
    orfbsNu μ β γ ε₅ ε₆ α L k =
      1 - L (k - 1) - L k - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅ -
        ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) := rfl

@[simp, grind =]
theorem orfbsNu_apply (μ β γ ε₅ ε₆ α : ℝ) (L : ℕ → ℝ) (k : ℕ) :
    orfbsNu μ β γ ε₅ ε₆ α L k =
      1 - L (k - 1) - L k - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅ -
        ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) := rfl

private lemma metricNorm_uk_le {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u)
    {k : ℕ} (hk : 1 ≤ k) :
    metricNorm (metricInv hS) (u k) ≤ L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  rw [(hseq m).2.2]
  exact hM.lipschitz_kernel m (y m) (x m)

private lemma two_mul_inner_le_of_isMetricLipschitz {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {c : ℝ} (hc : 0 ≤ c) (a b : H)
    (ha : metricNorm (metricInv hS) a ≤ c * metricNorm S b) (z : H) :
    2 * ⟪a, z⟫_ℝ ≤ c * metricNorm S b ^ 2 + c * metricNorm S z ^ 2 := by
  have hcs := (le_abs_self ⟪a, z⟫_ℝ).trans (abs_inner_le_metricNormInv hS a z)
  have h1 : metricNorm (metricInv hS) a * metricNorm S z ≤
      (c * metricNorm S b) * metricNorm S z :=
    mul_le_mul_of_nonneg_right ha (metricNorm_nonneg S z)
  have hsq : 0 ≤ (metricNorm S b - metricNorm S z) ^ 2 := sq_nonneg _
  have hmul : 2 * ((c * metricNorm S b) * metricNorm S z) ≤
      c * metricNorm S b ^ 2 + c * metricNorm S z ^ 2 := by
    have : 0 ≤ c * (metricNorm S b - metricNorm S z) ^ 2 := mul_nonneg hc hsq
    linarith [show c * (metricNorm S b - metricNorm S z) ^ 2 =
      c * metricNorm S b ^ 2 + c * metricNorm S z ^ 2 -
        2 * ((c * metricNorm S b) * metricNorm S z) by ring]
  linarith

private lemma metricNorm_shift_sq {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (γ : ℝ) (x z b : H) :
    metricNorm S ((x + γ • metricInv hS b) - z) ^ 2 =
      metricNorm S (x - z) ^ 2 + 2 * γ * ⟪b, x - z⟫_ℝ +
        γ ^ 2 * metricNorm (metricInv hS) b ^ 2 := by
  have heq : (x + γ • metricInv hS b) - z = (x - z) + γ • metricInv hS b := by abel
  rw [heq, metricNorm_add_sq hS, metricNorm_smul, metricNorm_apply_metricInv]
  have h1 : ⟪x - z, S (γ • metricInv hS b)⟫_ℝ = γ * ⟪b, x - z⟫_ℝ := by
    rw [map_smul, inner_smul_right, apply_metricInv, real_inner_comm]
  rw [h1, mul_pow, sq_abs]
  ring

omit [CompleteSpace H] in
private lemma metricNorm_add_young_sq {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {ε : ℝ} (hε : 0 < ε) (u v : H) :
    metricNorm S (u + v) ^ 2 ≤
      (1 + ε) * metricNorm S u ^ 2 + (1 + ε⁻¹) * metricNorm S v ^ 2 := by
  rw [metricNorm_add_sq hS]
  have hcs := (le_abs_self ⟪u, S v⟫_ℝ).trans (abs_inner_metric_le hS u v)
  set a := metricNorm S u
  set b := metricNorm S v
  have hsq : 0 ≤ (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b) ^ 2 := sq_nonneg _
  have hr : Real.sqrt ε * Real.sqrt ε⁻¹ = 1 := by
    rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
  have hid : (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b) ^ 2 =
      ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b) := by
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt (inv_pos.mpr hε).le]
    have hcross : 2 * (Real.sqrt ε * a) * (Real.sqrt ε⁻¹ * b) =
        2 * (Real.sqrt ε * Real.sqrt ε⁻¹) * (a * b) := by ring
    rw [hcross, hr]
    ring
  linarith

/-- Core one-step descent inequality for Algorithm 3.3 under `ρ`-strong monotonicity of `A`
(`ρ ≥ 0`), keeping the `2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ`,
`2 * γ * ρ * metricNorm S (y k - xStar) ^ 2`, and `α * metricNorm S (x k - x (k - 1)) ^ 2` terms. -/
theorem orfbs_step_strong_core {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hThree : ThreeOperatorAssumption hS A B C μ β)
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {ρ : ℝ} (hA_strong : IsSetMetricStronglyMonotone hS ρ A)
    {ε₅ ε₆ α : ℝ} (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)))
    {k : ℕ} (hk : 1 ≤ k) :
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u (k + 1) xStar +
      2 * γ * ρ * metricNorm S (y k - xStar) ^ 2 +
      2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ +
      α * metricNorm S (x k - x (k - 1)) ^ 2 +
      orfbsNu μ β γ ε₅ ε₆ α L k * metricNorm S (y k - x k) ^ 2 ≤
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar := by
  have hSinv := isMetricOperator_metricInv_uncond hS
  have hprev_k : seqPrev xPrev₀ x k = x (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  obtain ⟨hmem_k, hx_next, hu_next⟩ := hseq k
  rw [hprev_k] at hx_next
  obtain ⟨aStar, haStar, vStar, hvStar, hsumStar⟩ := (mem_opAdd_iff).mp hxStar
  rw [mem_ofFun_iff] at hvStar
  have haStar_eq : aStar = -(B xStar + C xStar) := by
    calc aStar = (aStar + vStar) - vStar := by abel
      _ = 0 - (B xStar + C xStar) := by rw [hsumStar, hvStar]
      _ = -(B xStar + C xStar) := zero_sub _
  rw [haStar_eq] at haStar
  have hmonoA : ρ * metricNorm S (y k - xStar) ^ 2 ≤
      ⟪(M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k)) -
        (-(B xStar + C xStar)), y k - xStar⟫_ℝ :=
    hA_strong hmem_k haStar
  have h2gA : 2 * γ * ρ * metricNorm S (y k - xStar) ^ 2 ≤
      2 * ⟪S (x k) - S (y k), y k - xStar⟫_ℝ +
        2 * ⟪u k - u (k + 1), y k - xStar⟫_ℝ -
        2 * γ * ⟪B (x k) - B xStar, y k - xStar⟫_ℝ -
        2 * γ * ⟪C (x k) - C xStar, y k - xStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hmonoA (by linarith [hM.gamma_pos] : 0 ≤ 2 * γ)
    have hvec : (2 * γ) • ((M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k)) -
        (-(B xStar + C xStar))) =
        (2 : ℝ) • ((S (x k) - S (y k)) + (u k - u (k + 1)) -
          γ • (B (x k) - B xStar) - γ • (C (x k) - C xStar)) := by
      have hu_sub : u (k + 1) = γ • (M k (y k) - M k (x k)) - (S (y k) - S (x k)) := by
        rw [hu_next]; module
      calc (2 * γ) • ((M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k)) -
            (-(B xStar + C xStar)))
          = (2 : ℝ) • ((γ * γ⁻¹) • u k - γ • (M k (y k) - M k (x k)) -
              γ • (B (x k) - B xStar) - γ • (C (x k) - C xStar)) := by module
        _ = (2 : ℝ) • ((S (x k) - S (y k)) + (u k - u (k + 1)) -
              γ • (B (x k) - B xStar) - γ • (C (x k) - C xStar)) := by
            rw [mul_inv_cancel₀ hM.gamma_pos.ne', one_smul, hu_sub]
            module
    have hinner_eq : (2 * γ) *
        ⟪(M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k)) -
          (-(B xStar + C xStar)), y k - xStar⟫_ℝ =
        2 * ⟪S (x k) - S (y k), y k - xStar⟫_ℝ +
          2 * ⟪u k - u (k + 1), y k - xStar⟫_ℝ -
          2 * γ * ⟪B (x k) - B xStar, y k - xStar⟫_ℝ -
          2 * γ * ⟪C (x k) - C xStar, y k - xStar⟫_ℝ := by
      rw [← real_inner_smul_left, hvec, real_inner_smul_left]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      ring
    linarith
  -- Step (55): `2 ⟪S x_k - S y_k, y_k - xStar⟫`
  have h55 : 2 * ⟪S (x k) - S (y k), y k - xStar⟫_ℝ =
      metricNorm S (x k - xStar) ^ 2 - metricNorm S (x (k + 1) - xStar) ^ 2 -
        2 * γ * ⟪x (k + 1) - xStar, B (x k) - B (x (k - 1))⟫_ℝ -
        γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 -
        metricNorm S (y k - x k) ^ 2 := by
    have h3pt := two_mul_inner_metric_sub_eq hS (x k) (y k) xStar
    rw [map_sub] at h3pt
    have hyk_eq : y k - xStar =
        (x (k + 1) - xStar) + γ • metricInv hS (B (x k) - B (x (k - 1))) := by
      rw [hx_next, map_sub, smul_sub]
      abel
    have hyk_sq : metricNorm S (y k - xStar) ^ 2 =
        metricNorm S (x (k + 1) - xStar) ^ 2 +
          2 * γ * ⟪x (k + 1) - xStar, B (x k) - B (x (k - 1))⟫_ℝ +
          γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 := by
      rw [hyk_eq, metricNorm_add_sq hS, metricNorm_smul, metricNorm_apply_metricInv]
      have h1 : ⟪x (k + 1) - xStar, S (γ • metricInv hS (B (x k) - B (x (k - 1))))⟫_ℝ =
          γ * ⟪x (k + 1) - xStar, B (x k) - B (x (k - 1))⟫_ℝ := by
        rw [map_smul, inner_smul_right, apply_metricInv]
      rw [h1, mul_pow, sq_abs]
      ring
    have hsymm : metricNorm S (x k - y k) = metricNorm S (y k - x k) := by
      rw [← metricNorm_neg, neg_sub]
    rw [h3pt, hyk_sq, hsymm]
    ring
  -- Step (56): `2 ⟪u_k - u_{k+1}, y_k - xStar⟫`
  have h56 : 2 * ⟪u k - u (k + 1), y k - xStar⟫_ℝ ≤
      2 * ⟪u k, x k - xStar⟫_ℝ - 2 * ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ +
        L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
        L (k - 1) * metricNorm S (y k - x k) ^ 2 +
        γ * L k ^ 2 * μ * metricNorm S (y k - x k) ^ 2 +
        γ * μ * metricNorm S (x k - x (k - 1)) ^ 2 := by
    have hsplit : 2 * ⟪u k - u (k + 1), y k - xStar⟫_ℝ =
        2 * ⟪u k, x k - xStar⟫_ℝ + 2 * ⟪u k, y k - x k⟫_ℝ -
          2 * ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ -
          2 * ⟪u (k + 1), γ • metricInv hS (B (x k) - B (x (k - 1)))⟫_ℝ := by
      have hy1 : ⟪u k, y k - xStar⟫_ℝ = ⟪u k, x k - xStar⟫_ℝ + ⟪u k, y k - x k⟫_ℝ := by
        rw [show y k - xStar = (x k - xStar) + (y k - x k) by abel, inner_add_right]
      have hy2 : ⟪u (k + 1), y k - xStar⟫_ℝ =
          ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ +
            ⟪u (k + 1), γ • metricInv hS (B (x k) - B (x (k - 1)))⟫_ℝ := by
        rw [show y k - xStar =
          (x (k + 1) - xStar) + γ • metricInv hS (B (x k) - B (x (k - 1))) by
            rw [hx_next, map_sub, smul_sub]; abel, inner_add_right]
      rw [inner_sub_left, hy1, hy2]
      ring
    have hb1 : 2 * ⟪u k, y k - x k⟫_ℝ ≤
        L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
          L (k - 1) * metricNorm S (y k - x k) ^ 2 :=
      two_mul_inner_le_of_isMetricLipschitz hS (hM.L_nonneg (k - 1)) (u k)
        (y (k - 1) - x (k - 1)) (metricNorm_uk_le hM hseq hk) (y k - x k)
    have huk1_le : metricNorm (metricInv hS) (u (k + 1)) ≤ L k * metricNorm S (y k - x k) := by
      rw [hu_next]
      exact hM.lipschitz_kernel k (y k) (x k)
    have hb2 : -2 * ⟪u (k + 1), γ • metricInv hS (B (x k) - B (x (k - 1)))⟫_ℝ ≤
        γ * L k ^ 2 * μ * metricNorm S (y k - x k) ^ 2 +
          γ * μ * metricNorm S (x k - x (k - 1)) ^ 2 := by
      have hcs := (neg_le_abs _).trans
        (abs_inner_le_metricNormInv hS (u (k + 1)) (γ • metricInv hS (B (x k) - B (x (k - 1)))))
      rw [metricNorm_smul, abs_of_pos hM.gamma_pos, metricNorm_apply_metricInv] at hcs
      have hB_lip := hThree.lipschitz_B (x k) (x (k - 1))
      have hprod : metricNorm (metricInv hS) (u (k + 1)) *
          (γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1)))) ≤
          (L k * metricNorm S (y k - x k)) * (γ * (μ * metricNorm S (x k - x (k - 1)))) :=
        mul_le_mul huk1_le (mul_le_mul_of_nonneg_left hB_lip hM.gamma_pos.le)
          (mul_nonneg hM.gamma_pos.le (metricNorm_nonneg _ _))
          (mul_nonneg (hM.L_nonneg k) (metricNorm_nonneg S _))
      have hsq :
          0 ≤ γ * μ * (L k * metricNorm S (y k - x k) - metricNorm S (x k - x (k - 1))) ^ 2 :=
        mul_nonneg (mul_nonneg hM.gamma_pos.le hThree.mu_nonneg) (sq_nonneg _)
      linarith [show γ * μ * (L k * metricNorm S (y k - x k) - metricNorm S (x k - x (k - 1))) ^ 2 =
        γ * L k ^ 2 * μ * metricNorm S (y k - x k) ^ 2 +
          γ * μ * metricNorm S (x k - x (k - 1)) ^ 2 -
          2 * ((L k * metricNorm S (y k - x k)) * (γ * (μ * metricNorm S (x k - x (k - 1))))) by
        ring]
    linarith
  -- Step (57): `-2 γ ⟪C x_k - C xStar, y_k - xStar⟫`
  have h57 : -2 * γ * ⟪C (x k) - C xStar, y k - xStar⟫_ℝ ≤
      (γ * β / 2) * metricNorm S (y k - x k) ^ 2 := by
    have hm := hThree.cocoercive_C.three_point_le hThree.beta_pos (x k) xStar (y k)
    have hmul := mul_le_mul_of_nonneg_left hm (by linarith [hM.gamma_pos] : 0 ≤ 2 * γ)
    linarith
  -- Step (59): monotonicity of B and Young's inequality
  have h59 : -2 * γ * ⟪B (x k) - B xStar, y k - xStar⟫_ℝ -
      2 * γ * ⟪x (k + 1) - xStar, B (x k) - B (x (k - 1))⟫_ℝ -
      γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 ≤
      -2 * γ * ⟪B (x k) - B xStar, x (k + 1) - xStar⟫_ℝ +
        2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
        γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 -
        γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2 -
        2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ +
        γ * ε₅ * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 +
        (γ / ε₅) * metricNorm S (y k - x k) ^ 2 := by
    have h3pt_inv := two_mul_inner_metricInv_sub_eq hS (B xStar) (B (x k)) (B (x (k - 1)))
    have hB_exp : -2 * γ * ⟪B (x k) - B xStar, y k - xStar⟫_ℝ -
        2 * γ * ⟪x (k + 1) - xStar, B (x k) - B (x (k - 1))⟫_ℝ -
        γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 =
        -2 * γ * ⟪B (x k) - B xStar, x (k + 1) - xStar⟫_ℝ +
          2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
          γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 -
          γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2 -
          2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ +
          2 * γ * ⟪B (x k) - B (x (k - 1)), x k - y k⟫_ℝ := by
      have hyk_split : ⟪B (x k) - B xStar, y k - xStar⟫_ℝ =
          ⟪B (x k) - B xStar, x (k + 1) - xStar⟫_ℝ +
            γ * ⟪B (x k) - B xStar, metricInv hS (B (x k) - B (x (k - 1)))⟫_ℝ := by
        rw [show y k - xStar =
          (x (k + 1) - xStar) + γ • metricInv hS (B (x k) - B (x (k - 1))) by
            rw [hx_next, map_sub, smul_sub]; abel, inner_add_right, inner_smul_right]
      have hcomm1 : ⟪x (k + 1) - xStar, B (x k) - B (x (k - 1))⟫_ℝ =
          ⟪B (x k) - B (x (k - 1)), x (k + 1) - xStar⟫_ℝ := real_inner_comm _ _
      have hB_id : ⟪B (x k) - B (x (k - 1)), x k - x (k + 1)⟫_ℝ =
          ⟪B (x k) - B (x (k - 1)), x k - xStar⟫_ℝ -
            ⟪B (x k) - B (x (k - 1)), x (k + 1) - xStar⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      have hB_id2 : ⟪B (x k) - B (x (k - 1)), x k - xStar⟫_ℝ =
          ⟪B (x k) - B xStar, x k - xStar⟫_ℝ -
            ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      have hxy_k : ⟪B (x k) - B (x (k - 1)), x k - y k⟫_ℝ =
          ⟪B (x k) - B (x (k - 1)), x k - x (k + 1)⟫_ℝ -
            γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 := by
        rw [show x k - y k =
          (x k - x (k + 1)) - γ • metricInv hS (B (x k) - B (x (k - 1))) by
            rw [hx_next, map_sub, smul_sub]; abel,
          inner_sub_right, inner_smul_right, metricNorm_sq hSinv, real_inner_comm]
      have h3pt' : 2 * ⟪B (x k) - B xStar, metricInv hS (B (x k) - B (x (k - 1)))⟫_ℝ =
          metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2 +
            metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 -
            metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 := by
        have hneg1 : B xStar - B (x k) = -(B (x k) - B xStar) := by abel
        have hneg2 : B xStar - B (x (k - 1)) = -(B (x (k - 1)) - B xStar) := by abel
        rw [hneg1, inner_neg_left, metricNorm_neg, hneg2, metricNorm_neg] at h3pt_inv
        linarith
      rw [hyk_split, hcomm1, hxy_k, hB_id, hB_id2]
      linear_combination -γ ^ 2 * h3pt'
    have hB_mono_nonneg : 0 ≤ 2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ :=
      mul_nonneg (by linarith [hM.gamma_pos]) (hThree.monotone_B (x k) xStar)
    have hyoungB : 2 * γ * ⟪B (x k) - B (x (k - 1)), x k - y k⟫_ℝ ≤
        γ * ε₅ * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 +
          (γ / ε₅) * metricNorm S (y k - x k) ^ 2 := by
      have hw := two_mul_inner_le_weighted hS hε₅ (B (x k) - B (x (k - 1))) (x k - y k)
      have hB_lip := hThree.lipschitz_B (x k) (x (k - 1))
      have hB_sq : metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 ≤
          μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
        have hp := pow_le_pow_left₀ (metricNorm_nonneg _ _) hB_lip 2
        rwa [mul_pow] at hp
      have hsymm : metricNorm S (x k - y k) = metricNorm S (y k - x k) := by
        rw [← metricNorm_neg, neg_sub]
      rw [hsymm] at hw
      have hmul := mul_le_mul_of_nonneg_left hw hM.gamma_pos.le
      have h1 : γ * (ε₅ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2) ≤
          γ * (ε₅ * (μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB_sq hε₅.le) hM.gamma_pos.le
      calc 2 * γ * ⟪B (x k) - B (x (k - 1)), x k - y k⟫_ℝ
          = γ * (2 * ⟪B (x k) - B (x (k - 1)), x k - y k⟫_ℝ) := by ring
        _ ≤ γ * (ε₅ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 +
              ε₅⁻¹ * metricNorm S (y k - x k) ^ 2) := hmul
        _ = γ * (ε₅ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2) +
              (γ / ε₅) * metricNorm S (y k - x k) ^ 2 := by rw [div_eq_mul_inv]; ring
        _ ≤ γ * (ε₅ * (μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2)) +
              (γ / ε₅) * metricNorm S (y k - x k) ^ 2 :=
            add_le_add_left h1 ((γ / ε₅) * metricNorm S (y k - x k) ^ 2)
        _ = γ * ε₅ * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 +
              (γ / ε₅) * metricNorm S (y k - x k) ^ 2 := by ring
    linarith
  -- Step (60): combining (54)-(59) and rewriting the shifted norms
  have hshift_k : metricNorm S ((x k + γ • metricInv hS (B (x (k - 1)))) -
      (γ • metricInv hS (B xStar) + xStar)) ^ 2 =
      metricNorm S (x k - xStar) ^ 2 +
        2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
        γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 := by
    have heq : (x k + γ • metricInv hS (B (x (k - 1)))) -
        (γ • metricInv hS (B xStar) + xStar) =
        ((x k - xStar) + γ • metricInv hS (B (x (k - 1)) - B xStar)) - 0 := by
      rw [map_sub, smul_sub]; abel
    rw [heq, metricNorm_shift_sq hS γ]
    simp only [sub_zero]
  have hshift_k1 : metricNorm S ((x (k + 1) + γ • metricInv hS (B (x k))) -
      (γ • metricInv hS (B xStar) + xStar)) ^ 2 =
      metricNorm S (x (k + 1) - xStar) ^ 2 +
        2 * γ * ⟪B (x k) - B xStar, x (k + 1) - xStar⟫_ℝ +
        γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2 := by
    have heq : (x (k + 1) + γ • metricInv hS (B (x k))) -
        (γ • metricInv hS (B xStar) + xStar) =
        ((x (k + 1) - xStar) + γ • metricInv hS (B (x k) - B xStar)) - 0 := by
      rw [map_sub, smul_sub]; abel
    rw [heq, metricNorm_shift_sq hS γ]
    simp only [sub_zero]
  -- Step (61): bounding `A' * ‖x_{k+1} - x_k‖_S^2`
  set A' : ℝ := (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
  have hA'_pos : 0 < A' := by
    dsimp only [A']
    exact div_pos (by have := hM.gamma_pos; have := hThree.mu_nonneg; positivity) hdenom
  have hstep_sq : metricNorm S (x (k + 1) - x k) ^ 2 ≤
      (1 + ε₆) * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 +
        (1 + ε₆⁻¹) * metricNorm S (y k - x k) ^ 2 := by
    have hdiff : x (k + 1) - x k =
        ((-γ) • metricInv hS (B (x k) - B (x (k - 1)))) + (y k - x k) := by
      rw [hx_next, map_sub, smul_sub]
      module
    rw [hdiff]
    have hyoung := metricNorm_add_young_sq hS hε₆
      ((-γ) • metricInv hS (B (x k) - B (x (k - 1)))) (y k - x k)
    rw [metricNorm_smul S (-γ), abs_neg, abs_of_pos hM.gamma_pos,
      metricNorm_apply_metricInv] at hyoung
    have hB_lip := hThree.lipschitz_B (x k) (x (k - 1))
    have hB_sq : metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2 ≤
        μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
      have hp := pow_le_pow_left₀ (metricNorm_nonneg _ _) hB_lip 2
      rwa [mul_pow] at hp
    have hmul : (1 + ε₆) * (γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1)))) ^ 2 ≤
        (1 + ε₆) * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
      have h1 : (γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1)))) ^ 2 ≤
          γ ^ 2 * (μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hB_sq (sq_nonneg γ)
      calc (1 + ε₆) * (γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1)))) ^ 2
          ≤ (1 + ε₆) * (γ ^ 2 * (μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 + ε₆) * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by ring
    linarith
  have hA'_alg : γ * μ * (ε₅ * μ + 1) + A' * ((1 + ε₆) * γ ^ 2 * μ ^ 2) + α = A' := by
    have h1 : A' * ((1 + ε₆) * γ ^ 2 * μ ^ 2) * (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) =
        (α + γ * μ * (ε₅ * μ + 1)) * ((1 + ε₆) * γ ^ 2 * μ ^ 2) := by
      dsimp only [A']
      rw [mul_right_comm, div_mul_cancel₀ _ hdenom.ne']
    exact (eq_div_iff hdenom.ne').mpr (by linear_combination h1)
  have hA'_mul := mul_le_mul_of_nonneg_left hstep_sq hA'_pos.le
  rw [orfbsS_apply, orfbsS_apply, orfbsNu_apply, Nat.add_sub_cancel, seqPrev_succ, hprev_k,
    hshift_k, hshift_k1]
  have hcomb : metricNorm S (x (k + 1) - xStar) ^ 2 +
      2 * γ * ⟪B (x k) - B xStar, x (k + 1) - xStar⟫_ℝ +
      γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2 +
      2 * ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ +
      2 * γ * ρ * metricNorm S (y k - xStar) ^ 2 +
      2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ ≤
      metricNorm S (x k - xStar) ^ 2 +
      2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
      γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 +
      2 * ⟪u k, x k - xStar⟫_ℝ +
      L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
      γ * μ * (ε₅ * μ + 1) * metricNorm S (x k - x (k - 1)) ^ 2 -
      (1 - L (k - 1) - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅) *
        metricNorm S (y k - x k) ^ 2 := by
    linarith
  have hA'_div : ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) =
      A' * (1 + ε₆⁻¹) := by
    dsimp only [A']; ring
  rw [hA'_div]
  calc metricNorm S (x (k + 1) - xStar) ^ 2 +
        2 * γ * ⟪B (x k) - B xStar, x (k + 1) - xStar⟫_ℝ +
        γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2 +
        2 * ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ +
        L k * metricNorm S (y k - x k) ^ 2 +
        A' * metricNorm S (x (k + 1) - x k) ^ 2 +
        2 * γ * ρ * metricNorm S (y k - xStar) ^ 2 +
        2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ +
        α * metricNorm S (x k - x (k - 1)) ^ 2 +
        (1 - L (k - 1) - L k - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅ -
          A' * (1 + ε₆⁻¹)) *
          metricNorm S (y k - x k) ^ 2
      ≤ (metricNorm S (x k - xStar) ^ 2 +
          2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
          γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 +
          2 * ⟪u k, x k - xStar⟫_ℝ +
          L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
          γ * μ * (ε₅ * μ + 1) * metricNorm S (x k - x (k - 1)) ^ 2 -
          (1 - L (k - 1) - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅) *
            metricNorm S (y k - x k) ^ 2) +
        L k * metricNorm S (y k - x k) ^ 2 +
        A' * ((1 + ε₆) * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 +
          (1 + ε₆⁻¹) * metricNorm S (y k - x k) ^ 2) +
        α * metricNorm S (x k - x (k - 1)) ^ 2 +
        (1 - L (k - 1) - L k - γ * L k ^ 2 * μ - γ * β / 2 - γ / ε₅ -
          A' * (1 + ε₆⁻¹)) * metricNorm S (y k - x k) ^ 2 := by
        linarith
    _ = metricNorm S (x k - xStar) ^ 2 +
          2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
          γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 +
          2 * ⟪u k, x k - xStar⟫_ℝ +
          L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
          (γ * μ * (ε₅ * μ + 1) + A' * ((1 + ε₆) * γ ^ 2 * μ ^ 2) + α) *
            metricNorm S (x k - x (k - 1)) ^ 2 := by ring
    _ = metricNorm S (x k - xStar) ^ 2 +
          2 * γ * ⟪B (x (k - 1)) - B xStar, x k - xStar⟫_ℝ +
          γ ^ 2 * metricNorm (metricInv hS) (B (x (k - 1)) - B xStar) ^ 2 +
          2 * ⟪u k, x k - xStar⟫_ℝ +
          L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) ^ 2 +
          A' * metricNorm S (x k - x (k - 1)) ^ 2 := by rw [hA'_alg]

/-- **Lemma 3.3 (`momentum.tex:941-1057`, strengthened descent)**: retains both the monotone inner
product $2\gamma\langle B x_k - B x^*, x_k - x^* \rangle \ge 0$ and $\alpha \|x_k - x_{k-1}\|_S^2$
needed for Minty's trick and step-difference summability in Theorem 3.5. -/
theorem orfbsS_succ_add_inner_le {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hThree : ThreeOperatorAssumption hS A B C μ β)
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {ε₅ ε₆ α : ℝ} (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)))
    {k : ℕ} (hk : 1 ≤ k) :
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u (k + 1) xStar +
      2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ +
      α * metricNorm S (x k - x (k - 1)) ^ 2 +
      orfbsNu μ β γ ε₅ ε₆ α L k * metricNorm S (y k - x k) ^ 2 ≤
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar := by
  have hA0 : IsSetMetricStronglyMonotone hS 0 A := fun _ _ _ _ hu' hv' ↦ by
    rw [zero_mul, real_inner_comm]
    exact hThree.maximalMonotone_A.isSetMonotone hu' hv'
  have h := orfbs_step_strong_core hThree hM hA0 hε₅ hε₆ hα hdenom hseq hxStar hk
  linarith

/-- **Lemma 3.3 (Eq. (46), `momentum.tex:941-948`)**: Lyapunov descent inequality
$S_{k+1}(x^*) \le S_k(x^*) - \nu_k \|y_k - x_k\|_S^2$ for all $k \ge 1$. -/
theorem orfbsS_succ_le {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hThree : ThreeOperatorAssumption hS A B C μ β)
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {ε₅ ε₆ α : ℝ} (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)))
    {k : ℕ} (hk : 1 ≤ k) :
    orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u (k + 1) xStar ≤
      orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar -
        orfbsNu μ β γ ε₅ ε₆ α L k * metricNorm S (y k - x k) ^ 2 := by
  have h := orfbsS_succ_add_inner_le hThree hM hε₅ hε₆ hα hdenom hseq hxStar hk
  have hB_nn : 0 ≤ 2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ :=
    mul_nonneg (by linarith [hM.gamma_pos]) (hThree.monotone_B (x k) xStar)
  have hα_nn : 0 ≤ α * metricNorm S (x k - x (k - 1)) ^ 2 := by positivity
  linarith

end LyapunovAndLemma33

end

end Papers.arxiv_2511_14050
