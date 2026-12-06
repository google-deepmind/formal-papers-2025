module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.LeftRightNhds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_23946.Defs

/-!
# Mode-Combination Envelope, Escape Time, Grönwall Difference Estimate, and Bootstrap Separation

Unconditional analytical core of Section 4 of `Navier-revision.tex` (`arXiv:2512.23946v2`):

## Main declarations

* `Papers.arxiv_2512_23946.modeEnvelope`: finite normal-mode growth envelope
  $F_N(t) = \sum_{j=0}^{N-1} |c_j| e^{\lambda_j t}$, with nonnegativity, strict positivity,
  continuity, derivative formula, strict monotonicity, and divergence to $+\infty$ as
  $t \to +\infty$.
* `Papers.arxiv_2512_23946.escapeTime`, `Papers.arxiv_2512_23946.exists_escapeTime`,
  `Papers.arxiv_2512_23946.escapeTime_pos_of_lt`,
  `Papers.arxiv_2512_23946.tendsto_escapeTime_nhdsGT`,
  `Papers.arxiv_2512_23946.escapeTime_le_const_mul_abs_log`: existence and uniqueness of the
  escape time $T^\delta > 0$ solving $\delta F_N(T^\delta) = \varepsilon_0$, divergence
  $T^\delta \to +\infty$ as $\delta \to 0^+$, and the logarithmic upper bound
  $T^\delta = O(|\log \delta|)$ of Theorem 2.2 (`\label{ThmNonlinear}`, line 293).
* `Papers.arxiv_2512_23946.modeEnvelope_le_top_mode`,
  `Papers.arxiv_2512_23946.linear_plus_integral_modeEnvelope_le`: top-mode domination
  $F_N(t) \le C_4 |c_{N-1}| e^{\lambda_{N-1} t}$ and integrated envelope bound for $t \ge 0$.
* `Papers.arxiv_2512_23946.gronwall_difference_bound`,
  `Papers.arxiv_2512_23946.gronwall_difference_bound_Ioo`: Grönwall differential inequality
  $y'(t) \le \Lambda y(t) + C \delta^2 F_N(t)^2$ with $\Lambda < 2\lambda_j$ yielding
  $y(t) \le C_3 \delta^2 F_N(t)^2$.
* `Papers.arxiv_2512_23946.h2ExitTime`, `Papers.arxiv_2512_23946.l2ExitTime`,
  `Papers.arxiv_2512_23946.bootstrap_exit_time_and_separation`: maximal exit-time ordering
  $T^\delta \le \min\{T^\star, T^{\star\star}\}$ and the nonlinear $L^2$ separation lower bound
  $\delta |c_{N-1}| e^{\lambda_{N-1} T^\delta} - 2 C_3 \delta^2 F_N(T^\delta)^2 \ge
  \frac{1}{2C_4}\varepsilon_0 > 0$.

## Source correspondence

- Theorem 2.2 (`Navier-revision.tex`, `\label{ThmNonlinear}`,
  line 293): logarithmic escape-time bound $T^\delta = O(|\log \delta|)$
  (`escapeTime_le_const_mul_abs_log`).
- Mode combination and escape time (`Navier-revision.tex`,
  lines 532–572, Eqs. `\eqref{Ordering}`–`\eqref{H2bound-V}`): `modeEnvelope`,
  `exists_escapeTime`, `tendsto_escapeTime_nhdsGT`, `escapeTime_le_const_mul_abs_log`,
  `linear_plus_integral_modeEnvelope_le`, `h2ExitTime`, `l2ExitTime`.
- Difference-function Grönwall estimate (`Navier-revision.tex`,
  lines 618–630, Eq. `\eqref{Bound-Ud}`): `gronwall_difference_bound`,
  `gronwall_difference_bound_Ioo`.
- Top-mode domination, exit-time comparison, and nonlinear separation
  (`Navier-revision.tex`, Section 4.3, lines 635–665):
  `modeEnvelope_le_top_mode`, `bootstrap_exit_time_and_separation`.

## Formalization notes

- On line 645 of `Navier-revision.tex` (`arXiv:2512.23946v2`,
  Section 4.3), the inequality displays $2C_3 \delta F_N(T^\delta) = 2C_2 \varepsilon_0$ when
  applying `\eqref{H2bound-V}`; the leading constant from `\eqref{H2bound-V}` (line 570) is
  $2C_2$, which is used in `bootstrap_exit_time_and_separation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Set Filter
open scoped Topology

/-! ### Finite normal-mode growth envelope $F_N(t)$ -/

/-- Finite normal-mode growth envelope
$F_N(t) = \sum_{j=0}^{N-1} |c_j| e^{\lambda_j t}$ from Section 4.1 (`Navier-revision.tex`,
line 547). -/
def modeEnvelope (N : ℕ) (c lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, |c j| * Real.exp (lam j * t)

theorem modeEnvelope_def (N : ℕ) (c lam : ℕ → ℝ) :
    modeEnvelope N c lam = fun t ↦ ∑ j ∈ Finset.range N, |c j| * Real.exp (lam j * t) := by
  unfold modeEnvelope; rfl

@[simp, grind =]
theorem modeEnvelope_apply (N : ℕ) (c lam : ℕ → ℝ) (t : ℝ) :
    modeEnvelope N c lam t = ∑ j ∈ Finset.range N, |c j| * Real.exp (lam j * t) := by
  unfold modeEnvelope; rfl

theorem modeEnvelope_zero_mode (c lam : ℕ → ℝ) (t : ℝ) : modeEnvelope 0 c lam t = 0 := by
  simp

theorem modeEnvelope_at_zero (N : ℕ) (c lam : ℕ → ℝ) :
    modeEnvelope N c lam 0 = ∑ j ∈ Finset.range N, |c j| := by
  simp

theorem modeEnvelope_nonneg (N : ℕ) (c lam : ℕ → ℝ) (t : ℝ) :
    0 ≤ modeEnvelope N c lam t := by
  rw [modeEnvelope_apply]
  exact Finset.sum_nonneg fun j _ ↦ by positivity

theorem modeEnvelope_pos {N : ℕ} {c lam : ℕ → ℝ} (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (t : ℝ) :
    0 < modeEnvelope N c lam t := by
  rw [modeEnvelope_apply]
  refine Finset.sum_pos' (fun j _ ↦ by positivity) ⟨N - 1, ?_, ?_⟩
  · exact Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one)
  · have habs : 0 < |c (N - 1)| := abs_pos.mpr hc
    positivity

theorem continuous_modeEnvelope (N : ℕ) (c lam : ℕ → ℝ) :
    Continuous (modeEnvelope N c lam) := by
  rw [modeEnvelope_def]
  fun_prop

theorem hasDerivAt_modeEnvelope (N : ℕ) (c lam : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (modeEnvelope N c lam)
      (∑ j ∈ Finset.range N, |c j| * lam j * Real.exp (lam j * t)) t := by
  rw [modeEnvelope_def]
  have hterm : ∀ j ∈ Finset.range N,
      HasDerivAt (fun s : ℝ ↦ |c j| * Real.exp (lam j * s))
        (|c j| * lam j * Real.exp (lam j * t)) t := by
    intro j _
    have h1 : HasDerivAt (fun s : ℝ ↦ lam j * s) (lam j) t := by
      simpa using (hasDerivAt_id t).const_mul (lam j)
    convert h1.exp.const_mul |c j| using 1
    ring
  simpa using HasDerivAt.fun_sum hterm

theorem differentiable_modeEnvelope (N : ℕ) (c lam : ℕ → ℝ) :
    Differentiable ℝ (modeEnvelope N c lam) :=
  fun t ↦ (hasDerivAt_modeEnvelope N c lam t).differentiableAt

theorem deriv_modeEnvelope (N : ℕ) (c lam : ℕ → ℝ) (t : ℝ) :
    deriv (modeEnvelope N c lam) t =
      ∑ j ∈ Finset.range N, |c j| * lam j * Real.exp (lam j * t) :=
  (hasDerivAt_modeEnvelope N c lam t).deriv

theorem monotone_modeEnvelope {N : ℕ} {c lam : ℕ → ℝ}
    (hlam : ∀ j ∈ Finset.range N, 0 ≤ lam j) : Monotone (modeEnvelope N c lam) := by
  intro t₁ t₂ ht
  rw [modeEnvelope_apply, modeEnvelope_apply]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (hlam j hj))) (abs_nonneg _)

theorem strictMono_modeEnvelope {N : ℕ} {c lam : ℕ → ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j) :
    StrictMono (modeEnvelope N c lam) := by
  intro t₁ t₂ ht
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one)
  rw [modeEnvelope_apply, modeEnvelope_apply]
  refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨N - 1, hmem, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le (hlam j hj).le)) (abs_nonneg _)
  · exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht (hlam (N - 1) hmem))) (abs_pos.mpr hc)

theorem tendsto_modeEnvelope_atTop {N : ℕ} {c lam : ℕ → ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : 0 < lam (N - 1)) :
    Tendsto (modeEnvelope N c lam) atTop atTop := by
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one)
  have hlow : Tendsto (fun t : ℝ ↦ |c (N - 1)| * Real.exp (lam (N - 1) * t)) atTop atTop :=
    Tendsto.const_mul_atTop (abs_pos.mpr hc)
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hlam tendsto_id))
  refine tendsto_atTop_mono (fun t ↦ ?_) hlow
  rw [modeEnvelope_apply]
  exact Finset.single_le_sum (f := fun j ↦ |c j| * Real.exp (lam j * t))
    (fun j _ ↦ by positivity) hmem

/-! ### Escape time $T^\delta$ and asymptotic behavior as $\delta \to 0^+$ -/

/-- The unique escape time $T^\delta > 0$ satisfying $\delta F_N(T^\delta) = \varepsilon_0$
(defined as the supremum of positive solutions, defaulting to $0$ when none exists). -/
def escapeTime (N : ℕ) (c lam : ℕ → ℝ) (ε₀ δ : ℝ) : ℝ :=
  sSup {Tδ : ℝ | 0 < Tδ ∧ δ * modeEnvelope N c lam Tδ = ε₀}

theorem escapeTime_def (N : ℕ) (c lam : ℕ → ℝ) (ε₀ δ : ℝ) :
    escapeTime N c lam ε₀ δ = sSup {Tδ : ℝ | 0 < Tδ ∧ δ * modeEnvelope N c lam Tδ = ε₀} := by
  unfold escapeTime; rfl

/-- Existence and uniqueness of the positive escape time $T^\delta > 0$ solving
$\delta F_N(T^\delta) = \varepsilon_0$ (`Navier-revision.tex`, line 549). -/
theorem exists_escapeTime {N : ℕ} {c lam : ℕ → ℝ} {δ ε₀ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hδ : 0 < δ) (hinit : δ * modeEnvelope N c lam 0 < ε₀) :
    ∃! Tδ : ℝ, 0 < Tδ ∧ δ * modeEnvelope N c lam Tδ = ε₀ := by
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one)
  have hg_top : Tendsto (fun t : ℝ ↦ δ * modeEnvelope N c lam t) atTop atTop :=
    Tendsto.const_mul_atTop hδ (tendsto_modeEnvelope_atTop hN hc (hlam (N - 1) hmem))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hg_top ε₀)
  set T₁ : ℝ := max 1 M
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hg_cont : ContinuousOn (fun t : ℝ ↦ δ * modeEnvelope N c lam t) (Icc 0 T₁) :=
    (continuous_const.mul (continuous_modeEnvelope N c lam)).continuousOn
  obtain ⟨Tδ, hTδ_mem, hTδ_eq⟩ :=
    intermediate_value_Icc hT₁_pos.le hg_cont ⟨hinit.le, hM T₁ (le_max_right 1 M)⟩
  have hTδ_pos : 0 < Tδ := by
    rcases eq_or_lt_of_le hTδ_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨Tδ, ⟨hTδ_pos, hTδ_eq⟩, fun T' ⟨_, hT'_eq⟩ ↦ ?_⟩
  exact (strictMono_modeEnvelope hN hc hlam).injective
    (mul_left_cancel₀ hδ.ne' (hT'_eq.trans hTδ_eq.symm))

theorem escapeTime_eq_of_eq {N : ℕ} {c lam : ℕ → ℝ} {δ ε₀ Tδ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hδ : 0 < δ) (hinit : δ * modeEnvelope N c lam 0 < ε₀)
    (hTδ_pos : 0 < Tδ) (hTδ_eq : δ * modeEnvelope N c lam Tδ = ε₀) :
    escapeTime N c lam ε₀ δ = Tδ := by
  have huniq := exists_escapeTime hN hc hlam hδ hinit
  have hub : BddAbove {T' : ℝ | 0 < T' ∧ δ * modeEnvelope N c lam T' = ε₀} :=
    ⟨Tδ, fun T' hT' ↦ (huniq.unique hT' ⟨hTδ_pos, hTδ_eq⟩).le⟩
  rw [escapeTime_def]
  exact le_antisymm
    (csSup_le ⟨Tδ, hTδ_pos, hTδ_eq⟩ fun T' hT' ↦ (huniq.unique hT' ⟨hTδ_pos, hTδ_eq⟩).le)
    (le_csSup hub ⟨hTδ_pos, hTδ_eq⟩)

theorem escapeTime_pos {N : ℕ} {c lam : ℕ → ℝ} {δ ε₀ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hδ : 0 < δ) (hinit : δ * modeEnvelope N c lam 0 < ε₀) :
    0 < escapeTime N c lam ε₀ δ := by
  obtain ⟨Tδ, ⟨hTδ_pos, hTδ_eq⟩, _⟩ := exists_escapeTime hN hc hlam hδ hinit
  rwa [escapeTime_eq_of_eq hN hc hlam hδ hinit hTδ_pos hTδ_eq]

/-- Positivity of the escape time `escapeTime N c lam ε₀ δ` whenever
$0 < \delta < \varepsilon_0 / F_N(0)$. -/
theorem escapeTime_pos_of_lt {N : ℕ} {c lam : ℕ → ℝ} {δ ε₀ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hδ : 0 < δ) (hδ_lt : δ < ε₀ / modeEnvelope N c lam 0) :
    0 < escapeTime N c lam ε₀ δ :=
  escapeTime_pos hN hc hlam hδ ((lt_div_iff₀ (modeEnvelope_pos hN hc 0)).mp hδ_lt)

theorem mul_modeEnvelope_escapeTime {N : ℕ} {c lam : ℕ → ℝ} {δ ε₀ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hδ : 0 < δ) (hinit : δ * modeEnvelope N c lam 0 < ε₀) :
    δ * modeEnvelope N c lam (escapeTime N c lam ε₀ δ) = ε₀ := by
  obtain ⟨Tδ, ⟨hTδ_pos, hTδ_eq⟩, _⟩ := exists_escapeTime hN hc hlam hδ hinit
  rwa [escapeTime_eq_of_eq hN hc hlam hδ hinit hTδ_pos hTδ_eq]

/-- For fixed $\varepsilon_0 > 0$, the escape time $T^\delta$ solving
$\delta F_N(T^\delta) = \varepsilon_0$ diverges to $+\infty$ as $\delta \to 0^+$. -/
theorem tendsto_escapeTime_nhdsGT {N : ℕ} {c lam : ℕ → ℝ} {ε₀ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hε₀ : 0 < ε₀) : Tendsto (escapeTime N c lam ε₀) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set M' : ℝ := max 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hFM'_pos : 0 < modeEnvelope N c lam M' := modeEnvelope_pos hN hc M'
  have hδ₁_pos : 0 < ε₀ / modeEnvelope N c lam M' := div_pos hε₀ hFM'_pos
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with δ hδ_mem
  have hδ_pos : 0 < δ := hδ_mem.1
  have hF_lt : modeEnvelope N c lam 0 < modeEnvelope N c lam M' :=
    strictMono_modeEnvelope hN hc hlam hM'_pos
  have hδ_lt_eps : δ * modeEnvelope N c lam M' < ε₀ := by
    have h1 := mul_lt_mul_of_pos_right hδ_mem.2 hFM'_pos
    rwa [div_mul_cancel₀ _ hFM'_pos.ne'] at h1
  have hinit : δ * modeEnvelope N c lam 0 < ε₀ :=
    lt_trans (mul_lt_mul_of_pos_left hF_lt hδ_pos) hδ_lt_eps
  have heq := mul_modeEnvelope_escapeTime hN hc hlam hδ_pos hinit
  have hF_gt : modeEnvelope N c lam M' < modeEnvelope N c lam (escapeTime N c lam ε₀ δ) :=
    lt_of_mul_lt_mul_left (by linarith) hδ_pos.le
  exact le_trans (le_max_right 1 M)
    ((strictMono_modeEnvelope hN hc hlam).lt_iff_lt.mp hF_gt).le

/-- Logarithmic upper bound $T^\delta = O(|\log \delta|)$ as $\delta \to 0^+$ from Theorem 2.2
(`Navier-revision.tex`, `\label{ThmNonlinear}`, line 293): there exist $\delta_0 \in (0, e^{-1}]$
and $C_T > 0$ such that $T^\delta \le C_T |\log \delta|$ for all $\delta \in (0, \delta_0)$. -/
theorem escapeTime_le_const_mul_abs_log {N : ℕ} {c lam : ℕ → ℝ} {ε₀ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j ∈ Finset.range N, 0 < lam j)
    (hε₀ : 0 < ε₀) :
    ∃ δ₀ C_T : ℝ, 0 < δ₀ ∧ δ₀ ≤ Real.exp (-1) ∧ 0 < C_T ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        escapeTime N c lam ε₀ δ ≤ C_T * |Real.log δ| := by
  have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one)
  have hlam_top : 0 < lam (N - 1) := hlam (N - 1) hmem
  have hc_pos : 0 < |c (N - 1)| := abs_pos.mpr hc
  have hF0_pos : 0 < modeEnvelope N c lam 0 := modeEnvelope_pos hN hc 0
  set δ₀ : ℝ := min (Real.exp (-1)) (ε₀ / (2 * modeEnvelope N c lam 0))
  set M : ℝ := max 0 (Real.log (ε₀ / |c (N - 1)|))
  set C_T : ℝ := (M + 1) / lam (N - 1)
  have hM_nonneg : 0 ≤ M := le_max_left 0 _
  refine ⟨δ₀, C_T, lt_min (Real.exp_pos (-1)) (by positivity), min_le_left _ _,
    div_pos (by positivity) hlam_top, fun {δ} hδ_pos hδ_lt ↦ ?_⟩
  have hδ_lt_exp : δ < Real.exp (-1) := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_lt_div : δ < ε₀ / (2 * modeEnvelope N c lam 0) :=
    lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hinit : δ * modeEnvelope N c lam 0 < ε₀ := by
    have h1 : δ * (2 * modeEnvelope N c lam 0) < ε₀ :=
      (lt_div_iff₀ (by positivity : 0 < 2 * modeEnvelope N c lam 0)).mp hδ_lt_div
    have h2 : 0 < δ * modeEnvelope N c lam 0 := mul_pos hδ_pos hF0_pos
    linarith
  set Tδ : ℝ := escapeTime N c lam ε₀ δ
  have heq : δ * modeEnvelope N c lam Tδ = ε₀ :=
    mul_modeEnvelope_escapeTime hN hc hlam hδ_pos hinit
  have htop_term : |c (N - 1)| * Real.exp (lam (N - 1) * Tδ) ≤ modeEnvelope N c lam Tδ := by
    rw [modeEnvelope_apply]
    exact Finset.single_le_sum (f := fun j ↦ |c j| * Real.exp (lam j * Tδ))
      (fun j _ ↦ by positivity) hmem
  have hprod_le : δ * (|c (N - 1)| * Real.exp (lam (N - 1) * Tδ)) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_left htop_term hδ_pos.le).trans_eq heq
  have hprod_pos : 0 < δ * (|c (N - 1)| * Real.exp (lam (N - 1) * Tδ)) := by positivity
  have hlog_le : Real.log (δ * (|c (N - 1)| * Real.exp (lam (N - 1) * Tδ))) ≤ Real.log ε₀ :=
    Real.log_le_log hprod_pos hprod_le
  rw [Real.log_mul hδ_pos.ne' (by positivity),
    Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have hlog_div : Real.log (ε₀ / |c (N - 1)|) = Real.log ε₀ - Real.log |c (N - 1)| :=
    Real.log_div hε₀.ne' hc_pos.ne'
  have hlog_δ_lt : Real.log δ < -1 := by
    have h := Real.log_lt_log hδ_pos hδ_lt_exp
    rwa [Real.log_exp] at h
  have habs_log : |Real.log δ| = -Real.log δ := abs_of_neg (by linarith)
  have h1_le_abs : 1 ≤ |Real.log δ| := by linarith
  have hlam_mul_le : lam (N - 1) * Tδ ≤ (M + 1) * |Real.log δ| := by
    have hle1 : lam (N - 1) * Tδ ≤ M + |Real.log δ| := by
      have hM_ge : Real.log (ε₀ / |c (N - 1)|) ≤ M := le_max_right 0 _
      linarith
    have hM_mul : M ≤ M * |Real.log δ| := le_mul_of_one_le_right hM_nonneg h1_le_abs
    linarith
  rw [show C_T * |Real.log δ| = ((M + 1) * |Real.log δ|) / lam (N - 1) by
    dsimp [C_T]; ring]
  exact (le_div_iff₀ hlam_top).mpr (by linarith)

/-! ### Top-mode domination and integrated envelope bound -/

/-- Top-mode domination (`Navier-revision.tex`, Section 4.3, lines 635–637): when
$\lambda_j \le \lambda_{N-1}$ for all $j < N$ and $c_{N-1} \ne 0$, there exists $C_4 > 0$
independent of $\delta, t$ such that
$F_N(t) \le C_4 |c_{N-1}| e^{\lambda_{N-1} t}$ for all $t \ge 0$. -/
theorem modeEnvelope_le_top_mode {N : ℕ} {c lam : ℕ → ℝ}
    (hc : c (N - 1) ≠ 0) (hlam : ∀ j < N, lam j ≤ lam (N - 1)) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ t : ℝ, 0 ≤ t →
      modeEnvelope N c lam t ≤ C₄ * |c (N - 1)| * Real.exp (lam (N - 1) * t) := by
  have habs : 0 < |c (N - 1)| := abs_pos.mpr hc
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, |c j| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨(∑ j ∈ Finset.range N, |c j|) / |c (N - 1)| + 1, by positivity, fun t ht ↦ ?_⟩
  rw [modeEnvelope_apply]
  have hstep1 : ∑ j ∈ Finset.range N, |c j| * Real.exp (lam j * t) ≤
      (∑ j ∈ Finset.range N, |c j|) * Real.exp (lam (N - 1) * t) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hlam j (Finset.mem_range.mp hj)) ht))
      (abs_nonneg _)
  have hstep2 : ∑ j ∈ Finset.range N, |c j| ≤
      ((∑ j ∈ Finset.range N, |c j|) / |c (N - 1)| + 1) * |c (N - 1)| := by
    rw [add_mul, div_mul_cancel₀ _ habs.ne', one_mul]; linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le)

/-- Algebraic bound from `\eqref{H2bound-V}` (`Navier-revision.tex`, lines 569–570): for $t \ge 0$
and $\delta \ge 0$,
$C_0 \delta + C_1 \delta \sum_{j=0}^{N-1} \frac{|c_j|}{\lambda_j}(e^{\lambda_j t} - 1) \le
C_2 \delta F_N(t)$ for an explicit constant $C_2 > 0$ independent of $\delta, t$. -/
theorem linear_plus_integral_modeEnvelope_le {N : ℕ} {c lam : ℕ → ℝ} {C₀ C₁ : ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0) (hlam : ∀ j < N, 0 < lam j)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ δ t : ℝ, 0 ≤ δ → 0 ≤ t →
      C₀ * δ + C₁ * δ * ∑ j ∈ Finset.range N, |c j| / lam j * (Real.exp (lam j * t) - 1) ≤
        C₂ * δ * modeEnvelope N c lam t := by
  have hF0_pos : 0 < modeEnvelope N c lam 0 := modeEnvelope_pos hN hc 0
  have hinv_nonneg : 0 ≤ ∑ j ∈ Finset.range N, (lam j)⁻¹ :=
    Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr (hlam j (Finset.mem_range.mp hj)).le
  refine ⟨C₀ / modeEnvelope N c lam 0 + C₁ * (∑ j ∈ Finset.range N, (lam j)⁻¹) + 1,
    by positivity, fun δ t hδ ht ↦ ?_⟩
  have hF0_le : modeEnvelope N c lam 0 ≤ modeEnvelope N c lam t :=
    monotone_modeEnvelope (fun j hj ↦ (hlam j (Finset.mem_range.mp hj)).le) ht
  have hsum_le : ∑ j ∈ Finset.range N, |c j| / lam j * (Real.exp (lam j * t) - 1) ≤
      (∑ j ∈ Finset.range N, (lam j)⁻¹) * modeEnvelope N c lam t := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hlj : 0 < lam j := hlam j (Finset.mem_range.mp hj)
    have hterm_le : |c j| * Real.exp (lam j * t) ≤ modeEnvelope N c lam t := by
      rw [modeEnvelope_apply]
      exact Finset.single_le_sum (f := fun i ↦ |c i| * Real.exp (lam i * t))
        (fun i _ ↦ by positivity) hj
    have hsub := mul_le_mul_of_nonneg_left
      (sub_le_self (Real.exp (lam j * t)) zero_le_one) (abs_nonneg (c j))
    have h1 := mul_le_mul_of_nonneg_left (hsub.trans hterm_le) (inv_nonneg.mpr hlj.le)
    have heq : |c j| / lam j * (Real.exp (lam j * t) - 1) =
        (lam j)⁻¹ * (|c j| * (Real.exp (lam j * t) - 1)) := by ring
    linarith
  have h0_bound : C₀ ≤ (C₀ / modeEnvelope N c lam 0) * modeEnvelope N c lam t := by
    have h1 := mul_le_mul_of_nonneg_left hF0_le (div_nonneg hC₀ hF0_pos.le)
    rwa [div_mul_cancel₀ C₀ hF0_pos.ne'] at h1
  have h1 := mul_le_mul_of_nonneg_right h0_bound hδ
  have h2 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hC₁ hδ)
  nlinarith [mul_nonneg hδ (modeEnvelope_nonneg N c lam t)]

/-! ### Grönwall difference estimate (`\eqref{Bound-Ud}`) -/

private lemma modeEnvelope_sq_le_sum_sq (N : ℕ) (c lam : ℕ → ℝ) (s : ℝ) :
    (modeEnvelope N c lam s) ^ 2 ≤
      (N : ℝ) * ∑ j ∈ Finset.range N, |c j| ^ 2 * Real.exp (2 * lam j * s) := by
  rw [modeEnvelope_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun _ : ℕ ↦ (1 : ℝ)) (fun j ↦ |c j| * Real.exp (lam j * s))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg N))
  have hexp : (Real.exp (lam j * s)) ^ 2 = Real.exp (2 * lam j * s) := by
    rw [sq, ← Real.exp_add]; ring_nf
  calc
    (|c j| * Real.exp (lam j * s)) ^ 2 = |c j| ^ 2 * (Real.exp (lam j * s)) ^ 2 := by ring
    _ = |c j| ^ 2 * Real.exp (2 * lam j * s) := by rw [hexp]
    _ ≤ |c j| ^ 2 * Real.exp (2 * lam j * s) := le_rfl

private lemma mode_sq_exp_le_modeEnvelope_sq {N : ℕ} {c lam : ℕ → ℝ}
    {j : ℕ} (hj : j ∈ Finset.range N) (t : ℝ) :
    |c j| ^ 2 * Real.exp (2 * lam j * t) ≤ (modeEnvelope N c lam t) ^ 2 := by
  have hterm : |c j| * Real.exp (lam j * t) ≤ modeEnvelope N c lam t := by
    rw [modeEnvelope_apply]
    exact Finset.single_le_sum (f := fun i ↦ |c i| * Real.exp (lam i * t))
      (fun i _ ↦ by positivity) hj
  have hsq := pow_le_pow_left₀ (by positivity) hterm 2
  have hexp : (Real.exp (lam j * t)) ^ 2 = Real.exp (2 * lam j * t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  calc
    |c j| ^ 2 * Real.exp (2 * lam j * t) = (|c j| * Real.exp (lam j * t)) ^ 2 := by
      rw [← hexp]; ring
    _ ≤ (modeEnvelope N c lam t) ^ 2 := hsq

/-- Grönwall difference estimate (`Navier-revision.tex`, Eq. `\eqref{Bound-Ud}`, lines 623–630):
if $y(0) = 0$, $y$ is continuous on $[0, T]$, and
$y'(t) \le \Lambda y(t) + C \delta^2 F_N(t)^2$ on $[0, T)$ with $\Lambda < 2\lambda_j$ for all
$j < N$, then $y(t) \le C_3 \delta^2 F_N(t)^2$ for all $t \in [0, T]$, with an explicit $C_3 > 0$
independent of $\delta$ and $t$. -/
theorem gronwall_difference_bound {N : ℕ} {c lam : ℕ → ℝ} {Λ C T : ℝ}
    (hgap : ∀ j < N, Λ < 2 * lam j) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ {δ : ℝ} {y y' : ℝ → ℝ},
      y 0 = 0 →
      ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ico 0 T, HasDerivAt y (y' t) t) →
      (∀ t ∈ Ico 0 T, y' t ≤ Λ * y t + C * δ ^ 2 * (modeEnvelope N c lam t) ^ 2) →
      ∀ t ∈ Icc 0 T, y t ≤ C₃ * δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
  set Cpos : ℝ := max C 0
  have hCpos_nonneg : 0 ≤ Cpos := le_max_right C 0
  have hC_le : C ≤ Cpos := le_max_left C 0
  have hgap_inv_nonneg : 0 ≤ ∑ j ∈ Finset.range N, (2 * lam j - Λ)⁻¹ :=
    Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr (by linarith [hgap j (Finset.mem_range.mp hj)])
  set C₃ : ℝ := Cpos * (N : ℝ) * (∑ j ∈ Finset.range N, (2 * lam j - Λ)⁻¹) + 1
  refine ⟨C₃, by positivity, fun {δ y y'} hy0 hy_cont hy_deriv hy_ineq t ht ↦ ?_⟩
  set A : ℕ → ℝ := fun j ↦ Cpos * δ ^ 2 * (N : ℝ) * |c j| ^ 2 / (2 * lam j - Λ)
  have hA_nonneg : ∀ j ∈ Finset.range N, 0 ≤ A j := fun j hj ↦ by
    have hden : 0 < 2 * lam j - Λ := by linarith [hgap j (Finset.mem_range.mp hj)]
    dsimp [A]; positivity
  let phi : ℝ → ℝ :=
    fun s ↦ ∑ j ∈ Finset.range N, A j * (Real.exp (2 * lam j * s) - Real.exp (Λ * s))
  let phi' : ℝ → ℝ := fun s ↦
    ∑ j ∈ Finset.range N, A j * (2 * lam j * Real.exp (2 * lam j * s) - Λ * Real.exp (Λ * s))
  have hphi_deriv : ∀ s : ℝ, HasDerivAt phi (phi' s) s := fun s ↦ by
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun r : ℝ ↦ A j * (Real.exp (2 * lam j * r) - Real.exp (Λ * r)))
          (A j * (2 * lam j * Real.exp (2 * lam j * s) - Λ * Real.exp (Λ * s))) s := fun j _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * lam j * r) (2 * lam j) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * lam j)
      have h2 : HasDerivAt (fun r : ℝ ↦ Λ * r) Λ s := by
        simpa using (hasDerivAt_id s).const_mul Λ
      convert (h1.exp.sub h2.exp).const_mul (A j) using 1; ring
    simpa [phi, phi'] using HasDerivAt.fun_sum hterm
  have hphi'_id : ∀ s : ℝ, phi' s = Λ * phi s + Cpos * δ ^ 2 * (N : ℝ) *
      ∑ j ∈ Finset.range N, |c j| ^ 2 * Real.exp (2 * lam j * s) := fun s ↦ by
    dsimp [phi', phi]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hden : (2 * lam j - Λ) ≠ 0 := by linarith [hgap j (Finset.mem_range.mp hj)]
    dsimp [A]; field_simp [hden]; ring
  let g : ℝ → ℝ := fun s ↦ y s - phi s
  let g' : ℝ → ℝ := fun s ↦ y' s - phi' s
  have hg_cont : ContinuousOn g (Icc 0 T) := hy_cont.sub
    (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦ (hphi_deriv s).continuousAt))
  have hg_liminf : ∀ s ∈ Ico 0 T, ∀ r : ℝ,
      g' s < r → ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (g z - g s) < r := by
    intro s hs r hr
    have hd : HasDerivAt g (g' s) s := (hy_deriv s hs).sub (hphi_deriv s)
    have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * (g (s + h) - g s) < r := by
      simpa [smul_eq_mul] using (tendsto_order.mp hd.tendsto_slope_zero_right).2 r hr
    rw [(nhdsGT_basis s).frequently_iff]
    intro u hu
    obtain ⟨h, hh_mem, hh_lt⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.mpr hu)) hslope).exists
    refine ⟨s + h, ⟨by linarith [hh_mem.1], by linarith [hh_mem.2]⟩, ?_⟩
    simpa [add_sub_cancel_left] using hh_lt
  have hg_bound : ∀ s ∈ Ico 0 T, g' s ≤ Λ * g s + 0 := by
    intro s hs
    have hC_step := mul_le_mul_of_nonneg_right hC_le
      (by positivity : 0 ≤ δ ^ 2 * (modeEnvelope N c lam s) ^ 2)
    have hfor_step := mul_le_mul_of_nonneg_left (modeEnvelope_sq_le_sum_sq N c lam s)
      (by positivity : 0 ≤ Cpos * δ ^ 2)
    have hy's := hy_ineq s hs
    have hphi's := hphi'_id s
    dsimp [g, g']; linarith
  have hg0 : g 0 ≤ (0 : ℝ) := by simp [g, phi, hy0]
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hg_cont hg_liminf hg0 hg_bound t ht
  rw [sub_zero, gronwallBound_ε0_δ0] at hgron
  have hphi_le : phi t ≤ (Cpos * (N : ℝ) * ∑ j ∈ Finset.range N, (2 * lam j - Λ)⁻¹) *
      δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
    dsimp [phi]
    have hsum1 : ∑ j ∈ Finset.range N, A j * (Real.exp (2 * lam j * t) - Real.exp (Λ * t)) ≤
        ∑ j ∈ Finset.range N,
          (Cpos * (N : ℝ) * (2 * lam j - Λ)⁻¹) * δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hden : 0 < 2 * lam j - Λ := by linarith [hgap j (Finset.mem_range.mp hj)]
      have h1 : A j * (Real.exp (2 * lam j * t) - Real.exp (Λ * t)) ≤
          A j * Real.exp (2 * lam j * t) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (Λ * t)]) (hA_nonneg j hj)
      have h2 := mul_le_mul_of_nonneg_left
        (mode_sq_exp_le_modeEnvelope_sq (c := c) (lam := lam) hj t)
        (by positivity : 0 ≤ Cpos * δ ^ 2 * (N : ℝ) / (2 * lam j - Λ))
      have heq1 : A j * Real.exp (2 * lam j * t) =
          (Cpos * δ ^ 2 * (N : ℝ) / (2 * lam j - Λ)) * (|c j| ^ 2 * Real.exp (2 * lam j * t)) := by
        dsimp [A]; ring
      have heq2 : (Cpos * δ ^ 2 * (N : ℝ) / (2 * lam j - Λ)) * (modeEnvelope N c lam t) ^ 2 =
          (Cpos * (N : ℝ) * (2 * lam j - Λ)⁻¹) * δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
        ring
      linarith
    rwa [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hsum1
  have hF_sq_nonneg : 0 ≤ δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by positivity
  refine (sub_nonpos.mp hgron).trans (hphi_le.trans ?_)
  dsimp [C₃]; nlinarith

/-- Uniform-in-$T$ open-interval variant of `gronwall_difference_bound` requiring
differentiability and the differential inequality only on $(0, T)$ with continuity on $[0, T]$,
matching global PDE regularity on $(0, \infty) \times \Omega$. -/
theorem gronwall_difference_bound_Ioo {N : ℕ} {c lam : ℕ → ℝ} {Λ C : ℝ}
    (hgap : ∀ j < N, Λ < 2 * lam j) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ {T δ : ℝ} {y y' : ℝ → ℝ},
      0 ≤ T →
      y 0 = 0 →
      ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t) →
      (∀ t ∈ Ioo 0 T, y' t ≤ Λ * y t + C * δ ^ 2 * (modeEnvelope N c lam t) ^ 2) →
      ∀ t ∈ Icc 0 T, y t ≤ C₃ * δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
  set Cpos : ℝ := max C 0
  have hC_le : C ≤ Cpos := le_max_left C 0
  have hgap_inv_nonneg : 0 ≤ ∑ j ∈ Finset.range N, (2 * lam j - Λ)⁻¹ :=
    Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr (by linarith [hgap j (Finset.mem_range.mp hj)])
  set C₃ : ℝ := Cpos * (N : ℝ) * (∑ j ∈ Finset.range N, (2 * lam j - Λ)⁻¹) + 1
  refine ⟨C₃, by positivity, fun {T δ y y'} _ hy0 hy_cont hy_deriv hy_ineq t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hy0]; positivity
  set A : ℕ → ℝ := fun j ↦ Cpos * δ ^ 2 * (N : ℝ) * |c j| ^ 2 / (2 * lam j - Λ)
  have hA_nonneg : ∀ j ∈ Finset.range N, 0 ≤ A j := fun j hj ↦ by
    have hden : 0 < 2 * lam j - Λ := by linarith [hgap j (Finset.mem_range.mp hj)]
    dsimp [A]; positivity
  let phi : ℝ → ℝ :=
    fun s ↦ ∑ j ∈ Finset.range N, A j * (Real.exp (2 * lam j * s) - Real.exp (Λ * s))
  let phi' : ℝ → ℝ := fun s ↦
    ∑ j ∈ Finset.range N, A j * (2 * lam j * Real.exp (2 * lam j * s) - Λ * Real.exp (Λ * s))
  have hphi_deriv : ∀ s : ℝ, HasDerivAt phi (phi' s) s := fun s ↦ by
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun r : ℝ ↦ A j * (Real.exp (2 * lam j * r) - Real.exp (Λ * r)))
          (A j * (2 * lam j * Real.exp (2 * lam j * s) - Λ * Real.exp (Λ * s))) s := fun j _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * lam j * r) (2 * lam j) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * lam j)
      have h2 : HasDerivAt (fun r : ℝ ↦ Λ * r) Λ s := by
        simpa using (hasDerivAt_id s).const_mul Λ
      convert (h1.exp.sub h2.exp).const_mul (A j) using 1; ring
    simpa [phi, phi'] using HasDerivAt.fun_sum hterm
  have hphi'_id : ∀ s : ℝ, phi' s = Λ * phi s + Cpos * δ ^ 2 * (N : ℝ) *
      ∑ j ∈ Finset.range N, |c j| ^ 2 * Real.exp (2 * lam j * s) := fun s ↦ by
    dsimp [phi', phi]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hden : (2 * lam j - Λ) ≠ 0 := by linarith [hgap j (Finset.mem_range.mp hj)]
    dsimp [A]; field_simp [hden]; ring
  let g : ℝ → ℝ := fun s ↦ y s - phi s
  let g' : ℝ → ℝ := fun s ↦ y' s - phi' s
  have hg_cont : ContinuousOn g (Icc 0 T) := hy_cont.sub
    (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun s ↦ (hphi_deriv s).continuousAt))
  have hg0_eq : g 0 = 0 := by simp [g, phi, hy0]
  have hg_a : ∀ a ∈ Ioo 0 t, g t ≤ max (g a) 0 * Real.exp (Λ * (t - a)) := fun a ha ↦ by
    have hI : Ico a t ⊆ Ioo 0 T := fun s hs ↦
      ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hg_liminf : ∀ s ∈ Ico a t, ∀ r : ℝ,
        g' s < r → ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (g z - g s) < r := by
      intro s hs r hr
      have hd : HasDerivAt g (g' s) s := (hy_deriv s (hI hs)).sub (hphi_deriv s)
      have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * (g (s + h) - g s) < r := by
        simpa [smul_eq_mul] using (tendsto_order.mp hd.tendsto_slope_zero_right).2 r hr
      rw [(nhdsGT_basis s).frequently_iff]
      intro u hu
      obtain ⟨h, hh_mem, hh_lt⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.mpr hu)) hslope).exists
      refine ⟨s + h, ⟨by linarith [hh_mem.1], by linarith [hh_mem.2]⟩, ?_⟩
      simpa [add_sub_cancel_left] using hh_lt
    have hg_bound : ∀ s ∈ Ico a t, g' s ≤ Λ * g s + 0 := fun s hs ↦ by
      have hC_step := mul_le_mul_of_nonneg_right hC_le
        (by positivity : 0 ≤ δ ^ 2 * (modeEnvelope N c lam s) ^ 2)
      have hfor_step := mul_le_mul_of_nonneg_left (modeEnvelope_sq_le_sum_sq N c lam s)
        (by positivity : 0 ≤ Cpos * δ ^ 2)
      have hy's := hy_ineq s (hI hs)
      have hphi's := hphi'_id s
      dsimp [g, g']; linarith
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (hg_cont.mono (Icc_subset_Icc ha.1.le ht.2)) hg_liminf (le_max_left (g a) 0)
      hg_bound t ⟨ha.2.le, le_rfl⟩
    rwa [gronwallBound_ε0] at hgron
  have hg_tend : Tendsto (fun a : ℝ ↦ max (g a) 0 * Real.exp (Λ * (t - a))) (𝓝[>] 0)
      (𝓝 (max (g 0) 0 * Real.exp (Λ * (t - 0)))) := by
    have hcw : ContinuousWithinAt g (Icc 0 T) 0 := hg_cont 0 ⟨le_rfl, ht_pos.le.trans ht.2⟩
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Icc 0 T] 0 :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (lt_of_lt_of_le ht_pos ht.2))
        fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    exact ((hcw.tendsto.mono_left hmono).max tendsto_const_nhds).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub continuousWithinAt_id)))
  rw [hg0_eq, max_self, zero_mul] at hg_tend
  have hgt_le : g t ≤ 0 := ge_of_tendsto hg_tend (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos)
    hg_a)
  have hphi_le : phi t ≤ (Cpos * (N : ℝ) * ∑ j ∈ Finset.range N, (2 * lam j - Λ)⁻¹) *
      δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
    dsimp [phi]
    have hsum1 : ∑ j ∈ Finset.range N, A j * (Real.exp (2 * lam j * t) - Real.exp (Λ * t)) ≤
        ∑ j ∈ Finset.range N,
          (Cpos * (N : ℝ) * (2 * lam j - Λ)⁻¹) * δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hden : 0 < 2 * lam j - Λ := by linarith [hgap j (Finset.mem_range.mp hj)]
      have h1 : A j * (Real.exp (2 * lam j * t) - Real.exp (Λ * t)) ≤
          A j * Real.exp (2 * lam j * t) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (Λ * t)]) (hA_nonneg j hj)
      have h2 := mul_le_mul_of_nonneg_left
        (mode_sq_exp_le_modeEnvelope_sq (c := c) (lam := lam) hj t)
        (by positivity : 0 ≤ Cpos * δ ^ 2 * (N : ℝ) / (2 * lam j - Λ))
      have heq1 : A j * Real.exp (2 * lam j * t) =
          (Cpos * δ ^ 2 * (N : ℝ) / (2 * lam j - Λ)) * (|c j| ^ 2 * Real.exp (2 * lam j * t)) := by
        dsimp [A]; ring
      have heq2 : (Cpos * δ ^ 2 * (N : ℝ) / (2 * lam j - Λ)) * (modeEnvelope N c lam t) ^ 2 =
          (Cpos * (N : ℝ) * (2 * lam j - Λ)⁻¹) * δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by
        ring
      linarith
    rwa [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hsum1
  have hF_sq_nonneg : 0 ≤ δ ^ 2 * (modeEnvelope N c lam t) ^ 2 := by positivity
  refine (sub_nonpos.mp hgt_le).trans (hphi_le.trans ?_)
  dsimp [C₃]; nlinarith

/-! ### Exit-time bootstrap and nonlinear separation (`\eqref{T-star}`–`\eqref{T-star2}`) -/

/-- Maximal $H^2$-bootstrap exit time $T^\star$ from `\eqref{T-star}`
(`Navier-revision.tex`, line 550). -/
def h2ExitTime (Tmax C₁ δ₀ : ℝ) (h2Norm : ℝ → ℝ) : ℝ :=
  sSup {t ∈ Ioo 0 Tmax | h2Norm t ≤ 2 * C₁ * δ₀}

theorem h2ExitTime_def (Tmax C₁ δ₀ : ℝ) (h2Norm : ℝ → ℝ) :
    h2ExitTime Tmax C₁ δ₀ h2Norm = sSup {t ∈ Ioo 0 Tmax | h2Norm t ≤ 2 * C₁ * δ₀} := by
  unfold h2ExitTime; rfl

@[simp, grind =]
theorem h2ExitTime_apply (Tmax C₁ δ₀ : ℝ) (h2Norm : ℝ → ℝ) :
    h2ExitTime Tmax C₁ δ₀ h2Norm = sSup {t ∈ Ioo 0 Tmax | h2Norm t ≤ 2 * C₁ * δ₀} := by
  unfold h2ExitTime; rfl

/-- Maximal $L^2$-bootstrap exit time $T^{\star\star}$ from `\eqref{T-star2}`
(`Navier-revision.tex`, line 554). -/
def l2ExitTime (N : ℕ) (c lam : ℕ → ℝ) (Tmax C₁ δ : ℝ) (l2Norm : ℝ → ℝ) : ℝ :=
  sSup {t ∈ Ioo 0 Tmax | l2Norm t ≤ 3 * C₁ * δ * modeEnvelope N c lam t}

theorem l2ExitTime_def (N : ℕ) (c lam : ℕ → ℝ) (Tmax C₁ δ : ℝ) (l2Norm : ℝ → ℝ) :
    l2ExitTime N c lam Tmax C₁ δ l2Norm =
      sSup {t ∈ Ioo 0 Tmax | l2Norm t ≤ 3 * C₁ * δ * modeEnvelope N c lam t} := by
  unfold l2ExitTime; rfl

@[simp, grind =]
theorem l2ExitTime_apply (N : ℕ) (c lam : ℕ → ℝ) (Tmax C₁ δ : ℝ) (l2Norm : ℝ → ℝ) :
    l2ExitTime N c lam Tmax C₁ δ l2Norm =
      sSup {t ∈ Ioo 0 Tmax | l2Norm t ≤ 3 * C₁ * δ * modeEnvelope N c lam t} := by
  unfold l2ExitTime; rfl

/-- Exit-time bootstrap and nonlinear separation (`Navier-revision.tex`, Section 4.3,
lines 635–665): when $\varepsilon_0 < \min\left\{\frac{C_1 \delta_0}{2C_2}, \frac{C_1}{C_3},
\frac{1}{4 C_3 C_4}\right\}$, the escape time $T^\delta$ precedes both exit times
$T^\star$ and $T^{\star\star}$, and the two nonlinear solutions separate at $t = T^\delta$ by at
least $\frac{1}{2C_4}\varepsilon_0 > 0$. -/
theorem bootstrap_exit_time_and_separation {N : ℕ} {c lam : ℕ → ℝ}
    {Tmax Tδ δ δ₀ ε₀ C₁ C₂ C₃ C₄ : ℝ}
    {h2Norm l2Norm diffL2Norm sepL2Norm : ℝ → ℝ}
    (hN : 1 ≤ N) (hc : c (N - 1) ≠ 0)
    (hlam_pos : ∀ j ∈ Finset.range N, 0 < lam j)
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hTδ_pos : 0 < Tδ) (hTδ_le : Tδ ≤ Tmax)
    (hTδ_eq : δ * modeEnvelope N c lam Tδ = ε₀)
    (htop : ∀ t : ℝ, 0 ≤ t →
      modeEnvelope N c lam t ≤ C₄ * |c (N - 1)| * Real.exp (lam (N - 1) * t))
    (hε₀_small : ε₀ < min (C₁ * δ₀ / (2 * C₂)) (min (C₁ / C₃) (1 / (4 * C₃ * C₄))))
    (hH2_cont : ContinuousOn h2Norm (Icc 0 Tδ))
    (hL2_cont : ContinuousOn l2Norm (Icc 0 Tδ))
    (hTstar_pos : 0 < h2ExitTime Tmax C₁ δ₀ h2Norm)
    (hTstar2_pos : 0 < l2ExitTime N c lam Tmax C₁ δ l2Norm)
    (hH2_boot : ∀ t ∈ Icc 0 (min (h2ExitTime Tmax C₁ δ₀ h2Norm)
        (min (l2ExitTime N c lam Tmax C₁ δ l2Norm) Tδ)),
      h2Norm t ≤ 2 * C₂ * δ * modeEnvelope N c lam t)
    (hDiff_boot : ∀ t ∈ Icc 0 (min (h2ExitTime Tmax C₁ δ₀ h2Norm)
        (min (l2ExitTime N c lam Tmax C₁ δ l2Norm) Tδ)),
      diffL2Norm t ≤ C₃ * δ ^ 2 * (modeEnvelope N c lam t) ^ 2)
    (hL2_split : ∀ t ∈ Icc 0 (min (h2ExitTime Tmax C₁ δ₀ h2Norm)
        (min (l2ExitTime N c lam Tmax C₁ δ l2Norm) Tδ)),
      l2Norm t ≤ 2 * C₁ * δ * modeEnvelope N c lam t + diffL2Norm t)
    (hSep_split : ∀ t ∈ Icc 0 (min (h2ExitTime Tmax C₁ δ₀ h2Norm)
        (min (l2ExitTime N c lam Tmax C₁ δ l2Norm) Tδ)),
      δ * |c (N - 1)| * Real.exp (lam (N - 1) * t) - 2 * diffL2Norm t ≤ sepL2Norm t) :
    Tδ ≤ h2ExitTime Tmax C₁ δ₀ h2Norm ∧
    Tδ ≤ l2ExitTime N c lam Tmax C₁ δ l2Norm ∧
    (1 / (2 * C₄)) * ε₀ ≤
      δ * |c (N - 1)| * Real.exp (lam (N - 1) * Tδ) -
        2 * C₃ * δ ^ 2 * (modeEnvelope N c lam Tδ) ^ 2 ∧
    (1 / (2 * C₄)) * ε₀ ≤ sepL2Norm Tδ ∧
    0 < (1 / (2 * C₄)) * ε₀ := by
  have hε₁ : ε₀ < C₁ * δ₀ / (2 * C₂) := lt_of_lt_of_le hε₀_small (min_le_left _ _)
  have hε₂ : ε₀ < C₁ / C₃ :=
    lt_of_lt_of_le hε₀_small ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : ε₀ < 1 / (4 * C₃ * C₄) :=
    lt_of_lt_of_le hε₀_small ((min_le_right _ _).trans (min_le_right _ _))
  set Tstar : ℝ := h2ExitTime Tmax C₁ δ₀ h2Norm
  set Tstar2 : ℝ := l2ExitTime N c lam Tmax C₁ δ l2Norm
  set Tm : ℝ := min Tstar (min Tstar2 Tδ)
  have hTm_pos : 0 < Tm := lt_min hTstar_pos (lt_min hTstar2_pos hTδ_pos)
  have hTm_le_Tstar : Tm ≤ Tstar := min_le_left _ _
  have hTm_le_Tstar2 : Tm ≤ Tstar2 := (min_le_right _ _).trans (min_le_left _ _)
  have hTm_le_Tδ : Tm ≤ Tδ := (min_le_right _ _).trans (min_le_right _ _)
  have hTm_mem_Icc : Tm ∈ Icc 0 Tm := ⟨hTm_pos.le, le_rfl⟩
  have hTm_mem_Tδ : Tm ∈ Icc 0 Tδ := ⟨hTm_pos.le, hTm_le_Tδ⟩
  have hF_mono : Monotone (modeEnvelope N c lam) :=
    monotone_modeEnvelope fun j hj ↦ (hlam_pos j hj).le
  have hδF_Tm_le_eps : δ * modeEnvelope N c lam Tm ≤ ε₀ :=
    (mul_le_mul_of_nonneg_left (hF_mono hTm_le_Tδ) hδ.le).trans hTδ_eq.le
  have hδF_Tm_pos : 0 < δ * modeEnvelope N c lam Tm :=
    mul_pos hδ (modeEnvelope_pos hN hc Tm)
  have hH2_strict : h2Norm Tm < 2 * C₁ * δ₀ := by
    have h1 := hH2_boot Tm hTm_mem_Icc
    have h2 : (2 * C₂) * (δ * modeEnvelope N c lam Tm) ≤ (2 * C₂) * ε₀ :=
      mul_le_mul_of_nonneg_left hδF_Tm_le_eps (by positivity)
    have h3 : 2 * C₂ * ε₀ < C₁ * δ₀ := by
      have hmul := mul_lt_mul_of_pos_left hε₁ (by positivity : 0 < 2 * C₂)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * C₂) ≠ 0)] at hmul
    nlinarith
  have hL2_strict : l2Norm Tm < 3 * C₁ * δ * modeEnvelope N c lam Tm := by
    have h1 := hL2_split Tm hTm_mem_Icc
    have h2 := hDiff_boot Tm hTm_mem_Icc
    have hC₃_lt : C₃ * (δ * modeEnvelope N c lam Tm) < C₁ := by
      have hmul := mul_lt_mul_of_pos_left hε₂ hC₃
      rw [mul_div_cancel₀ _ hC₃.ne'] at hmul
      exact (mul_le_mul_of_nonneg_left hδF_Tm_le_eps hC₃.le).trans_lt hmul
    have h3 := mul_lt_mul_of_pos_right hC₃_lt hδF_Tm_pos
    linarith
  have hTδ_le_both : Tδ ≤ Tstar ∧ Tδ ≤ Tstar2 := by
    by_contra hnot
    have hTm_lt_Tδ : Tm < Tδ := by
      by_cases h1 : Tδ ≤ Tstar
      · exact lt_of_le_of_lt hTm_le_Tstar2 (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)
      · exact lt_of_le_of_lt hTm_le_Tstar (lt_of_not_ge h1)
    have hTm_lt_Tmax : Tm < Tmax := lt_of_lt_of_le hTm_lt_Tδ hTδ_le
    have hnhds_eq : 𝓝[Icc 0 Tδ] Tm = 𝓝 Tm :=
      nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hTm_pos hTm_lt_Tδ)
    have hev1 : ∀ᶠ t in 𝓝 Tm, h2Norm t < 2 * C₁ * δ₀ := by
      rw [← hnhds_eq]
      exact (tendsto_order.mp (hH2_cont Tm hTm_mem_Tδ)).2 (2 * C₁ * δ₀) hH2_strict
    have hev2 : ∀ᶠ t in 𝓝 Tm, l2Norm t - 3 * C₁ * δ * modeEnvelope N c lam t < 0 := by
      rw [← hnhds_eq]
      have hcont2 : ContinuousWithinAt (fun t ↦ l2Norm t - 3 * C₁ * δ * modeEnvelope N c lam t)
          (Icc 0 Tδ) Tm :=
        (hL2_cont Tm hTm_mem_Tδ).sub
          ((continuous_const.mul (continuous_modeEnvelope N c lam)).continuousWithinAt)
      exact (tendsto_order.mp hcont2).2 0 (sub_lt_zero.mpr hL2_strict)
    have hev3 : ∀ᶠ t in 𝓝 Tm, t < Tδ := (tendsto_order.mp tendsto_id).2 Tδ hTm_lt_Tδ
    have hev4 : ∀ᶠ t in 𝓝 Tm, t < Tmax := (tendsto_order.mp tendsto_id).2 Tmax hTm_lt_Tmax
    obtain ⟨ε, _, hε_all⟩ :=
      (nhds_basis_Ioo_pos Tm).eventually_iff.mp (hev1.and (hev2.and (hev3.and hev4)))
    set t₁ : ℝ := Tm + ε / 2
    have ht₁_mem : t₁ ∈ Ioo (Tm - ε) (Tm + ε) := by
      dsimp [t₁]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ht₁_h2, ht₁_l2, ht₁_lt_Tδ, ht₁_lt_Tmax⟩ := hε_all ht₁_mem
    have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₁_le_Tstar : t₁ ≤ Tstar :=
      le_csSup ⟨Tmax, fun s hs ↦ hs.1.2.le⟩ ⟨⟨ht₁_pos, ht₁_lt_Tmax⟩, ht₁_h2.le⟩
    have ht₁_le_Tstar2 : t₁ ≤ Tstar2 :=
      le_csSup ⟨Tmax, fun s hs ↦ hs.1.2.le⟩ ⟨⟨ht₁_pos, ht₁_lt_Tmax⟩, sub_nonpos.mp ht₁_l2.le⟩
    have ht₁_le_Tm : t₁ ≤ Tm := le_min ht₁_le_Tstar (le_min ht₁_le_Tstar2 ht₁_lt_Tδ.le)
    dsimp [t₁] at ht₁_le_Tm; linarith
  have hTm_eq_Tδ : Tm = Tδ :=
    le_antisymm hTm_le_Tδ (le_min hTδ_le_both.1 (le_min hTδ_le_both.2 le_rfl))
  have htop_Tδ : (1 / C₄) * ε₀ ≤ δ * |c (N - 1)| * Real.exp (lam (N - 1) * Tδ) := by
    have h2 : ε₀ ≤ C₄ * (δ * |c (N - 1)| * Real.exp (lam (N - 1) * Tδ)) := by
      have h1 := mul_le_mul_of_nonneg_left (htop Tδ hTδ_pos.le) hδ.le
      linarith [hTδ_eq]
    rwa [one_div, inv_mul_le_iff₀ hC₄]
  have hquad_Tδ : 2 * C₃ * δ ^ 2 * (modeEnvelope N c lam Tδ) ^ 2 ≤ (1 / (2 * C₄)) * ε₀ := by
    have hmul : 2 * C₃ * ε₀ ≤ 1 / (2 * C₄) := by
      have h1 := mul_lt_mul_of_pos_left hε₃ (by positivity : 0 < 2 * C₃)
      have h2 : 2 * C₃ * (1 / (4 * C₃ * C₄)) = 1 / (2 * C₄) := by
        field_simp [hC₃.ne', hC₄.ne']; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right hmul hε₀.le
    have hsq : δ ^ 2 * (modeEnvelope N c lam Tδ) ^ 2 = ε₀ ^ 2 := by
      linear_combination (δ * modeEnvelope N c lam Tδ + ε₀) * hTδ_eq
    nlinarith
  have hsep_alg : (1 / (2 * C₄)) * ε₀ ≤
      δ * |c (N - 1)| * Real.exp (lam (N - 1) * Tδ) -
        2 * C₃ * δ ^ 2 * (modeEnvelope N c lam Tδ) ^ 2 := by
    have hhalf : (1 / C₄) * ε₀ - (1 / (2 * C₄)) * ε₀ = (1 / (2 * C₄)) * ε₀ := by
      field_simp [hC₄.ne']; ring
    linarith
  have hTδ_mem_Tm : Tδ ∈ Icc 0 Tm := ⟨hTδ_pos.le, hTm_eq_Tδ.ge⟩
  have hsep_norm : (1 / (2 * C₄)) * ε₀ ≤ sepL2Norm Tδ := by
    have h1 := hSep_split Tδ hTδ_mem_Tm
    have h2 := hDiff_boot Tδ hTδ_mem_Tm
    linarith
  exact ⟨hTδ_le_both.1, hTδ_le_both.2, hsep_alg, hsep_norm, by positivity⟩

end Papers.arxiv_2512_23946
