module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.OneStepDescent

/-!
# Repaired Stepsize Existence and Joint Feasibility

Explicit algebraic construction of feasible stepsize parameters
$(\bar{c}_\alpha, \bar{c}_\theta, \gamma, \rho, \tau, \theta, \alpha, \beta, \bar{g})$ for
the repaired $\mathrm{DPP}^2$ Lyapunov analysis with decoupled dual stepsize $\tau > 0$ and
penalty $\rho \ge \tau$, supporting arbitrary upper stepsize caps $\alpha < \alpha_{\max}$, from
Zichong Ou, Dandan Wang, Zixuan Liu, and Jie Lu, *Distributed Nonconvex Optimization with Double
Privacy Protection and Exact Convergence* (`arXiv:2511.02283v1`), proved under standard Lean
axioms.

## Main declarations

- **Algebraic parameterization and coefficient bounds**: `one_lt_one_add_inv_two_mul`,
  `kappaG_param_bounds`, `lyapXi3_pos_of_gt`, `lyapXi3_eq_one_of_param`,
  `one_le_lyapXi1_of_param`, `lyapXi2_pos`, `lyapXi4_pos`, `lyapXi5_pos`, `lyapXi7_nonneg`,
  `mul_lt_one_of_xi7_mul_lt_xi6`, `exists_small_gBar_bounds`.
- **Stepsize existence and admissibility**: `exists_dpp2_stepsize_lt`, `exists_dpp2_stepsize`,
  `dpp2_admissible_sandwich_and_posDef`, `Dpp2StepsizeAdmissible`, `dpp2StepsizeAdmissible_iff`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section IV-A, Eqs. (23)–(27) (`single-column_SupplementaryMaterial.tex:420-436`),
  together with Theorem 1 (`single-column_SupplementaryMaterial.tex:480-498`), Theorem 2
  (`single-column_SupplementaryMaterial.tex:516-527`), and Corollary 1 ("Selection of DP
  parameters", `single-column_SupplementaryMaterial.tex:559-563`): `exists_dpp2_stepsize_lt`,
  `exists_dpp2_stepsize`, `dpp2_admissible_sandwich_and_posDef`.

## Formalization Notes

- As shown by `lemma1_unamended_counterexample` and
  `dpp2State_tau_eq_rho_divergence_counterexample` in `LyapunovDescent.lean`, the unamended
  parameter regime (Eqs. (24)–(27), `single-column_SupplementaryMaterial.tex:431-436`) sets
  $\tau = \rho$ and $\bar{c}_\theta < 1 / \kappa_{\mathbf{G}}$, causing $V^1 - V^0 > 0$ and
  exponential divergence; moreover, writing
  $\bar{c}_\alpha < \kappa_{\mathbf{L}} / (\kappa_{\mathbf{L}} - 1)$ divides by zero when
  $\kappa_{\mathbf{L}} = 1$. Choosing
  $\bar{c}_\alpha = 1 + (2 \kappa_{\mathbf{L}})^{-1}$ gives
  $(\kappa_{\mathbf{L}} - 1) \bar{c}_\alpha < \kappa_{\mathbf{L}}$ and
  $\kappa_{\mathbf{G}} \in [1, 2)$ uniformly for all $\kappa_{\mathbf{L}} \ge 1$; decoupling
  $\tau = 2 / \underline{\lambda}_{\mathbf{L}}$ from $\rho \ge \tau$ with
  $\bar{c}_\theta = 4 \kappa_{\mathbf{G}}$ and $\gamma = 1/8$ yields $\xi_3 = 1 > 0$,
  $\xi_1 \ge 1 > 0$, and joint feasibility under any prescribed upper bound
  $\alpha < \alpha_{\max}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

/-! ### 1. Algebraic Parameterization and Coefficient Bounds -/

section AlgebraicFeasibility

/-- Uniform choice $\bar{c}_\alpha = 1 + \frac{1}{2 \kappa_{\mathbf{L}}}$ for any condition number
$\kappa_{\mathbf{L}} \ge 1$: satisfies $\bar{c}_\alpha > 1$, $(\kappa_{\mathbf{L}} - 1)
\bar{c}_\alpha < \kappa_{\mathbf{L}}$, and $\kappa_{\mathbf{L}} - (\kappa_{\mathbf{L}} - 1)
\bar{c}_\alpha \in (1/2, 1]$, including the regular-graph boundary $\kappa_{\mathbf{L}} = 1$. -/
theorem one_lt_one_add_inv_two_mul {kL : ℝ} (hkL : 1 ≤ kL) :
    let c_α := 1 + 1 / (2 * kL)
    1 < c_α ∧ (kL - 1) * c_α < kL ∧
      1 / 2 < kL - (kL - 1) * c_α ∧ kL - (kL - 1) * c_α ≤ 1 := by
  dsimp only
  have hkL_pos : 0 < kL := by linarith
  have hid : kL - (kL - 1) * (1 + 1 / (2 * kL)) = 1 / 2 + 1 / (2 * kL) := by
    field_simp [hkL_pos.ne']
    ring
  have hinv_pos : 0 < 1 / (2 * kL) := by positivity
  have hinv_le : 1 / (2 * kL) ≤ 1 / 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ two_pos (by linarith)
  refine ⟨by linarith, ?_, by rw [hid]; linarith, by rw [hid]; linarith⟩
  linarith

/-- Spectral feasibility and uniform condition-number bound $\kappa_{\mathbf{G}} \in [1, 2)$
under $\bar{c}_\alpha = 1 + (2\kappa_{\mathbf{L}})^{-1}$, $\alpha = \bar{c}_\alpha \bar{g}$, and
$\beta = (\alpha - \bar{g}) / \underline{\lambda}_{\mathbf{L}}$ for any $\bar{g} > 0$. -/
theorem kappaG_param_bounds {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {gBar : ℝ} (hgBar : 0 < gBar) :
    let c_α := 1 + 1 / (2 * kappaL L)
    let α := c_α * gBar
    let β := (α - gBar) / lambdaMinPosL L
    1 < c_α ∧ (kappaL L - 1) * c_α < kappaL L ∧
      0 < β ∧ β * lambdaMaxL L < α ∧
      lambdaMaxG L α β = gBar ∧ 1 ≤ kappaG L α β ∧ kappaG L α β < 2 := by
  dsimp only
  obtain ⟨hc1, hc2, hlo, hhi⟩ := one_lt_one_add_inv_two_mul (hL.one_le_kappaL hN hd)
  set c_α := 1 + 1 / (2 * kappaL L)
  have hkG_eq : kappaG L (c_α * gBar) ((c_α * gBar - gBar) / lambdaMinPosL L) =
      (kappaL L - (kappaL L - 1) * c_α)⁻¹ := kappaG_param hN hd hL hc2 hgBar
  have hpos : 0 < kappaL L - (kappaL L - 1) * c_α := by linarith
  refine ⟨hc1, hc2, div_lambdaMinPosL_pos hN hd hL hc1 hgBar,
    beta_mul_lambdaMaxL_lt_of_param hN hd hL hc2 hgBar,
    lambdaMaxG_param hN hd hL c_α gBar, ?_, ?_⟩
  · rw [hkG_eq, inv_eq_one_div, one_le_div hpos]
    exact hhi
  · rw [hkG_eq, inv_eq_one_div, div_lt_iff₀ hpos]
    linarith

/-- Sharp decoupling criterion for positivity of the dual-damping coefficient $\xi_3$: whenever
$\bar{c}_\theta > \kappa_{\mathbf{G}} (1 + 4 \gamma + 2 (\tau \underline{\lambda}_{\mathbf{L}}
)^{-2})$, we have $\xi_3 > 0$. -/
theorem lyapXi3_pos_of_gt {lMin kG c_θ γ τ : ℝ} (hkG : 0 < kG)
    (hc_θ : kG * (1 + 4 * γ + 2 / (τ ^ 2 * lMin ^ 2)) < c_θ) :
    0 < lyapXi3 lMin kG c_θ γ τ := by
  rw [lyapXi3_apply]
  have h1 : 1 + 4 * γ + 2 / (τ ^ 2 * lMin ^ 2) < c_θ / kG :=
    (lt_div_iff₀ hkG).mpr (by linarith)
  have hmul : (1 / 2 : ℝ) * (1 + 4 * γ + 2 / (τ ^ 2 * lMin ^ 2)) < (1 / 2) * (c_θ / kG) := by
    linarith
  have hid1 : (1 / 2 : ℝ) * (1 + 4 * γ + 2 / (τ ^ 2 * lMin ^ 2)) =
      1 / 2 + 2 * γ + 1 / (τ ^ 2 * lMin ^ 2) := by ring
  have hid2 : (1 / 2 : ℝ) * (c_θ / kG) = c_θ / (2 * kG) := by
    field_simp [hkG.ne']
  linarith

/-- Exact normalization $\xi_3 = 1$ at $\bar{c}_\theta = 4 \kappa_{\mathbf{G}}$, $\gamma = 1/8$,
and $\tau = 2 / \underline{\lambda}_{\mathbf{L}}$. -/
theorem lyapXi3_eq_one_of_param {lMin kG : ℝ} (hlMin : 0 < lMin) (hkG : 0 < kG) :
    lyapXi3 lMin kG (4 * kG) (1 / 8) (2 / lMin) = 1 := by
  rw [lyapXi3_apply]
  field_simp [hlMin.ne', hkG.ne']
  norm_num

/-- Lower bound $\xi_1 \ge 1$ for sufficiently large penalty $\rho$. -/
theorem one_le_lyapXi1_of_param {lMin lMax kG MBar c_α c_θ τ ρ : ℝ}
    (hlMin : 0 < lMin) (hkG : 0 < kG)
    (hρ : (kG / lMin) * (c_θ * τ * lMax / 2 +
      (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) + 1) + τ / 2 ≤ ρ) :
    1 ≤ lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ := by
  rw [lyapXi1_apply]
  have hsub : (kG / lMin) * (c_θ * τ * lMax / 2 +
      (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) + 1) ≤ ρ - τ / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ lMin / kG)
  have hid : (kG / lMin) * (c_θ * τ * lMax / 2 +
      (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) + 1) * (lMin / kG) =
      c_θ * τ * lMax / 2 + (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) + 1 := by
    field_simp [hlMin.ne', hkG.ne']
  rw [hid] at hmul
  linarith

/-- Strict positivity $\xi_2 > 0$ when $\bar{c}_\theta > 0$ and $\gamma > 0$. -/
theorem lyapXi2_pos (lMax MBar : ℝ) {c_θ γ : ℝ} (hc_θ : 0 < c_θ) (hγ : 0 < γ) (τ ρ : ℝ) :
    0 < lyapXi2 lMax MBar c_θ γ τ ρ := by
  rw [lyapXi2_apply]
  positivity

/-- Strict positivity $\xi_4 > 0$ for all $\bar{c}_\theta \in \mathbb{R}$. -/
theorem lyapXi4_pos (c_θ : ℝ) : 0 < lyapXi4 c_θ := by
  rw [lyapXi4_apply]
  positivity

/-- Strict positivity $\xi_5 > 0$ when $\bar{c}_\theta > 0$. -/
theorem lyapXi5_pos {c_θ : ℝ} (hc_θ : 0 < c_θ) : 0 < lyapXi5 c_θ := by
  rw [lyapXi5_apply]
  positivity

/-- Nonnegativity $\xi_7 \ge 0$ when $\bar{M} \ge 0$. -/
theorem lyapXi7_nonneg {MBar : ℝ} (hMBar : 0 ≤ MBar) : 0 ≤ lyapXi7 MBar := by
  rw [lyapXi7_apply]
  positivity

/-- Stationarity-damping feasibility $\xi_7 \alpha < \xi_6$ implies $\alpha \bar{M} < 1$
and $0 < 1 - \alpha \bar{M}$, even when $\bar{M} = 0$. -/
theorem mul_lt_one_of_xi7_mul_lt_xi6 {MBar α : ℝ} (hα : 0 ≤ α)
    (h67 : lyapXi7 MBar * α < lyapXi6) :
    α * MBar < 1 ∧ 0 < 1 - α * MBar := by
  rw [lyapXi7_apply, lyapXi6_def] at h67
  have h1 : α * MBar ≤ (MBar + 14 * MBar ^ 2) * α := by nlinarith
  have h2 : α * MBar < 1 := by linarith
  exact ⟨h2, sub_pos.mpr h2⟩

/-- Explicit smallness witness for $\bar{g} > 0$ satisfying all Lyapunov-descent, sandwich, and
stepsize-cap inequalities simultaneously. -/
theorem exists_small_gBar_bounds {c_α c_θ ρ lMax kG τ xi1 xi2 xi4 xi5 xi7 α_max : ℝ}
    (hc_α : 0 < c_α) (hc_θ : 0 < c_θ) (hρ : 0 < ρ) (hlMax : 0 < lMax) (hkG : 0 < kG)
    (hτ : 0 < τ) (hxi1 : 1 ≤ xi1) (hxi2 : 0 < xi2) (hxi4 : 0 < xi4) (hxi5 : 0 < xi5)
    (hxi7 : 0 ≤ xi7) (hα_max : 0 < α_max) :
    ∃ gBar : ℝ,
      0 < gBar ∧ gBar ≤ 1 ∧ c_θ * gBar ≤ 1 ∧ ρ * lMax * gBar ≤ 1 ∧
        gBar < 4 / (kG * c_θ ^ 2 * τ * lMax) ∧ xi2 * gBar < xi1 ∧
        0 < 1 - xi4 * gBar - xi5 * gBar ^ 2 ∧
        xi7 * (c_α * gBar) < lyapXi6 ∧ c_α * gBar < α_max := by
  let B₁ : ℝ := 1
  let B₂ : ℝ := 1 / c_θ
  let B₃ : ℝ := 1 / (ρ * lMax)
  let B₄ : ℝ := 4 / (kG * c_θ ^ 2 * τ * lMax)
  let B₅ : ℝ := xi1 / xi2
  let B₆ : ℝ := 1 / (xi4 + xi5)
  let B₇ : ℝ := (1 / 4) / (c_α * (xi7 + 1))
  let B₈ : ℝ := α_max / c_α
  let m : ℝ := min B₁ (min B₂ (min B₃ (min B₄ (min B₅ (min B₆ (min B₇ B₈))))))
  have hB₁ : 0 < B₁ := one_pos
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  have hB₄ : 0 < B₄ := by positivity
  have hB₅ : 0 < B₅ := by positivity
  have hB₆ : 0 < B₆ := by positivity
  have hB₇ : 0 < B₇ := by positivity
  have hB₈ : 0 < B₈ := by positivity
  have hm_pos : 0 < m :=
    lt_min hB₁ (lt_min hB₂ (lt_min hB₃ (lt_min hB₄ (lt_min hB₅ (lt_min hB₆ (lt_min hB₇ hB₈))))))
  let gBar : ℝ := (1 / 2) * m
  have hgBar_pos : 0 < gBar := by positivity
  have hgBar_lt_m : gBar < m := by dsimp only [gBar]; linarith
  have hm₁ : m ≤ B₁ := min_le_left _ _
  have hm₂ : m ≤ B₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ B₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₄ : m ≤ B₄ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hm₅ : m ≤ B₅ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hm₆ : m ≤ B₆ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hm₇ : m ≤ B₇ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))))
  have hm₈ : m ≤ B₈ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))))
  have hg₁ : gBar ≤ 1 := (hgBar_lt_m.trans_le hm₁).le
  have hg₂ : c_θ * gBar ≤ 1 := by
    have h := (lt_div_iff₀ hc_θ).mp (hgBar_lt_m.trans_le hm₂)
    linarith
  have hg₃ : ρ * lMax * gBar ≤ 1 := by
    have h := (lt_div_iff₀ (mul_pos hρ hlMax)).mp (hgBar_lt_m.trans_le hm₃)
    linarith
  have hg₄ : gBar < 4 / (kG * c_θ ^ 2 * τ * lMax) := hgBar_lt_m.trans_le hm₄
  have hg₅ : xi2 * gBar < xi1 := by
    have h := (lt_div_iff₀ hxi2).mp (hgBar_lt_m.trans_le hm₅)
    linarith
  have hg₆ : 0 < 1 - xi4 * gBar - xi5 * gBar ^ 2 := by
    have hlin : (xi4 + xi5) * gBar < 1 := by
      have h := (lt_div_iff₀ (add_pos hxi4 hxi5)).mp (hgBar_lt_m.trans_le hm₆)
      linarith
    have hsq : gBar ^ 2 ≤ gBar := by nlinarith
    have hquad : xi4 * gBar + xi5 * gBar ^ 2 ≤ (xi4 + xi5) * gBar := by nlinarith
    linarith
  have hg₇ : xi7 * (c_α * gBar) < lyapXi6 := by
    have hden : 0 < c_α * (xi7 + 1) := mul_pos hc_α (by linarith)
    have h := (lt_div_iff₀ hden).mp (hgBar_lt_m.trans_le hm₇)
    have hcαg : 0 < c_α * gBar := mul_pos hc_α hgBar_pos
    have hlt : xi7 * (c_α * gBar) < (xi7 + 1) * (c_α * gBar) := by linarith
    rw [lyapXi6_def]
    linarith
  have hg₈ : c_α * gBar < α_max := by
    have h := (lt_div_iff₀ hc_α).mp (hgBar_lt_m.trans_le hm₈)
    linarith
  exact ⟨gBar, hgBar_pos, hg₁, hg₂, hg₃, hg₄, hg₅, hg₆, hg₇, hg₈⟩

end AlgebraicFeasibility

/-! ### 2. Repaired Stepsize Tuple Existence Theorems -/

section StepsizeExistence

/-- Existence of a jointly feasible repaired $\mathrm{DPP}^2$ stepsize tuple
$(\bar{c}_\alpha, \bar{c}_\theta, \gamma, \rho, \tau, \theta, \alpha, \beta, \bar{g})$
satisfying an arbitrary upper bound $\alpha < \alpha_{\max}$ together with all hypotheses of
one-step Lyapunov descent (`lyapunovV_dpp2GenState_succ_sub_le`), the upper and lower potential
sandwich bounds (`lyapunovV_ge_zeta3_mul_hatV` and `lyapunovV_le_zeta4_mul_hatV`), and strict
positivity of all damping rates $\xi_1 - \xi_2 \bar{g} > 0$, $\xi_3 - \xi_4 \bar{g} - \xi_5
\bar{g}^2 > 0$, $\xi_6 - \xi_7 \alpha > 0$, and $\zeta_5 > 0$. -/
theorem exists_dpp2_stepsize_lt {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {α_max : ℝ} (hα_max : 0 < α_max) :
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ,
      let lMin := lambdaMinPosL L
      let lMax := lambdaMaxL L
      let kG := kappaG L α β
      let MBar := maxSmoothness M
      let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
      let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ
      let xi3 := lyapXi3 lMin kG c_θ γ τ
      let xi4 := lyapXi4 c_θ
      let xi5 := lyapXi5 c_θ
      let xi6 := lyapXi6
      let xi7 := lyapXi7 MBar
      1 < c_α ∧ (kappaL L - 1) * c_α < kappaL L ∧
        0 ≤ β ∧ 0 < β ∧ β * lMax < α ∧
        lambdaMaxG L α β = gBar ∧ 0 < gBar ∧ gBar ≤ 1 ∧
        0 < γ ∧ 0 < τ ∧ 1 ≤ τ * lMin ∧ τ ≤ ρ ∧ 0 < ρ ∧
        0 < α ∧ α = c_α * gBar ∧ α < α_max ∧
        0 < c_θ ∧ 0 < θ ∧ θ = c_θ * gBar ∧ θ ≤ 1 ∧
        ρ * lMax * gBar ≤ 1 ∧
        gBar < 4 / (kG * c_θ ^ 2 * τ * lMax) ∧
        xi2 * gBar < xi1 ∧ 0 < xi1 - xi2 * gBar ∧
        0 < xi3 - xi4 * gBar - xi5 * gBar ^ 2 ∧
        xi7 * α < xi6 ∧ 0 < xi6 - xi7 * α ∧
        0 < lyapZeta5 xi1 xi2 xi6 xi7 gBar α := by
  dsimp only
  set lMin := lambdaMinPosL L
  set lMax := lambdaMaxL L
  set kL := kappaL L
  set MBar := maxSmoothness M
  have hlMin_pos : 0 < lMin := hL.lambdaMinPosL_pos hN hd
  have hlMax_pos : 0 < lMax := hL.lambdaMaxL_pos hN hd
  have hkL_ge : 1 ≤ kL := hL.one_le_kappaL hN hd
  have hMBar_nn : 0 ≤ MBar := maxSmoothness_nonneg hf
  set c_α : ℝ := 1 + 1 / (2 * kL)
  obtain ⟨hc_α1, hc_α2, _, hkG_den_hi⟩ := one_lt_one_add_inv_two_mul hkL_ge
  have hc_α_pos : 0 < c_α := by linarith
  have hkG_den_pos : 0 < kL - (kL - 1) * c_α := by linarith
  set kG_val : ℝ := (kL - (kL - 1) * c_α)⁻¹
  have hkG_ge : 1 ≤ kG_val := by
    dsimp only [kG_val]
    rw [inv_eq_one_div, one_le_div hkG_den_pos]
    exact hkG_den_hi
  have hkG_pos : 0 < kG_val := by linarith
  set c_θ : ℝ := 4 * kG_val
  have hc_θ_pos : 0 < c_θ := by positivity
  set τ : ℝ := 2 / lMin
  have hτ_pos : 0 < τ := by positivity
  have hτlMin : 1 ≤ τ * lMin := by
    dsimp only [τ]
    rw [div_mul_cancel₀ _ hlMin_pos.ne']
    norm_num
  set γ : ℝ := 1 / 8
  have hγ_pos : 0 < γ := by norm_num
  set ρ : ℝ := max τ ((kG_val / lMin) * (c_θ * τ * lMax / 2 +
    (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) + 1) + τ / 2)
  have hτρ : τ ≤ ρ := le_max_left _ _
  have hρ_pos : 0 < ρ := hτ_pos.trans_le hτρ
  have hxi1_ge : 1 ≤ lyapXi1 lMin lMax kG_val MBar c_α c_θ τ ρ :=
    one_le_lyapXi1_of_param hlMin_pos hkG_pos (le_max_right _ _)
  have hxi2_pos : 0 < lyapXi2 lMax MBar c_θ γ τ ρ :=
    lyapXi2_pos lMax MBar hc_θ_pos hγ_pos τ ρ
  have hxi3_eq : lyapXi3 lMin kG_val c_θ γ τ = 1 := lyapXi3_eq_one_of_param hlMin_pos hkG_pos
  have hxi4_pos : 0 < lyapXi4 c_θ := lyapXi4_pos c_θ
  have hxi5_pos : 0 < lyapXi5 c_θ := lyapXi5_pos hc_θ_pos
  have hxi7_nn : 0 ≤ lyapXi7 MBar := lyapXi7_nonneg hMBar_nn
  obtain ⟨gBar, hgBar_pos, hgBar_le, hθ_le, hρgBar, hgBar_hi, h12, h345, h67, hα_lt⟩ :=
    exists_small_gBar_bounds hc_α_pos hc_θ_pos hρ_pos hlMax_pos hkG_pos hτ_pos hxi1_ge hxi2_pos
      hxi4_pos hxi5_pos hxi7_nn hα_max
  set α : ℝ := c_α * gBar
  set β : ℝ := (α - gBar) / lMin
  set θ : ℝ := c_θ * gBar
  have hα_pos : 0 < α := mul_pos hc_α_pos hgBar_pos
  have hθ_pos : 0 < θ := mul_pos hc_θ_pos hgBar_pos
  have hkG_eq : kappaG L α β = kG_val := kappaG_param hN hd hL hc_α2 hgBar_pos
  have hβ_pos : 0 < β := div_lambdaMinPosL_pos hN hd hL hc_α1 hgBar_pos
  have hβα : β * lMax < α := beta_mul_lambdaMaxL_lt_of_param hN hd hL hc_α2 hgBar_pos
  have hgBar_eq : lambdaMaxG L α β = gBar := lambdaMaxG_param hN hd hL c_α gBar
  refine ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar, ?_⟩
  rw [hkG_eq, hxi3_eq]
  have hz5 : 0 < lyapZeta5 (lyapXi1 lMin lMax kG_val MBar c_α c_θ τ ρ)
      (lyapXi2 lMax MBar c_θ γ τ ρ) lyapXi6 (lyapXi7 MBar) gBar α :=
    lyapZeta5_pos hgBar_pos hα_pos h12 h67
  refine ⟨hc_α1, hc_α2, hβ_pos.le, hβ_pos, hβα, hgBar_eq, hgBar_pos, hgBar_le, hγ_pos, hτ_pos,
    hτlMin, hτρ, hρ_pos, hα_pos, rfl, hα_lt, hc_θ_pos, hθ_pos, rfl, hθ_le, hρgBar, hgBar_hi,
    h12, sub_pos.mpr h12, h345, h67, sub_pos.mpr h67, hz5⟩

/-- Unconstrained existence of a jointly feasible repaired $\mathrm{DPP}^2$ stepsize tuple,
obtained from `exists_dpp2_stepsize_lt` with $\alpha_{\max} = 1$. -/
theorem exists_dpp2_stepsize {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothLocalObjectives M f) :
    ∃ c_α c_θ γ ρ τ θ α β gBar : ℝ,
      let lMin := lambdaMinPosL L
      let lMax := lambdaMaxL L
      let kG := kappaG L α β
      let MBar := maxSmoothness M
      let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
      let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ
      let xi3 := lyapXi3 lMin kG c_θ γ τ
      let xi4 := lyapXi4 c_θ
      let xi5 := lyapXi5 c_θ
      let xi6 := lyapXi6
      let xi7 := lyapXi7 MBar
      1 < c_α ∧ (kappaL L - 1) * c_α < kappaL L ∧
        0 ≤ β ∧ 0 < β ∧ β * lMax < α ∧
        lambdaMaxG L α β = gBar ∧ 0 < gBar ∧ gBar ≤ 1 ∧
        0 < γ ∧ 0 < τ ∧ 1 ≤ τ * lMin ∧ τ ≤ ρ ∧ 0 < ρ ∧
        0 < α ∧ α = c_α * gBar ∧
        0 < c_θ ∧ 0 < θ ∧ θ = c_θ * gBar ∧ θ ≤ 1 ∧
        ρ * lMax * gBar ≤ 1 ∧
        gBar < 4 / (kG * c_θ ^ 2 * τ * lMax) ∧
        xi2 * gBar < xi1 ∧ 0 < xi1 - xi2 * gBar ∧
        0 < xi3 - xi4 * gBar - xi5 * gBar ^ 2 ∧
        xi7 * α < xi6 ∧ 0 < xi6 - xi7 * α ∧
        0 < lyapZeta5 xi1 xi2 xi6 xi7 gBar α := by
  obtain ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar,
    hc1, hc2, hβnn, hβpos, hβα, hgBar_eq, hgBar_pos, hgBar_le,
    hγ, hτ, hτlMin, hτρ, hρ, hα_pos, hα_eq, _, hc_θ, hθ_pos, hθ_eq, hθ_le,
    hρgBar, hgBar_hi, h12, h12_sub, h345, h67, h67_sub, hz5⟩ :=
    exists_dpp2_stepsize_lt hN hd hL hf one_pos
  exact ⟨c_α, c_θ, γ, ρ, τ, θ, α, β, gBar,
    hc1, hc2, hβnn, hβpos, hβα, hgBar_eq, hgBar_pos, hgBar_le,
    hγ, hτ, hτlMin, hτρ, hρ, hα_pos, hα_eq, hc_θ, hθ_pos, hθ_eq, hθ_le,
    hρgBar, hgBar_hi, h12, h12_sub, h345, h67, h67_sub, hz5⟩

/-- Consequences of any admissible stepsize tuple: positive definiteness of $\mathbf{G}$,
strict bounds $0 < \zeta_3 < 1/2$, $1 \le \zeta_4$, nonnegative noise weights $D_1, D_2 \ge 0$,
and $0 < 1 - \alpha \bar{M}$. -/
theorem dpp2_admissible_sandwich_and_posDef {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {M : Fin N → ℝ} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    {c_θ τ θ α β gBar : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α)
    (hgBar : lambdaMaxG L α β = gBar) (hτ : 0 < τ) (hα_pos : 0 < α) (hc_θ : 0 < c_θ)
    (hθ : θ = c_θ * gBar) (hgBar_hi : gBar < 4 / (kappaG L α β * c_θ ^ 2 * τ * lambdaMaxL L))
    (h67 : lyapXi7 (maxSmoothness M) * α < lyapXi6) :
    (weightMatrixG L α β).PosDef ∧
      0 < lyapZeta3 (lambdaMaxL L) (kappaG L α β) θ τ gBar ∧
      lyapZeta3 (lambdaMaxL L) (kappaG L α β) θ τ gBar < 1 / 2 ∧
      1 ≤ lyapZeta4 (lambdaMinPosL L) θ τ gBar ∧
      0 ≤ noiseWeightD1 (lambdaMaxL L) (maxSmoothness M) τ gBar α ∧
      0 ≤ noiseWeightD2 (lambdaMaxL L) gBar β ∧
      α * maxSmoothness M < 1 ∧ 0 < 1 - α * maxSmoothness M := by
  have hgBar_pos : 0 < gBar := hgBar ▸ lambdaMaxG_pos hN hd hL hβ hβα
  have hkG_pos : 0 < kappaG L α β := by linarith [one_le_kappaG hN hd hL hβ hβα]
  obtain ⟨hz3_pos, hz3_lt⟩ :=
    lyapZeta3_pos hgBar_pos hkG_pos hτ (hL.lambdaMaxL_pos hN hd) hc_θ hθ hgBar_hi
  obtain ⟨hαM, h1mαM⟩ := mul_lt_one_of_xi7_mul_lt_xi6 hα_pos.le h67
  exact ⟨posDef_weightMatrixG hN hd hL hβ hβα, hz3_pos, hz3_lt,
    one_le_lyapZeta4 (lambdaMinPosL L) θ τ gBar,
    noiseWeightD1_nonneg (maxSmoothness_nonneg hf) hgBar_pos hα_pos,
    noiseWeightD2_nonneg (lambdaMaxL L) hgBar_pos β, hαM, h1mαM⟩

/-- Admissible repaired stepsize and Lyapunov tuple $(c_\alpha, c_\theta, \gamma, \rho, \tau,
\theta, \alpha, \beta, \bar{g})$ for consensus Laplacian $\mathbf{L}$ and local smoothness
moduli $\mathbf{M}$ satisfying all stepsize, coupling, descent, and sandwich positivity bounds of
repaired Theorems 1–2. -/
def Dpp2StepsizeAdmissible {N d : ℕ} [NeZero N] (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)
    (M : Fin N → ℝ) (c_α c_θ γ ρ τ θ α β gBar : ℝ) : Prop :=
  let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
  let MBar := maxSmoothness M; let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
  let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ; let xi3 := lyapXi3 lMin kG c_θ γ τ
  let xi4 := lyapXi4 c_θ; let xi5 := lyapXi5 c_θ
  let ζ₃ := lyapZeta3 lMax kG θ τ gBar; let ζ₄ := lyapZeta4 lMin θ τ gBar
  let ζ₅ := lyapZeta5 xi1 xi2 lyapXi6 (lyapXi7 MBar) gBar α
  0 < β ∧ β * lMax < α ∧ lambdaMaxG L α β = gBar ∧ 0 < gBar ∧ gBar ≤ 1 ∧ 0 < γ ∧ 0 < τ ∧
    1 ≤ τ * lMin ∧ τ ≤ ρ ∧ 0 < α ∧ α = c_α * gBar ∧ 0 < c_θ ∧ 0 < θ ∧ θ = c_θ * gBar ∧
    θ ≤ 1 ∧ ρ * lMax * gBar ≤ 1 ∧ gBar < 4 / (kG * c_θ ^ 2 * τ * lMax) ∧
    xi2 * gBar < xi1 ∧ 0 < xi3 - xi4 * gBar - xi5 * gBar ^ 2 ∧
    lyapXi7 MBar * α < lyapXi6 ∧ 0 < ζ₃ ∧ 1 ≤ ζ₄ ∧ 0 < ζ₅

theorem dpp2StepsizeAdmissible_iff {N d : ℕ} [NeZero N]
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (M : Fin N → ℝ)
    (c_α c_θ γ ρ τ θ α β gBar : ℝ) :
    Dpp2StepsizeAdmissible L M c_α c_θ γ ρ τ θ α β gBar ↔
      let lMin := lambdaMinPosL L; let lMax := lambdaMaxL L; let kG := kappaG L α β
      let MBar := maxSmoothness M; let xi1 := lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ
      let xi2 := lyapXi2 lMax MBar c_θ γ τ ρ; let xi3 := lyapXi3 lMin kG c_θ γ τ
      let xi4 := lyapXi4 c_θ; let xi5 := lyapXi5 c_θ
      let ζ₃ := lyapZeta3 lMax kG θ τ gBar; let ζ₄ := lyapZeta4 lMin θ τ gBar
      let ζ₅ := lyapZeta5 xi1 xi2 lyapXi6 (lyapXi7 MBar) gBar α
      0 < β ∧ β * lMax < α ∧ lambdaMaxG L α β = gBar ∧ 0 < gBar ∧ gBar ≤ 1 ∧ 0 < γ ∧ 0 < τ ∧
        1 ≤ τ * lMin ∧ τ ≤ ρ ∧ 0 < α ∧ α = c_α * gBar ∧ 0 < c_θ ∧ 0 < θ ∧ θ = c_θ * gBar ∧
        θ ≤ 1 ∧ ρ * lMax * gBar ≤ 1 ∧ gBar < 4 / (kG * c_θ ^ 2 * τ * lMax) ∧
        xi2 * gBar < xi1 ∧ 0 < xi3 - xi4 * gBar - xi5 * gBar ^ 2 ∧
        lyapXi7 MBar * α < lyapXi6 ∧ 0 < ζ₃ ∧ 1 ≤ ζ₄ ∧ 0 < ζ₅ := Iff.rfl

end StepsizeExistence

end Papers.arxiv_2511_02283

end
