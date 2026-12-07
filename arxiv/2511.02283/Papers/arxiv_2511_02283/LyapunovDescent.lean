module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.Algorithm
public import Papers.arxiv_2511_02283.PathGraph

/-!
# Lyapunov Potentials, Unamended Divergence Counterexamples, and Sandwich Bounds

Lyapunov potential functions $V$ and $\hat{V}$, genuine-carrier counterexamples to the unamended
Lemma 1 and $\tau = \rho$ primal-dual dynamics, and repaired stepsize
coefficients and quadratic sandwich bounds (Appendix C, Eqs. (53)–(55),
`single-column_SupplementaryMaterial.tex:807-823`) from Ou, Wang, Liu, and Lu
(`arXiv:2511.02283v1`), formalized under standard Lean axioms.

## Main declarations

- **Lyapunov potentials**: `lyapunovV`, `lyapunovV_def`, `lyapunovV_apply`,
  `lyapunovHatV`, `lyapunovHatV_def`, `lyapunovHatV_apply`, `lyapunovHatV_nonneg`.
- **Counterexamples to unamended Lemma 1 and $\tau = \rho$ dynamics**:
  `dpp2State_shiftedQuadObjectives_step_zero`, `lemma1_unamended_counterexample`,
  `tauEqRhoSeqA`, `tauEqRhoSeqB`, `tauEqRhoSeqA_wronskian`,
  `dpp2ReducedState_nonconvexSumPL_noiseless`, `dpp2ReducedState_nonconvexSumPL_decomp`,
  `dpp2State_tau_eq_rho_divergence_counterexample`.
- **Repaired parameters and sandwich bounds**: `lyapXi1`–`lyapXi7`, `noiseWeightD1`,
  `noiseWeightD2`, `lyapZeta1`–`lyapZeta5`, `noiseWeightD1_nonneg`, `noiseWeightD2_nonneg`,
  `lyapZeta3_pos`, `one_le_lyapZeta4`, `lyapunovV_ge_zeta3_mul_hatV`,
  `lyapunovV_le_zeta4_mul_hatV`, `lyapunovV_le_unamended_zeta4_counterexample`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section IV-A, Lemma 1 and Eqs. (23)–(29) (`single-column_SupplementaryMaterial.tex:420-454`):
  `lyapunovV`, `lemma1_unamended_counterexample`,
  `dpp2State_tau_eq_rho_divergence_counterexample`, `lyapXi1`–`lyapXi7`, `noiseWeightD1`,
  `noiseWeightD2`.
- Section IV-A, Theorem 1 (`single-column_SupplementaryMaterial.tex:480-498`) and Appendix C,
  Eqs. (53)–(55) (`single-column_SupplementaryMaterial.tex:807-823`): `lyapunovHatV`,
  `lyapZeta1`–`lyapZeta5`, `lyapZeta3_pos`, `one_le_lyapZeta4`, `lyapunovV_ge_zeta3_mul_hatV`,
  `lyapunovV_le_zeta4_mul_hatV`, `lyapunovV_le_unamended_zeta4_counterexample`.

## Formalization Notes

- In Lemma 1 and Appendix A, expanding
  $\frac{1}{2}\|\mathbf{g}^k - \mathbf{g}_a^k + \mathbf{s}^k\|_{\mathbf{G}^2\mathbf{K}}^2$ omits
  the leading $\frac{1}{2}\|\mathbf{s}^k\|_{\mathbf{G}^2\mathbf{K}}^2$ term and replaces
  $\underline{\lambda}_{\mathbf{G}} = \bar{\lambda}_{\mathbf{G}}/\kappa_{\mathbf{G}}$ by
  $\bar{\lambda}_{\mathbf{G}}$ in $\xi_3$, causing $V^1 - V^0 > 0$ at $k = 0$ for every parameter
  tuple satisfying eqs. (24)–(27) (`lemma1_unamended_counterexample`); moreover, at $\tau = \rho$
  the noiseless trajectory on nonconvex local objectives with Polyak–Łojasiewicz global sum
  diverges exponentially for all $\rho > 0$ and $\alpha > \beta$
  (`dpp2State_tau_eq_rho_divergence_counterexample`).
- In Theorem 1 and Appendix C, eq. (55),
  $\zeta_2$ is written as $1 - c_2 + \sqrt{(c_2 - 1)^2 + \theta^2}$ instead of
  $c_2 - 1 + \sqrt{(c_2 - 1)^2 + \theta^2}$, which violates $V^k \le \zeta_4 \hat{V}^k$ whenever
  $c_2 > 1$ (`lyapunovV_le_unamended_zeta4_counterexample`; Theorem 1's own stepsize conditions
  ensure $c_2 < 1$, where the printed $\zeta_2$ strictly exceeds the sharp value). The corrected
  `lyapZeta2` satisfies $\frac{1}{2} c_2 + \frac{\theta^2}{4 \zeta_2} =
  \frac{1}{2} + \frac{\zeta_2}{4}$ and yields `lyapunovV_le_zeta4_mul_hatV` unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace Set
open scoped Matrix RealInnerProductSpace

/-! ### 1. Lyapunov Potentials $V$ and $\hat{V}$ -/

section LyapunovPotentials

variable {N d : ℕ}

private lemma quadFormNormSq_projK_nonneg_all (x : EuclideanSpace ℝ (Fin N × Fin d)) :
    0 ≤ quadFormNormSq (projK N d) x := by
  by_cases hN : N = 0
  · subst hN
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, quadFormNormSq_zero_right]
  · have : NeZero N := ⟨hN⟩
    exact quadFormNormSq_nonneg (projK_posSemidef N d) x

/-- Primal-dual Lyapunov potential
$V(\mathbf{x}, \mathbf{q}) = \frac{1}{2}\|\mathbf{x}\|_{\mathbf{K}}^2 +
\frac{1}{2}\|\mathbf{s}\|_{\theta \mathbf{G}\mathbf{K} + \tau^{-1}\mathbf{Q}\mathbf{G}}^2 +
\frac{1}{2}\theta \langle \mathbf{x}, \mathbf{K}\mathbf{s} \rangle + (f(\bar{x}) - f^*)$,
where $\mathbf{s} = \mathbf{q} + \nabla \tilde{f}(\mathbf{J}\mathbf{x})$. At $\tau = \rho$, this
coincides with equation (28). -/
def lyapunovV (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (τ θ α β : ℝ)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  (1 / 2 : ℝ) * quadFormNormSq (projK N d) x +
    (1 / 2 : ℝ) * quadFormNormSq
      (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β))
      (dualGradVarS f x q) +
    (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin (dualGradVarS f x q)⟫ +
    (globalObjective f (consensusAvg x) - optValue f)

theorem lyapunovV_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (τ θ α β : ℝ) :
    lyapunovV f L τ θ α β = fun x q ↦
      (1 / 2 : ℝ) * quadFormNormSq (projK N d) x +
        (1 / 2 : ℝ) * quadFormNormSq
          (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β))
          (dualGradVarS f x q) +
        (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin (dualGradVarS f x q)⟫ +
        (globalObjective f (consensusAvg x) - optValue f) := by rfl

@[simp, grind =] theorem lyapunovV_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (τ θ α β : ℝ)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovV f L τ θ α β x q =
      (1 / 2 : ℝ) * quadFormNormSq (projK N d) x +
        (1 / 2 : ℝ) * quadFormNormSq
          (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β))
          (dualGradVarS f x q) +
        (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin (dualGradVarS f x q)⟫ +
        (globalObjective f (consensusAvg x) - optValue f) := by rfl

/-- Auxiliary comparison potential
$\hat{V}(\mathbf{x}, \mathbf{q}) = \|\mathbf{x}\|_{\mathbf{K}}^2 + \|\mathbf{s}\|_{\mathbf{K}}^2 +
(f(\bar{x}) - f^*)$ from Appendix C. -/
def lyapunovHatV (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  quadFormNormSq (projK N d) x + quadFormNormSq (projK N d) (dualGradVarS f x q) +
    (globalObjective f (consensusAvg x) - optValue f)

theorem lyapunovHatV_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    lyapunovHatV f = fun x q ↦
      quadFormNormSq (projK N d) x + quadFormNormSq (projK N d) (dualGradVarS f x q) +
        (globalObjective f (consensusAvg x) - optValue f) := by rfl

@[simp, grind =] theorem lyapunovHatV_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovHatV f x q =
      quadFormNormSq (projK N d) x + quadFormNormSq (projK N d) (dualGradVarS f x q) +
        (globalObjective f (consensusAvg x) - optValue f) := by rfl

/-- Nonnegativity of `lyapunovHatV` whenever the global objective is bounded below. -/
theorem lyapunovHatV_nonneg {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_lb : IsLowerBoundedGlobal f) (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    0 ≤ lyapunovHatV f x q := by
  rw [lyapunovHatV_apply]
  exact add_nonneg (add_nonneg (quadFormNormSq_projK_nonneg_all x)
    (quadFormNormSq_projK_nonneg_all _)) (globalObjective_sub_optValue_nonneg hf_lb _)

end LyapunovPotentials

/-! ### 2. Counterexamples to Unamended Lemma 1 and $\tau = \rho$ Primal-Dual Dynamics -/

section Counterexamples

private lemma weightMatrixG_pathMatrixL3_antisymMode3 {d : ℕ} (α β : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (weightMatrixG (pathMatrixL3 d) α β).toEuclideanLin (antisymMode3 u) =
      (α - β) • antisymMode3 u := by
  rw [weightMatrixG_toEuclideanLin_apply, pathMatrixL3_toEuclideanLin_antisymMode3, sub_smul]

private lemma consensusAvg_antisymMode3 {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    consensusAvg (antisymMode3 u) = 0 := by
  rw [consensusAvg_def, Fin.sum_univ_three]
  simp

/-- Universal one-step evaluation at $k = 0$ on the $3$-node path graph `pathMatrixL3 1` and
$1$-smooth strongly convex family `shiftedQuadObjectives a` ($a \ne 0$): for any $\rho$,
$\bar{g} > 0$, $\bar{c}_\theta < 1$, $\alpha$, $\beta = (\alpha - \bar{g}) /
\underline{\lambda}_{\mathbf{L}}$, and mixing sequence $\eta$, the noiseless `dpp2State`
initialized at $(0, 0, 0)$ satisfies $V^1 - V^0 = (1 - \bar{c}_\theta)\bar{g}^2\|a\|^2 > 0$. -/
theorem dpp2State_shiftedQuadObjectives_step_zero {a : EuclideanSpace ℝ (Fin 1)} (ha : a ≠ 0)
    (c_θ ρ gBar α β : ℝ) (η : ℕ → ℝ) (hgBar : 0 < gBar) (hc_θ : c_θ < 1)
    (hβ : β = (α - gBar) / lambdaMinPosL (pathMatrixL3 1)) :
    let L := pathMatrixL3 1
    let f := shiftedQuadObjectives a
    let traj := dpp2State f L ρ α β η 0 0 0
    let x0 := (traj 0).1
    let q0 := (traj 0).2.2
    let x1 := (traj 1).1
    let q1 := (traj 1).2.2
    x0 = 0 ∧ q0 = 0 ∧ dualGradVarS f x0 q0 = -antisymMode3 a ∧
      quadFormNormSq (projK 3 1) (dualGradVarS f x0 q0) = 2 * ‖a‖ ^ 2 ∧
      0 < quadFormNormSq (projK 3 1) (dualGradVarS f x0 q0) ∧
      x1 = gBar • antisymMode3 a ∧ q1 = 0 ∧ dualGradVarS f x1 q1 = -antisymMode3 a ∧
      lyapunovV f L ρ (c_θ * gBar) α β x1 q1 - lyapunovV f L ρ (c_θ * gBar) α β x0 q0 =
        (1 - c_θ) * gBar ^ 2 * ‖a‖ ^ 2 ∧
      0 < lyapunovV f L ρ (c_θ * gBar) α β x1 q1 - lyapunovV f L ρ (c_θ * gBar) α β x0 q0 := by
  dsimp only
  have hproj1 := dpp2State_proj_eq_dpp2ReducedState (shiftedQuadObjectives a) (pathMatrixL3 1)
    ρ α β η 0 0 0 1
  have hx0 : (dpp2State (shiftedQuadObjectives a) (pathMatrixL3 1) ρ α β η 0 0 0 0).1 = 0 := by
    simp
  have hq0 : (dpp2State (shiftedQuadObjectives a) (pathMatrixL3 1) ρ α β η 0 0 0 0).2.2 = 0 := by
    simp
  have hs0 : dualGradVarS (shiftedQuadObjectives a) 0 0 = -antisymMode3 a := by
    rw [dualGradVarS_def, zero_add, gradAvgAtConsensus_def, map_zero,
      gradient_stackedObjective_shiftedQuadObjectives_zero]
  have hKs0 : quadFormNormSq (projK 3 1) (-antisymMode3 a) = 2 * ‖a‖ ^ 2 := by
    rw [quadFormNormSq_projK, map_neg, projK_antisymMode3, norm_neg, norm_antisymMode3_sq]
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hαβ : α - β = gBar := by
    rw [hβ, lambdaMinPosL_pathMatrixL3 (by omega : 0 < 1), div_one]; ring
  have hred1 : dpp2ReducedState (shiftedQuadObjectives a) (pathMatrixL3 1) ρ ρ α β 0 0 0 1 =
      (gBar • antisymMode3 a, 0) := by
    rw [dpp2ReducedState_succ, dpp2ReducedState_zero]
    simp only [Pi.zero_apply, add_zero, map_zero, smul_zero,
      gradient_stackedObjective_shiftedQuadObjectives_zero, map_neg,
      weightMatrixG_pathMatrixL3_antisymMode3, hαβ, sub_neg_eq_add, zero_add]
  have hx1 : (dpp2State (shiftedQuadObjectives a) (pathMatrixL3 1) ρ α β η 0 0 0 1).1 =
      gBar • antisymMode3 a := by
    simpa [hred1] using congrArg Prod.fst hproj1
  have hq1 : (dpp2State (shiftedQuadObjectives a) (pathMatrixL3 1) ρ α β η 0 0 0 1).2.2 = 0 := by
    simpa [hred1] using congrArg Prod.snd hproj1
  have hs1 : dualGradVarS (shiftedQuadObjectives a) (gBar • antisymMode3 a) 0 =
      -antisymMode3 a := by
    rw [dualGradVarS_def, zero_add, gradAvgAtConsensus_def, map_smul, projJ_antisymMode3,
      smul_zero, gradient_stackedObjective_shiftedQuadObjectives_zero]
  have hKx1 : quadFormNormSq (projK 3 1) (gBar • antisymMode3 a) = 2 * gBar ^ 2 * ‖a‖ ^ 2 := by
    rw [quadFormNormSq_projK, map_smul, projK_antisymMode3, norm_smul, Real.norm_of_nonneg hgBar.le,
      mul_pow, norm_antisymMode3_sq]; ring
  have hinner1 : ⟪gBar • antisymMode3 a, (projK 3 1).toEuclideanLin (-antisymMode3 a)⟫ =
      -(2 * gBar * ‖a‖ ^ 2) := by
    rw [map_neg, projK_antisymMode3, real_inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_antisymMode3_sq]; ring
  have havg1 : consensusAvg (gBar • antisymMode3 a) = 0 := by
    rw [consensusAvg_smul, consensusAvg_antisymMode3, smul_zero]
  rw [hx0, hq0, hx1, hq1]
  have hdiff : lyapunovV (shiftedQuadObjectives a) (pathMatrixL3 1) ρ (c_θ * gBar) α β
        (gBar • antisymMode3 a) 0 -
      lyapunovV (shiftedQuadObjectives a) (pathMatrixL3 1) ρ (c_θ * gBar) α β 0 0 =
      (1 - c_θ) * gBar ^ 2 * ‖a‖ ^ 2 := by
    rw [lyapunovV_apply, lyapunovV_apply, hs1, hs0, quadFormNormSq_zero_right, inner_zero_left,
      hKx1, hinner1, havg1, consensusAvg_zero]
    ring
  refine ⟨rfl, rfl, hs0, by rw [hs0, hKs0], by rw [hs0, hKs0]; positivity, rfl, rfl, hs1, hdiff, ?_⟩
  rw [hdiff]
  have h1 : 0 < 1 - c_θ := sub_pos.mpr hc_θ
  positivity

/-- Genuine-carrier counterexample to the unamended Lemma 1 of
`arXiv:2511.02283v1`: on the $3$-node connected path graph `pathMatrixL3 1` and $1$-smooth
bounded-below Polyak–Łojasiewicz objective family `shiftedQuadObjectives a` ($a \ne 0$),
(i) explicit parameters satisfying all of the unamended inequalities (23)–(27)
(`single-column_SupplementaryMaterial.tex:420-436`), together with
$0 < \beta < \alpha / \bar{\lambda}_{\mathbf{L}}$ and $\bar{\lambda}_{\mathbf{G}} = \bar{g}$,
exist, and (ii) every parameter tuple $(\bar{c}_\alpha, \bar{c}_\theta, \rho, \bar{g}, \alpha,
\beta)$ satisfying those hypotheses and every mixing sequence $\eta^k \in (0, 1)$ produces
$V^1 - V^0 = (1 - \bar{c}_\theta)\bar{g}^2\|a\|^2 > 0$ at $k = 0$ with zero noise
($\mathbf{w} = 0, \mathbf{e} = 0$). -/
theorem lemma1_unamended_counterexample {a : EuclideanSpace ℝ (Fin 1)} (ha : a ≠ 0) :
    let L := pathMatrixL3 1
    let M : Fin 3 → ℝ := fun _ ↦ 1
    let f := shiftedQuadObjectives a
    IsConsensusLaplacian L ∧ IsSmoothLocalObjectives M f ∧ IsLowerBoundedGlobal f ∧
      IsPolyakLojasiewicz 3 f ∧
      (∃ c_α c_θ γ ρ gBar α β : ℝ,
        let MBar := maxSmoothness M
        let kG := kappaG L α β
        let lMin := lambdaMinPosL L
        let lMax := lambdaMaxL L
        let xi1_orig := (ρ * lMax / 2) * (1 / kG - c_θ) -
          (1 + 3 * MBar ^ 2 / 4 + MBar ^ 2 * c_α / 2)
        let xi2_orig := (1 / 2) * (1 + 1 / γ) * ρ ^ 2 * lMax + c_θ / 4 +
          c_θ * ρ * lMax / 2 + 11 / 4 +
          MBar ^ 2 * (2 / γ + c_θ * ρ * lMax / 4 + c_θ ^ 2 / 2)
        let xi3_orig := c_θ / 2 - 5 * γ / 2 - 1 / (ρ ^ 2 * lMin ^ 2)
        let xi4_orig := c_θ ^ 2 / 4
        let xi5_orig := 7 * c_θ ^ 2 / 4
        let xi6 := (1 / 4 : ℝ)
        let xi7 := MBar + (21 / 2 : ℝ) * MBar ^ 2
        1 < c_α ∧ c_α < kappaL L / (kappaL L - 1) ∧
        0 < c_θ ∧ c_θ < 1 ∧ c_θ < 1 / kG ∧ 0 < γ ∧ γ < c_θ / 5 ∧
        max ((4 + 3 * MBar ^ 2 + 2 * MBar ^ 2 * c_α) / (2 * lMax * (1 / kG - c_θ)))
          (1 / Real.sqrt (lMin ^ 2 * (c_θ / 2 - 5 * γ / 2))) < ρ ∧
        0 < gBar ∧
        gBar < xi1_orig / xi2_orig ∧
        gBar < (-xi4_orig + Real.sqrt (xi4_orig ^ 2 + 4 * xi3_orig * xi5_orig)) /
          (2 * xi5_orig) ∧
        gBar < xi6 / (c_α * xi7) ∧
        gBar < α ∧ α < xi6 / xi7 ∧ α = c_α * gBar ∧
        β = (α - gBar) / lMin ∧ 0 < β ∧ β * lMax < α ∧ lambdaMaxG L α β = gBar) ∧
      (∀ (c_α c_θ ρ gBar α β : ℝ) (η : ℕ → ℝ),
        1 < c_α → c_α < kappaL L / (kappaL L - 1) →
        0 < c_θ → c_θ < 1 → c_θ < 1 / kappaG L α β → 0 < gBar →
        α = c_α * gBar → β = (α - gBar) / lambdaMinPosL L →
        0 < β → β * lambdaMaxL L < α → lambdaMaxG L α β = gBar →
        (∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) 1) →
        let traj := dpp2State f L ρ α β η 0 0 0
        lyapunovV f L ρ (c_θ * gBar) α β (traj 1).1 (traj 1).2.2 -
            lyapunovV f L ρ (c_θ * gBar) α β (traj 0).1 (traj 0).2.2 =
          (1 - c_θ) * gBar ^ 2 * ‖a‖ ^ 2 ∧
        0 < lyapunovV f L ρ (c_θ * gBar) α β (traj 1).1 (traj 1).2.2 -
            lyapunovV f L ρ (c_θ * gBar) α β (traj 0).1 (traj 0).2.2) := by
  dsimp only
  have hd : 0 < (1 : ℕ) := by omega
  have hN : 2 ≤ (3 : ℕ) := by omega
  have hL := isConsensusLaplacian_pathMatrixL3 1
  have hlMin := lambdaMinPosL_pathMatrixL3 hd
  have hlMax := lambdaMaxL_pathMatrixL3 hd
  have hkL := kappaL_pathMatrixL3 hd
  have hMBar : maxSmoothness (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 := maxSmoothness_shiftedQuadObjectives
  refine ⟨hL, isSmoothLocalObjectives_shiftedQuadObjectives a,
    isLowerBoundedGlobal_shiftedQuadObjectives a, isPolyakLojasiewicz_shiftedQuadObjectives a,
    ?_, ?_⟩
  · let gBar : ℝ := 1 / 5000
    let c_α : ℝ := 5 / 4
    let α : ℝ := c_α * gBar
    let β : ℝ := (α - gBar) / lambdaMinPosL (pathMatrixL3 1)
    refine ⟨c_α, 1 / 4, 1 / 40, 10, gBar, α, β, ?_⟩
    have hc₂ : (kappaL (pathMatrixL3 1) - 1) * c_α < kappaL (pathMatrixL3 1) := by
      rw [hkL]; norm_num [c_α]
    have hkG : kappaG (pathMatrixL3 1) α β = 2 := by
      rw [kappaG_param hN hd hL hc₂ (by norm_num [gBar]), hkL]; norm_num [c_α]
    have hgBar_eq : lambdaMaxG (pathMatrixL3 1) α β = gBar :=
      lambdaMaxG_param hN hd hL c_α gBar
    have hsqrt1 : Real.sqrt ((lambdaMinPosL (pathMatrixL3 1)) ^ 2 *
        ((1 / 4 : ℝ) / 2 - 5 * (1 / 40 : ℝ) / 2)) = 1 / 4 := by
      rw [hlMin, show (1 : ℝ) ^ 2 * ((1 / 4 : ℝ) / 2 - 5 * (1 / 40 : ℝ) / 2) = (1 / 4) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt2 : gBar * (2 * (7 * (1 / 4 : ℝ) ^ 2 / 4)) + (1 / 4 : ℝ) ^ 2 / 4 <
        Real.sqrt (((1 / 4 : ℝ) ^ 2 / 4) ^ 2 +
          4 * ((1 / 4 : ℝ) / 2 - 5 * (1 / 40 : ℝ) / 2 - 1 / (10 ^ 2 * (1 : ℝ) ^ 2)) *
            (7 * (1 / 4 : ℝ) ^ 2 / 4)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num [gBar])
    rw [hsqrt1, hkL, hlMin, hlMax, hkG, hMBar, hgBar_eq]
    refine ⟨by norm_num [c_α], by norm_num [c_α], by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num [gBar], by norm_num [gBar, c_α], ?_,
      by norm_num [gBar, c_α], by norm_num [α, c_α, gBar], by norm_num [α, c_α, gBar], rfl,
      by dsimp only [β]; rw [hlMin],
      by dsimp only [β]; rw [hlMin]; norm_num [α, c_α, gBar],
      by dsimp only [β]; rw [hlMin]; norm_num [α, c_α, gBar], by norm_num [gBar]⟩
    have hpos : (0 : ℝ) < 2 * (7 * (1 / 4 : ℝ) ^ 2 / 4) := by norm_num
    rw [lt_div_iff₀ hpos]
    linarith
  · intro c_α c_θ ρ gBar α β η hc_α₁ hc_α₂ _ hc_θ_lt1 _ hgBar₁ hα hβ _ _ _ _
    have hstep :=
      dpp2State_shiftedQuadObjectives_step_zero ha c_θ ρ gBar α β η hgBar₁ hc_θ_lt1 hβ
    exact ⟨hstep.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2⟩

/-- Scalar primal-dual recurrence pair $(a_k, b_k)$ governing the antisymmetric eigenmode of
`dpp2State` at $\tau = \rho$ on `nonconvexSumPLObjectives`. -/
def tauEqRhoSeqPair (ρ g : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let p := tauEqRhoSeqPair ρ g k
    ((1 + g / 2 - ρ * g) * p.1 - g * p.2, p.2 + ρ * p.1)

/-- Primal scalar amplitude $a_k$ along the antisymmetric eigenmode at $\tau = \rho$. -/
def tauEqRhoSeqA (ρ g : ℝ) (k : ℕ) : ℝ := (tauEqRhoSeqPair ρ g k).1

/-- Dual scalar amplitude $b_k$ along the antisymmetric eigenmode at $\tau = \rho$. -/
def tauEqRhoSeqB (ρ g : ℝ) (k : ℕ) : ℝ := (tauEqRhoSeqPair ρ g k).2

theorem tauEqRhoSeqA_def (ρ g : ℝ) :
    tauEqRhoSeqA ρ g = fun k ↦ (tauEqRhoSeqPair ρ g k).1 := by rfl

theorem tauEqRhoSeqB_def (ρ g : ℝ) :
    tauEqRhoSeqB ρ g = fun k ↦ (tauEqRhoSeqPair ρ g k).2 := by rfl

@[simp, grind =] theorem tauEqRhoSeqA_zero (ρ g : ℝ) : tauEqRhoSeqA ρ g 0 = 1 := by rfl

@[simp, grind =] theorem tauEqRhoSeqB_zero (ρ g : ℝ) : tauEqRhoSeqB ρ g 0 = 0 := by rfl

@[simp, grind =] theorem tauEqRhoSeqA_succ (ρ g : ℝ) (k : ℕ) :
    tauEqRhoSeqA ρ g (k + 1) =
      (1 + g / 2 - ρ * g) * tauEqRhoSeqA ρ g k - g * tauEqRhoSeqB ρ g k := by rfl

@[simp, grind =] theorem tauEqRhoSeqB_succ (ρ g : ℝ) (k : ℕ) :
    tauEqRhoSeqB ρ g (k + 1) = tauEqRhoSeqB ρ g k + ρ * tauEqRhoSeqA ρ g k := by rfl

/-- Second-order recurrence $a_{k+2} = (2 + g/2 - \rho g) a_{k+1} - (1 + g/2) a_k$. -/
theorem tauEqRhoSeqA_succ_succ (ρ g : ℝ) (k : ℕ) :
    tauEqRhoSeqA ρ g (k + 2) =
      (2 + g / 2 - ρ * g) * tauEqRhoSeqA ρ g (k + 1) - (1 + g / 2) * tauEqRhoSeqA ρ g k := by
  simp only [tauEqRhoSeqA_succ, tauEqRhoSeqB_succ]
  ring

/-- Exact $2 \times 2$ Wronskian identity $a_{k+1}^2 - a_k a_{k+2} = \rho g (1 + g/2)^k$. -/
theorem tauEqRhoSeqA_wronskian (ρ g : ℝ) (k : ℕ) :
    (tauEqRhoSeqA ρ g (k + 1)) ^ 2 - tauEqRhoSeqA ρ g k * tauEqRhoSeqA ρ g (k + 2) =
      ρ * g * (1 + g / 2) ^ k := by
  induction k with
  | zero =>
    simp only [zero_add, pow_zero, tauEqRhoSeqA_succ, tauEqRhoSeqB_succ, tauEqRhoSeqA_zero,
      tauEqRhoSeqB_zero]
    ring
  | succ k ih =>
    have hrec := tauEqRhoSeqA_succ_succ ρ g k
    calc (tauEqRhoSeqA ρ g (k + 2)) ^ 2 - tauEqRhoSeqA ρ g (k + 1) * tauEqRhoSeqA ρ g (k + 3)
        = (tauEqRhoSeqA ρ g (k + 2)) ^ 2 - tauEqRhoSeqA ρ g (k + 1) *
            ((2 + g / 2 - ρ * g) * tauEqRhoSeqA ρ g (k + 2) -
              (1 + g / 2) * tauEqRhoSeqA ρ g (k + 1)) := by
            rw [show k + 3 = (k + 1) + 2 by omega, tauEqRhoSeqA_succ_succ ρ g (k + 1)]
      _ = (1 + g / 2) *
            ((tauEqRhoSeqA ρ g (k + 1)) ^ 2 - tauEqRhoSeqA ρ g k * tauEqRhoSeqA ρ g (k + 2)) := by
            rw [hrec]; ring
      _ = ρ * g * (1 + g / 2) ^ (k + 1) := by rw [ih, pow_succ]; ring

/-- Closed-form noiseless trajectory of `dpp2ReducedState` at $\tau = \rho$ along the antisymmetric
mode of `pathMatrixL3 d` for `nonconvexSumPLObjectives d`. -/
theorem dpp2ReducedState_nonconvexSumPL_noiseless {d : ℕ} (ρ α β : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    dpp2ReducedState (nonconvexSumPLObjectives d) (pathMatrixL3 d) ρ ρ α β 0 0 (antisymMode3 u) k =
      (tauEqRhoSeqA ρ (α - β) k • antisymMode3 u,
       tauEqRhoSeqB ρ (α - β) k • antisymMode3 u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dpp2ReducedState_succ, ih]
    dsimp only
    have hgrad : gradient (stackedObjective (nonconvexSumPLObjectives d))
        (tauEqRhoSeqA ρ (α - β) k • antisymMode3 u) =
        (-(tauEqRhoSeqA ρ (α - β) k / 2)) • antisymMode3 u := by
      rw [← antisymMode3_smul, gradient_stackedObjective_nonconvexSumPL_antisymMode3,
        antisymMode3_smul, smul_smul, ← neg_smul]
      congr 1; ring
    refine Prod.ext ?_ ?_
    · simp only [Pi.zero_apply, add_zero, map_zero, smul_zero, hgrad, map_smul,
        pathMatrixL3_toEuclideanLin_antisymMode3, smul_smul, ← add_smul,
        weightMatrixG_pathMatrixL3_antisymMode3, tauEqRhoSeqA_succ]
      rw [← sub_smul]
      congr 1; ring
    · simp only [Pi.zero_apply, add_zero, map_smul, pathMatrixL3_toEuclideanLin_antisymMode3,
        smul_smul, ← add_smul, tauEqRhoSeqB_succ]

private lemma gradient_stackedObjective_nonconvexSumPL_add {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    gradient (stackedObjective (nonconvexSumPLObjectives d)) (x + y) =
      gradient (stackedObjective (nonconvexSumPLObjectives d)) x +
        gradient (stackedObjective (nonconvexSumPLObjectives d)) y := by
  have hd_xy := fun i ↦ differentiable_nonconvexSumPLObjectives d i (nodeSlice (x + y) i)
  have hd_x := fun i ↦ differentiable_nonconvexSumPLObjectives d i (nodeSlice x i)
  have hd_y := fun i ↦ differentiable_nonconvexSumPLObjectives d i (nodeSlice y i)
  rw [gradient_stackedObjective hd_xy, gradient_stackedObjective hd_x,
    gradient_stackedObjective hd_y]
  refine ext_nodeSlice fun i ↦ ?_
  fin_cases i <;> simp [nodeSlice_add, smul_add, neg_add_rev, add_comm]

private lemma gradient_stackedObjective_nonconvexSumPL_neg {d : ℕ}
    (x : EuclideanSpace ℝ (Fin 3 × Fin d)) :
    gradient (stackedObjective (nonconvexSumPLObjectives d)) (-x) =
      -gradient (stackedObjective (nonconvexSumPLObjectives d)) x := by
  have h0 : gradient (stackedObjective (nonconvexSumPLObjectives d)) 0 = 0 := by
    simpa using gradient_stackedObjective_nonconvexSumPL_antisymMode3 (0 : EuclideanSpace ℝ (Fin d))
  have h := gradient_stackedObjective_nonconvexSumPL_add x (-x)
  rw [add_neg_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Linear superposition and noise-oddness of `dpp2ReducedState` on the quadratic family
`nonconvexSumPLObjectives d`: the noisy trajectory decomposes into the noiseless trajectory from
`x₀` plus the zero-initialized noise response, which negates under `(w, e) ↦ (-w, -e)`. -/
theorem dpp2ReducedState_nonconvexSumPL_decomp {d : ℕ}
    (L : Matrix (Fin 3 × Fin d) (Fin 3 × Fin d) ℝ) (ρ τ α β : ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin 3 × Fin d)) (x₀ : EuclideanSpace ℝ (Fin 3 × Fin d))
    (k : ℕ) :
    dpp2ReducedState (nonconvexSumPLObjectives d) L ρ τ α β w e x₀ k =
      dpp2ReducedState (nonconvexSumPLObjectives d) L ρ τ α β 0 0 x₀ k +
        dpp2ReducedState (nonconvexSumPLObjectives d) L ρ τ α β w e 0 k ∧
    dpp2ReducedState (nonconvexSumPLObjectives d) L ρ τ α β (-w) (-e) 0 k =
      -dpp2ReducedState (nonconvexSumPLObjectives d) L ρ τ α β w e 0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ih_add, ih_neg⟩
    have hfst_add := congrArg Prod.fst ih_add
    have hsnd_add := congrArg Prod.snd ih_add
    have hfst_neg := congrArg Prod.fst ih_neg
    have hsnd_neg := congrArg Prod.snd ih_neg
    rw [Prod.fst_add] at hfst_add
    rw [Prod.snd_add] at hsnd_add
    rw [Prod.fst_neg] at hfst_neg
    rw [Prod.snd_neg] at hsnd_neg
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp only [dpp2ReducedState_succ_fst, Prod.fst_add, Pi.zero_apply, add_zero, map_zero,
        smul_zero, hfst_add, hsnd_add, gradient_stackedObjective_nonconvexSumPL_add, map_add,
        smul_add]
      module
    · simp only [dpp2ReducedState_succ_snd, Prod.snd_add, Pi.zero_apply, add_zero, hfst_add,
        hsnd_add, map_add, smul_add]
      module
    · simp only [dpp2ReducedState_succ_fst, Prod.fst_neg, Pi.neg_apply, hfst_neg, hsnd_neg,
        gradient_stackedObjective_nonconvexSumPL_neg, map_add, map_neg, smul_add, smul_neg]
      module
    · simp only [dpp2ReducedState_succ_snd, Prod.snd_neg, Pi.neg_apply, hfst_neg, hsnd_neg,
        map_add, map_neg, smul_add, smul_neg]
      module

/-- Divergence counterexample for the unamended $\tau = \rho$ primal-dual dynamics (`dpp2State`)
under Assumptions 1–4 simultaneously: on `L = pathMatrixL3 1` and `f = nonconvexSumPLObjectives 1`
(which has genuinely nonconvex local objectives $f_0, f_2$ and Polyak–Łojasiewicz global sum with
$\nu = 1/2$), starting from `x₀ = antisymMode3 (EuclideanSpace.single 0 1)` with zero noise, for
**every** $\rho > 0$, $\alpha - \beta > 0$, and mixing sequence $\eta : \mathbb{N} \to \mathbb{R}$,
the consensus disagreement energy grows at least exponentially like
$2 \rho (\alpha - \beta) (1 + (\alpha - \beta)/2)^k$. -/
theorem dpp2State_tau_eq_rho_divergence_counterexample {ρ α β : ℝ} (hρ : 0 < ρ)
    (hαβ : 0 < α - β) (η : ℕ → ℝ) :
    let L := pathMatrixL3 1
    let f := nonconvexSumPLObjectives 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x₀ := antisymMode3 e₀
    IsConsensusLaplacian L ∧ IsSmoothLocalObjectives nonconvexSumPLSmoothness f ∧
      IsLowerBoundedGlobal f ∧ IsPolyakLojasiewicz (1 / 2) f ∧
      ¬ ConvexOn ℝ univ (f 0) ∧ ¬ ConvexOn ℝ univ (f 2) ∧
      ∀ k : ℕ,
        let a := tauEqRhoSeqA ρ (α - β)
        let b := tauEqRhoSeqB ρ (α - β)
        (dpp2State f L ρ α β η 0 0 x₀ k).1 = a k • x₀ ∧
        (dpp2State f L ρ α β η 0 0 x₀ k).2.2 = b k • x₀ ∧
        (a (k + 1)) ^ 2 - a k * a (k + 2) = ρ * (α - β) * (1 + (α - β) / 2) ^ k ∧
        2 * ρ * (α - β) * (1 + (α - β) / 2) ^ k ≤
          ‖(projK 3 1).toEuclideanLin (dpp2State f L ρ α β η 0 0 x₀ k).1‖ ^ 2 +
            2 * ‖(projK 3 1).toEuclideanLin (dpp2State f L ρ α β η 0 0 x₀ (k + 1)).1‖ ^ 2 +
            ‖(projK 3 1).toEuclideanLin (dpp2State f L ρ α β η 0 0 x₀ (k + 2)).1‖ ^ 2 := by
  dsimp only
  have hd : 0 < (1 : ℕ) := by omega
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨isConsensusLaplacian_pathMatrixL3 1, isSmoothLocalObjectives_nonconvexSumPL 1,
    isLowerBoundedGlobal_nonconvexSumPL 1, isPolyakLojasiewicz_nonconvexSumPL 1,
    not_convexOn_nonconvexSumPLObjectives_zero hd, not_convexOn_nonconvexSumPLObjectives_two hd,
    fun k ↦ ?_⟩
  have hchar : ∀ t : ℕ,
      (dpp2State (nonconvexSumPLObjectives 1) (pathMatrixL3 1) ρ α β η 0 0 (antisymMode3 e₀) t).1 =
        tauEqRhoSeqA ρ (α - β) t • antisymMode3 e₀ ∧
      (dpp2State (nonconvexSumPLObjectives 1) (pathMatrixL3 1) ρ α β η 0 0
        (antisymMode3 e₀) t).2.2 = tauEqRhoSeqB ρ (α - β) t • antisymMode3 e₀ := fun t ↦ by
    have hp := dpp2State_proj_eq_dpp2ReducedState (nonconvexSumPLObjectives 1) (pathMatrixL3 1)
      ρ α β η 0 0 (antisymMode3 e₀) t
    rw [dpp2ReducedState_nonconvexSumPL_noiseless] at hp
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have hnorm : ∀ t : ℕ,
      ‖(projK 3 1).toEuclideanLin
        ((dpp2State (nonconvexSumPLObjectives 1) (pathMatrixL3 1) ρ α β η 0 0
          (antisymMode3 e₀) t).1)‖ ^ 2 = 2 * (tauEqRhoSeqA ρ (α - β) t) ^ 2 := fun t ↦ by
    rw [(hchar t).1, map_smul, projK_antisymMode3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_antisymMode3_sq, he₀]
    ring
  have hwron := tauEqRhoSeqA_wronskian ρ (α - β) k
  refine ⟨(hchar k).1, (hchar k).2, hwron, ?_⟩
  rw [hnorm k, hnorm (k + 1), hnorm (k + 2)]
  set ak := tauEqRhoSeqA ρ (α - β) k
  set ak1 := tauEqRhoSeqA ρ (α - β) (k + 1)
  set ak2 := tauEqRhoSeqA ρ (α - β) (k + 2)
  have hwpos : 0 < ρ * (α - β) * (1 + (α - β) / 2) ^ k := by
    have : 0 < 1 + (α - β) / 2 := by linarith
    positivity
  have hid : 2 * ak ^ 2 + 2 * (2 * ak1 ^ 2) + 2 * ak2 ^ 2 =
      2 * (ak + ak2) ^ 2 + 4 * (ak1 ^ 2 - ak * ak2) := by ring
  nlinarith [sq_nonneg (ak + ak2)]

end Counterexamples

/-! ### 3. Repaired Lyapunov Coefficients and Quadratic Sandwich Bounds -/

section CoefficientsAndSandwich

/-- Repaired primal consensus-damping linear coefficient $\xi_1$. -/
def lyapXi1 (lMin lMax kG MBar c_α c_θ τ ρ : ℝ) : ℝ :=
  (ρ - τ / 2) * (lMin / kG) - c_θ * τ * lMax / 2 -
    (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2)

theorem lyapXi1_def :
    lyapXi1 = fun lMin lMax kG MBar c_α c_θ τ ρ ↦
      (ρ - τ / 2) * (lMin / kG) - c_θ * τ * lMax / 2 -
        (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) := by rfl

@[simp, grind =] theorem lyapXi1_apply (lMin lMax kG MBar c_α c_θ τ ρ : ℝ) :
    lyapXi1 lMin lMax kG MBar c_α c_θ τ ρ =
      (ρ - τ / 2) * (lMin / kG) - c_θ * τ * lMax / 2 -
        (3 / 2 + MBar ^ 2 / 2 + c_α * MBar ^ 2 / 2) := by rfl

/-- Repaired primal consensus-damping quadratic coefficient $\xi_2$. -/
def lyapXi2 (lMax MBar c_θ γ τ ρ : ℝ) : ℝ :=
  (1 / 2) * (1 + 1 / γ) * ρ ^ 2 * lMax ^ 2 + (5 / 2 + 1 / (2 * γ)) * MBar ^ 2 +
    ((1 / 2) * c_θ + 1 + (1 / (8 * γ)) * c_θ ^ 2 + (1 / 2) * c_θ ^ 2 + (3 / 4) * c_θ) *
      τ ^ 2 * lMax ^ 2 +
    1 + (1 / 2) * c_θ ^ 2 +
    (1 / (4 * γ) + 1 / 2) * (1 + c_θ ^ 2) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2)

theorem lyapXi2_def :
    lyapXi2 = fun lMax MBar c_θ γ τ ρ ↦
      (1 / 2) * (1 + 1 / γ) * ρ ^ 2 * lMax ^ 2 + (5 / 2 + 1 / (2 * γ)) * MBar ^ 2 +
        ((1 / 2) * c_θ + 1 + (1 / (8 * γ)) * c_θ ^ 2 + (1 / 2) * c_θ ^ 2 + (3 / 4) * c_θ) *
          τ ^ 2 * lMax ^ 2 +
        1 + (1 / 2) * c_θ ^ 2 +
        (1 / (4 * γ) + 1 / 2) * (1 + c_θ ^ 2) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) := by rfl

@[simp, grind =] theorem lyapXi2_apply (lMax MBar c_θ γ τ ρ : ℝ) :
    lyapXi2 lMax MBar c_θ γ τ ρ =
      (1 / 2) * (1 + 1 / γ) * ρ ^ 2 * lMax ^ 2 + (5 / 2 + 1 / (2 * γ)) * MBar ^ 2 +
        ((1 / 2) * c_θ + 1 + (1 / (8 * γ)) * c_θ ^ 2 + (1 / 2) * c_θ ^ 2 + (3 / 4) * c_θ) *
          τ ^ 2 * lMax ^ 2 +
        1 + (1 / 2) * c_θ ^ 2 +
        (1 / (4 * γ) + 1 / 2) * (1 + c_θ ^ 2) * (ρ ^ 2 * lMax ^ 2 + MBar ^ 2) := by rfl

/-- Repaired dual-gradient damping leading coefficient $\xi_3$. -/
def lyapXi3 (lMin kG c_θ γ τ : ℝ) : ℝ :=
  c_θ / (2 * kG) - (1 / 2 + 2 * γ + 1 / (τ ^ 2 * lMin ^ 2))

theorem lyapXi3_def :
    lyapXi3 = fun lMin kG c_θ γ τ ↦
      c_θ / (2 * kG) - (1 / 2 + 2 * γ + 1 / (τ ^ 2 * lMin ^ 2)) := by rfl

@[simp, grind =] theorem lyapXi3_apply (lMin kG c_θ γ τ : ℝ) :
    lyapXi3 lMin kG c_θ γ τ =
      c_θ / (2 * kG) - (1 / 2 + 2 * γ + 1 / (τ ^ 2 * lMin ^ 2)) := by rfl

/-- Repaired dual-gradient damping linear loss coefficient $\xi_4$. -/
def lyapXi4 (c_θ : ℝ) : ℝ := 2 + (3 / 4) * c_θ ^ 2

theorem lyapXi4_def : lyapXi4 = fun c_θ ↦ 2 + (3 / 4) * c_θ ^ 2 := by rfl

@[simp, grind =] theorem lyapXi4_apply (c_θ : ℝ) : lyapXi4 c_θ = 2 + (3 / 4) * c_θ ^ 2 := by rfl

/-- Repaired dual-gradient damping quadratic loss coefficient $\xi_5$. -/
def lyapXi5 (c_θ : ℝ) : ℝ := (3 / 2) * c_θ ^ 2

theorem lyapXi5_def : lyapXi5 = fun c_θ ↦ (3 / 2) * c_θ ^ 2 := by rfl

@[simp, grind =] theorem lyapXi5_apply (c_θ : ℝ) : lyapXi5 c_θ = (3 / 2) * c_θ ^ 2 := by rfl

/-- Stationarity-descent constant $\xi_6 = 1/4$. -/
def lyapXi6 : ℝ := 1 / 4

@[simp, grind =] theorem lyapXi6_def : lyapXi6 = 1 / 4 := by rfl

/-- Repaired stationarity-descent smoothness coefficient $\xi_7 = \bar{M} + 14 \bar{M}^2$. -/
def lyapXi7 (MBar : ℝ) : ℝ := MBar + 14 * MBar ^ 2

theorem lyapXi7_def : lyapXi7 = fun MBar ↦ MBar + 14 * MBar ^ 2 := by rfl

@[simp, grind =] theorem lyapXi7_apply (MBar : ℝ) : lyapXi7 MBar = MBar + 14 * MBar ^ 2 := by rfl

/-- Repaired state-perturbation noise energy weight $D_1$. -/
def noiseWeightD1 (lMax MBar τ gBar α : ℝ) : ℝ :=
  1 + 3 / (2 * gBar) + 7 * τ ^ 2 * lMax ^ 2 + 14 * MBar ^ 2 + 2 / α + MBar

theorem noiseWeightD1_def :
    noiseWeightD1 = fun lMax MBar τ gBar α ↦
      1 + 3 / (2 * gBar) + 7 * τ ^ 2 * lMax ^ 2 + 14 * MBar ^ 2 + 2 / α + MBar := by rfl

@[simp, grind =] theorem noiseWeightD1_apply (lMax MBar τ gBar α : ℝ) :
    noiseWeightD1 lMax MBar τ gBar α =
      1 + 3 / (2 * gBar) + 7 * τ ^ 2 * lMax ^ 2 + 14 * MBar ^ 2 + 2 / α + MBar := by rfl

/-- Repaired direction-perturbation noise energy weight $D_2$. -/
def noiseWeightD2 (lMax gBar β : ℝ) : ℝ :=
  (1 + 3 / (2 * gBar)) * β ^ 2 * lMax ^ 2

theorem noiseWeightD2_def :
    noiseWeightD2 = fun lMax gBar β ↦ (1 + 3 / (2 * gBar)) * β ^ 2 * lMax ^ 2 := by rfl

@[simp, grind =] theorem noiseWeightD2_apply (lMax gBar β : ℝ) :
    noiseWeightD2 lMax gBar β = (1 + 3 / (2 * gBar)) * β ^ 2 * lMax ^ 2 := by rfl

/-- Nonnegativity of $D_1$ when $\bar{M} \ge 0$, $\bar{g} > 0$, and $\alpha > 0$. -/
theorem noiseWeightD1_nonneg {lMax MBar τ gBar α : ℝ} (hMBar : 0 ≤ MBar) (hgBar : 0 < gBar)
    (hα : 0 < α) : 0 ≤ noiseWeightD1 lMax MBar τ gBar α := by
  rw [noiseWeightD1_apply]; positivity

/-- Nonnegativity of $D_2$ when $\bar{g} > 0$. -/
theorem noiseWeightD2_nonneg (lMax : ℝ) {gBar : ℝ} (hgBar : 0 < gBar) (β : ℝ) :
    0 ≤ noiseWeightD2 lMax gBar β := by
  rw [noiseWeightD2_apply]; positivity

/-- Lower-sandwich Young parameter $\zeta_1$. -/
def lyapZeta1 (lMax kG θ τ gBar : ℝ) : ℝ :=
  let c₁ := (gBar / kG) * (θ + 1 / (τ * lMax))
  1 - c₁ + Real.sqrt ((c₁ - 1) ^ 2 + θ ^ 2)

theorem lyapZeta1_def :
    lyapZeta1 = fun lMax kG θ τ gBar ↦
      let c₁ := (gBar / kG) * (θ + 1 / (τ * lMax))
      1 - c₁ + Real.sqrt ((c₁ - 1) ^ 2 + θ ^ 2) := by rfl

@[simp, grind =] theorem lyapZeta1_apply (lMax kG θ τ gBar : ℝ) :
    lyapZeta1 lMax kG θ τ gBar =
      let c₁ := (gBar / kG) * (θ + 1 / (τ * lMax))
      1 - c₁ + Real.sqrt ((c₁ - 1) ^ 2 + θ ^ 2) := by rfl

/-- Repaired upper-sandwich Young parameter $\zeta_2 = c_2 - 1 + \sqrt{(c_2 - 1)^2 + \theta^2}$,
where $c_2 = \bar{g}(\theta + (\tau \underline{\lambda}_{\mathbf{L}})^{-1})$. -/
def lyapZeta2 (lMin θ τ gBar : ℝ) : ℝ :=
  let c₂ := gBar * (θ + 1 / (τ * lMin))
  c₂ - 1 + Real.sqrt ((c₂ - 1) ^ 2 + θ ^ 2)

theorem lyapZeta2_def :
    lyapZeta2 = fun lMin θ τ gBar ↦
      let c₂ := gBar * (θ + 1 / (τ * lMin))
      c₂ - 1 + Real.sqrt ((c₂ - 1) ^ 2 + θ ^ 2) := by rfl

@[simp, grind =] theorem lyapZeta2_apply (lMin θ τ gBar : ℝ) :
    lyapZeta2 lMin θ τ gBar =
      let c₂ := gBar * (θ + 1 / (τ * lMin))
      c₂ - 1 + Real.sqrt ((c₂ - 1) ^ 2 + θ ^ 2) := by rfl

/-- Lower-sandwich constant $\zeta_3 = \frac{1}{2} - \frac{\zeta_1}{4}$. -/
def lyapZeta3 (lMax kG θ τ gBar : ℝ) : ℝ :=
  1 / 2 - lyapZeta1 lMax kG θ τ gBar / 4

theorem lyapZeta3_def :
    lyapZeta3 = fun lMax kG θ τ gBar ↦ 1 / 2 - lyapZeta1 lMax kG θ τ gBar / 4 := by rfl

@[simp, grind =] theorem lyapZeta3_apply (lMax kG θ τ gBar : ℝ) :
    lyapZeta3 lMax kG θ τ gBar = 1 / 2 - lyapZeta1 lMax kG θ τ gBar / 4 := by rfl

/-- Upper-sandwich constant $\zeta_4 = \max(\frac{1}{2} + \frac{\zeta_2}{4}, 1)$. -/
def lyapZeta4 (lMin θ τ gBar : ℝ) : ℝ :=
  max (1 / 2 + lyapZeta2 lMin θ τ gBar / 4) 1

theorem lyapZeta4_def :
    lyapZeta4 = fun lMin θ τ gBar ↦ max (1 / 2 + lyapZeta2 lMin θ τ gBar / 4) 1 := by rfl

@[simp, grind =] theorem lyapZeta4_apply (lMin θ τ gBar : ℝ) :
    lyapZeta4 lMin θ τ gBar = max (1 / 2 + lyapZeta2 lMin θ τ gBar / 4) 1 := by rfl

/-- Stationarity-rate minimum coefficient
$\zeta_5 = \min(\bar{g}(\xi_1 - \xi_2 \bar{g}), \alpha(\xi_6 - \xi_7 \alpha))$. -/
def lyapZeta5 (xi1 xi2 xi6 xi7 gBar α : ℝ) : ℝ :=
  min (gBar * (xi1 - xi2 * gBar)) (α * (xi6 - xi7 * α))

theorem lyapZeta5_def :
    lyapZeta5 = fun xi1 xi2 xi6 xi7 gBar α ↦
      min (gBar * (xi1 - xi2 * gBar)) (α * (xi6 - xi7 * α)) := by rfl

@[simp, grind =] theorem lyapZeta5_apply (xi1 xi2 xi6 xi7 gBar α : ℝ) :
    lyapZeta5 xi1 xi2 xi6 xi7 gBar α =
      min (gBar * (xi1 - xi2 * gBar)) (α * (xi6 - xi7 * α)) := by rfl

private lemma lyapZeta1_pos_of_theta_pos (lMax kG : ℝ) {θ : ℝ} (hθ : 0 < θ) (τ gBar : ℝ) :
    0 < lyapZeta1 lMax kG θ τ gBar := by
  rw [lyapZeta1_apply]; dsimp only
  set c₁ := (gBar / kG) * (θ + 1 / (τ * lMax))
  have hlt : |c₁ - 1| < Real.sqrt ((c₁ - 1) ^ 2 + θ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hθ])
  linarith [le_abs_self (c₁ - 1)]

private lemma lyapZeta2_pos_of_theta_pos (lMin : ℝ) {θ : ℝ} (hθ : 0 < θ) (τ gBar : ℝ) :
    0 < lyapZeta2 lMin θ τ gBar := by
  rw [lyapZeta2_apply]; dsimp only
  set c₂ := gBar * (θ + 1 / (τ * lMin))
  have hlt : |1 - c₂| < Real.sqrt ((c₂ - 1) ^ 2 + θ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, show (1 - c₂) ^ 2 = (c₂ - 1) ^ 2 by ring]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hθ])
  linarith [le_abs_self (1 - c₂)]

/-- Strict bounds $0 < \zeta_3 < 1/2$ when $\theta = \bar{c}_\theta \bar{g}$ and
$\bar{g} < 4 / (\kappa_{\mathbf{G}} \bar{c}_\theta^2 \tau \bar{\lambda}_{\mathbf{L}})$. -/
theorem lyapZeta3_pos {lMax kG θ τ gBar c_θ : ℝ} (hgBar : 0 < gBar) (hkG : 0 < kG) (hτ : 0 < τ)
    (hlMax : 0 < lMax) (hc_θ : 0 < c_θ) (hθ : θ = c_θ * gBar)
    (hgBar_hi : gBar < 4 / (kG * c_θ ^ 2 * τ * lMax)) :
    0 < lyapZeta3 lMax kG θ τ gBar ∧ lyapZeta3 lMax kG θ τ gBar < 1 / 2 := by
  have hθ_pos : 0 < θ := by rw [hθ]; positivity
  have hz1_pos := lyapZeta1_pos_of_theta_pos lMax kG hθ_pos τ gBar
  rw [lyapZeta3_apply]
  refine ⟨?_, by linarith⟩
  rw [lyapZeta1_apply]; dsimp only
  set c₁ := (gBar / kG) * (θ + 1 / (τ * lMax))
  have hc₁_pos : 0 < c₁ := by positivity
  have hθ_sq : θ ^ 2 < 4 * c₁ := by
    have hmul : gBar * (kG * c_θ ^ 2 * τ * lMax) < 4 :=
      (lt_div_iff₀ (by positivity)).mp hgBar_hi
    have h1 : θ ^ 2 < 4 * (gBar / kG) * (1 / (τ * lMax)) := by
      rw [hθ, show (c_θ * gBar) ^ 2 = gBar * (gBar * (kG * c_θ ^ 2 * τ * lMax)) /
          (kG * τ * lMax) by field_simp [hkG.ne', hτ.ne', hlMax.ne']]
      have hden : 0 < kG * τ * lMax := by positivity
      have hnum : gBar * (gBar * (kG * c_θ ^ 2 * τ * lMax)) < gBar * 4 :=
        mul_lt_mul_of_pos_left hmul hgBar
      calc gBar * (gBar * (kG * c_θ ^ 2 * τ * lMax)) / (kG * τ * lMax)
          < (gBar * 4) / (kG * τ * lMax) := div_lt_div_of_pos_right hnum hden
        _ = 4 * (gBar / kG) * (1 / (τ * lMax)) := by ring
    have h2 : 0 < 4 * (gBar / kG) * θ := by positivity
    have h3 : 4 * c₁ = 4 * (gBar / kG) * θ + 4 * (gBar / kG) * (1 / (τ * lMax)) := by
      simp only [c₁]; ring
    linarith
  have hsqrt_lt : Real.sqrt ((c₁ - 1) ^ 2 + θ ^ 2) < c₁ + 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ c₁ + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- Lower bound $1 \le \zeta_4$. -/
theorem one_le_lyapZeta4 (lMin θ τ gBar : ℝ) : 1 ≤ lyapZeta4 lMin θ τ gBar := by
  rw [lyapZeta4_apply]; exact le_max_right _ _

/-- Lower sandwich bound $\zeta_3 \hat{V}(\mathbf{x}, \mathbf{q}) \le V(\mathbf{x}, \mathbf{q})$
and $f(\bar{x}) - f^* \le V(\mathbf{x}, \mathbf{q})$. -/
theorem lyapunovV_ge_zeta3_mul_hatV {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf_lb : IsLowerBoundedGlobal f)
    {τ θ α β c_θ : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α) (hτ : 0 < τ) (hc_θ : 0 < c_θ)
    (hθ : θ = c_θ * lambdaMaxG L α β)
    (hgBar_hi : lambdaMaxG L α β < 4 / (kappaG L α β * c_θ ^ 2 * τ * lambdaMaxL L))
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapZeta3 (lambdaMaxL L) (kappaG L α β) θ τ (lambdaMaxG L α β) * lyapunovHatV f x q ≤
        lyapunovV f L τ θ α β x q ∧
      globalObjective f (consensusAvg x) - optValue f ≤ lyapunovV f L τ θ α β x q := by
  have : NeZero N := ⟨by omega⟩
  set gBar := lambdaMaxG L α β
  set kG := kappaG L α β
  set lMax := lambdaMaxL L
  set s := dualGradVarS f x q
  have hgBar_pos : 0 < gBar := lambdaMaxG_pos hN hd hL hβ hβα
  have hgMin_pos : 0 < lambdaMinG L α β := lambdaMinG_pos hβα
  have hkG_pos : 0 < kG := by linarith [one_le_kappaG hN hd hL hβ hβα]
  have hlMax_pos : 0 < lMax := hL.lambdaMaxL_pos hN hd
  have hθ_pos : 0 < θ := by rw [hθ]; positivity
  obtain ⟨hz3_pos, hz3_lt⟩ := lyapZeta3_pos hgBar_pos hkG_pos hτ hlMax_pos hc_θ hθ hgBar_hi
  have hz1_pos : 0 < lyapZeta1 lMax kG θ τ gBar :=
    lyapZeta1_pos_of_theta_pos lMax kG hθ_pos τ gBar
  set z1 := lyapZeta1 lMax kG θ τ gBar
  set c₁ := (gBar / kG) * (θ + 1 / (τ * lMax))
  have hgMin_eq : lambdaMinG L α β = gBar / kG := by
    have hkG_eq : kG = gBar / lambdaMinG L α β := kappaG_def L α β
    rw [hkG_eq]; field_simp [hgMin_pos.ne', hgBar_pos.ne']
  have hz1_id : θ ^ 2 / (4 * z1) = z1 / 4 - 1 / 2 + c₁ / 2 := by
    have hsq : (z1 - (1 - c₁)) ^ 2 = (c₁ - 1) ^ 2 + θ ^ 2 := by
      simp only [z1, lyapZeta1_apply, c₁]
      rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    field_simp [hz1_pos.ne']; linarith
  have hquad_s : c₁ * ‖(projK N d).toEuclideanLin s‖ ^ 2 ≤
      quadFormNormSq (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β))
        s := by
    rw [quadFormNormSq_add_left, quadFormNormSq_smul_left, quadFormNormSq_smul_left]
    have h1 := mul_le_mul_of_nonneg_left
      (lambdaMinG_mul_norm_projK_sq_le_quadFormNormSq hN hd hL α hβ s) hθ_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (inv_lambdaMaxL_mul_lambdaMinG_le_quadFormNormSq_pinvQ hN hd hL hβ hβα s)
      (inv_nonneg.mpr hτ.le)
    rw [hgMin_eq] at h1 h2
    have hc₁_rew : c₁ * ‖(projK N d).toEuclideanLin s‖ ^ 2 =
        θ * ((gBar / kG) * ‖(projK N d).toEuclideanLin s‖ ^ 2) +
          τ⁻¹ * (lMax⁻¹ * (gBar / kG) * ‖(projK N d).toEuclideanLin s‖ ^ 2) := by
      simp only [c₁, one_div, mul_inv_rev]; ring
    linarith
  have hinner : -((z1 / 4) * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (θ ^ 2 / (4 * z1)) * ‖(projK N d).toEuclideanLin s‖ ^ 2) ≤
      (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin s⟫ := by
    have hsymmK : (projK N d).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (projK_isHermitian N d)
    have hKxKs : ⟪x, (projK N d).toEuclideanLin s⟫ =
        ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin s⟫ := by
      conv_lhs => rw [← projK_mul_projK N d]
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hsymmK]
    rw [hKxKs]
    have hcs : -⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin s⟫ ≤
        ‖(projK N d).toEuclideanLin x‖ * ‖(projK N d).toEuclideanLin s‖ := by
      linarith [neg_le_abs ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin s⟫,
        abs_real_inner_le_norm ((projK N d).toEuclideanLin x) ((projK N d).toEuclideanLin s)]
    have hyoung : (1 / 2 : ℝ) * θ *
          (‖(projK N d).toEuclideanLin x‖ * ‖(projK N d).toEuclideanLin s‖) ≤
        (z1 / 4) * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
          (θ ^ 2 / (4 * z1)) * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
      have hsq_nn : 0 ≤ (z1 * ‖(projK N d).toEuclideanLin x‖ -
          θ * ‖(projK N d).toEuclideanLin s‖) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq_nn (by positivity : (0 : ℝ) ≤ 4 * z1)
      have hrew : (z1 * ‖(projK N d).toEuclideanLin x‖ -
            θ * ‖(projK N d).toEuclideanLin s‖) ^ 2 / (4 * z1) =
          (z1 / 4) * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
            (θ ^ 2 / (4 * z1)) * ‖(projK N d).toEuclideanLin s‖ ^ 2 -
            (1 / 2 : ℝ) * θ *
              (‖(projK N d).toEuclideanLin x‖ * ‖(projK N d).toEuclideanLin s‖) := by
        field_simp [hz1_pos.ne']; ring
      linarith
    nlinarith
  have hcore : lyapZeta3 lMax kG θ τ gBar *
        (‖(projK N d).toEuclideanLin x‖ ^ 2 + ‖(projK N d).toEuclideanLin s‖ ^ 2) +
        (globalObjective f (consensusAvg x) - optValue f) ≤
      lyapunovV f L τ θ α β x q := by
    rw [lyapunovV_apply, quadFormNormSq_projK, lyapZeta3_apply,
      show dualGradVarS f x q = s from rfl, show lyapZeta1 lMax kG θ τ gBar = z1 from rfl]
    nlinarith [hz1_id]
  have hf_nn := globalObjective_sub_optValue_nonneg hf_lb (consensusAvg x)
  have hnorms_nn : 0 ≤ ‖(projK N d).toEuclideanLin x‖ ^ 2 + ‖(projK N d).toEuclideanLin s‖ ^ 2 :=
    by positivity
  refine ⟨?_, by nlinarith⟩
  rw [lyapunovHatV_apply, quadFormNormSq_projK, quadFormNormSq_projK,
    show dualGradVarS f x q = s from rfl]
  nlinarith

/-- Upper sandwich bound $V(\mathbf{x}, \mathbf{q}) \le \zeta_4 \hat{V}(\mathbf{x}, \mathbf{q})$. -/
theorem lyapunovV_le_zeta4_mul_hatV {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    {L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ} (hL : IsConsensusLaplacian L)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf_lb : IsLowerBoundedGlobal f)
    {τ θ α β : ℝ} (hβ : 0 ≤ β) (hβα : β * lambdaMaxL L < α) (hτ : 0 < τ) (hθ : 0 < θ)
    (x q : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovV f L τ θ α β x q ≤
      lyapZeta4 (lambdaMinPosL L) θ τ (lambdaMaxG L α β) * lyapunovHatV f x q := by
  have : NeZero N := ⟨by omega⟩
  set gBar := lambdaMaxG L α β
  set lMin := lambdaMinPosL L
  set s := dualGradVarS f x q
  set z2 := lyapZeta2 lMin θ τ gBar
  set c₂ := gBar * (θ + 1 / (τ * lMin))
  have hz2_pos : 0 < z2 := lyapZeta2_pos_of_theta_pos lMin hθ τ gBar
  have hz2_id : θ ^ 2 / (4 * z2) = z2 / 4 + 1 / 2 - c₂ / 2 := by
    have hsq : (z2 - (c₂ - 1)) ^ 2 = (c₂ - 1) ^ 2 + θ ^ 2 := by
      simp only [z2, lyapZeta2_apply, c₂]
      rw [add_sub_cancel_left, Real.sq_sqrt (by positivity)]
    field_simp [hz2_pos.ne']; linarith
  have hquad_s :
      quadFormNormSq (θ • (weightMatrixG L α β * projK N d) + τ⁻¹ • (pinvQ L * weightMatrixG L α β))
        s ≤ c₂ * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
    rw [quadFormNormSq_add_left, quadFormNormSq_smul_left, quadFormNormSq_smul_left]
    have h1 := mul_le_mul_of_nonneg_left
      (quadFormNormSq_weightMatrixG_mul_projK_le hN hd hL α hβ s) hθ.le
    have h2 := mul_le_mul_of_nonneg_left
      (quadFormNormSq_pinvQ_mul_weightMatrixG_le hN hd hL hβ hβα s) (inv_nonneg.mpr hτ.le)
    have hc₂_rew : c₂ * ‖(projK N d).toEuclideanLin s‖ ^ 2 =
        θ * (gBar * ‖(projK N d).toEuclideanLin s‖ ^ 2) +
          τ⁻¹ * (lMin⁻¹ * gBar * ‖(projK N d).toEuclideanLin s‖ ^ 2) := by
      simp only [c₂, one_div, mul_inv_rev]; ring
    linarith
  have hinner : (1 / 2 : ℝ) * θ * ⟪x, (projK N d).toEuclideanLin s⟫ ≤
      (z2 / 4) * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
        (θ ^ 2 / (4 * z2)) * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
    have hsymmK : (projK N d).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (projK_isHermitian N d)
    have hKxKs : ⟪x, (projK N d).toEuclideanLin s⟫ =
        ⟪(projK N d).toEuclideanLin x, (projK N d).toEuclideanLin s⟫ := by
      conv_lhs => rw [← projK_mul_projK N d]
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hsymmK]
    rw [hKxKs]
    have hcs := real_inner_le_norm ((projK N d).toEuclideanLin x) ((projK N d).toEuclideanLin s)
    have hyoung : (1 / 2 : ℝ) * θ *
          (‖(projK N d).toEuclideanLin x‖ * ‖(projK N d).toEuclideanLin s‖) ≤
        (z2 / 4) * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
          (θ ^ 2 / (4 * z2)) * ‖(projK N d).toEuclideanLin s‖ ^ 2 := by
      have hsq_nn : 0 ≤ (z2 * ‖(projK N d).toEuclideanLin x‖ -
          θ * ‖(projK N d).toEuclideanLin s‖) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq_nn (by positivity : (0 : ℝ) ≤ 4 * z2)
      have hrew : (z2 * ‖(projK N d).toEuclideanLin x‖ -
            θ * ‖(projK N d).toEuclideanLin s‖) ^ 2 / (4 * z2) =
          (z2 / 4) * ‖(projK N d).toEuclideanLin x‖ ^ 2 +
            (θ ^ 2 / (4 * z2)) * ‖(projK N d).toEuclideanLin s‖ ^ 2 -
            (1 / 2 : ℝ) * θ *
              (‖(projK N d).toEuclideanLin x‖ * ‖(projK N d).toEuclideanLin s‖) := by
        field_simp [hz2_pos.ne']; ring
      linarith
    nlinarith
  have hcore : lyapunovV f L τ θ α β x q ≤
      (1 / 2 + z2 / 4) * (‖(projK N d).toEuclideanLin x‖ ^ 2 +
        ‖(projK N d).toEuclideanLin s‖ ^ 2) +
        (globalObjective f (consensusAvg x) - optValue f) := by
    rw [lyapunovV_apply, quadFormNormSq_projK, show dualGradVarS f x q = s from rfl]
    nlinarith [hz2_id]
  have hf_nn := globalObjective_sub_optValue_nonneg hf_lb (consensusAvg x)
  have hnorms_nn : 0 ≤ ‖(projK N d).toEuclideanLin x‖ ^ 2 + ‖(projK N d).toEuclideanLin s‖ ^ 2 :=
    by positivity
  have hz4_left : 1 / 2 + z2 / 4 ≤ lyapZeta4 lMin θ τ gBar := by
    rw [lyapZeta4_apply]; exact le_max_left _ _
  have hz4_right : 1 ≤ lyapZeta4 lMin θ τ gBar := one_le_lyapZeta4 lMin θ τ gBar
  rw [lyapunovHatV_apply, quadFormNormSq_projK, quadFormNormSq_projK,
    show dualGradVarS f x q = s from rfl]
  nlinarith

/-- Genuine-carrier counterexample showing that the unamended formula
$\zeta_2^{\mathrm{orig}} = 1 - c_2 + \sqrt{(c_2 - 1)^2 + \theta^2}$ in equation (55) violates $V
\le \max(\frac{1}{2} + \frac{1}{4}\zeta_2^{\mathrm{orig}}, 1)
\hat{V}$ on `L = pathMatrixL3 1` and `f = shiftedQuadObjectives a` ($a \ne 0$) whenever $c_2 > 1$
(demonstrated under standing $0 < \beta < \alpha / \bar{\lambda}_{\mathbf{L}}$ at $\alpha = 2$,
$\beta = 1/2$, $\tau = 1$, $\theta = 1$, where $\bar{g} = 3/2$ and $c_2 = 3 > 1$). -/
theorem lyapunovV_le_unamended_zeta4_counterexample {a : EuclideanSpace ℝ (Fin 1)} (ha : a ≠ 0) :
    let L := pathMatrixL3 1
    let f := shiftedQuadObjectives a
    let α : ℝ := 2
    let β : ℝ := 1 / 2
    let c₂ := lambdaMaxG L α β * ((1 : ℝ) + 1 / (1 * lambdaMinPosL L))
    let zeta2_orig := 1 - c₂ + Real.sqrt ((c₂ - 1) ^ 2 + (1 : ℝ) ^ 2)
    let zeta4_orig := max (1 / 2 + zeta2_orig / 4) 1
    0 < β ∧ β * lambdaMaxL L < α ∧
      zeta4_orig * lyapunovHatV f 0 0 < lyapunovV f L 1 1 α β 0 0 := by
  dsimp only
  have hlMin : lambdaMinPosL (pathMatrixL3 1) = 1 := lambdaMinPosL_pathMatrixL3 (by omega : 0 < 1)
  have hlMax : lambdaMaxL (pathMatrixL3 1) = 3 := lambdaMaxL_pathMatrixL3 (by omega : 0 < 1)
  have hgBar : lambdaMaxG (pathMatrixL3 1) 2 (1 / 2) = 3 / 2 := by
    rw [lambdaMaxG_def, hlMin]; norm_num
  have hs0 : dualGradVarS (shiftedQuadObjectives a) 0 0 = -antisymMode3 a := by
    rw [dualGradVarS_def, zero_add, gradAvgAtConsensus_def, map_zero,
      gradient_stackedObjective_shiftedQuadObjectives_zero]
  have hGK : quadFormNormSq (weightMatrixG (pathMatrixL3 1) 2 (1 / 2) * projK 3 1)
      (-antisymMode3 a) = 3 * ‖a‖ ^ 2 := by
    rw [quadFormNormSq_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_neg,
      projK_antisymMode3, map_neg, weightMatrixG_pathMatrixL3_antisymMode3, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_antisymMode3_sq]; ring
  have hQG : quadFormNormSq (pinvQ (pathMatrixL3 1) * weightMatrixG (pathMatrixL3 1) 2 (1 / 2))
      (-antisymMode3 a) = 3 * ‖a‖ ^ 2 := by
    rw [quadFormNormSq_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_neg,
      weightMatrixG_pathMatrixL3_antisymMode3, map_neg, map_smul, pinvQ_pathMatrixL3_antisymMode3,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_antisymMode3_sq]; ring
  have hKs : quadFormNormSq (projK 3 1) (-antisymMode3 a) = 2 * ‖a‖ ^ 2 := by
    rw [quadFormNormSq_projK, map_neg, projK_antisymMode3, norm_neg, norm_antisymMode3_sq]
  have hf0 : globalObjective (shiftedQuadObjectives a)
      (consensusAvg (0 : EuclideanSpace ℝ (Fin 3 × Fin 1))) -
      optValue (shiftedQuadObjectives a) = 0 := by
    rw [consensusAvg_zero, globalObjective_shiftedQuadObjectives, optValue_shiftedQuadObjectives,
      norm_zero]; ring
  have hV : lyapunovV (shiftedQuadObjectives a) (pathMatrixL3 1) 1 1 2 (1 / 2) 0 0 =
      3 * ‖a‖ ^ 2 := by
    rw [lyapunovV_apply, hs0, hf0, quadFormNormSq_zero_right, inner_zero_left,
      quadFormNormSq_add_left, quadFormNormSq_smul_left, quadFormNormSq_smul_left, hGK, hQG]
    ring
  have hHatV : lyapunovHatV (shiftedQuadObjectives a) 0 0 = 2 * ‖a‖ ^ 2 := by
    rw [lyapunovHatV_apply, hs0, hf0, quadFormNormSq_zero_right, hKs]; ring
  have hsqrt : Real.sqrt (((3 / 2 : ℝ) * (1 + 1 / (1 * 1)) - 1) ^ 2 + 1 ^ 2) < 3 := by
    rw [show ((3 / 2 : ℝ) * (1 + 1 / (1 * 1)) - 1) ^ 2 + 1 ^ 2 = 5 by norm_num,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hz4 : max (1 / 2 + (1 - (3 / 2 : ℝ) * (1 + 1 / (1 * 1)) +
      Real.sqrt (((3 / 2 : ℝ) * (1 + 1 / (1 * 1)) - 1) ^ 2 + 1 ^ 2)) / 4) 1 = 1 :=
    max_eq_right (by linarith)
  refine ⟨by norm_num, by rw [hlMax]; norm_num, ?_⟩
  rw [hlMin, hgBar, hz4, hHatV, hV]
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  linarith

end CoefficientsAndSandwich

end Papers.arxiv_2511_02283

end
