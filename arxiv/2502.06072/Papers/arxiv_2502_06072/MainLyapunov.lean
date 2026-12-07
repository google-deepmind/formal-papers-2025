module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.FocusSet

/-!
# Main Lyapunov Function, Gap Constants, and Reassigned Execution Law

This module defines the main projection-based Lyapunov function $V(\bm{x}) =
h_{\mathrm{ID}}(\bm{x}, m(\bm{x})) + L_h N (1 - m(\bm{x}))$, the drift rate $\rho_V$, the drift
constant $K_V$, the optimality-gap constant $C_{\mathrm{ID}}$, the finite-time gap constant
$C_{\mathrm{finite}}$, and the reassigned-coordinate wrappers `reassignedMainLyapunov` and
`reassignedExecLaw`, together with parameter invariance (independence of $N$) and Cesàro limit
existence of $\mathbb{E}[V(\bm{X}_t)]$.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.mainLyapunov`,
  `Papers.arxiv_2502_06072.WCMDP.reassignedMainLyapunov`: main Lyapunov function $V(\bm{x})$.
* `Papers.arxiv_2502_06072.WCMDP.rhoV`, `Papers.arxiv_2502_06072.WCMDP.kV`,
  `Papers.arxiv_2502_06072.WCMDP.idGapConst`,
  `Papers.arxiv_2502_06072.WCMDP.finiteTimeGapConst`: drift and gap constants.
* `Papers.arxiv_2502_06072.WCMDP.reassignedExecLaw`,
  `Papers.arxiv_2502_06072.WCMDP.exists_tendsto_cesaro_mainLyapunov`: execution law on
  reassigned coordinates and Cesàro limit existence of $\mathbb{E}[V(\bm{X}_t)]$.

## Source correspondence

Corresponds to Section 4, Appendix E,
and Appendix H of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

/-! ### 1. Main Lyapunov Function $V(\bm{x})$ and Constants $\rho_V, K_V, C_{\mathrm{ID}}$ -/

section MainLyapunovDefs

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Main Lyapunov function
$$V(\bm{x}) = h_{\mathrm{ID}}(\bm{x}, m(\bm{x})) + L_h N (1 - m(\bm{x}))$$
(`eq:main-lyapunov-def`). -/
noncomputable def mainLyapunov (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) : ℝ :=
  M.idSubsetLyapunov y hy τ x (M.focusFrac y hy τ x) +
    M.lyapunovLipschitzConst τ * (N : ℝ) * (1 - M.focusFrac y hy τ x)

lemma mainLyapunov_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.mainLyapunov y hy τ x =
      M.idSubsetLyapunov y hy τ x (M.focusFrac y hy τ x) +
        M.lyapunovLipschitzConst τ * (N : ℝ) * (1 - M.focusFrac y hy τ x) := by rfl

lemma mainLyapunov_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) {τ : ℕ} (hτ : 1 ≤ τ) (x : Fin N → S → ℝ) :
    0 ≤ M.mainLyapunov y hy τ x := by
  rw [mainLyapunov_def, M.idSubsetLyapunov_focusFrac_eq]
  have h1 := M.idSubsetLyapunovCount_nonneg y hy τ x (M.focusCount y hy τ x)
  have h2 := M.lyapunovLipschitzConst_nonneg hτ
  have h3 : 0 ≤ 1 - M.focusFrac y hy τ x := sub_nonneg.mpr (M.focusFrac_le_one y hy τ x)
  positivity

lemma mainLyapunov_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y}
    {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ) {x : Fin N → S → ℝ}
    (hx : IsSystemStateDist x) :
    M.mainLyapunov y hy τ x ≤ M.lyapunovLipschitzConst τ * (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [mainLyapunov_def, M.idSubsetLyapunov_focusFrac_eq, focusFrac_def]
  have hhid := M.idSubsetLyapunovCount_le hAss hx (M.focusCount_le y hy τ x)
  have hterm : M.lyapunovLipschitzConst τ * (N : ℝ) *
      (1 - (M.focusCount y hy τ x : ℝ) / N) =
      M.lyapunovLipschitzConst τ * ((N : ℝ) - M.focusCount y hy τ x) := by
    field_simp [hNpos.ne']
  linarith

lemma idSubsetLyapunov_one_le_mainLyapunov (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    {x : Fin N → S → ℝ} (hx : IsSystemStateDist x) :
    M.idSubsetLyapunov y hy τ x 1 ≤ M.mainLyapunov y hy τ x := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1_eq : (1 : ℝ) = (N : ℝ) / N := (div_self hNpos.ne').symm
  rw [mainLyapunov_def]
  conv_lhs => rw [h1_eq, M.idSubsetLyapunov_div_natCast]
  rw [M.idSubsetLyapunov_focusFrac_eq]
  have hlip := M.idSubsetLyapunovCount_sub_le hAss hx (M.focusCount_le y hy τ x) (le_rfl : N ≤ N)
  have hdiff_nn : 0 ≤ (N : ℝ) - M.focusCount y hy τ x :=
    sub_nonneg.mpr (Nat.cast_le.mpr (M.focusCount_le y hy τ x))
  have hterm : M.lyapunovLipschitzConst τ * (N : ℝ) *
      (1 - M.focusFrac y hy τ x) =
      M.lyapunovLipschitzConst τ * ((N : ℝ) - M.focusCount y hy τ x) := by
    rw [focusFrac_def]; field_simp [hNpos.ne']
  have hsub : M.idSubsetLyapunovCount y hy τ x N -
      M.idSubsetLyapunovCount y hy τ x (M.focusCount y hy τ x) ≤
      M.lyapunovLipschitzConst τ * ((N : ℝ) - M.focusCount y hy τ x) := by
    rw [abs_sub_comm (M.focusCount y hy τ x : ℝ) (N : ℝ), abs_of_nonneg hdiff_nn] at hlip
    linarith [(abs_le.mp hlip).1]
  linarith

lemma lyapunovLipschitzConst_mul_one_sub_focusFrac_le_mainLyapunov (M : WCMDP S A N K)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.lyapunovLipschitzConst τ * (N : ℝ) * (1 - M.focusFrac y hy τ x) ≤
      M.mainLyapunov y hy τ x := by
  rw [mainLyapunov_def, M.idSubsetLyapunov_focusFrac_eq]
  linarith [M.idSubsetLyapunovCount_nonneg y hy τ x (M.focusCount y hy τ x)]

lemma mainLyapunov_stateIndicator_step_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s s' : Fin N → S) :
    M.mainLyapunov y hy τ (stateIndicator s') ≤
      M.idSubsetLyapunovCount y hy τ (stateIndicator s')
          (M.focusCount y hy τ (stateIndicator s)) +
        M.lyapunovLipschitzConst τ * (N : ℝ) *
          (1 - M.focusFrac y hy τ (stateIndicator s)) +
        2 * M.lyapunovLipschitzConst τ * (N : ℝ) *
          max (M.focusFrac y hy τ (stateIndicator s) -
            M.focusFrac y hy τ (stateIndicator s')) 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set n := M.focusCount y hy τ (stateIndicator s)
  set n' := M.focusCount y hy τ (stateIndicator s')
  have hnN : n ≤ N := M.focusCount_le y hy τ (stateIndicator s)
  have hn'N : n' ≤ N := M.focusCount_le y hy τ (stateIndicator s')
  rw [mainLyapunov_def, M.idSubsetLyapunov_focusFrac_eq]
  change M.idSubsetLyapunovCount y hy τ (stateIndicator s') n' +
      M.lyapunovLipschitzConst τ * (N : ℝ) *
        (1 - M.focusFrac y hy τ (stateIndicator s')) ≤
    M.idSubsetLyapunovCount y hy τ (stateIndicator s') n +
      M.lyapunovLipschitzConst τ * (N : ℝ) *
        (1 - M.focusFrac y hy τ (stateIndicator s)) +
      2 * M.lyapunovLipschitzConst τ * (N : ℝ) *
        max (M.focusFrac y hy τ (stateIndicator s) -
          M.focusFrac y hy τ (stateIndicator s')) 0
  have hLh_nn := M.lyapunovLipschitzConst_nonneg hAss.tau_pos
  rcases le_total n n' with hle | hlt
  · have hlip := M.idSubsetLyapunovCount_sub_le hAss (isSystemStateDist_stateIndicator s')
      hn'N hnN
    have hdiff_nn : (0 : ℝ) ≤ (n' : ℝ) - n := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    have h1 : M.idSubsetLyapunovCount y hy τ (stateIndicator s') n' -
        M.idSubsetLyapunovCount y hy τ (stateIndicator s') n ≤
        M.lyapunovLipschitzConst τ * ((n' : ℝ) - n) := by
      have h2 := (abs_le.mp hlip).2
      rwa [abs_of_nonneg hdiff_nn] at h2
    have hcancel : M.lyapunovLipschitzConst τ * (N : ℝ) *
        (1 - M.focusFrac y hy τ (stateIndicator s)) -
        M.lyapunovLipschitzConst τ * (N : ℝ) *
          (1 - M.focusFrac y hy τ (stateIndicator s')) =
        M.lyapunovLipschitzConst τ * ((n' : ℝ) - n) := by
      rw [focusFrac_def, focusFrac_def]; change
        M.lyapunovLipschitzConst τ * (N : ℝ) * (1 - (n : ℝ) / N) -
          M.lyapunovLipschitzConst τ * (N : ℝ) * (1 - (n' : ℝ) / N) =
        M.lyapunovLipschitzConst τ * ((n' : ℝ) - n)
      field_simp [hNpos.ne']; ring
    have hmax_nn : 0 ≤ 2 * M.lyapunovLipschitzConst τ * (N : ℝ) *
        max (M.focusFrac y hy τ (stateIndicator s) -
          M.focusFrac y hy τ (stateIndicator s')) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  · have hmono := M.idSubsetLyapunovCount_mono y hy τ (stateIndicator s') hlt
    have hdiff : M.lyapunovLipschitzConst τ * (N : ℝ) *
        (1 - M.focusFrac y hy τ (stateIndicator s')) -
        M.lyapunovLipschitzConst τ * (N : ℝ) *
          (1 - M.focusFrac y hy τ (stateIndicator s)) =
        M.lyapunovLipschitzConst τ * (N : ℝ) *
          (M.focusFrac y hy τ (stateIndicator s) -
            M.focusFrac y hy τ (stateIndicator s')) := by ring
    have hle_max : M.focusFrac y hy τ (stateIndicator s) -
        M.focusFrac y hy τ (stateIndicator s') ≤
        max (M.focusFrac y hy τ (stateIndicator s) -
          M.focusFrac y hy τ (stateIndicator s')) 0 := le_max_left _ _
    have hmax_nn : 0 ≤ max (M.focusFrac y hy τ (stateIndicator s) -
        M.focusFrac y hy τ (stateIndicator s')) 0 := le_max_right _ _
    have h2 : M.focusFrac y hy τ (stateIndicator s) - M.focusFrac y hy τ (stateIndicator s') ≤
        2 * max (M.focusFrac y hy τ (stateIndicator s) -
          M.focusFrac y hy τ (stateIndicator s')) 0 := by linarith
    have h1 : M.lyapunovLipschitzConst τ * (N : ℝ) *
        (M.focusFrac y hy τ (stateIndicator s) -
          M.focusFrac y hy τ (stateIndicator s')) ≤
        2 * M.lyapunovLipschitzConst τ * (N : ℝ) *
          max (M.focusFrac y hy τ (stateIndicator s) -
            M.focusFrac y hy τ (stateIndicator s')) 0 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hLh_nn hNpos.le)
      linarith
    linarith

/-- Drift rate $\rho_V = (1 - \gamma) / (1 + L_h / \eta_c) \in (0, 1)$ from Lemma `lem:drift-V`
(`Appendix.tex`, eq. (61)). -/
noncomputable def rhoV (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  (1 - gammaMix τ) / (1 + M.lyapunovLipschitzConst τ / M.reassignSlope)

lemma rhoV_def (M : WCMDP S A N K) (τ : ℕ) :
    M.rhoV τ = (1 - gammaMix τ) / (1 + M.lyapunovLipschitzConst τ / M.reassignSlope) := by rfl

lemma rhoV_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) : 0 < M.rhoV τ := by
  rw [rhoV_def]
  have h1 : 0 < 1 - gammaMix τ := sub_pos.mpr (gammaMix_lt_one hτ)
  have h2 : 0 ≤ M.lyapunovLipschitzConst τ / M.reassignSlope :=
    div_nonneg (M.lyapunovLipschitzConst_nonneg hτ) M.reassignSlope_pos.le
  positivity

lemma rhoV_le_one_sub_gamma (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) :
    M.rhoV τ ≤ 1 - gammaMix τ := by
  rw [rhoV_def]
  have h1 : 0 ≤ 1 - gammaMix τ := (sub_pos.mpr (gammaMix_lt_one hτ)).le
  have hden : 1 ≤ 1 + M.lyapunovLipschitzConst τ / M.reassignSlope :=
    le_add_of_nonneg_right (div_nonneg (M.lyapunovLipschitzConst_nonneg hτ) M.reassignSlope_pos.le)
  exact div_le_self h1 hden

lemma rhoV_lt_one (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) : M.rhoV τ < 1 :=
  (M.rhoV_le_one_sub_gamma hτ).trans_lt (by linarith [gammaMix_pos τ])

@[simp]
lemma reindex_rhoV (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (τ : ℕ) :
    (M.reindex σ).rhoV τ = M.rhoV τ := by
  rw [rhoV_def, rhoV_def, reindex_lyapunovLipschitzConst, reindex_reassignSlope]

/-- Drift constant $K_V = 2 C_h + C_h K_{\mathrm{conf}} + 2 L_h K_{\mathrm{mono}} +
\rho_V L_h K_{\mathrm{cov}} / \sqrt{N}$ from Lemma `lem:drift-V`. -/
noncomputable def kV (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
    2 * M.lyapunovLipschitzConst τ * M.kMono τ +
    M.rhoV τ * M.lyapunovLipschitzConst τ * M.kCov τ / Real.sqrt N

lemma kV_def (M : WCMDP S A N K) (τ : ℕ) :
    M.kV τ =
      2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
        2 * M.lyapunovLipschitzConst τ * M.kMono τ +
        M.rhoV τ * M.lyapunovLipschitzConst τ * M.kCov τ / Real.sqrt N := by rfl

lemma kV_nonneg (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) : 0 ≤ M.kV τ := by
  rw [kV_def]
  have h1 := M.lyapunovDriftConst_nonneg hτ
  have h2 := M.lyapunovLipschitzConst_nonneg hτ
  have h3 := M.kConf_pos.le
  have h4 := (M.kMono_pos hτ).le
  have h5 := (M.kCov_pos hτ).le
  have h6 := (M.rhoV_pos hτ).le
  positivity

/-- Optimality-gap constant $C_{\mathrm{ID}}$ in Theorem 1 (`thm:opt-gap-bound`), matching the
closed-form expression of `Appendix.tex` whenever $L_h > 0$ (i.e., $r_{\max} > 0$ or
$c_{\max} > 0$) and taking value $1 > 0$ in the degenerate zero-reward/zero-cost case $L_h = 0$.
$C_{\mathrm{ID}}$ is strictly positive and depends only on `(K, rMax, cMax, αMin, τ)` (hence
is independent of `N`). -/
noncomputable def idGapConst (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  if M.lyapunovLipschitzConst τ = 0 then 1 else
    ((2 * M.rMax + M.lyapunovLipschitzConst τ) *
        (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) / (1 - gammaMix τ)) *
      (2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
        2 * M.lyapunovLipschitzConst τ * M.kMono τ) +
      (2 * M.rMax + M.lyapunovLipschitzConst τ) * M.kCov τ +
      2 * M.rMax * M.kConf

lemma idGapConst_eq_of_pos (M : WCMDP S A N K) {τ : ℕ}
    (hLh : 0 < M.lyapunovLipschitzConst τ) :
    M.idGapConst τ =
      ((2 * M.rMax + M.lyapunovLipschitzConst τ) *
          (1 / M.lyapunovLipschitzConst τ + 1 / M.reassignSlope) / (1 - gammaMix τ)) *
        (2 * M.lyapunovDriftConst τ + M.lyapunovDriftConst τ * M.kConf +
          2 * M.lyapunovLipschitzConst τ * M.kMono τ) +
        (2 * M.rMax + M.lyapunovLipschitzConst τ) * M.kCov τ +
        2 * M.rMax * M.kConf := by
  simp only [idGapConst, hLh.ne', ↓reduceIte]

lemma idGapConst_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) : 0 < M.idGapConst τ := by
  by_cases hLh : M.lyapunovLipschitzConst τ = 0
  · simp [idGapConst, hLh]
  · have hLh_pos : 0 < M.lyapunovLipschitzConst τ :=
      lt_of_le_of_ne (M.lyapunovLipschitzConst_nonneg hτ) (Ne.symm hLh)
    rw [M.idGapConst_eq_of_pos hLh_pos]
    have hr := M.rMax_nonneg
    have hCh := M.lyapunovDriftConst_nonneg hτ
    have hη := M.reassignSlope_pos
    have hγ : 0 < 1 - gammaMix τ := sub_pos.mpr (gammaMix_lt_one hτ)
    have hkc := M.kConf_pos
    have hkm := M.kMono_pos hτ
    have hkcov := M.kCov_pos hτ
    positivity

/-- Finite-time bound constant $C_{\mathrm{finite}} = (2 r_{\max} + L_h) / \rho_V =
(1 + 2 r_{\max} / L_h) L_h / \rho_V$ from Proposition 1 (`prop:finite-time-bound`), positive
and independent of `N`. -/
noncomputable def finiteTimeGapConst (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  if M.lyapunovLipschitzConst τ = 0 then 1 else
    (2 * M.rMax + M.lyapunovLipschitzConst τ) / M.rhoV τ

lemma finiteTimeGapConst_eq_of_pos (M : WCMDP S A N K) {τ : ℕ}
    (hLh : 0 < M.lyapunovLipschitzConst τ) :
    M.finiteTimeGapConst τ = (2 * M.rMax + M.lyapunovLipschitzConst τ) / M.rhoV τ := by
  simp only [finiteTimeGapConst, hLh.ne', ↓reduceIte]

lemma finiteTimeGapConst_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) :
    0 < M.finiteTimeGapConst τ := by
  by_cases hLh : M.lyapunovLipschitzConst τ = 0
  · simp [finiteTimeGapConst, hLh]
  · have hLh_pos : 0 < M.lyapunovLipschitzConst τ :=
      lt_of_le_of_ne (M.lyapunovLipschitzConst_nonneg hτ) (Ne.symm hLh)
    rw [M.finiteTimeGapConst_eq_of_pos hLh_pos]
    have hr := M.rMax_nonneg
    have hρ := M.rhoV_pos hτ
    positivity

lemma rMax_eq_zero_of_lyapunovLipschitzConst_eq_zero (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ)
    (hLh : M.lyapunovLipschitzConst τ = 0) : M.rMax = 0 ∧ M.cMax = 0 := by
  rw [lyapunovLipschitzConst_def] at hLh
  have hcTau : 0 < cTau τ := cTau_pos hτ
  have hmax : max M.cMax M.rMax = 0 := by nlinarith
  exact ⟨le_antisymm (hmax ▸ le_max_right _ _) M.rMax_nonneg,
    le_antisymm (hmax ▸ le_max_left _ _) M.cMax_nonneg⟩

lemma lpObj_sub_avgReward_eq_zero_of_rMax_eq_zero (M : WCMDP S A N K) (π : HistoryPolicy M)
    (y : Fin N → S → A → ℝ) (hy : M.IsLPFeasible y) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (hr : M.rMax = 0) :
    M.lpObj y = 0 ∧ M.avgReward π s₀ = 0 ∧ ∀ T : ℕ, M.finiteHorizonAvgReward π s₀ T = 0 := by
  have hlp0 : M.lpObj y = 0 := by
    have h1 := M.abs_lpObj_le hy
    rw [hr] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hfh0 : ∀ T : ℕ, M.finiteHorizonAvgReward π s₀ T = 0 := fun T ↦ by
    have h1 := M.abs_finiteHorizonAvgReward_le π s₀ T
    rw [hr] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hlim : M.avgReward π s₀ = 0 := by
    rw [avgReward_def, show M.finiteHorizonAvgReward π s₀ = fun _ ↦ (0 : ℝ) from funext hfh0]
    exact tendsto_const_nhds.limUnder_eq
  exact ⟨hlp0, hlim, hfh0⟩

/-- Main Lyapunov function $V(\bm{s})$ evaluated on the reassigned coordinate system at state
profile `s : Fin N → S`. -/
noncomputable def reassignedMainLyapunov (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (s : Fin N → S) : ℝ :=
  (M.reassigned y hy).mainLyapunov (M.reassignedLPSol y hy)
    (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s)

lemma reassignedMainLyapunov_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (s : Fin N → S) :
    M.reassignedMainLyapunov y hy τ s =
      (M.reassigned y hy).mainLyapunov (M.reassignedLPSol y hy)
        (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s) := by rfl

lemma reassignedMainLyapunov_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) {τ : ℕ} (hτ : 1 ≤ τ) (s : Fin N → S) :
    0 ≤ M.reassignedMainLyapunov y hy τ s :=
  (M.reassigned y hy).mainLyapunov_nonneg (M.reassignedLPSol y hy)
    (M.isLPFeasible_reassignedLPSol y hy) hτ (stateIndicator s)

lemma reassignedMainLyapunov_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) :
    M.reassignedMainLyapunov y hy τ s ≤ M.lyapunovLipschitzConst τ * (N : ℝ) := by
  rw [reassignedMainLyapunov_def, ← M.reindex_lyapunovLipschitzConst (M.reassignPerm y hy) τ]
  exact (M.reassigned y hy).mainLyapunov_le (hAss.reindex (M.reassignPerm y hy))
    (isSystemStateDist_stateIndicator s)

end MainLyapunovDefs

/-! ### 2. Parameter Invariance and Reassigned Execution Law -/

section ParamInvariance

lemma idGapConst_eq_of_params {S₁ A₁ S₂ A₂ : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype A₁] [DecidableEq A₁] [Fintype S₂] [DecidableEq S₂] [Fintype A₂] [DecidableEq A₂]
    {N₁ N₂ K : ℕ} [NeZero N₁] [NeZero N₂] [NeZero K]
    (M₁ : WCMDP S₁ A₁ N₁ K) (M₂ : WCMDP S₂ A₂ N₂ K) (τ : ℕ)
    (hr : M₁.rMax = M₂.rMax) (hc : M₁.cMax = M₂.cMax) (hα : M₁.αMin = M₂.αMin) :
    M₁.idGapConst τ = M₂.idGapConst τ := by
  have hthr : M₁.reassignCostThreshold = M₂.reassignCostThreshold := by
    rw [reassignCostThreshold_def, reassignCostThreshold_def, hα]
  have hgrp : M₁.reassignGroupSize = M₂.reassignGroupSize := by
    rw [reassignGroupSize_def, reassignGroupSize_def, hc, hα, hthr]
  have hslp : M₁.reassignSlope = M₂.reassignSlope := by
    rw [reassignSlope_def, reassignSlope_def, hα, hthr, hgrp]
  have hint : M₁.reassignIntercept = M₂.reassignIntercept := by
    rw [reassignIntercept_def, reassignIntercept_def, hthr]
  have hLh : M₁.lyapunovLipschitzConst τ = M₂.lyapunovLipschitzConst τ := by
    rw [lyapunovLipschitzConst_def, lyapunovLipschitzConst_def, hc, hr]
  have hCh : M₁.lyapunovDriftConst τ = M₂.lyapunovDriftConst τ := by
    rw [lyapunovDriftConst_def, lyapunovDriftConst_def, hc, hr]
  have hkc : M₁.kConf = M₂.kConf := by
    rw [kConf_def, kConf_def, hc, hint, hslp]
  have hkm : M₁.kMono τ = M₂.kMono τ := by
    rw [kMono_def, kMono_def, hkc, hCh, hint, hslp]
  have hkcov : M₁.kCov τ = M₂.kCov τ := by
    rw [kCov_def, kCov_def, hslp, hint, hLh]
  simp only [idGapConst, hr, hLh, hslp, hCh, hkc, hkm, hkcov]

lemma finiteTimeGapConst_eq_of_params {S₁ A₁ S₂ A₂ : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype A₁] [DecidableEq A₁] [Fintype S₂] [DecidableEq S₂] [Fintype A₂] [DecidableEq A₂]
    {N₁ N₂ K : ℕ} [NeZero N₁] [NeZero N₂] [NeZero K]
    (M₁ : WCMDP S₁ A₁ N₁ K) (M₂ : WCMDP S₂ A₂ N₂ K) (τ : ℕ)
    (hr : M₁.rMax = M₂.rMax) (hc : M₁.cMax = M₂.cMax) (hα : M₁.αMin = M₂.αMin) :
    M₁.finiteTimeGapConst τ = M₂.finiteTimeGapConst τ := by
  have hthr : M₁.reassignCostThreshold = M₂.reassignCostThreshold := by
    rw [reassignCostThreshold_def, reassignCostThreshold_def, hα]
  have hgrp : M₁.reassignGroupSize = M₂.reassignGroupSize := by
    rw [reassignGroupSize_def, reassignGroupSize_def, hc, hα, hthr]
  have hslp : M₁.reassignSlope = M₂.reassignSlope := by
    rw [reassignSlope_def, reassignSlope_def, hα, hthr, hgrp]
  have hLh : M₁.lyapunovLipschitzConst τ = M₂.lyapunovLipschitzConst τ := by
    rw [lyapunovLipschitzConst_def, lyapunovLipschitzConst_def, hc, hr]
  have hρ : M₁.rhoV τ = M₂.rhoV τ := by
    rw [rhoV_def, rhoV_def, hLh, hslp]
  simp only [finiteTimeGapConst, hr, hLh, hρ]

end ParamInvariance

section ReassignedExec

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Coupled ideal/actual execution law of `idPolicyWithReassignment` on the reassigned
coordinate system. -/
noncomputable def reassignedExecLaw (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    Measure (ℕ → (Fin N → S) × (Fin N → A)) :=
  (M.reassigned y hy).idExecLaw (M.reassignedLPSol y hy)
    (M.isLPFeasible_reassignedLPSol y hy) (fun i ↦ s₀ (M.reassignPerm y hy i))

lemma reassignedExecLaw_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    M.reassignedExecLaw y hy s₀ =
      (M.reassigned y hy).idExecLaw (M.reassignedLPSol y hy)
        (M.isLPFeasible_reassignedLPSol y hy) (fun i ↦ s₀ (M.reassignPerm y hy i)) := by rfl

instance reassignedExecLaw_isProbabilityMeasure (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    IsProbabilityMeasure (M.reassignedExecLaw y hy s₀) := by
  rw [reassignedExecLaw_def]; infer_instance

lemma integral_idExecLaw_state_eq_pathLaw (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ) (φ : (Fin N → S) → ℝ) :
    (∫ ω, φ (ω t).1 ∂M.idExecLaw y hy s₀) =
      ∫ ω, φ (ω t).1 ∂M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀ := by
  have hmeas_eval : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hφ_meas : Measurable φ := fun _ _ ↦ MeasurableSet.of_discrete
  rw [← integral_map hmeas_eval.aemeasurable hφ_meas.aestronglyMeasurable,
    M.idExecLaw_map_state y hy s₀ t,
    integral_map hmeas_eval.aemeasurable hφ_meas.aestronglyMeasurable]

/-- The expected Cesàro average of $\mathbb{E}[V(\bm{X}_t)]$ under the reassigned ID execution
law converges to a finite limit as $T \to \infty$. -/
theorem exists_tendsto_cesaro_mainLyapunov (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (s₀ : Fin N → S) :
    ∃ L_V : ℝ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1 ∂M.reassignedExecLaw y hy s₀)
      atTop (𝓝 L_V) := by
  rw [reassignedExecLaw_def]
  have hrew : ∀ t : ℕ,
      (∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1
          ∂(M.reassigned y hy).idExecLaw (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) (fun i ↦ s₀ (M.reassignPerm y hy i))) =
        ∫ ω, M.reassignedMainLyapunov y hy τ (ω t).1
          ∂(M.reassigned y hy).pathLaw ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy)).toHistoryPolicy
            (fun i ↦ s₀ (M.reassignPerm y hy i)) := fun t ↦
    (M.reassigned y hy).integral_idExecLaw_state_eq_pathLaw (M.reassignedLPSol y hy)
      (M.isLPFeasible_reassignedLPSol y hy) (fun i ↦ s₀ (M.reassignPerm y hy i)) t
      (M.reassignedMainLyapunov y hy τ)
  simp_rw [hrew]
  exact (M.reassigned y hy).stationaryPolicy_exists_tendsto_cesaro_integral
    ((M.reassigned y hy).idPolicy (M.reassignedLPSol y hy)
      (M.isLPFeasible_reassignedLPSol y hy))
    (fun i ↦ s₀ (M.reassignPerm y hy i)) (fun p ↦ M.reassignedMainLyapunov y hy τ p.1)

end ReassignedExec

end WCMDP

end Papers.arxiv_2502_06072
