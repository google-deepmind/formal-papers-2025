module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Chenghong Bian, Haotian Wu, Deniz
   Gündüz, "Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent
   Surfaces", arXiv:2505.01170 (v2), https://arxiv.org/abs/2505.01170. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.TikhonovBall
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.TorusQuadraticMM
public import Papers.arxiv_2505_01170.ProblemFormulation

/-!
# Receive Combiner and RIS Phase-Shift Subproblems

Formalization in Lean with standard Lean axioms of the receive combiner (`F₂`) and multi-RIS
phase-shift (`θ`) alternating-optimization subproblems:

1. **Receive combiner subproblem (`F₂`)**:
   - `combinerOpt`, `combinerOpt_def`, `combinerOpt_eq`: closed-form MMSE combiner
     $F_2^{\mathrm{opt}} = W \bar{\Upsilon}^H (\bar{\Upsilon}\bar{\Upsilon}^H +
     \sigma^2 I_N)^{-1}$.
   - `combinerOpt_stationary`, `airFCObj_eq_combinerOpt_add`,
     `isMinOn_combinerSubproblem_combinerOpt`, `eq_combinerOpt_of_isMinOn`,
     `isMinOn_combinerSubproblem_iff_eq_combinerOpt`, `airFCObj_combinerOpt_le`: first-order
     stationarity, exact quadratic excess identity, global optimality, and uniqueness for
     $\sigma^2 > 0$.
2. **RIS phase-shift subproblem (`θ`) via majorization–minimization**:
   - `risSubproblemObj_eq_quadObj`, `risSubproblemObj_eq_expanded`: exact quadratic compression
     over `flatPhase θ` and trace expansion.
   - `risCurvatureBound`, `risCurvatureBound_def`, `risCurvatureBound_nonneg`,
     `risCurvatureBound_posSemidef_smul_one_sub`, `risTraceBound`, `risTraceBound_def`,
     `risTraceBound_nonneg`, `risCurvatureBound_le_trace`,
     `risTraceBound_posSemidef_smul_one_sub`: spectral ($\lambda_{\max}(\Omega)$) and trace
     ($\mathrm{Re}(\mathrm{tr}\,\Omega)$) majorization curvature bounds.
   - `risMajorizer`, `risMajorizer_def`, `risMajorizer_sub_subproblemObj_eq`,
     `risMajorizer_self`, `risSubproblemObj_le_majorizer`: separable majorizer and tangency.
   - `risPhaseOpt`, `risPhaseOpt_def`, `risPhaseOpt_apply`, `flatPhase_risPhaseOpt`,
     `risPhaseOpt_isUnitModulusRIS`, `risPhaseOpt_entrywise`,
     `isMinOn_risMajorizer_risPhaseOpt`, `risSubproblemObj_risPhaseOpt_le`,
     `airFCObj_risPhaseOpt_le`, `airFCObj_risPhaseOpt_spectral_le`,
     `airFCObj_risPhaseOpt_trace_le`: closed-form unit-modulus MM phase update, global
     minimization of the surrogate, and monotone descent of `airFCObj`.

## Source correspondence

- `AirFC_Conference.tex` (`arXiv:2505.01170v2`):
  - Section III.2, Eqs. (17)–(18):
    `combinerOpt`, `combinerOpt_eq`, `isMinOn_combinerSubproblem_combinerOpt`,
    `eq_combinerOpt_of_isMinOn`, `airFCObj_combinerOpt_le`.
  - Section III.3, Eqs. (19)–(27):
    `risCurvatureBound`, `risTraceBound`, `risMajorizer`, `risMajorizer_self`,
    `risSubproblemObj_le_majorizer`, `risPhaseOpt`, `risPhaseOpt_isUnitModulusRIS`,
    `risPhaseOpt_entrywise`, `isMinOn_risMajorizer_risPhaseOpt`, `airFCObj_risPhaseOpt_le`,
    `airFCObj_risPhaseOpt_spectral_le`, `airFCObj_risPhaseOpt_trace_le`.

## Formalization Notes

- Section III.2, Eq. (18) writes
  $(\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_N)^{-1} W \bar{\Upsilon}^H$ (and the preceding
  sentence mentions differentiating with respect to $F_1^*$ instead of $F_2^*$); for the
  right-multiplication objective $\|F_2 \bar{\Upsilon} - W\|_F^2 + \sigma^2 \|F_2\|_F^2$, the
  true unique global minimizer is $W \bar{\Upsilon}^H (\bar{\Upsilon}\bar{\Upsilon}^H +
  \sigma^2 I_N)^{-1}$ (`combinerOpt_eq`).
- Section III.3, Eqs. (26)–(27) print
  $- \varphi^*$ in place of $+ \varphi^*$ inside the majorizer inner product and the optimal
  phase alignment formula; `risMajorizer` and `risPhaseOpt_entrywise` formalize the repaired
  $+ \varphi^*$ sign yielding monotone descent.
-/

public section

namespace Papers.arxiv_2505_01170

open Matrix PaperLib
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_re_trace_mul_conjTranspose {p q : Type*}
    [Fintype p] [Fintype q] (M : Matrix p q ℂ) :
    ‖M‖ ^ 2 = RCLike.re (M * Mᴴ).trace := by
  have hfro : ((‖M‖ ^ 2 : ℝ) : ℂ) = (M * Mᴴ).trace := by
    rw [← Matrix.trace_mul_comm Mᴴ M, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hre := congrArg RCLike.re hfro
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre

section ReceiveCombiner

/-! ### 1. Receive combiner subproblem -/

/-- Closed-form MMSE optimal receive combiner
$F_2^{\mathrm{opt}} = W \bar{\Upsilon}^H (\bar{\Upsilon} \bar{\Upsilon}^H + \sigma^2 I_N)^{-1}$
for the right-multiplication Tikhonov combiner subproblem. -/
noncomputable def combinerOpt {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Optimization.frobeniusTikhonovRightSol (combinerUpsilonBar sys F₁ θ) W σSq

/-- Definitional equation for `combinerOpt`. -/
theorem combinerOpt_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerOpt sys W σSq F₁ θ =
      Optimization.frobeniusTikhonovRightSol (combinerUpsilonBar sys F₁ θ) W σSq := by
  rfl

/-- Explicit closed-form formula for `combinerOpt`:
$F_2^{\mathrm{opt}} = W \bar{\Upsilon}^H
(\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_N)^{-1}$. -/
theorem combinerOpt_eq {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerOpt sys W σSq F₁ θ =
      W * (combinerUpsilonBar sys F₁ θ)ᴴ *
        (combinerUpsilonBar sys F₁ θ * (combinerUpsilonBar sys F₁ θ)ᴴ +
          (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
  rw [combinerOpt_def, Optimization.frobeniusTikhonovRightSol_def]

/-- For `W = 0`, the optimal receive combiner vanishes. -/
@[simp, grind =]
theorem combinerOpt_zero_weight {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (σSq : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerOpt sys 0 σSq F₁ θ = 0 := by
  rw [combinerOpt_def, Optimization.frobeniusTikhonovRightSol_zero_left]

/-- For zero transmit precoder `F₁ = 0`, the optimal receive combiner vanishes. -/
@[simp, grind =]
theorem combinerOpt_zero_precoder {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerOpt sys W σSq 0 θ = 0 := by
  rw [combinerOpt_def, combinerUpsilonBar_def, Matrix.mul_zero,
    Optimization.frobeniusTikhonovRightSol_zero_right]

/-- First-order normal equation satisfied by `combinerOpt` for `0 < σSq`:
$F_2^{\mathrm{opt}} (\bar{\Upsilon} \bar{\Upsilon}^H + \sigma^2 I_N) = W \bar{\Upsilon}^H$. -/
theorem combinerOpt_stationary {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerOpt sys W σSq F₁ θ *
        (combinerUpsilonBar sys F₁ θ * (combinerUpsilonBar sys F₁ θ)ᴴ +
          (σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      W * (combinerUpsilonBar sys F₁ θ)ᴴ := by
  rw [combinerOpt_def]
  exact Optimization.stationary_eq_frobeniusTikhonovRightSol
    (combinerUpsilonBar sys F₁ θ) W hσ

/-- Exact quadratic excess identity around `combinerOpt` for `0 < σSq`:
$f(F_2) = f(F_2^{\mathrm{opt}}) + \|(F_2 - F_2^{\mathrm{opt}})\bar{\Upsilon}\|_F^2 +
\sigma^2 \|F_2 - F_2^{\mathrm{opt}}\|_F^2$. -/
theorem airFCObj_eq_combinerOpt_add {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    airFCObj sys W σSq F₁ F₂ θ =
      airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ +
        (‖(F₂ - combinerOpt sys W σSq F₁ θ) * combinerUpsilonBar sys F₁ θ‖ ^ 2 +
          σSq * ‖F₂ - combinerOpt sys W σSq F₁ θ‖ ^ 2) := by
  rw [airFCObj_eq_combinerObj, airFCObj_eq_combinerObj,
    Optimization.frobeniusTikhonovRightObj_eq_add _ _ _ (combinerOpt sys W σSq F₁ θ) F₂,
    combinerOpt_stationary sys W hσ F₁ θ, sub_self, inner_zero_right, map_zero, mul_zero,
    add_zero]

/-- Global unconstrained optimality of `combinerOpt` for the receive combiner subproblem when
`0 < σSq`. -/
theorem isMinOn_combinerSubproblem_combinerOpt {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsMinOn (fun F₂ => airFCObj sys W σSq F₁ F₂ θ) Set.univ
      (combinerOpt sys W σSq F₁ θ) := by
  intro F₂ _
  change airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ ≤
    airFCObj sys W σSq F₁ F₂ θ
  rw [airFCObj_eq_combinerObj, airFCObj_eq_combinerObj, combinerOpt_def]
  exact Optimization.isMinOn_univ_frobeniusTikhonovRightSol
    (combinerUpsilonBar sys F₁ θ) W hσ (Set.mem_univ F₂)

/-- Uniqueness of the global minimizer of the receive combiner subproblem for `0 < σSq`. -/
theorem eq_combinerOpt_of_isMinOn {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    {F₂ : Matrix (Fin N) (Fin N) ℂ}
    (hmin : IsMinOn (fun F => airFCObj sys W σSq F₁ F θ) Set.univ F₂) :
    F₂ = combinerOpt sys W σSq F₁ θ := by
  rw [combinerOpt_def]
  refine Optimization.eq_frobeniusTikhonovRightSol_of_isMinOn
    (combinerUpsilonBar sys F₁ θ) W hσ ?_
  intro F hF
  have hle := hmin hF
  change airFCObj sys W σSq F₁ F₂ θ ≤ airFCObj sys W σSq F₁ F θ at hle
  rwa [airFCObj_eq_combinerObj, airFCObj_eq_combinerObj] at hle

/-- Characterization of global minimizers of the receive combiner subproblem for `0 < σSq`. -/
theorem isMinOn_combinerSubproblem_iff_eq_combinerOpt {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) :
    IsMinOn (fun F => airFCObj sys W σSq F₁ F θ) Set.univ F₂ ↔
      F₂ = combinerOpt sys W σSq F₁ θ := by
  refine ⟨eq_combinerOpt_of_isMinOn sys W hσ F₁ θ, ?_⟩
  rintro rfl
  exact isMinOn_combinerSubproblem_combinerOpt sys W hσ F₁ θ

/-- Receive combiner update inequality: `combinerOpt` achieves `airFCObj` no larger than any
alternative combiner `F₂` whenever `0 < σSq`. -/
theorem airFCObj_combinerOpt_le {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) :
    airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ ≤ airFCObj sys W σSq F₁ F₂ θ :=
  isMinOn_combinerSubproblem_combinerOpt sys W hσ F₁ θ (Set.mem_univ F₂)

end ReceiveCombiner

section RISMajorizer

/-! ### 2. RIS phase-shift quadratic reduction, curvature bounds, and majorizer -/

/-- Reduction of the RIS subproblem objective $\|F_2 H(\theta) F_1 - W\|_F^2$ to the
unit-torus quadratic objective plus $\|W\|_F^2$. -/
theorem risSubproblemObj_eq_quadObj {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 =
      Optimization.unitTorusQuadObj (risQuadMatrix sys F₁ F₂) (risLinearVec sys W F₁ F₂)
          (flatPhase θ) +
        ‖W‖ ^ 2 := by
  have h := airFCObj_eq_risQuadObj sys W 0 F₁ F₂ θ
  rw [airFCObj_def, zero_mul, add_zero, add_zero] at h
  exact h

/-- Explicit expanded trace form of the RIS subproblem objective:
$\|F_2 \hat{H} \Theta \bar{H} F_1 - W\|_F^2 = \mathrm{Re}(v^H \Omega v) - 2\,\mathrm{Re}(v \cdot
\varphi) + \mathrm{Re}(\mathrm{tr}(W W^H))$. -/
theorem risSubproblemObj_eq_expanded {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 =
      RCLike.re (star (flatPhase θ) ⬝ᵥ (risQuadMatrix sys F₁ F₂ *ᵥ flatPhase θ)) -
        2 * RCLike.re (flatPhase θ ⬝ᵥ risLinearVec sys W F₁ F₂) +
        RCLike.re (W * Wᴴ).trace := by
  rw [risSubproblemObj_eq_quadObj, Optimization.unitTorusQuadObj_def,
    frobenius_norm_sq_eq_re_trace_mul_conjTranspose]

/-- Spectral curvature bound $\lambda_{\max}(\Omega)$ for the RIS phase-shift quadratic
majorizer. -/
noncomputable def risCurvatureBound {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Optimization.unitTorusSpectralBound (risQuadMatrix sys F₁ F₂)

/-- Definitional equation for `risCurvatureBound`. -/
theorem risCurvatureBound_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    risCurvatureBound sys F₁ F₂ =
      Optimization.unitTorusSpectralBound (risQuadMatrix sys F₁ F₂) := by
  rfl

/-- Nonnegativity of `risCurvatureBound`. -/
theorem risCurvatureBound_nonneg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ risCurvatureBound sys F₁ F₂ := by
  rw [risCurvatureBound_def, Optimization.unitTorusSpectralBound_def]
  exact Optimization.maxEigenvalueBound_nonneg (risQuadMatrix_posSemidef sys F₁ F₂)

/-- Positive semidefiniteness of $\lambda_{\max}(\Omega) I - \Omega$ for `risQuadMatrix`. -/
theorem risCurvatureBound_posSemidef_smul_one_sub {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    ((risCurvatureBound sys F₁ F₂ : ℂ) • 1 - risQuadMatrix sys F₁ F₂).PosSemidef := by
  rw [risCurvatureBound_def]
  exact Optimization.posSemidef_unitTorusSpectralBound_smul_one_sub
    (risQuadMatrix_posSemidef sys F₁ F₂).isHermitian

/-- Trace curvature upper bound $\mathrm{Re}(\mathrm{tr}\,\Omega)$ for the RIS phase-shift
quadratic majorizer. -/
noncomputable def risTraceBound {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  RCLike.re (risQuadMatrix sys F₁ F₂).trace

/-- Definitional equation for `risTraceBound`. -/
theorem risTraceBound_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    risTraceBound sys F₁ F₂ = RCLike.re (risQuadMatrix sys F₁ F₂).trace := by
  rfl

/-- The spectral curvature bound $\lambda_{\max}(\Omega)$ is at most the trace bound
$\mathrm{Re}(\mathrm{tr}\,\Omega)$. -/
theorem risCurvatureBound_le_trace {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    risCurvatureBound sys F₁ F₂ ≤ risTraceBound sys F₁ F₂ := by
  rw [risCurvatureBound_def, risTraceBound_def, Optimization.unitTorusSpectralBound_def]
  exact Optimization.maxEigenvalueBound_le_re_trace (risQuadMatrix_posSemidef sys F₁ F₂)

/-- Nonnegativity of `risTraceBound`. -/
theorem risTraceBound_nonneg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ risTraceBound sys F₁ F₂ :=
  (risCurvatureBound_nonneg sys F₁ F₂).trans (risCurvatureBound_le_trace sys F₁ F₂)

/-- Positive semidefiniteness of $\mathrm{Re}(\mathrm{tr}\,\Omega) I - \Omega$ for
`risQuadMatrix`. -/
theorem risTraceBound_posSemidef_smul_one_sub {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    ((risTraceBound sys F₁ F₂ : ℂ) • 1 - risQuadMatrix sys F₁ F₂).PosSemidef := by
  rw [risTraceBound_def]
  exact Optimization.posSemidef_trace_smul_one_sub (risQuadMatrix_posSemidef sys F₁ F₂)

/-- Separable quadratic majorizer for the RIS phase-shift subproblem centered at `θ₀` with
curvature parameter `lam`: $g(\theta \mid \theta_0) + \|W\|_F^2$. -/
noncomputable def risMajorizer {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ₀ θ : ∀ i : Fin L, Fin (m i) → ℂ) : ℝ :=
  Optimization.unitTorusQuadMajorizer (risQuadMatrix sys F₁ F₂) (risLinearVec sys W F₁ F₂)
      lam (flatPhase θ₀) (flatPhase θ) +
    ‖W‖ ^ 2

/-- Definitional equation for `risMajorizer`. -/
theorem risMajorizer_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ₀ θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    risMajorizer sys W F₁ F₂ lam θ₀ θ =
      Optimization.unitTorusQuadMajorizer (risQuadMatrix sys F₁ F₂)
          (risLinearVec sys W F₁ F₂) lam (flatPhase θ₀) (flatPhase θ) +
        ‖W‖ ^ 2 := by
  rfl

/-- Exact majorization gap identity for the RIS phase-shift subproblem on unit-modulus phase
configurations `θ`. -/
theorem risMajorizer_sub_subproblemObj_eq {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ₀ : ∀ i : Fin L, Fin (m i) → ℂ) {θ : ∀ i : Fin L, Fin (m i) → ℂ}
    (hθ : IsUnitModulusRIS θ) :
    risMajorizer sys W F₁ F₂ lam θ₀ θ - ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 =
      RCLike.re (star (flatPhase θ - flatPhase θ₀) ⬝ᵥ
        (((lam : ℂ) • 1 - risQuadMatrix sys F₁ F₂) *ᵥ (flatPhase θ - flatPhase θ₀))) := by
  rw [risMajorizer_def, risSubproblemObj_eq_quadObj, add_sub_add_right_eq_sub]
  exact Optimization.unitTorusQuadMajorizer_sub_obj_eq (risLinearVec sys W F₁ F₂) lam
    (flatPhase θ₀) (risQuadMatrix_posSemidef sys F₁ F₂).isHermitian
    ((flatPhase_mem_unitTorus_iff θ).mpr hθ)

/-- Exact tangency of `risMajorizer` at the center point `θ₀` for any unit-modulus `θ₀`. -/
theorem risMajorizer_self {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    {θ₀ : ∀ i : Fin L, Fin (m i) → ℂ} (hθ₀ : IsUnitModulusRIS θ₀) :
    risMajorizer sys W F₁ F₂ lam θ₀ θ₀ = ‖F₂ * sys.effectiveChannel θ₀ * F₁ - W‖ ^ 2 := by
  rw [risMajorizer_def,
    Optimization.unitTorusQuadMajorizer_self _ _
      ((flatPhase_mem_unitTorus_iff θ₀).mpr hθ₀)
      (risQuadMatrix_posSemidef sys F₁ F₂).isHermitian,
    ← risSubproblemObj_eq_quadObj]

/-- Global majorization of the RIS subproblem objective by `risMajorizer` on unit-modulus RIS
configurations whenever $\lambda I - \Omega \succeq 0$. -/
theorem risSubproblemObj_le_majorizer {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) {lam : ℝ}
    (hlam : ((lam : ℂ) • 1 - risQuadMatrix sys F₁ F₂).PosSemidef)
    (θ₀ : ∀ i : Fin L, Fin (m i) → ℂ) {θ : ∀ i : Fin L, Fin (m i) → ℂ}
    (hθ : IsUnitModulusRIS θ) :
    ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 ≤ risMajorizer sys W F₁ F₂ lam θ₀ θ := by
  rw [risSubproblemObj_eq_quadObj, risMajorizer_def]
  exact add_le_add_left
    (Optimization.unitTorusQuadObj_le_majorizer (risLinearVec sys W F₁ F₂) (flatPhase θ₀) hlam
      ((flatPhase_mem_unitTorus_iff θ).mpr hθ))
    (‖W‖ ^ 2)

end RISMajorizer

section RISPhaseUpdate

/-! ### 3. Closed-form RIS phase-shift MM update and monotone descent -/

/-- Closed-form majorization–minimization update for the multi-RIS phase shifts, with repaired
$+\varphi^*$ alignment sign. -/
noncomputable def risPhaseOpt {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : ∀ i : Fin L, Fin (m i) → ℂ :=
  unflattenPhase
    (Optimization.unitTorusQuadMMStep (risQuadMatrix sys F₁ F₂) (risLinearVec sys W F₁ F₂)
      lam (flatPhase θ))

/-- Definitional equation for `risPhaseOpt`. -/
theorem risPhaseOpt_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    risPhaseOpt sys W F₁ F₂ lam θ =
      unflattenPhase
        (Optimization.unitTorusQuadMMStep (risQuadMatrix sys F₁ F₂)
          (risLinearVec sys W F₁ F₂) lam (flatPhase θ)) := by
  rfl

/-- Entrywise evaluation of `risPhaseOpt` in terms of `Optimization.unitTorusQuadMMStep`. -/
@[simp, grind =]
theorem risPhaseOpt_apply {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (i : Fin L) (k : Fin (m i)) :
    risPhaseOpt sys W F₁ F₂ lam θ i k =
      Optimization.unitTorusQuadMMStep (risQuadMatrix sys F₁ F₂)
        (risLinearVec sys W F₁ F₂) lam (flatPhase θ) ⟨i, k⟩ := by
  rfl

/-- Flattening `risPhaseOpt` yields `Optimization.unitTorusQuadMMStep` on `flatPhase θ`. -/
@[simp, grind =]
theorem flatPhase_risPhaseOpt {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    flatPhase (risPhaseOpt sys W F₁ F₂ lam θ) =
      Optimization.unitTorusQuadMMStep (risQuadMatrix sys F₁ F₂)
        (risLinearVec sys W F₁ F₂) lam (flatPhase θ) := by
  rw [risPhaseOpt_def, flatPhase_unflattenPhase]

/-- Every MM phase update `risPhaseOpt` satisfies the unit-modulus RIS constraint. -/
theorem risPhaseOpt_isUnitModulusRIS {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsUnitModulusRIS (risPhaseOpt sys W F₁ F₂ lam θ) := by
  rw [← flatPhase_mem_unitTorus_iff, flatPhase_risPhaseOpt]
  exact Optimization.unitTorusQuadMMStep_mem_unitTorus _ _ _ _

/-- Closed-form exponential phase formula for `risPhaseOpt`:
$\theta^{\mathrm{opt}}_{i,k} = \exp\bigl(j \arg(((\lambda I - \Omega) v_0 +
\varphi^*)_{(i,k)})\bigr)$. -/
theorem risPhaseOpt_entrywise {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (i : Fin L) (k : Fin (m i)) :
    risPhaseOpt sys W F₁ F₂ lam θ i k =
      Complex.exp
        (Complex.arg
          ((((lam : ℂ) •
              (1 : Matrix ((j : Fin L) × Fin (m j)) ((j : Fin L) × Fin (m j)) ℂ) -
              risQuadMatrix sys F₁ F₂) *ᵥ flatPhase θ +
            star (risLinearVec sys W F₁ F₂)) ⟨i, k⟩) * Complex.I) := by
  rw [risPhaseOpt_apply, Optimization.unitTorusQuadMMStep_def,
    Optimization.unitPhaseAlign_apply]

/-- Global optimality of `risPhaseOpt` for the majorizer `risMajorizer` over all unit-modulus
RIS configurations `{θ' | IsUnitModulusRIS θ'}`. -/
theorem isMinOn_risMajorizer_risPhaseOpt {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsMinOn (risMajorizer sys W F₁ F₂ lam θ) {θ' | IsUnitModulusRIS θ'}
      (risPhaseOpt sys W F₁ F₂ lam θ) := by
  intro θ' hθ'
  change risMajorizer sys W F₁ F₂ lam θ (risPhaseOpt sys W F₁ F₂ lam θ) ≤
    risMajorizer sys W F₁ F₂ lam θ θ'
  rw [risMajorizer_def, risMajorizer_def, flatPhase_risPhaseOpt]
  refine add_le_add_left ?_ (‖W‖ ^ 2)
  exact Optimization.isMinOn_unitTorusQuadMajorizer_mmStep
    (risQuadMatrix_posSemidef sys F₁ F₂).isHermitian (risLinearVec sys W F₁ F₂) lam
    (flatPhase θ) ((flatPhase_mem_unitTorus_iff θ').mpr hθ')

/-- Monotone descent of the RIS subproblem objective under `risPhaseOpt` whenever
$\lambda I - \Omega \succeq 0$ and `IsUnitModulusRIS θ`. -/
theorem risSubproblemObj_risPhaseOpt_le {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) {lam : ℝ}
    (hlam : ((lam : ℂ) • 1 - risQuadMatrix sys F₁ F₂).PosSemidef)
    {θ : ∀ i : Fin L, Fin (m i) → ℂ} (hθ : IsUnitModulusRIS θ) :
    ‖F₂ * sys.effectiveChannel (risPhaseOpt sys W F₁ F₂ lam θ) * F₁ - W‖ ^ 2 ≤
      ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 := by
  calc ‖F₂ * sys.effectiveChannel (risPhaseOpt sys W F₁ F₂ lam θ) * F₁ - W‖ ^ 2
      ≤ risMajorizer sys W F₁ F₂ lam θ (risPhaseOpt sys W F₁ F₂ lam θ) :=
        risSubproblemObj_le_majorizer sys W F₁ F₂ hlam θ
          (risPhaseOpt_isUnitModulusRIS sys W F₁ F₂ lam θ)
    _ ≤ risMajorizer sys W F₁ F₂ lam θ θ :=
        isMinOn_risMajorizer_risPhaseOpt sys W F₁ F₂ lam θ hθ
    _ = ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 :=
        risMajorizer_self sys W F₁ F₂ lam hθ

/-- Monotone descent of `airFCObj` under the RIS MM update `risPhaseOpt` whenever
$\lambda I - \Omega \succeq 0$ and `IsUnitModulusRIS θ`. -/
theorem airFCObj_risPhaseOpt_le {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) {lam : ℝ}
    (hlam : ((lam : ℂ) • 1 - risQuadMatrix sys F₁ F₂).PosSemidef)
    {θ : ∀ i : Fin L, Fin (m i) → ℂ} (hθ : IsUnitModulusRIS θ) :
    airFCObj sys W σSq F₁ F₂ (risPhaseOpt sys W F₁ F₂ lam θ) ≤
      airFCObj sys W σSq F₁ F₂ θ := by
  rw [airFCObj_def, airFCObj_def]
  exact add_le_add_left (risSubproblemObj_risPhaseOpt_le sys W F₁ F₂ hlam hθ) (σSq * ‖F₂‖ ^ 2)

/-- Monotone descent of `airFCObj` under `risPhaseOpt` using the spectral curvature bound
`risCurvatureBound sys F₁ F₂`. -/
theorem airFCObj_risPhaseOpt_spectral_le {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) {θ : ∀ i : Fin L, Fin (m i) → ℂ}
    (hθ : IsUnitModulusRIS θ) :
    airFCObj sys W σSq F₁ F₂ (risPhaseOpt sys W F₁ F₂ (risCurvatureBound sys F₁ F₂) θ) ≤
      airFCObj sys W σSq F₁ F₂ θ :=
  airFCObj_risPhaseOpt_le sys W σSq F₁ F₂
    (risCurvatureBound_posSemidef_smul_one_sub sys F₁ F₂) hθ

/-- Monotone descent of `airFCObj` under `risPhaseOpt` using the trace curvature bound
`risTraceBound sys F₁ F₂`. -/
theorem airFCObj_risPhaseOpt_trace_le {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) {θ : ∀ i : Fin L, Fin (m i) → ℂ}
    (hθ : IsUnitModulusRIS θ) :
    airFCObj sys W σSq F₁ F₂ (risPhaseOpt sys W F₁ F₂ (risTraceBound sys F₁ F₂) θ) ≤
      airFCObj sys W σSq F₁ F₂ θ :=
  airFCObj_risPhaseOpt_le sys W σSq F₁ F₂
    (risTraceBound_posSemidef_smul_one_sub sys F₁ F₂) hθ

end RISPhaseUpdate

end Papers.arxiv_2505_01170
