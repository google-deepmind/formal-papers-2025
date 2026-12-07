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
public import Papers.arxiv_2505_01170.ProblemFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transmit Precoder Optimization Subproblem (Section III.1)

Formalization in Lean with standard Lean axioms of the transmit precoder (`F₁`) subproblem for
the over-the-air multi-RIS imitation error minimization problem `(P1)`, using the Frobenius-ball
Tikhonov and spectral theory from `PaperLib.Optimization.FrobeniusLeastSquares`:

1. **Lagrangian and regularized candidate**:
   - `precoderLagrangian`, `precoderLagrangian_def`, `precoderLagrangian_apply`,
     `precoderLagrangian_eq_agg`, `precoderLagrangian_eq_tikhonov`,
     `isMinOn_univ_precoderLagrangian_precoderCand`.
   - `precoderCand`, `precoderCand_def`, `precoderCand_apply`, `precoderCand_eq_closedForm`,
     `precoderCand_eq_pushThrough`, `precoderCand_stationary`.
2. **Spectral power formula, monotonicity, and dual upper bound**:
   - `precoderCand_norm_sq_eq_trace`, `precoderCand_norm_sq_eq_spectral`,
     `precoderCand_norm_sq_antitone`, `precoderCand_norm_sq_strictAnti`.
   - `precoderSpectralUpperBound`, `precoderSpectralUpperBound_def`,
     `precoderSpectralUpperBound_eq`, `precoderSpectralUpperBound_nonneg`,
     `precoderCand_norm_sq_le_of_upperBound`.
3. **Optimal dual multiplier and global KKT precoder solution**:
   - `precoderOptLambda`, `precoderOptLambda_def`, `precoderOptLambda_nonneg`,
     `precoderOptLambda_eq_zero_of_slack`, `precoderOptLambda_spec_active`,
     `precoderOptLambda_unique_active`.
   - `precoderOpt`, `precoderOpt_def`, `precoderOpt_norm_sq_le`,
     `precoderOpt_complementary_slackness`, `precoderOpt_kkt_cases`,
     `precoderOpt_eq_inv_of_isUnit`, `airFCFeasible_precoderOpt`,
     `isMinOn_precoderSubproblem_precoderOpt`, `eq_precoderOpt_of_isMinOn_active`,
     `airFCObj_precoderOpt_le`, `airFCObj_precoderOpt_le_of_feasible`.

## Source correspondence

- `AirFC_Conference.tex` (`arXiv:2505.01170v2`):
  - Section III.1, Eq. (8a)–(8b):
    `isMinOn_precoderSubproblem_precoderOpt`, `airFCObj_precoderOpt_le`.
  - Section III.1, Eq. (10): `precoderLagrangian`, `precoderLagrangian_eq_tikhonov`.
  - Section III.1, Eq. (11): `precoderCand`,
    `precoderCand_eq_closedForm`, `precoderCand_eq_pushThrough`.
  - Section III.1, Eq. (12)–(13): `precoderOptLambda`, `precoderOpt`,
    `precoderOpt_complementary_slackness`, `precoderOpt_kkt_cases`,
    `precoderOpt_eq_inv_of_isUnit`.
  - Section III.1, Eq. (14)–(16):
    `precoderCand_norm_sq_eq_trace`, `precoderCand_norm_sq_eq_spectral`,
    `precoderCand_norm_sq_strictAnti`, `precoderSpectralUpperBound`,
    `precoderSpectralUpperBound_eq`, `precoderOptLambda_spec_active`.

## Formalization Notes

- Section III.1, Eq. (13) writes `((Υᴴ * Υ)⁻¹ * Υᴴ * W)` inside the slackness test and uses
  strict inequality `< Pmax`; this implicitly assumes `Υᴴ * Υ` is invertible and omits the
  boundary `‖Υ.pinv * W‖_F^2 = Pmax`. Using the Moore–Penrose pseudoinverse `Υ.pinv * W` and
  `≤ Pmax` in `precoderOptLambda` and `precoderOpt` handles both singular and boundary cases
  and agrees with `(Υᴴ * Υ)⁻¹ * Υᴴ * W` whenever `IsUnit (Υᴴ * Υ)`
  (`precoderOpt_eq_inv_of_isUnit`).
-/

public section

namespace Papers.arxiv_2505_01170

open Matrix PaperLib Set
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_unitary_conjTranspose_mul {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖(U : Matrix (Fin N) (Fin N) ℂ)ᴴ * M‖ ^ 2 = ‖M‖ ^ 2 := by
  have hsq (B : Matrix (Fin N) (Fin N) ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  apply Complex.ofReal_injective
  rw [hsq, hsq]
  calc (((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * M)ᴴ *
          ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * M)).trace
      = (Mᴴ * ((U : Matrix (Fin N) (Fin N) ℂ) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * M)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (Mᴴ * M).trace := by rw [hU, Matrix.one_mul]

section LagrangianAndCandidate

/-! ### 1. Precoder Lagrangian and Tikhonov candidate -/

/-- Lagrangian $\mathcal{L}(F_1, \lambda) = \|\Upsilon F_1 - W\|_F^2 +
\lambda (\|F_1\|_F^2 - P_{\max})$ for the transmit precoder subproblem with effective channel
$\Upsilon = F_2 \hat{H} \Theta \bar{H}$. -/
noncomputable def precoderLagrangian {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ) : ℝ :=
  ‖precoderUpsilon sys F₂ θ * F₁ - W‖ ^ 2 + lam * (‖F₁‖ ^ 2 - Pmax)

/-- Definitional equation for `precoderLagrangian`. -/
theorem precoderLagrangian_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderLagrangian sys W Pmax F₂ θ =
      fun F₁ lam => ‖precoderUpsilon sys F₂ θ * F₁ - W‖ ^ 2 + lam * (‖F₁‖ ^ 2 - Pmax) := by
  rfl

/-- Evaluation of `precoderLagrangian`. -/
@[simp, grind =]
theorem precoderLagrangian_apply {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ) :
    precoderLagrangian sys W Pmax F₂ θ F₁ lam =
      ‖precoderUpsilon sys F₂ θ * F₁ - W‖ ^ 2 + lam * (‖F₁‖ ^ 2 - Pmax) := by
  rfl

/-- Block-concatenated form of `precoderLagrangian`. -/
theorem precoderLagrangian_eq_agg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ) :
    precoderLagrangian sys W Pmax F₂ θ F₁ lam =
      ‖F₂ * sys.aggRxChannel * risDiagMatrix θ * sys.aggTxChannel * F₁ - W‖ ^ 2 +
        lam * (‖F₁‖ ^ 2 - Pmax) := by
  rw [precoderLagrangian_apply, precoderUpsilon_eq_agg]

/-- Exact relation between `precoderLagrangian` and `Optimization.frobeniusTikhonovLeftObj`. -/
theorem precoderLagrangian_eq_tikhonov {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ) :
    precoderLagrangian sys W Pmax F₂ θ F₁ lam =
      Optimization.frobeniusTikhonovLeftObj (precoderUpsilon sys F₂ θ) W lam F₁ - lam * Pmax := by
  rw [precoderLagrangian_apply, Optimization.frobeniusTikhonovLeftObj_def]
  ring

/-- Regularized precoder candidate $(\Upsilon^H \Upsilon + \lambda I_N)^{-1} \Upsilon^H W$ for a
Lagrange multiplier `lam`. -/
noncomputable def precoderCand {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (lam : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W lam

/-- Definitional equation for `precoderCand`. -/
theorem precoderCand_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderCand sys W F₂ θ =
      fun lam => Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W lam := by
  rfl

/-- Evaluation of `precoderCand` at `lam`. -/
@[simp, grind =]
theorem precoderCand_apply {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (lam : ℝ) :
    precoderCand sys W F₂ θ lam =
      Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W lam := by
  rfl

/-- Closed-form matrix-inverse formula for `precoderCand`. -/
theorem precoderCand_eq_closedForm {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (lam : ℝ) :
    precoderCand sys W F₂ θ lam =
      ((precoderUpsilon sys F₂ θ)ᴴ * precoderUpsilon sys F₂ θ +
          (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
        (precoderUpsilon sys F₂ θ)ᴴ * W := by
  rw [precoderCand_apply, Optimization.frobeniusTikhonovLeftSol_def]

/-- Push-through formula $\Upsilon^H (\Upsilon \Upsilon^H + \lambda I_N)^{-1} W$ for
`precoderCand` when `0 < lam`. -/
theorem precoderCand_eq_pushThrough {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    precoderCand sys W F₂ θ lam =
      (precoderUpsilon sys F₂ θ)ᴴ *
        (precoderUpsilon sys F₂ θ * (precoderUpsilon sys F₂ θ)ᴴ +
          (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * W := by
  rw [precoderCand_apply]
  exact Optimization.frobeniusTikhonovLeftSol_eq_conjTranspose_mul_inv
    (precoderUpsilon sys F₂ θ) W hlam

/-- First-order stationarity equation satisfied by `precoderCand` for `0 < lam`. -/
theorem precoderCand_stationary {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ((precoderUpsilon sys F₂ θ)ᴴ * precoderUpsilon sys F₂ θ +
        (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * precoderCand sys W F₂ θ lam =
      (precoderUpsilon sys F₂ θ)ᴴ * W := by
  rw [precoderCand_apply]
  exact Optimization.stationary_eq_frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W hlam

/-- Global unconstrained optimality of `precoderCand` for `precoderLagrangian` when `0 < lam`. -/
theorem isMinOn_univ_precoderLagrangian_precoderCand {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) {lam : ℝ}
    (hlam : 0 < lam) :
    IsMinOn (fun F₁ => precoderLagrangian sys W Pmax F₂ θ F₁ lam) Set.univ
      (precoderCand sys W F₂ θ lam) := by
  intro F₁ _
  change precoderLagrangian sys W Pmax F₂ θ (precoderCand sys W F₂ θ lam) lam ≤
    precoderLagrangian sys W Pmax F₂ θ F₁ lam
  rw [precoderLagrangian_eq_tikhonov, precoderLagrangian_eq_tikhonov, precoderCand_apply]
  have hle := Optimization.isMinOn_univ_frobeniusTikhonovLeftSol
    (precoderUpsilon sys F₂ θ) W hlam (Set.mem_univ F₁)
  change Optimization.frobeniusTikhonovLeftObj (precoderUpsilon sys F₂ θ) W lam
      (Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W lam) ≤
    Optimization.frobeniusTikhonovLeftObj (precoderUpsilon sys F₂ θ) W lam F₁ at hle
  linarith

end LagrangianAndCandidate

section SpectralAndUpperBound

/-! ### 2. Spectral power formula, monotonicity, and dual upper bound -/

/-- Spectral sum formula for `‖precoderCand sys W F₂ θ lam‖_F^2` when `0 < lam`. -/
theorem precoderCand_norm_sq_eq_spectral {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    let Υ := precoderUpsilon sys F₂ θ
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvalues
    ‖precoderCand sys W F₂ θ lam‖ ^ 2 =
      ∑ i : Fin N, RCLike.re ((Uᴴ * Υᴴ * W * Wᴴ * Υ * U) i i) / (σ i + lam) ^ 2 := by
  rw [precoderCand_apply]
  exact Optimization.frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum_re
    (precoderUpsilon sys F₂ θ) W hlam

/-- Trace form of `‖precoderCand sys W F₂ θ lam‖_F^2` using the eigenvalue matrix $\Sigma$ of
$\Upsilon^H \Upsilon$ when `0 < lam`. -/
theorem precoderCand_norm_sq_eq_trace {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) {lam : ℝ} (hlam : 0 < lam) :
    let Υ := precoderUpsilon sys F₂ θ
    let U : Matrix (Fin N) (Fin N) ℂ :=
      (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvalues
    let SigmaMat : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i => (σ i : ℂ)
    ‖precoderCand sys W F₂ θ lam‖ ^ 2 =
      RCLike.re
        (((SigmaMat + (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ ^ 2 *
          (Uᴴ * Υᴴ * W * Wᴴ * Υ * U)).trace) := by
  intro Υ U σ SigmaMat
  have hshift : SigmaMat + (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun i => ((σ i + lam : ℝ) : ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [SigmaMat, Complex.ofReal_add]
    · simp [SigmaMat, hij]
  have hinv : (SigmaMat + (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      Matrix.diagonal fun i => (((σ i + lam : ℝ) : ℂ))⁻¹ := by
    rw [hshift]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ ?_)
    have hpos : 0 < σ i + lam :=
      add_pos_of_nonneg_of_pos (Matrix.eigenvalues_conjTranspose_mul_self_nonneg Υ i) hlam
    exact_mod_cast hpos.ne'
  have hsq : (SigmaMat + (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ ^ 2 =
      Matrix.diagonal fun i => (((((σ i + lam) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    rw [sq, hinv, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rw [← sq, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow]
  rw [precoderCand_norm_sq_eq_spectral sys W F₂ θ hlam, hsq, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, inv_mul_eq_div]
  rfl

/-- Monotone decreasing property of `lam ↦ ‖precoderCand sys W F₂ θ lam‖_F^2` on `Set.Ioi 0`. -/
theorem precoderCand_norm_sq_antitone {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    AntitoneOn (fun lam : ℝ => ‖precoderCand sys W F₂ θ lam‖ ^ 2) (Set.Ioi 0) := by
  simpa only [precoderCand_apply] using
    Optimization.antitoneOn_frobeniusTikhonovLeftSol_norm_sq (precoderUpsilon sys F₂ θ) W

/-- Strict decreasing property of `lam ↦ ‖precoderCand sys W F₂ θ lam‖_F^2` on `Set.Ioi 0`
whenever `Υᴴ * W ≠ 0`. -/
theorem precoderCand_norm_sq_strictAnti {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hΥW : (precoderUpsilon sys F₂ θ)ᴴ * W ≠ 0) :
    StrictAntiOn (fun lam : ℝ => ‖precoderCand sys W F₂ θ lam‖ ^ 2) (Set.Ioi 0) := by
  simpa only [precoderCand_apply] using
    Optimization.strictAntiOn_frobeniusTikhonovLeftSol_norm_sq (precoderUpsilon sys F₂ θ) W hΥW

/-- Spectral upper bound $\lambda^{\mathrm{up}}$ for bisection search of the transmit-power
Lagrange multiplier. -/
noncomputable def precoderSpectralUpperBound {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) : ℝ :=
  let Υ := precoderUpsilon sys F₂ θ
  let U : Matrix (Fin N) (Fin N) ℂ :=
    (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvectorUnitary
  √((∑ i : Fin N, RCLike.re ((Uᴴ * Υᴴ * W * Wᴴ * Υ * U) i i)) / Pmax)

/-- Definitional equation for `precoderSpectralUpperBound`. -/
theorem precoderSpectralUpperBound_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderSpectralUpperBound sys W Pmax F₂ θ =
      let Υ := precoderUpsilon sys F₂ θ
      let U : Matrix (Fin N) (Fin N) ℂ :=
        (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvectorUnitary
      √((∑ i : Fin N, RCLike.re ((Uᴴ * Υᴴ * W * Wᴴ * Υ * U) i i)) / Pmax) := by
  rfl

/-- Exact norm-based formula `√(‖Υᴴ * W‖_F^2 / Pmax)` for `precoderSpectralUpperBound`. -/
theorem precoderSpectralUpperBound_eq {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderSpectralUpperBound sys W Pmax F₂ θ =
      √(‖(precoderUpsilon sys F₂ θ)ᴴ * W‖ ^ 2 / Pmax) := by
  rw [precoderSpectralUpperBound_def]
  dsimp only
  set Υ := precoderUpsilon sys F₂ θ
  set U := (Matrix.isHermitian_conjTranspose_mul_self Υ).eigenvectorUnitary
  have hsum :
      (∑ i : Fin N, RCLike.re (((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Υᴴ * W * Wᴴ * Υ *
        (U : Matrix (Fin N) (Fin N) ℂ)) i i)) = ‖Υᴴ * W‖ ^ 2 := by
    have hdiag : ∀ i : Fin N,
        RCLike.re (((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Υᴴ * W * Wᴴ * Υ *
          (U : Matrix (Fin N) (Fin N) ℂ)) i i) =
          ∑ j : Fin N, ‖((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Υᴴ * W) i j‖ ^ 2 := fun i =>
      (Optimization.spectralWeight_eq_re_diag Υ W i).symm
    simp_rw [hdiag]
    calc ∑ i : Fin N, ∑ j : Fin N, ‖((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * Υᴴ * W) i j‖ ^ 2
        = ‖(U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Υᴴ * W)‖ ^ 2 := by
            rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
            simp only [Complex.normSq_eq_norm_sq, Matrix.mul_assoc]
      _ = ‖Υᴴ * W‖ ^ 2 := frobenius_norm_sq_unitary_conjTranspose_mul U (Υᴴ * W)
  rw [hsum]

/-- Nonnegativity of `precoderSpectralUpperBound`. -/
theorem precoderSpectralUpperBound_nonneg {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    0 ≤ precoderSpectralUpperBound sys W Pmax F₂ θ := by
  rw [precoderSpectralUpperBound_eq]
  exact Real.sqrt_nonneg _

/-- Any positive multiplier `lam ≥ precoderSpectralUpperBound sys W Pmax F₂ θ` renders the
candidate precoder power at most `Pmax`. -/
theorem precoderCand_norm_sq_le_of_upperBound {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {Pmax lam : ℝ}
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (hP : 0 < Pmax) (hbound : precoderSpectralUpperBound sys W Pmax F₂ θ ≤ lam)
    (hlam : 0 < lam) :
    ‖precoderCand sys W F₂ θ lam‖ ^ 2 ≤ Pmax := by
  rw [precoderSpectralUpperBound_eq] at hbound
  rw [precoderCand_apply]
  exact Optimization.frobeniusTikhonovLeftSol_norm_sq_le_of_upperBound
    (precoderUpsilon sys F₂ θ) W hP hbound hlam

end SpectralAndUpperBound

section OptimalPrecoder

/-! ### 3. Optimal Lagrange multiplier and global KKT precoder solution -/

/-- Optimal KKT Lagrange multiplier `lam^opt ≥ 0` for the transmit power constraint
`‖F₁‖_F^2 ≤ Pmax`. -/
noncomputable def precoderOptLambda {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : ℝ :=
  if h : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax then 0
  else if hP : 0 < Pmax then
    Classical.choose
      (Optimization.existsUnique_pos_multiplier_frobeniusBall
        (precoderUpsilon sys F₂ θ) W hP (lt_of_not_ge h)).exists
  else 0

/-- Definitional equation for `precoderOptLambda`. -/
theorem precoderOptLambda_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderOptLambda sys W Pmax F₂ θ =
      if h : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax then 0
      else if hP : 0 < Pmax then
        Classical.choose
          (Optimization.existsUnique_pos_multiplier_frobeniusBall
            (precoderUpsilon sys F₂ θ) W hP (lt_of_not_ge h)).exists
      else 0 := by
  rfl

/-- Nonnegativity of `precoderOptLambda`. -/
theorem precoderOptLambda_nonneg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    0 ≤ precoderOptLambda sys W Pmax F₂ θ := by
  rw [precoderOptLambda_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (Classical.choose_spec
      (Optimization.existsUnique_pos_multiplier_frobeniusBall
        (precoderUpsilon sys F₂ θ) W h2 (lt_of_not_ge h1)).exists).1.le
  · exact le_rfl

/-- In the slack power regime `‖Υ.pinv * W‖_F^2 ≤ Pmax`, `precoderOptLambda = 0`. -/
theorem precoderOptLambda_eq_zero_of_slack {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ}
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (h : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax) :
    precoderOptLambda sys W Pmax F₂ θ = 0 := by
  rw [precoderOptLambda_def]
  simp [h]

/-- In the active power regime `0 < Pmax < ‖Υ.pinv * W‖_F^2`, `precoderOptLambda` lies in
`(0, precoderSpectralUpperBound]` and saturates the transmit power constraint. -/
theorem precoderOptLambda_spec_active {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax)
    (hact : Pmax < ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2) :
    0 < precoderOptLambda sys W Pmax F₂ θ ∧
      precoderOptLambda sys W Pmax F₂ θ ≤ precoderSpectralUpperBound sys W Pmax F₂ θ ∧
      ‖precoderCand sys W F₂ θ (precoderOptLambda sys W Pmax F₂ θ)‖ ^ 2 = Pmax := by
  have hnotle : ¬ ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax := not_le_of_gt hact
  have huniq := Optimization.existsUnique_pos_multiplier_frobeniusBall
    (precoderUpsilon sys F₂ θ) W hP (lt_of_not_ge hnotle)
  have hlam : precoderOptLambda sys W Pmax F₂ θ = Classical.choose huniq.exists := by
    rw [precoderOptLambda_def]
    simp [hnotle, hP]
  have hspec := Classical.choose_spec huniq.exists
  obtain ⟨lam', ⟨hlam'_Ioc, hlam'_eq⟩, _⟩ :=
    Optimization.existsUnique_multiplier_frobeniusBall (precoderUpsilon sys F₂ θ) W hP hact
  have hEq : Classical.choose huniq.exists = lam' :=
    huniq.unique hspec ⟨hlam'_Ioc.1, hlam'_eq⟩
  refine ⟨hlam ▸ hspec.1, ?_, ?_⟩
  · rw [hlam, hEq, precoderSpectralUpperBound_eq]
    exact hlam'_Ioc.2
  · rw [precoderCand_apply, hlam]
    exact hspec.2

/-- Uniqueness of the positive multiplier in the active power regime
`0 < Pmax < ‖Υ.pinv * W‖_F^2`. -/
theorem precoderOptLambda_unique_active {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {Pmax lam : ℝ}
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (hP : 0 < Pmax) (hact : Pmax < ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2)
    (hlam : 0 < lam) (hnorm : ‖precoderCand sys W F₂ θ lam‖ ^ 2 = Pmax) :
    lam = precoderOptLambda sys W Pmax F₂ θ := by
  have huniq := Optimization.existsUnique_pos_multiplier_frobeniusBall
    (precoderUpsilon sys F₂ θ) W hP hact
  have hact' := precoderOptLambda_spec_active sys W F₂ θ hP hact
  rw [precoderCand_apply] at hnorm
  have hnorm' : ‖Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W
      (precoderOptLambda sys W Pmax F₂ θ)‖ ^ 2 = Pmax := by
    rw [← precoderCand_apply]
    exact hact'.2.2
  exact huniq.unique ⟨hlam, hnorm⟩ ⟨hact'.1, hnorm'⟩

/-- Optimal transmit precoder `F₁^opt` for the transmit-power-constrained subproblem. -/
noncomputable def precoderOpt {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax then
    (precoderUpsilon sys F₂ θ).pinv * W
  else
    Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W
      (precoderOptLambda sys W Pmax F₂ θ)

/-- Definitional equation for `precoderOpt`. -/
theorem precoderOpt_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderOpt sys W Pmax F₂ θ =
      if ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax then
        (precoderUpsilon sys F₂ θ).pinv * W
      else
        Optimization.frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W
          (precoderOptLambda sys W Pmax F₂ θ) := by
  rfl

/-- In the slack regime, `precoderOpt` equals `Υ.pinv * W`. -/
theorem precoderOpt_eq_pinv_of_slack {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (h : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax) :
    precoderOpt sys W Pmax F₂ θ = (precoderUpsilon sys F₂ θ).pinv * W := by
  rw [precoderOpt_def, ite_eq_left_iff.mpr fun hnot => absurd h hnot]

/-- In the active regime, `precoderOpt` equals `precoderCand` at `precoderOptLambda`. -/
theorem precoderOpt_eq_cand_of_active {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (hact : Pmax < ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2) :
    precoderOpt sys W Pmax F₂ θ =
      precoderCand sys W F₂ θ (precoderOptLambda sys W Pmax F₂ θ) := by
  rw [precoderOpt_def, precoderCand_apply]
  split_ifs with hle
  · exact absurd hle (not_le_of_gt hact)
  · rfl

/-- Primal transmit power feasibility `‖precoderOpt‖_F^2 ≤ Pmax` for `0 < Pmax`. -/
theorem precoderOpt_norm_sq_le {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax) :
    ‖precoderOpt sys W Pmax F₂ θ‖ ^ 2 ≤ Pmax := by
  rw [precoderOpt_def]
  split_ifs with hle
  · exact hle
  · have hspec := precoderOptLambda_spec_active sys W F₂ θ hP (lt_of_not_ge hle)
    rw [precoderCand_apply] at hspec
    exact hspec.2.2.le

/-- Complementary slackness condition `lam^opt * (‖F₁^opt‖_F^2 - Pmax) = 0` for `0 < Pmax`. -/
theorem precoderOpt_complementary_slackness {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ}
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax) :
    precoderOptLambda sys W Pmax F₂ θ * (‖precoderOpt sys W Pmax F₂ θ‖ ^ 2 - Pmax) = 0 := by
  by_cases hle : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax
  · rw [precoderOptLambda_eq_zero_of_slack sys W F₂ θ hle, zero_mul]
  · have hact := lt_of_not_ge hle
    have hspec := precoderOptLambda_spec_active sys W F₂ θ hP hact
    rw [precoderOpt_eq_cand_of_active sys W F₂ θ hact, hspec.2.2, sub_self, mul_zero]

/-- Two-regime KKT dichotomy for `(precoderOpt, precoderOptLambda)` when `0 < Pmax`: either
`lam^opt = 0` and `‖F₁^opt‖_F^2 ≤ Pmax`, or `lam^opt > 0` and `‖F₁^opt‖_F^2 = Pmax`. -/
theorem precoderOpt_kkt_cases {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax) :
    (precoderOptLambda sys W Pmax F₂ θ = 0 ∧ ‖precoderOpt sys W Pmax F₂ θ‖ ^ 2 ≤ Pmax) ∨
      (0 < precoderOptLambda sys W Pmax F₂ θ ∧ ‖precoderOpt sys W Pmax F₂ θ‖ ^ 2 = Pmax) := by
  by_cases hle : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax
  · exact Or.inl ⟨precoderOptLambda_eq_zero_of_slack sys W F₂ θ hle,
      precoderOpt_norm_sq_le sys W F₂ θ hP⟩
  · have hact := lt_of_not_ge hle
    have hspec := precoderOptLambda_spec_active sys W F₂ θ hP hact
    refine Or.inr ⟨hspec.1, ?_⟩
    rw [precoderOpt_eq_cand_of_active sys W F₂ θ hact]
    exact hspec.2.2

/-- Nonsingular slack closed form: when `Υᴴ * Υ` is invertible and
`‖(Υᴴ * Υ)⁻¹ * Υᴴ * W‖_F^2 ≤ Pmax`, `precoderOpt = (Υᴴ * Υ)⁻¹ * Υᴴ * W`. -/
theorem precoderOpt_eq_inv_of_isUnit {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (hU : IsUnit ((precoderUpsilon sys F₂ θ)ᴴ * precoderUpsilon sys F₂ θ))
    (hle : ‖((precoderUpsilon sys F₂ θ)ᴴ * precoderUpsilon sys F₂ θ)⁻¹ *
      (precoderUpsilon sys F₂ θ)ᴴ * W‖ ^ 2 ≤ Pmax) :
    precoderOpt sys W Pmax F₂ θ =
      ((precoderUpsilon sys F₂ θ)ᴴ * precoderUpsilon sys F₂ θ)⁻¹ *
        (precoderUpsilon sys F₂ θ)ᴴ * W := by
  have hpinv := Optimization.pinv_mul_eq_inv_conjTranspose_mul (precoderUpsilon sys F₂ θ) W hU
  rw [precoderOpt_eq_pinv_of_slack sys W F₂ θ (hpinv ▸ hle), hpinv]

/-- Feasibility of `(precoderOpt, θ)` for `(P1)` whenever `0 < Pmax` and `IsUnitModulusRIS θ`. -/
theorem airFCFeasible_precoderOpt {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {Pmax : ℝ} (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax) (hθ : IsUnitModulusRIS θ) :
    AirFCFeasible Pmax (precoderOpt sys W Pmax F₂ θ) θ :=
  (airFCFeasible_iff _ _ _).mpr ⟨precoderOpt_norm_sq_le sys W F₂ θ hP, hθ⟩

/-- Global optimality of `precoderOpt` for the transmit precoder subproblem on
`{F₁ | ‖F₁‖_F^2 ≤ Pmax}` when `0 < Pmax`, covering both slack and active regimes. -/
theorem isMinOn_precoderSubproblem_precoderOpt {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) {Pmax : ℝ}
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax) :
    IsMinOn (fun F₁ => airFCObj sys W σSq F₁ F₂ θ) {F₁ | ‖F₁‖ ^ 2 ≤ Pmax}
      (precoderOpt sys W Pmax F₂ θ) := by
  intro F₁ hF₁
  change airFCObj sys W σSq (precoderOpt sys W Pmax F₂ θ) F₂ θ ≤ airFCObj sys W σSq F₁ F₂ θ
  rw [airFCObj_eq_precoderObj, airFCObj_eq_precoderObj]
  have hls : ‖precoderUpsilon sys F₂ θ * precoderOpt sys W Pmax F₂ θ - W‖ ^ 2 ≤
      ‖precoderUpsilon sys F₂ θ * F₁ - W‖ ^ 2 := by
    by_cases hle : ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2 ≤ Pmax
    · rw [precoderOpt_eq_pinv_of_slack sys W F₂ θ hle]
      exact Optimization.isMinOn_ball_pinv_mul_of_norm_sq_le (precoderUpsilon sys F₂ θ) W hle hF₁
    · have hact := lt_of_not_ge hle
      have hspec := precoderOptLambda_spec_active sys W F₂ θ hP hact
      rw [precoderOpt_eq_cand_of_active sys W F₂ θ hact, precoderCand_apply]
      rw [precoderCand_apply] at hspec
      exact Optimization.isMinOn_ball_frobeniusTikhonovLeftSol (precoderUpsilon sys F₂ θ) W
        hspec.1 hspec.2.2 hF₁
  linarith

/-- Uniqueness of the global minimizer of the transmit precoder subproblem in the active regime
`0 < Pmax < ‖Υ.pinv * W‖_F^2`. -/
theorem eq_precoderOpt_of_isMinOn_active {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) {Pmax : ℝ}
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (hP : 0 < Pmax) (hact : Pmax < ‖(precoderUpsilon sys F₂ θ).pinv * W‖ ^ 2)
    {F₁ : Matrix (Fin N) (Fin N) ℂ} (hF₁ : ‖F₁‖ ^ 2 ≤ Pmax)
    (hmin : IsMinOn (fun F => airFCObj sys W σSq F F₂ θ) {F | ‖F‖ ^ 2 ≤ Pmax} F₁) :
    F₁ = precoderOpt sys W Pmax F₂ θ := by
  have hspec := precoderOptLambda_spec_active sys W F₂ θ hP hact
  rw [precoderCand_apply] at hspec
  have hmin_ls :
      IsMinOn (fun F => ‖precoderUpsilon sys F₂ θ * F - W‖ ^ 2) {F | ‖F‖ ^ 2 ≤ Pmax} F₁ := by
    intro F hF
    have hle := hmin hF
    change airFCObj sys W σSq F₁ F₂ θ ≤ airFCObj sys W σSq F F₂ θ at hle
    rw [airFCObj_eq_precoderObj, airFCObj_eq_precoderObj] at hle
    change ‖precoderUpsilon sys F₂ θ * F₁ - W‖ ^ 2 ≤ ‖precoderUpsilon sys F₂ θ * F - W‖ ^ 2
    linarith
  rw [precoderOpt_eq_cand_of_active sys W F₂ θ hact, precoderCand_apply]
  exact Optimization.eq_frobeniusTikhonovLeftSol_of_isMinOn_ball (precoderUpsilon sys F₂ θ) W
    hspec.1 hspec.2.2 hF₁ hmin_ls

/-- Monotone descent property of the optimal precoder update for problem `(P1)`. -/
theorem airFCObj_precoderOpt_le {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) {Pmax : ℝ} (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax) (hF₁ : ‖F₁‖ ^ 2 ≤ Pmax) :
    airFCObj sys W σSq (precoderOpt sys W Pmax F₂ θ) F₂ θ ≤ airFCObj sys W σSq F₁ F₂ θ :=
  isMinOn_precoderSubproblem_precoderOpt sys W σSq F₂ θ hP hF₁

/-- Descent property of `precoderOpt` from any feasible `(F₁, θ)`. -/
theorem airFCObj_precoderOpt_le_of_feasible {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) {Pmax : ℝ}
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) (hP : 0 < Pmax)
    (hfeas : AirFCFeasible Pmax F₁ θ) :
    airFCObj sys W σSq (precoderOpt sys W Pmax F₂ θ) F₂ θ ≤ airFCObj sys W σSq F₁ F₂ θ :=
  airFCObj_precoderOpt_le sys W σSq F₁ F₂ θ hP ((airFCFeasible_iff _ _ _).mp hfeas).1

end OptimalPrecoder

end Papers.arxiv_2505_01170
