module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón, "Reciprocal
   relationship between detectability and observability in a non-uniform setting",
   arXiv:2512.13589v1, https://arxiv.org/abs/2512.13589. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13589.OutputFeedback
public import Papers.arxiv_2512_13589.Detectability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Uniform Stabilizability, Adjoint/Dual Stability, and Controllability

Formalization of Section 6.2 and Figure 1 (`JDE-observability.tex:2837-2898`) of Ignacio Huerta
and Pablo Monzón, *"Reciprocal relationship between detectability and observability in a
non-uniform setting"* (`arXiv:2512.13589v1`, `JDE-observability.tex`), proved under standard Lean
axioms:

* **Non-uniform stability equivalence counterexample and repairs**:
  - `asympStableCounterexample` is a smooth 1D system that is forward NUES (`M = e^{3/2}`,
    `\beta = 1`, `\delta = 3`) while its adjoint fails backward NUES and its dual fails forward
    NUES, showing that literal Theorem 11 (`JDE-observability.tex:2777-2785`) fails without a
    spectral-gap or target-time hypothesis.
  - Spectral-gap (`\delta < \beta`) repairs: `isNUESBackwardNonnegWith_adjoint_of_lt`,
    `isNUESBackward_adjoint_of_lt`, `isNUESForwardWith_of_adjoint_backward_of_lt`,
    `isNUESForward_of_adjoint_backward_of_lt`, `isNUESForwardWith_dual_of_lt`,
    `isNUESForwardWith_of_dual_of_lt`, `isNUESBackwardNonnegWith_dual_of_lt`, and
    `isNUESBackward_dual_of_lt`.
  - Unconditional three-way equivalences for target-time NUES
    (`estabilidadOriginalAdjunto_target`, pairing `IsNUESTargetForward V`,
    `IsNUESBackward (adjointMatrix V)`, and `IsNUESForward (dualMatrix V)`) and uniform
    exponential stability (`estabilidadOriginalAdjunto_uniform`).
* **Liouville obstruction and non-vacuous stabilizability-to-controllability theorem**:
  - `not_joint_nues_backward_nuestab_exp_decay` and `teo_teorema_algo_vacuous` show that on
    `[Nonempty n]`, backward NUES (`\mu < \alpha`) together with exponential gain decay
    `\ell_c > \beta_c` (Eq. (6.9), `JDE-observability.tex:2808-2811`) are jointly contradictory
    via Liouville's determinant formula.
  - `fig1_step1_dual_stability` and `fig1_step2_dual_nuco` formalize the Figure 1
    (`JDE-observability.tex:2837-2898`) diagram steps.
  - `nucc_of_nuestab_exp_bound` proves `IsNUCC A B` directly via the transposed Duhamel identity
    for arbitrary real feedback growth/decay rate `\lambda \in \mathbb{R}`, specializing to
    `teo_teorema_algo`.
* **Genuine `Fin 2` witness**: `fin_two_nuestab_implies_nucc_witness` instantiates all
  hypotheses on $A(t) = (4 - t \sin t) I_2$, $B(t) = I_2$, $F(t) = 8 I_2$ (`\lambda = 0`).

## Main declarations

* `asympStableCounterexample`, `isNUESForward_asympStableCounterexample`,
  `not_isNUESBackward_adjoint_asympStableCounterexample`,
  `not_isNUESForward_dual_asympStableCounterexample`: forward-NUES counterexample.
* `isNUESBackwardNonnegWith_adjoint_of_lt`, `isNUESBackward_adjoint_of_lt`,
  `isNUESForwardWith_of_adjoint_backward_of_lt`, `isNUESForward_of_adjoint_backward_of_lt`,
  `isNUESForwardWith_dual_of_lt`, `isNUESForwardWith_of_dual_of_lt`,
  `isNUESBackwardNonnegWith_dual_of_lt`, `isNUESBackward_dual_of_lt`: spectral-gap repairs.
* `IsNUESTargetForwardWith`, `IsNUESTargetForward`, `IsUESWith`, `IsUES`,
  `estabilidadOriginalAdjunto_target`, `estabilidadOriginalAdjunto_uniform`: target-time and UES
  three-way equivalences.
* `not_joint_nues_backward_nuestab_exp_decay`, `teo_teorema_algo_vacuous`,
  `fig1_step1_dual_stability`, `fig1_step2_dual_nuco`, `nucc_of_nuestab_exp_bound`,
  `teo_teorema_algo`, `fin_two_nuestab_implies_nucc_witness`: Liouville obstruction, diagram
  steps, sharp direct stabilizability-to-controllability theorem, and non-vacuous `Fin 2` witness.
-/

public section
namespace Papers.arxiv_2512_13589
open Set MeasureTheory intervalIntegral Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Real RealInnerProductSpace

local notation "Mat[" m "," n "]" => Matrix m n ℝ
local notation "EucS[" n "]" => EuclideanSpace ℝ n
local notation "Euc[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) M
local notation "Φ[" A "," t "," s "]" => transitionMatrix A t s
local notation "W[" A "," B "," a "," b "]" => controllabilityGramianW A B a b

section Helpers

private theorem norm_one_eq_one_st {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Mat[n,n])‖ = 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := ℝ) 1]
  have hid : Euc[(1 : Mat[n,n])] = ContinuousLinearMap.id ℝ EucS[n] := by ext v i; simp
  rw [hid, ContinuousLinearMap.norm_id]

private theorem abs_le_abs_add_Icc {t s σ : ℝ} (hs : s ∈ Icc t (t + σ)) :
    |s| ≤ |t| + σ := by
  have hst : |s - t| ≤ σ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
  calc |s| = |t + (s - t)| := by ring_nf
    _ ≤ |t| + |s - t| := abs_add_le _ _
    _ ≤ |t| + σ := by linarith

private theorem hasNonUniformBoundedGrowthWith_dualMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Mat[n,n]} (hA : Continuous A) {K₀ a ε : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε) :
    HasNonUniformBoundedGrowthWith (dualMatrix A) K₀ (a + ε) ε := by
  rw [hasNonUniformBoundedGrowthWith_iff] at hBG ⊢; obtain ⟨hK₀, ha, hε, hΦ⟩ := hBG
  refine ⟨hK₀, add_pos ha hε, hε, fun r τ ↦ ?_⟩
  rw [transitionMatrix_dualMatrix hA r τ, norm_transpose]
  have hle : |r| ≤ |τ| + |r - τ| := by simpa only [add_sub_cancel] using abs_add_le τ (r - τ)
  calc ‖Φ[A,-τ,-r]‖ ≤ K₀ * exp (ε * |-r|) * exp (a * |-τ - -r|) := hΦ (-τ) (-r)
    _ = K₀ * exp (ε * |r|) * exp (a * |r - τ|) := by
        rw [abs_neg, show (-τ : ℝ) - -r = r - τ by ring]
    _ ≤ K₀ * exp (ε * (|τ| + |r - τ|)) * exp (a * |r - τ|) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hε.le)) hK₀.le)
        (exp_pos _).le
    _ = K₀ * exp (ε * |τ|) * exp ((a + ε) * |r - τ|) := by
        rw [mul_add, exp_add, show K₀ * (exp (ε * |τ|) * exp (ε * |r - τ|)) * exp (a * |r - τ|) =
          K₀ * exp (ε * |τ|) * (exp (ε * |r - τ|) * exp (a * |r - τ|)) by ring, ← exp_add]
        congr 2; ring

end Helpers

section StabilityEquivalence

section Counterexample

/-- Smooth 1D matrix path separating forward NUES from backward NUES of its adjoint and
forward NUES of its dual. -/
@[nolint defsWithUnderscore]
noncomputable def asympStableCounterexample (t : ℝ) : Mat[Fin 1,Fin 1] :=
  Matrix.of fun _ _ ↦ 1 / 2 - 3 * t / (2 * sqrt (t ^ 2 + 1))

/-- Definitional expansion of `asympStableCounterexample`. -/
theorem asympStableCounterexample_def :
    asympStableCounterexample =
      fun t ↦ Matrix.of fun _ _ : Fin 1 ↦ 1 / 2 - 3 * t / (2 * sqrt (t ^ 2 + 1)) := by
  rfl

/-- Entrywise evaluation of `asympStableCounterexample`. -/
@[simp] theorem asympStableCounterexample_apply (t : ℝ) (i j : Fin 1) :
    asympStableCounterexample t i j = 1 / 2 - 3 * t / (2 * sqrt (t ^ 2 + 1)) := by rfl

/-- Continuity of `asympStableCounterexample`. -/
theorem continuous_asympStableCounterexample : Continuous asympStableCounterexample := by
  rw [asympStableCounterexample_def]
  refine continuous_matrix fun _ _ ↦ continuous_const.sub ?_
  refine Continuous.div (continuous_const.mul continuous_id)
    (continuous_const.mul ((continuous_pow 2 |>.add continuous_const).sqrt)) fun t ↦ ?_
  have hpos : 0 < sqrt (t ^ 2 + 1) := sqrt_pos.mpr (by positivity)
  linarith

/-- Closed-form transition matrix of `asympStableCounterexample`. -/
theorem transitionMatrix_asympStableCounterexample (t s : ℝ) :
    Φ[asympStableCounterexample,t,s] =
      exp ((t - s) / 2 - 3 / 2 * (sqrt (t ^ 2 + 1) - sqrt (s ^ 2 + 1))) •
        (1 : Mat[Fin 1,Fin 1]) := by
  let f : ℝ → ℝ := fun r ↦ r / 2 - 3 / 2 * sqrt (r ^ 2 + 1)
  have hf : ∀ r, HasDerivAt f (1 / 2 - 3 * r / (2 * sqrt (r ^ 2 + 1))) r := fun r ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (1 : ℝ))
    have hrt : HasDerivAt (fun x : ℝ ↦ sqrt (x ^ 2 + 1))
        (2 * r / (2 * sqrt (r ^ 2 + 1))) r :=
      hsq.sqrt (by positivity)
    have h1 := ((hasDerivAt_id r).div_const 2).sub (hrt.const_mul (3 / 2 : ℝ))
    refine h1.congr_deriv ?_
    have hpos : sqrt (r ^ 2 + 1) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpos]
  let Y : ℝ → Mat[Fin 1,Fin 1] := fun r ↦ exp (f r) • (1 : Mat[Fin 1,Fin 1])
  have hY : ∀ r, HasDerivAt Y (asympStableCounterexample r * Y r) r := fun r ↦ by
    have h1 := ((Real.hasDerivAt_exp (f r)).comp r (hf r)).smul_const (1 : Mat[Fin 1,Fin 1])
    refine h1.congr_deriv ?_
    ext i j; fin_cases i; fin_cases j; simp [Y]
  have heq := eq_transitionMatrix_mul continuous_asympStableCounterexample hY t s
  have hmul := congrArg (· * (exp (-f s) • (1 : Mat[Fin 1,Fin 1]))) heq
  dsimp [Y] at hmul
  rw [smul_mul_smul, one_mul, ← exp_add,
    show f t + -f s = (t - s) / 2 - 3 / 2 * (sqrt (t ^ 2 + 1) - sqrt (s ^ 2 + 1)) by
      dsimp [f]; ring,
    Matrix.mul_assoc, smul_mul_smul, one_mul, ← exp_add, add_neg_cancel, exp_zero, one_smul,
    Matrix.mul_one] at hmul
  exact hmul.symm

/-- `asympStableCounterexample` is forward NUES with constants $(e^{3/2}, 1, 3)$. -/
theorem isNUESForwardWith_asympStableCounterexample :
    IsNUESForwardWith asympStableCounterexample (exp (3 / 2)) 1 3 := by
  rw [isNUESForwardWith_iff]
  refine ⟨one_le_exp (by norm_num), zero_lt_one, by norm_num, fun s r hsr ↦ ?_⟩
  rw [transitionMatrix_asympStableCounterexample r s, norm_smul, Real.norm_eq_abs,
    abs_of_pos (exp_pos _), norm_one_eq_one_st, mul_one]
  have hr_le : r ≤ sqrt (r ^ 2 + 1) := by
    refine le_trans (le_abs_self r) ?_
    rw [← sqrt_sq (abs_nonneg r), sq_abs]
    exact sqrt_le_sqrt (by linarith)
  have hs_le : sqrt (s ^ 2 + 1) ≤ |s| + 1 := by
    refine (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    nlinarith [abs_nonneg s]
  have hneg_s : -s ≤ |s| := neg_le_abs s
  have hexp : (r - s) / 2 - 3 / 2 * (sqrt (r ^ 2 + 1) - sqrt (s ^ 2 + 1)) ≤
      3 / 2 + 3 * |s| + (-1) * (r - s) := by linarith
  exact (exp_le_exp.mpr hexp).trans_eq (by rw [exp_add, exp_add])

/-- `asympStableCounterexample` is forward NUES. -/
theorem isNUESForward_asympStableCounterexample :
    IsNUESForward asympStableCounterexample := by
  rw [isNUESForward_iff]
  exact ⟨exp (3 / 2), 1, 3, isNUESForwardWith_asympStableCounterexample⟩

private theorem not_nues_of_asympStable_bound {M β : ℝ} (hβ : 0 < β)
    (hbd : ∀ T ≥ 0, ‖Φ[asympStableCounterexample,0,-T]‖ ≤ M * exp (-β * T)) : False := by
  have hM : 0 ≤ M := by
    have h0 := hbd 0 le_rfl
    rw [mul_zero, exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let T : ℝ := M * exp (3 / 2) / (2 + β)
  have hT : 0 ≤ T := by positivity
  have hlow : exp (2 * T - 3 / 2) ≤ ‖Φ[asympStableCounterexample,0,-T]‖ := by
    rw [transitionMatrix_asympStableCounterexample 0 (-T), norm_smul, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), norm_one_eq_one_st, mul_one]
    have hT_le : T ≤ sqrt ((-T) ^ 2 + 1) :=
      (sqrt_sq hT).symm.trans_le (sqrt_le_sqrt (by nlinarith))
    have h0 : sqrt ((0 : ℝ) ^ 2 + 1) = 1 := by norm_num
    apply exp_le_exp.mpr
    rw [h0]
    linarith
  have hmul := mul_le_mul_of_nonneg_right (hlow.trans (hbd T hT)) (exp_pos (β * T)).le
  rw [← exp_add, show 2 * T - 3 / 2 + β * T = (2 + β) * T - 3 / 2 by ring] at hmul
  have hexp_le : exp ((2 + β) * T) ≤ M * exp (3 / 2) := by
    have h2 := mul_le_mul_of_nonneg_right hmul (exp_pos (3 / 2)).le
    rw [← exp_add, show (2 + β) * T - 3 / 2 + 3 / 2 = (2 + β) * T by ring] at h2
    refine h2.trans_eq ?_
    rw [show M * exp (-β * T) * exp (β * T) * exp (3 / 2) =
      M * (exp (-β * T) * exp (β * T)) * exp (3 / 2) by ring,
      ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
  have hlin : (2 + β) * T = M * exp (3 / 2) := by
    dsimp [T]; field_simp [(by positivity : 2 + β ≠ 0)]
  linarith [Real.add_one_le_exp ((2 + β) * T)]

/-- The adjoint system of `asympStableCounterexample` is not backward NUES. -/
theorem not_isNUESBackward_adjoint_asympStableCounterexample :
    ¬ IsNUESBackward (adjointMatrix asympStableCounterexample) := by
  rw [isNUESBackward_iff]
  rintro ⟨M, β, δ, hBW⟩
  rw [isNUESBackwardWith_iff] at hBW; obtain ⟨_, hβ, _, hbd⟩ := hBW
  refine not_nues_of_asympStable_bound (M := M) hβ fun T hT ↦ ?_
  have h1 := hbd 0 (-T) (by linarith)
  rwa [transitionMatrix_adjointMatrix continuous_asympStableCounterexample (-T) 0,
    norm_transpose, abs_zero, mul_zero, exp_zero, mul_one, sub_zero, mul_neg, ← neg_mul] at h1

/-- The dual system of `asympStableCounterexample` is not forward NUES. -/
theorem not_isNUESForward_dual_asympStableCounterexample :
    ¬ IsNUESForward (dualMatrix asympStableCounterexample) := by
  rw [isNUESForward_iff]
  rintro ⟨M, β, δ, hFW⟩
  rw [isNUESForwardWith_iff] at hFW; obtain ⟨_, hβ, _, hbd⟩ := hFW
  refine not_nues_of_asympStable_bound (M := M) hβ fun T hT ↦ ?_
  have h1 := hbd 0 T hT
  rwa [transitionMatrix_dualMatrix continuous_asympStableCounterexample T 0, neg_zero,
    norm_transpose, abs_zero, mul_zero, exp_zero, mul_one, sub_zero] at h1

end Counterexample

section SpectralGapRepairs

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem transitionMatrix_eq_adjoint_transpose {V : ℝ → Mat[n,n]} (hV : Continuous V)
    (r s : ℝ) : Φ[V,r,s] = Φ[adjointMatrix V,s,r]ᵀ := by
  simpa only [adjointMatrix_adjointMatrix] using
    transitionMatrix_adjointMatrix (continuous_adjointMatrix hV) r s

private theorem transitionMatrix_eq_dual_transpose {V : ℝ → Mat[n,n]} (hV : Continuous V)
    (r s : ℝ) : Φ[V,r,s] = Φ[dualMatrix V,-s,-r]ᵀ := by
  simpa only [dualMatrix_dualMatrix, neg_neg] using
    transitionMatrix_dualMatrix (continuous_dualMatrix hV) r s

/-- Under the spectral-gap condition $\delta < \beta$, forward NUES of $V$ implies backward
NUES (with $\delta \ge 0$) for the adjoint system $V^a$ at decay rate $\beta - \delta$. -/
theorem isNUESBackwardNonnegWith_adjoint_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hFW : IsNUESForwardWith V M β δ) (hδβ : δ < β) :
    IsNUESBackwardNonnegWith (adjointMatrix V) M (β - δ) δ := by
  rw [isNUESForwardWith_iff] at hFW; obtain ⟨hM, _, hδ, hbd⟩ := hFW
  rw [isNUESBackwardNonnegWith_iff]
  refine ⟨hM, sub_pos.mpr hδβ, hδ, fun s r hrs ↦ ?_⟩
  rw [transitionMatrix_adjointMatrix hV r s, norm_transpose]
  have habs : |r| ≤ |s| + (s - r) := by
    calc |r| = |s + (r - s)| := by ring_nf
      _ ≤ |s| + |r - s| := abs_add_le _ _
      _ = |s| + (s - r) := by rw [abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
  calc ‖Φ[V,s,r]‖ ≤ M * exp (δ * |r|) * exp (-β * (s - r)) := hbd r s hrs
    _ ≤ M * exp (δ * (|s| + (s - r))) * exp (-β * (s - r)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hδ)) (by linarith)) (exp_pos _).le
    _ = M * exp (δ * |s|) * exp ((β - δ) * (r - s)) := by
        rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]; congr 2; ring

/-- Under the spectral-gap condition $\delta < \beta$, forward NUES of $V$ implies backward
NUES for the adjoint system $V^a$. -/
theorem isNUESBackward_adjoint_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hFW : IsNUESForwardWith V M β δ) (hδβ : δ < β) :
    IsNUESBackward (adjointMatrix V) :=
  (isNUESBackward_iff_exists_nonneg _).mpr
    ⟨M, β - δ, δ, isNUESBackwardNonnegWith_adjoint_of_lt hV hFW hδβ⟩

/-- Under the spectral-gap condition $\delta < \beta$, backward NUES (with $\delta \ge 0$) of
the adjoint system $V^a$ implies forward NUES of $V$ at decay rate $\beta - \delta$. -/
theorem isNUESForwardWith_of_adjoint_backward_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hBW : IsNUESBackwardNonnegWith (adjointMatrix V) M β δ) (hδβ : δ < β) :
    IsNUESForwardWith V M (β - δ) δ := by
  rw [isNUESBackwardNonnegWith_iff] at hBW; obtain ⟨hM, _, hδ, hbd⟩ := hBW
  rw [isNUESForwardWith_iff]
  refine ⟨hM, sub_pos.mpr hδβ, hδ, fun s r hsr ↦ ?_⟩
  rw [transitionMatrix_eq_adjoint_transpose hV r s, norm_transpose]
  have habs : |r| ≤ |s| + (r - s) := by
    calc |r| = |s + (r - s)| := by ring_nf
      _ ≤ |s| + |r - s| := abs_add_le _ _
      _ = |s| + (r - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
  calc ‖Φ[adjointMatrix V,s,r]‖ ≤ M * exp (δ * |r|) * exp (β * (s - r)) := hbd r s hsr
    _ ≤ M * exp (δ * (|s| + (r - s))) * exp (β * (s - r)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hδ)) (by linarith)) (exp_pos _).le
    _ = M * exp (δ * |s|) * exp (-(β - δ) * (r - s)) := by
        rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]; congr 2; ring

/-- Under the spectral-gap condition $\delta < \beta$, backward NUES (with $\delta \ge 0$) of
the adjoint system $V^a$ implies forward NUES of $V$. -/
theorem isNUESForward_of_adjoint_backward_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hBW : IsNUESBackwardNonnegWith (adjointMatrix V) M β δ) (hδβ : δ < β) :
    IsNUESForward V := by
  rw [isNUESForward_iff]
  exact ⟨M, β - δ, δ, isNUESForwardWith_of_adjoint_backward_of_lt hV hBW hδβ⟩

/-- Under the spectral-gap condition $\delta < \beta$, forward NUES of $V$ implies forward
NUES of the dual system $V^d$ at decay rate $\beta - \delta$. -/
theorem isNUESForwardWith_dual_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hFW : IsNUESForwardWith V M β δ) (hδβ : δ < β) :
    IsNUESForwardWith (dualMatrix V) M (β - δ) δ := by
  rw [isNUESForwardWith_iff] at hFW ⊢; obtain ⟨hM, _, hδ, hbd⟩ := hFW
  refine ⟨hM, sub_pos.mpr hδβ, hδ, fun s r hsr ↦ ?_⟩
  rw [transitionMatrix_dualMatrix hV r s, norm_transpose]
  have habs : |r| ≤ |s| + (r - s) := by
    calc |r| = |s + (r - s)| := by ring_nf
      _ ≤ |s| + |r - s| := abs_add_le _ _
      _ = |s| + (r - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
  calc ‖Φ[V,-s,-r]‖ ≤ M * exp (δ * |-r|) * exp (-β * (-s - -r)) :=
        hbd (-r) (-s) (neg_le_neg hsr)
    _ = M * exp (δ * |r|) * exp (-β * (r - s)) := by
        rw [abs_neg, show (-s : ℝ) - -r = r - s by ring]
    _ ≤ M * exp (δ * (|s| + (r - s))) * exp (-β * (r - s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hδ)) (by linarith)) (exp_pos _).le
    _ = M * exp (δ * |s|) * exp (-(β - δ) * (r - s)) := by
        rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]; congr 2; ring

/-- Under the spectral-gap condition $\delta < \beta$, forward NUES of the dual system $V^d$
implies forward NUES of $V$ at decay rate $\beta - \delta$. -/
theorem isNUESForwardWith_of_dual_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hFW : IsNUESForwardWith (dualMatrix V) M β δ) (hδβ : δ < β) :
    IsNUESForwardWith V M (β - δ) δ := by
  have h := isNUESForwardWith_dual_of_lt (continuous_dualMatrix hV) hFW hδβ
  rwa [dualMatrix_dualMatrix] at h

/-- Under the spectral-gap condition $\delta < \beta$, backward NUES (with $\delta \ge 0$) of
$V$ implies backward NUES (with $\delta \ge 0$) of the dual system $V^d$ at decay rate
$\beta - \delta$. -/
theorem isNUESBackwardNonnegWith_dual_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hBW : IsNUESBackwardNonnegWith V M β δ) (hδβ : δ < β) :
    IsNUESBackwardNonnegWith (dualMatrix V) M (β - δ) δ := by
  rw [isNUESBackwardNonnegWith_iff] at hBW ⊢; obtain ⟨hM, _, hδ, hbd⟩ := hBW
  refine ⟨hM, sub_pos.mpr hδβ, hδ, fun s r hrs ↦ ?_⟩
  rw [transitionMatrix_dualMatrix hV r s, norm_transpose]
  have habs : |r| ≤ |s| + (s - r) := by
    calc |r| = |s + (r - s)| := by ring_nf
      _ ≤ |s| + |r - s| := abs_add_le _ _
      _ = |s| + (s - r) := by rw [abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
  calc ‖Φ[V,-s,-r]‖ ≤ M * exp (δ * |-r|) * exp (β * (-s - -r)) :=
        hbd (-r) (-s) (neg_le_neg hrs)
    _ = M * exp (δ * |r|) * exp (β * (r - s)) := by
        rw [abs_neg, show (-s : ℝ) - -r = r - s by ring]
    _ ≤ M * exp (δ * (|s| + (s - r))) * exp (β * (r - s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hδ)) (by linarith)) (exp_pos _).le
    _ = M * exp (δ * |s|) * exp ((β - δ) * (r - s)) := by
        rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]; congr 2; ring

/-- Under the spectral-gap condition $\delta < \beta$, backward NUES (with $\delta \ge 0$) of
$V$ implies backward NUES of the dual system $V^d$. -/
theorem isNUESBackward_dual_of_lt {V : ℝ → Mat[n,n]} (hV : Continuous V)
    {M β δ : ℝ} (hBW : IsNUESBackwardNonnegWith V M β δ) (hδβ : δ < β) :
    IsNUESBackward (dualMatrix V) :=
  (isNUESBackward_iff_exists_nonneg _).mpr
    ⟨M, β - δ, δ, isNUESBackwardNonnegWith_dual_of_lt hV hBW hδβ⟩

end SpectralGapRepairs

section TargetAndUniformEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Target-time forward NUES with constants $(M, \beta, \delta)$: the non-uniformity weight
uses $|r|$ (target time) instead of $|s|$ (initial time). -/
@[nolint defsWithUnderscore]
def IsNUESTargetForwardWith (V : ℝ → Mat[n,n]) (M β δ : ℝ) : Prop :=
  1 ≤ M ∧ 0 < β ∧ 0 ≤ δ ∧ ∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ M * exp (δ * |r|) * exp (-β * (r - s))

/-- Definitional expansion of `IsNUESTargetForwardWith`. -/
theorem isNUESTargetForwardWith_def (V : ℝ → Mat[n,n]) (M β δ : ℝ) :
    IsNUESTargetForwardWith V M β δ =
      (1 ≤ M ∧ 0 < β ∧ 0 ≤ δ ∧
        ∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ M * exp (δ * |r|) * exp (-β * (r - s))) := by rfl

/-- Equational characterization of `IsNUESTargetForwardWith`. -/
@[simp] theorem isNUESTargetForwardWith_iff (V : ℝ → Mat[n,n]) (M β δ : ℝ) :
    IsNUESTargetForwardWith V M β δ ↔
      (1 ≤ M ∧ 0 < β ∧ 0 ≤ δ ∧
        ∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ M * exp (δ * |r|) * exp (-β * (r - s))) := by rfl

/-- Target-time forward NUES on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsNUESTargetForward (V : ℝ → Mat[n,n]) : Prop :=
  ∃ M β δ : ℝ, IsNUESTargetForwardWith V M β δ

/-- Definitional expansion of `IsNUESTargetForward`. -/
theorem isNUESTargetForward_def (V : ℝ → Mat[n,n]) :
    IsNUESTargetForward V = ∃ M β δ : ℝ, IsNUESTargetForwardWith V M β δ := by rfl

/-- Equational characterization of `IsNUESTargetForward`. -/
@[simp] theorem isNUESTargetForward_iff (V : ℝ → Mat[n,n]) :
    IsNUESTargetForward V ↔ ∃ M β δ : ℝ, IsNUESTargetForwardWith V M β δ := by rfl

/-- Uniform exponential stability (UES) forward with constants $(M, \beta)$. -/
@[nolint defsWithUnderscore]
def IsUESWith (V : ℝ → Mat[n,n]) (M β : ℝ) : Prop :=
  1 ≤ M ∧ 0 < β ∧ ∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ M * exp (-β * (r - s))

/-- Definitional expansion of `IsUESWith`. -/
theorem isUESWith_def (V : ℝ → Mat[n,n]) (M β : ℝ) :
    IsUESWith V M β = (1 ≤ M ∧ 0 < β ∧ ∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ M * exp (-β * (r - s))) := by
  rfl

/-- Equational characterization of `IsUESWith`. -/
@[simp] theorem isUESWith_iff (V : ℝ → Mat[n,n]) (M β : ℝ) :
    IsUESWith V M β ↔ (1 ≤ M ∧ 0 < β ∧ ∀ s r, s ≤ r → ‖Φ[V,r,s]‖ ≤ M * exp (-β * (r - s))) := by
  rfl

/-- Uniform exponential stability (UES) forward on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsUES (V : ℝ → Mat[n,n]) : Prop := ∃ M β : ℝ, IsUESWith V M β

/-- Definitional expansion of `IsUES`. -/
theorem isUES_def (V : ℝ → Mat[n,n]) : IsUES V = ∃ M β : ℝ, IsUESWith V M β := by rfl

/-- Equational characterization of `IsUES`. -/
@[simp] theorem isUES_iff (V : ℝ → Mat[n,n]) : IsUES V ↔ ∃ M β : ℝ, IsUESWith V M β := by rfl

/-- Unconditional 3-way equivalence for target-time NUES: target-time forward NUES of $V$,
backward NUES of the adjoint $V^a$, and initial-time forward NUES of the dual $V^d$ are
equivalent for all $\beta > 0$ and $\delta \ge 0$. -/
theorem estabilidadOriginalAdjunto_target {V : ℝ → Mat[n,n]} (hV : Continuous V) :
    (IsNUESTargetForward V ↔ IsNUESBackward (adjointMatrix V)) ∧
    (IsNUESTargetForward V ↔ IsNUESForward (dualMatrix V)) := by
  have h1 : IsNUESTargetForward V ↔ IsNUESBackward (adjointMatrix V) := by
    rw [isNUESTargetForward_iff, isNUESBackward_iff_exists_nonneg]
    refine exists_congr fun M ↦ exists_congr fun β ↦ exists_congr fun δ ↦ ?_
    rw [isNUESTargetForwardWith_iff, isNUESBackwardNonnegWith_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h s r hrs ↦ ?_, fun h s r hsr ↦ ?_⟩
    · rw [transitionMatrix_adjointMatrix hV r s, norm_transpose]
      simpa only [show β * (r - s) = -β * (s - r) by ring] using h r s hrs
    · rw [transitionMatrix_eq_adjoint_transpose hV r s, norm_transpose]
      simpa only [show -β * (r - s) = β * (s - r) by ring] using h r s hsr
  have h2 : IsNUESTargetForward V ↔ IsNUESForward (dualMatrix V) := by
    rw [isNUESTargetForward_iff, isNUESForward_iff]
    refine exists_congr fun M ↦ exists_congr fun β ↦ exists_congr fun δ ↦ ?_
    rw [isNUESTargetForwardWith_iff, isNUESForwardWith_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun h s r hsr ↦ ?_, fun h s r hsr ↦ ?_⟩
    · rw [transitionMatrix_dualMatrix hV r s, norm_transpose]
      simpa only [abs_neg, show (-s : ℝ) - -r = r - s by ring] using h (-r) (-s) (neg_le_neg hsr)
    · rw [transitionMatrix_eq_dual_transpose hV r s, norm_transpose]
      simpa only [abs_neg, show (-s : ℝ) - -r = r - s by ring] using h (-r) (-s) (neg_le_neg hsr)
  exact ⟨h1, h2⟩

/-- Initial-time forward NUES of $V$ is unconditionally equivalent to target-time forward NUES
of the dual system $V^d$. -/
theorem isNUESForward_iff_dual_targetForward {V : ℝ → Mat[n,n]} (hV : Continuous V) :
    IsNUESForward V ↔ IsNUESTargetForward (dualMatrix V) := by
  have h := (estabilidadOriginalAdjunto_target (continuous_dualMatrix hV)).2
  rw [dualMatrix_dualMatrix] at h; exact h.symm

/-- `asympStableCounterexample` fails target-time forward NUES while its dual satisfies it,
confirming why target-time forward NUES pairs with `IsNUESForward (dualMatrix V)` rather than
`IsNUESTargetForward (dualMatrix V)`. -/
theorem not_isNUESTargetForward_asympStableCounterexample :
    ¬ IsNUESTargetForward asympStableCounterexample := by
  rw [(estabilidadOriginalAdjunto_target continuous_asympStableCounterexample).1]
  exact not_isNUESBackward_adjoint_asympStableCounterexample

/-- The dual of `asympStableCounterexample` is target-time forward NUES. -/
theorem isNUESTargetForward_dual_asympStableCounterexample :
    IsNUESTargetForward (dualMatrix asympStableCounterexample) :=
  (isNUESForward_iff_dual_targetForward continuous_asympStableCounterexample).mp
    isNUESForward_asympStableCounterexample

/-- Unconditional 3-way equivalence for uniform exponential stability ($\delta = 0$): UES of
$V$, backward UES of $V^a$, and forward UES of $V^d$ are equivalent. -/
theorem estabilidadOriginalAdjunto_uniform {V : ℝ → Mat[n,n]} (hV : Continuous V) :
    (IsUES V ↔ ∃ M β : ℝ, IsNUESBackwardNonnegWith (adjointMatrix V) M β 0) ∧
    (IsUES V ↔ IsUES (dualMatrix V)) := by
  have h1 : IsUES V ↔ ∃ M β : ℝ, IsNUESBackwardNonnegWith (adjointMatrix V) M β 0 := by
    rw [isUES_iff]
    refine exists_congr fun M ↦ exists_congr fun β ↦ ?_
    rw [isUESWith_iff, isNUESBackwardNonnegWith_iff]
    simp only [le_refl, zero_mul, exp_zero, mul_one, true_and]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h s r hrs ↦ ?_, fun h s r hsr ↦ ?_⟩
    · rw [transitionMatrix_adjointMatrix hV r s, norm_transpose]
      simpa only [show β * (r - s) = -β * (s - r) by ring] using h r s hrs
    · rw [transitionMatrix_eq_adjoint_transpose hV r s, norm_transpose]
      simpa only [show -β * (r - s) = β * (s - r) by ring] using h r s hsr
  have h2 : IsUES V ↔ IsUES (dualMatrix V) := by
    rw [isUES_iff, isUES_iff]
    refine exists_congr fun M ↦ exists_congr fun β ↦ ?_
    rw [isUESWith_iff, isUESWith_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h s r hsr ↦ ?_, fun h s r hsr ↦ ?_⟩
    · rw [transitionMatrix_dualMatrix hV r s, norm_transpose]
      simpa only [show (-s : ℝ) - -r = r - s by ring] using h (-r) (-s) (neg_le_neg hsr)
    · rw [transitionMatrix_eq_dual_transpose hV r s, norm_transpose]
      simpa only [show (-s : ℝ) - -r = r - s by ring] using h (-r) (-s) (neg_le_neg hsr)
  exact ⟨h1, h2⟩

end TargetAndUniformEquivalence

end StabilityEquivalence

section LiouvilleAndFigureOne

/-- Liouville determinant obstruction: on any nonempty state space, backward NUES ($\mu < \alpha$)
for $A$ is incompatible with forward NUES for $A - BF$ whenever
$\|B(t)^T\| \le B_{\mathrm{bd}} e^{\beta_c |t|}$ and
$\|F(t)^T\| \le L_{\mathrm{bd}} e^{-\ell_c |t|}$ with $\beta_c < \ell_c$. -/
theorem not_joint_nues_backward_nuestab_exp_decay {n p : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype p] [DecidableEq p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F)
    {K α μ : ℝ} (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hStab : IsNUEStabWith A B F)
    {B_bd β_c L_bd ℓ_c : ℝ}
    (hB_le : ∀ t, ‖(B t)ᵀ‖ ≤ B_bd * exp (β_c * |t|))
    (hF_le : ∀ t, ‖(F t)ᵀ‖ ≤ L_bd * exp (-ℓ_c * |t|))
    (hβℓ : β_c < ℓ_c) : False := by
  have hNUED : IsNUEDWith A F B := by
    rw [isNUEDWith_iff]; rwa [isNUEStabWith_iff] at hStab
  have hF' : ∀ t, ‖F t‖ ≤ L_bd * exp ((-ℓ_c) * |t|) := fun t ↦ by
    rw [← norm_transpose]; exact hF_le t
  have hB' : ∀ t, ‖B t‖ ≤ B_bd * exp (-(-β_c) * |t|) := fun t ↦ by
    rw [← norm_transpose, neg_neg]; exact hB_le t
  exact not_joint_nues_backward_nued_exp_decay hA hF hB hBW hμα hNUED hF' hB' (by linarith)

/-- Mutually inconsistent exponential-decay stabilizability hypotheses whenever the state space
is nonempty (without needing the auxiliary
sign bounds $0 \le B_{\mathrm{bd}}, 0 \le \beta_c, 0 \le L_{\mathrm{bd}}$ or
$\alpha + \mu < \ell_c$). -/
theorem teo_teorema_algo_vacuous {n p : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype p] [DecidableEq p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F)
    {K₀ a ε K α μ B_bd β_c L_bd ℓ_c : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε)
    (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hStab : IsNUEStabWith A B F)
    (hB_le : ∀ t, ‖(B t)ᵀ‖ ≤ B_bd * exp (β_c * |t|))
    (hF_le : ∀ t, ‖(F t)ᵀ‖ ≤ L_bd * exp (-ℓ_c * |t|))
    (hℓ₂ : β_c + ε < ℓ_c) : False := by
  rw [hasNonUniformBoundedGrowthWith_iff] at hBG
  exact not_joint_nues_backward_nuestab_exp_decay hA hB hF hBW hμα hStab hB_le hF_le
    (by linarith [hBG.2.2.1])

/-- First step of Figure 1 (`JDE-observability.tex:2837-2898`): under spectral gaps $\mu < \alpha$
and $\mu_e < \alpha_e$, backward NUES of $A$ and forward NUES of $A - BF$ transfer to the dual
system $(A^d, A^d - F^d B^d)$. -/
theorem fig1_step1_dual_stability {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F)
    {K α μ K_e α_e μ_e : ℝ}
    (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hFW : IsNUESForwardWith (fun t ↦ A t - B t * F t) K_e α_e μ_e) (hμeαe : μ_e < α_e) :
    IsNUESBackwardWith (dualMatrix A) K (α - μ) μ ∧
    IsNUESForwardWith (fun t ↦ dualMatrix A t - dualMatrix F t * dualMatrix B t)
      K_e (α_e - μ_e) μ_e ∧
    IsNUESBackward (dualMatrix A) ∧
    IsNUEDWith (dualMatrix A) (dualMatrix B) (dualMatrix F) := by
  have hBW' := hBW
  rw [isNUESBackwardWith_iff] at hBW'
  have hμ_pos : 0 < μ := hBW'.2.2.1
  have hBW_nn : IsNUESBackwardNonnegWith A K α μ := by
    rw [isNUESBackwardNonnegWith_iff]; exact ⟨hBW'.1, hBW'.2.1, hμ_pos.le, hBW'.2.2.2⟩
  have hBWd_nn := isNUESBackwardNonnegWith_dual_of_lt hA hBW_nn hμα
  rw [isNUESBackwardNonnegWith_iff] at hBWd_nn
  have hBWd : IsNUESBackwardWith (dualMatrix A) K (α - μ) μ := by
    rw [isNUESBackwardWith_iff]; exact ⟨hBWd_nn.1, hBWd_nn.2.1, hμ_pos, hBWd_nn.2.2.2⟩
  have hBWd_ex : IsNUESBackward (dualMatrix A) := by
    rw [isNUESBackward_iff]; exact ⟨K, α - μ, μ, hBWd⟩
  have hdual_eq : dualMatrix (fun t ↦ A t - B t * F t) =
      fun t ↦ dualMatrix A t - dualMatrix F t * dualMatrix B t := by
    funext t; simp [dualMatrix_apply, Matrix.transpose_sub, Matrix.transpose_mul]
  have hE : Continuous (fun t ↦ A t - B t * F t) := hA.sub (hB.matrix_mul hF)
  have hFWd := isNUESForwardWith_dual_of_lt hE hFW hμeαe
  rw [hdual_eq] at hFWd
  have hNUEDd : IsNUEDWith (dualMatrix A) (dualMatrix B) (dualMatrix F) := by
    rw [isNUEDWith_iff, isNUESForward_iff]; exact ⟨K_e, α_e - μ_e, μ_e, hFWd⟩
  exact ⟨hBWd, hFWd, hBWd_ex, hNUEDd⟩

/-- Second step of Figure 1 (`JDE-observability.tex:2837-2898`): dual backward NUES
($\mu_d < \alpha_d$) together with dual NUED and exponential gain/input bounds implies that
$(A^d, B^d)$ is NUCO via `nuco_of_nued_exp_bound`. -/
theorem fig1_step2_dual_nuco {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F)
    (hBG : HasNonUniformBoundedGrowth A)
    {K_d α_d μ_d : ℝ} (hBWd : IsNUESBackwardWith (dualMatrix A) K_d α_d μ_d)
    (hμαd : μ_d < α_d)
    (hNUEDd : IsNUEDWith (dualMatrix A) (dualMatrix B) (dualMatrix F))
    {B_bd β_c : ℝ} (hB_bd : 0 ≤ B_bd) (hβ : 0 ≤ β_c)
    (hB_le : ∀ t, ‖(B t)ᵀ‖ ≤ B_bd * exp (β_c * |t|))
    {L_bd lam : ℝ} (hL_bd : 0 ≤ L_bd)
    (hF_le : ∀ t, ‖(F t)ᵀ‖ ≤ L_bd * exp (lam * |t|)) :
    IsNUCO (dualMatrix A) (dualMatrix B) := by
  rw [hasNonUniformBoundedGrowth_iff] at hBG
  obtain ⟨K₀, a, ε, hBGW⟩ := hBG
  have hBGd : HasNonUniformBoundedGrowth (dualMatrix A) := by
    rw [hasNonUniformBoundedGrowth_iff]
    exact ⟨K₀, a + ε, ε, hasNonUniformBoundedGrowthWith_dualMatrix hA hBGW⟩
  have hBd_le : ∀ t, ‖dualMatrix B t‖ ≤ B_bd * exp (β_c * |t|) := fun t ↦ by
    rw [dualMatrix_apply]; simpa only [abs_neg] using hB_le (-t)
  have hFd_le : ∀ t, ‖dualMatrix F t‖ ≤ L_bd * exp (lam * |t|) := fun t ↦ by
    rw [dualMatrix_apply]; simpa only [abs_neg] using hF_le (-t)
  exact nuco_of_nued_exp_bound (continuous_dualMatrix hA) (continuous_dualMatrix hB)
    (continuous_dualMatrix hF) hBGd hBWd hμαd hNUEDd hB_bd hβ hBd_le hL_bd hFd_le

end LiouvilleAndFigureOne

section MainStabilizabilityTheorem

private noncomputable def leftMulTransposeEucCLM {n : Type*} [Fintype n] (P : Mat[n,n])
    (v : EucS[n]) : Mat[n,n] →L[ℝ] EucS[n] :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun X ↦ eucApply (Xᵀ * Pᵀ) v, fun X Y ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul]⟩,
      fun c X ↦ by simp [Matrix.transpose_smul, Matrix.smul_mul]⟩

private theorem norm_sub_transpose_eucApply_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {P₁ P₂ : ℝ → Mat[n,n]} (hP₁ : Continuous P₁) (hP₂ : Continuous P₂)
    (A : ℝ → Mat[n,n]) {t σ : ℝ} (hσ : 0 ≤ σ) (v : EucS[n]) :
    ‖eucApply (Φ[P₂,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v -
        eucApply (Φ[P₁,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v‖ ≤
      ∫ s in t..(t + σ),
        ‖eucApply ((Φ[P₁,t + σ,s] * (P₂ s - P₁ s) * Φ[P₂,s,t])ᵀ * Φ[A,t,t + σ]ᵀ) v‖ := by
  let T := leftMulTransposeEucCLM Φ[A,t,t + σ] v
  have hΦ₁ : Continuous (fun s ↦ Φ[P₁,t + σ,s]) :=
    (continuous_transitionMatrix hP₁).comp (continuous_const.prodMk continuous_id)
  have hΦ₂ : Continuous (fun s ↦ Φ[P₂,s,t]) :=
    (continuous_transitionMatrix hP₂).comp (continuous_id.prodMk continuous_const)
  have hint : IntervalIntegrable
      (fun s ↦ Φ[P₁,t + σ,s] * (P₂ s - P₁ s) * Φ[P₂,s,t]) volume t (t + σ) :=
    ((hΦ₁.matrix_mul (hP₂.sub hP₁)).matrix_mul hΦ₂).intervalIntegrable t (t + σ)
  have hcomm := T.intervalIntegral_comp_comm hint
  have hsub := congrArg T (transitionMatrix_sub_transitionMatrix hP₁ hP₂ (t + σ) t)
  rw [map_sub, ← hcomm] at hsub
  have heq : eucApply (Φ[P₂,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v -
      eucApply (Φ[P₁,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v =
      ∫ s in t..(t + σ),
        eucApply ((Φ[P₁,t + σ,s] * (P₂ s - P₁ s) * Φ[P₂,s,t])ᵀ * Φ[A,t,t + σ]ᵀ) v := hsub
  rw [heq]
  exact intervalIntegral.norm_integral_le_integral_norm (le_add_of_nonneg_right hσ)

private theorem norm_backward_step_st {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Mat[n,n]} {K α μ : ℝ}
    (hBW : ∀ s r, r ≤ s → ‖Φ[A,r,s]‖ ≤ K * exp (μ * |s|) * exp (α * (r - s)))
    (hK : 0 ≤ K) (hμ : 0 ≤ μ) (t : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖Φ[A,t,t + σ]‖ ≤ K * exp (μ * |t| - (α - μ) * σ) := by
  have h1 := hBW (t + σ) t (le_add_of_nonneg_right hσ)
  have habs : |t + σ| ≤ |t| + σ := (abs_add_le t σ).trans_eq (by rw [abs_of_nonneg hσ])
  calc ‖Φ[A,t,t + σ]‖ ≤ K * exp (μ * |t + σ|) * exp (α * (t - (t + σ))) := h1
    _ ≤ K * exp (μ * (|t| + σ)) * exp (α * (-σ)) := by
        rw [sub_add_cancel_left]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hμ)) hK) (exp_pos _).le
    _ = K * exp (μ * |t| - (α - μ) * σ) := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Sharp non-vacuous direct theorem: for any continuous system $(A, B)$ with non-uniform bounded
growth and backward NUES ($\mu < \alpha$), if $A - BF$ is forward NUES with
$\|B(t)^T\| \le B_{\mathrm{bd}} e^{\beta_c |t|}$ and
$\|F(t)^T\| \le L_{\mathrm{bd}} e^{\lambda |t|}$ for an arbitrary real rate
$\lambda \in \mathbb{R}$, then $(A, B)$ is non-uniformly completely controllable
(`IsNUCC A B`). -/
theorem nucc_of_nuestab_exp_bound {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F)
    (hBG : HasNonUniformBoundedGrowth A)
    {K α μ : ℝ} (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hStab : IsNUEStabWith A B F)
    {B_bd β_c : ℝ} (hB_bd : 0 ≤ B_bd) (hβ : 0 ≤ β_c)
    (hB_le : ∀ t, ‖(B t)ᵀ‖ ≤ B_bd * exp (β_c * |t|))
    {L_bd lam : ℝ} (hL_bd : 0 ≤ L_bd)
    (hF_le : ∀ t, ‖(F t)ᵀ‖ ≤ L_bd * exp (lam * |t|)) :
    IsNUCC A B := by
  have hKal : HasNonUniformKalman A := hasNonUniformKalman_of_hasNonUniformBoundedGrowth hBG
  rw [hasNonUniformBoundedGrowth_iff] at hBG; obtain ⟨K₀, a, η, hBGW⟩ := hBG
  rw [hasNonUniformBoundedGrowthWith_iff] at hBGW; obtain ⟨hK₀, ha, hη, hBG_bd⟩ := hBGW
  rw [isNUESBackwardWith_iff] at hBW; obtain ⟨hK, hα, hμ, hBW_bd⟩ := hBW
  rw [isNUEStabWith_iff, isNUESForward_iff] at hStab; obtain ⟨K_e, α_e, μ_e, hFW⟩ := hStab
  rw [isNUESForwardWith_iff] at hFW; obtain ⟨hKe, hαe, hμe, hFW_bd⟩ := hFW
  let E : ℝ → Mat[n,n] := fun t ↦ A t - B t * F t
  have hE : Continuous E := hA.sub (hB.matrix_mul hF)
  let B₀ : ℝ := B_bd + 1; have hB₀_pos : 0 < B₀ := by linarith
  have hB_le' : ∀ t, ‖(B t)ᵀ‖ ≤ B₀ * exp (β_c * |t|) := fun t ↦
    (hB_le t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  let L₀ : ℝ := L_bd + 1; have hL₀_pos : 0 < L₀ := by linarith
  have hF_le' : ∀ t, ‖(F t)ᵀ‖ ≤ L₀ * exp (|lam| * |t|) := fun t ↦
    (hF_le t).trans (mul_le_mul (by linarith) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self lam) (abs_nonneg t))) (exp_pos _).le hL₀_pos.le)
  let R : ℝ := K_e * L₀; have hR_pos : 0 < R := by positivity
  let α₀ : ℝ → ℝ := fun s ↦ (4 * R ^ 2 * (s + 1) * exp (2 * (μ_e + 2 * |lam|) * s))⁻¹
  let α₁ : ℝ → ℝ := fun s ↦ (s + 1) * (B₀ * K₀) ^ 2 * exp (2 * (a + 2 * η + 2 * β_c) * s)
  have hα₀_pos : IsPosOnNonneg α₀ := fun s hs ↦ by positivity
  have hα₁_pos : IsPosOnNonneg α₁ := fun s hs ↦ by positivity
  have hW : HasNUCCBoundW A B := by
    rw [hasNUCCBoundW_iff]
    refine ⟨0, 0, le_rfl, le_rfl, α₀, α₁, hα₀_pos, hα₁_pos, fun t ↦ ?_⟩
    let σ₀ : ℝ := max (max 1 ((log (2 * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e))) |t|
    have hσ₀ : 0 < σ₀ :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
    have hσ_pos : 0 < σ :=
      lt_of_lt_of_le zero_lt_one (((le_max_left _ _).trans (le_max_left _ _)).trans hσ)
    have hσ_log : (log (2 * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e) ≤ σ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hσ
    have ht_le_σ : |t| ≤ σ := (le_max_right _ _).trans hσ
    have hsymm := isSymm_controllabilityGramianW hA hB t (t + σ)
    rw [show -2 * (0 : ℝ) * t = 0 by ring, show 2 * (0 : ℝ) * t = 0 by ring, exp_zero, one_mul]
    refine ⟨(smul_one_le_iff_forall_norm_eq_one hsymm _).mpr fun v hv ↦ ?_,
        (le_smul_one_iff_forall_norm_eq_one hsymm _).mpr fun v hv ↦ ?_⟩
    · rw [inner_controllabilityGramianW hA hB t (t + σ) v]
      let Wval : ℝ := ∫ s in t..(t + σ), ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ ^ 2
      have hW_nonneg : 0 ≤ Wval := integral_nonneg (le_add_of_nonneg_right hσ_pos.le) fun _ _ ↦
        sq_nonneg _
      have hDuhamel := norm_sub_transpose_eucApply_mul_le hA hE A (t := t) hσ_pos.le v
      rw [show eucApply (Φ[A,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v = v by
        rw [← Matrix.transpose_mul, transitionMatrix_mul_swap hA t (t + σ), Matrix.transpose_one,
          eucApply_one]] at hDuhamel
      have hv_le : 1 ≤ ‖eucApply (Φ[E,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v‖ +
          ∫ s in t..(t + σ),
            ‖eucApply ((Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t])ᵀ * Φ[A,t,t + σ]ᵀ) v‖ := by
        have htr := norm_add_le (eucApply (Φ[E,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v)
          (v - eucApply (Φ[E,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v)
        rw [add_sub_cancel, hv] at htr
        exact htr.trans (add_le_add le_rfl (by simpa only [norm_sub_rev] using hDuhamel))
      have hterm1 : ‖eucApply (Φ[E,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v‖ ≤ 1 / 2 := by
        have hA_bd := norm_backward_step_st hBW_bd (by positivity) hμ.le t hσ_pos.le
        have hE_bd : ‖Φ[E,t + σ,t]‖ ≤ K_e * exp (μ_e * |t| - α_e * σ) := by
          refine (hFW_bd t (t + σ) (le_add_of_nonneg_right hσ_pos.le)).trans_eq ?_
          rw [mul_assoc, ← exp_add]; congr 2; ring
        have hden : 0 < α - μ + α_e := by linarith
        have hexp_le : exp ((μ + μ_e) * |t| - (α - μ + α_e) * σ) ≤ (2 * K * K_e)⁻¹ := by
          have harg : (μ + μ_e) * |t| - (α - μ + α_e) * σ ≤ -log (2 * K * K_e) := by
            linarith [(div_le_iff₀' hden).mp hσ_log]
          exact (exp_le_exp.mpr harg).trans_eq (by rw [exp_neg, exp_log (by positivity)])
        calc ‖eucApply (Φ[E,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ) v‖
            ≤ ‖Φ[E,t + σ,t]ᵀ * Φ[A,t,t + σ]ᵀ‖ * ‖v‖ := norm_eucApply_le _ _
          _ ≤ ‖Φ[E,t + σ,t]‖ * ‖Φ[A,t,t + σ]‖ := by
              rw [hv, mul_one]
              exact (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [norm_transpose, norm_transpose])
          _ ≤ (K_e * exp (μ_e * |t| - α_e * σ)) * (K * exp (μ * |t| - (α - μ) * σ)) :=
              mul_le_mul hE_bd hA_bd (norm_nonneg _) (by positivity)
          _ = K * K_e * exp ((μ + μ_e) * |t| - (α - μ + α_e) * σ) := by
              rw [show (K_e * exp (μ_e * |t| - α_e * σ)) * (K * exp (μ * |t| - (α - μ) * σ)) =
                K * K_e * (exp (μ_e * |t| - α_e * σ) * exp (μ * |t| - (α - μ) * σ)) by ring,
                ← exp_add]; congr 2; ring
          _ ≤ K * K_e * (2 * K * K_e)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 1 / 2 := by field_simp [(by positivity : K ≠ 0), (by positivity : K_e ≠ 0)]
      have hInt_norm : ∀ s ∈ Icc t (t + σ),
          ‖eucApply ((Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t])ᵀ * Φ[A,t,t + σ]ᵀ) v‖ ≤
            R * exp ((μ_e + 2 * |lam|) * σ) * ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ :=
          fun s hs ↦ by
        have hmat : (Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t])ᵀ * Φ[A,t,t + σ]ᵀ =
            -(Φ[E,s,t]ᵀ * (F s)ᵀ * ((B s)ᵀ * Φ[A,t,s]ᵀ)) := by
          calc (Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t])ᵀ * Φ[A,t,t + σ]ᵀ
              = (Φ[A,t,t + σ] * (Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t]))ᵀ :=
                  (Matrix.transpose_mul _ _).symm
            _ = (Φ[A,t,s] * (-(B s * F s)) * Φ[E,s,t])ᵀ := by
                  simp only [← Matrix.mul_assoc Φ[A,t,t + σ],
                    transitionMatrix_mul_transitionMatrix hA t (t + σ) s, E, sub_sub_cancel_left]
            _ = -(Φ[E,s,t]ᵀ * (F s)ᵀ * ((B s)ᵀ * Φ[A,t,s]ᵀ)) := by
                  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_neg,
                    Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hmat, eucApply_neg_left, norm_neg, eucApply_mul]
        have hs_abs := abs_le_abs_add_Icc hs
        have hE_bd : ‖Φ[E,s,t]ᵀ‖ ≤ K_e * exp (μ_e * |t|) := by
          rw [norm_transpose]
          have hdec : exp (-α_e * (s - t)) ≤ 1 := exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.1))
          calc ‖Φ[E,s,t]‖ ≤ K_e * exp (μ_e * |t|) * exp (-α_e * (s - t)) := hFW_bd t s hs.1
            _ ≤ K_e * exp (μ_e * |t|) * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
            _ = K_e * exp (μ_e * |t|) := mul_one _
        have hF_bd' : ‖(F s)ᵀ‖ ≤ L₀ * exp (|lam| * (|t| + σ)) :=
          (hF_le' s).trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs (abs_nonneg lam))) hL₀_pos.le)
        have hprod : ‖Φ[E,s,t]ᵀ * (F s)ᵀ‖ ≤ R * exp ((μ_e + 2 * |lam|) * σ) := by
          refine (Matrix.l2_opNorm_mul _ _).trans
            ((mul_le_mul hE_bd hF_bd' (norm_nonneg _) (by positivity)).trans ?_)
          have hexp_eq : exp (μ_e * |t|) * exp (|lam| * (|t| + σ)) ≤
              exp ((μ_e + 2 * |lam|) * σ) := by
            rw [← exp_add]
            exact exp_le_exp.mpr (by nlinarith [ht_le_σ, hμe, abs_nonneg lam])
          calc K_e * exp (μ_e * |t|) * (L₀ * exp (|lam| * (|t| + σ)))
              = R * (exp (μ_e * |t|) * exp (|lam| * (|t| + σ))) := by dsimp [R]; ring
            _ ≤ R * exp ((μ_e + 2 * |lam|) * σ) :=
                mul_le_mul_of_nonneg_left hexp_eq hR_pos.le
        exact (norm_eucApply_le _ _).trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))
      have hΦA_cont : Continuous (fun s ↦ Φ[A,t,s]) :=
        (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
      have hΦA'_cont : Continuous (fun s ↦ Φ[A,t + σ,s]) :=
        (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
      have hΦE_cont : Continuous (fun s ↦ Φ[E,s,t]) :=
        (continuous_transitionMatrix hE).comp (continuous_id.prodMk continuous_const)
      have hBa_cont : Continuous (fun s ↦ ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖) :=
        (continuous_eucApply.comp
          (((hB.matrix_transpose.matrix_mul hΦA_cont.matrix_transpose)).prodMk
            continuous_const)).norm
      have hint_lhs : IntervalIntegrable (fun s ↦
          ‖eucApply ((Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t])ᵀ * Φ[A,t,t + σ]ᵀ) v‖)
          volume t (t + σ) :=
        (continuous_eucApply.comp ((((hΦA'_cont.matrix_mul (hE.sub hA)).matrix_mul
          hΦE_cont).matrix_transpose.matrix_mul continuous_const).prodMk
            continuous_const)).norm.intervalIntegrable t (t + σ)
      have hint_rhs : IntervalIntegrable
          (fun s ↦ R * exp ((μ_e + 2 * |lam|) * σ) * ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖)
          volume t (t + σ) :=
        (continuous_const.mul hBa_cont).intervalIntegrable t (t + σ)
      have hInt_mono := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hσ_pos.le)
        hint_lhs hint_rhs hInt_norm
      have hCS := intervalIntegral_mul_le_sqrt (a := t) (f := fun _ ↦ (1 : ℝ))
        (le_add_of_nonneg_right hσ_pos.le) continuousOn_const hBa_cont.continuousOn
      have hhalf : 1 / 2 ≤ R * exp ((μ_e + 2 * |lam|) * σ) * (sqrt σ * sqrt Wval) := by
        rw [show (∫ _ in t..(t + σ), (1 : ℝ) ^ 2) = σ by simp] at hCS
        have h1 : (∫ s in t..(t + σ),
            R * exp ((μ_e + 2 * |lam|) * σ) * ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖) =
            R * exp ((μ_e + 2 * |lam|) * σ) *
              ∫ s in t..(t + σ), 1 * ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ := by
          rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun s _ ↦ ?_; ring
        have h2 := mul_le_mul_of_nonneg_left hCS
          (by positivity : 0 ≤ R * exp ((μ_e + 2 * |lam|) * σ))
        linarith [hInt_mono.trans_eq h1]
      have hsq : (1 / 4 : ℝ) ≤ R ^ 2 * exp (2 * (μ_e + 2 * |lam|) * σ) * (σ * Wval) := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 2
        have hrew : (R * exp ((μ_e + 2 * |lam|) * σ) * (√σ * √Wval)) ^ 2 =
            R ^ 2 * exp (2 * (μ_e + 2 * |lam|) * σ) * (σ * Wval) := by
          rw [show (R * exp ((μ_e + 2 * |lam|) * σ) * (√σ * √Wval)) ^ 2 =
            R ^ 2 * exp ((μ_e + 2 * |lam|) * σ) ^ 2 * (√σ ^ 2 * √Wval ^ 2) by ring,
            sq_sqrt hσ_pos.le, sq_sqrt hW_nonneg, ← exp_nat_mul, Nat.cast_ofNat]
          ring_nf
        linarith
      have hsq' : (1 / 4 : ℝ) ≤
          R ^ 2 * exp (2 * (μ_e + 2 * |lam|) * σ) * (σ + 1) * Wval :=
        (hsq.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : σ ≤ σ + 1) (by positivity)) hW_nonneg)
      dsimp [α₀]
      rw [inv_le_iff_one_le_mul₀' (by positivity)]; linarith
    · rw [inner_controllabilityGramianW hA hB t (t + σ) v]
      have hΦA_cont : Continuous (fun s ↦ Φ[A,t,s]) :=
        (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
      have hint_lhs : IntervalIntegrable (fun s ↦ ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ ^ 2)
          volume t (t + σ) :=
        ((continuous_eucApply.comp
          ((hB.matrix_transpose.matrix_mul hΦA_cont.matrix_transpose).prodMk
            continuous_const)).norm.pow 2).intervalIntegrable t (t + σ)
      have hInt_bd : ∀ s ∈ Icc t (t + σ),
          ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ ^ 2 ≤
            (B₀ * K₀) ^ 2 * exp (2 * (a + 2 * η + 2 * β_c) * σ) := fun s hs ↦ by
        have hs_abs := abs_le_abs_add_Icc hs
        have hts_le : |t - s| ≤ σ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]; linarith [hs.2]
        have hB_s : ‖(B s)ᵀ‖ ≤ B₀ * exp (β_c * (|t| + σ)) :=
          (hB_le' s).trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs hβ)) hB₀_pos.le)
        have hΦ_s : ‖Φ[A,t,s]ᵀ‖ ≤ K₀ * exp (η * (|t| + σ) + a * σ) := by
          rw [norm_transpose]
          have h1 := hBG_bd t s
          have h2 : exp (η * |s|) * exp (a * |t - s|) ≤ exp (η * (|t| + σ) + a * σ) := by
            rw [← exp_add]
            exact exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hs_abs hη.le)
              (mul_le_mul_of_nonneg_left hts_le ha.le))
          exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK₀.le)
        have hnorm_le : ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ ≤
            B₀ * K₀ * exp ((a + 2 * η + 2 * β_c) * σ) := by
          have h1 : ‖eucApply ((B s)ᵀ * Φ[A,t,s]ᵀ) v‖ ≤ ‖(B s)ᵀ‖ * ‖Φ[A,t,s]ᵀ‖ := by
            simpa only [hv, mul_one] using (norm_eucApply_le ((B s)ᵀ * Φ[A,t,s]ᵀ) v).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg v))
          refine h1.trans ((mul_le_mul hB_s hΦ_s (norm_nonneg _) (by positivity)).trans ?_)
          have hexp_le : exp (β_c * (|t| + σ)) * exp (η * (|t| + σ) + a * σ) ≤
              exp ((a + 2 * η + 2 * β_c) * σ) := by
            rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [ht_le_σ, hη, hβ])
          calc B₀ * exp (β_c * (|t| + σ)) * (K₀ * exp (η * (|t| + σ) + a * σ))
              = B₀ * K₀ * (exp (β_c * (|t| + σ)) * exp (η * (|t| + σ) + a * σ)) := by ring
            _ ≤ B₀ * K₀ * exp ((a + 2 * η + 2 * β_c) * σ) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq ?_
        rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat]
        congr 2; ring
      have hmono := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hσ_pos.le) hint_lhs
        (continuous_const.intervalIntegrable t (t + σ)) hInt_bd
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_right (by linarith : σ ≤ σ + 1)
        (by positivity)).trans_eq (by dsimp [α₁]; ring))
  have hK_bd : HasNUCCBoundK A B :=
    hasNUCCBoundK_of_hasNonUniformKalman_of_hasNUCCBoundW hA hB hKal hW
  exact (isNUCC_iff_hasNUCCBoundW_and_hasNUCCBoundK A B).mpr ⟨hW, hK_bd⟩

/-- Non-vacuous stabilizability-to-controllability theorem (Theorem 12,
`JDE-observability.tex:2802-2814`, specialized to $\lambda = -\ell_c$, omitting the conflicting
decay inequalities $\alpha + \mu < \ell_c$ and $\beta_c + \varepsilon < \ell_c$ that render the
literal hypotheses vacuous on nonempty state spaces; see `teo_teorema_algo_vacuous`). -/
theorem teo_teorema_algo {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {B : ℝ → Mat[n,p]} (hB : Continuous B)
    {F : ℝ → Mat[p,n]} (hF : Continuous F)
    {K₀ a ε K α μ B_bd β_c L_bd ℓ_c : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε)
    (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hStab : IsNUEStabWith A B F)
    (hB_bd : 0 ≤ B_bd) (hβ : 0 ≤ β_c)
    (hB_le : ∀ t, ‖(B t)ᵀ‖ ≤ B_bd * exp (β_c * |t|))
    (hL_bd : 0 ≤ L_bd) (hF_le : ∀ t, ‖(F t)ᵀ‖ ≤ L_bd * exp (-ℓ_c * |t|)) : IsNUCC A B :=
  nucc_of_nuestab_exp_bound hA hB hF ((hasNonUniformBoundedGrowth_iff A).mpr ⟨K₀, a, ε, hBG⟩)
    hBW hμα hStab hB_bd hβ hB_le hL_bd hF_le

end MainStabilizabilityTheorem

section FinTwoWitness

private theorem norm_transitionMatrix_shiftedSin_one_st {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (c t s : ℝ) :
    ‖Φ[(fun r : ℝ ↦ (c - r * sin r) • (1 : Mat[n,n])),t,s]‖ =
      exp (c * (t - s) + t * cos t - s * cos s + sin s - sin t) := by
  let P : ℝ → Mat[n,n] := fun r ↦ (c - r * sin r) • 1
  have hP : Continuous P :=
    (continuous_const.sub (continuous_id.mul Real.continuous_sin)).smul continuous_const
  let f : ℝ → ℝ := fun r ↦ c * r + r * cos r - sin r
  have hf : ∀ r, HasDerivAt f (c - r * sin r) r := fun r ↦ by
    have h1 := ((hasDerivAt_id r).const_mul c).add ((hasDerivAt_id r).mul (Real.hasDerivAt_cos r))
    exact (h1.sub (Real.hasDerivAt_sin r)).congr_deriv (by simp; ring)
  let Y : ℝ → Mat[n,n] := fun r ↦ exp (f r) • 1
  have hY : ∀ r, HasDerivAt Y (P r * Y r) r := fun r ↦ by
    have hd := ((Real.hasDerivAt_exp (f r)).comp r (hf r)).smul_const (1 : Mat[n,n])
    refine hd.congr_deriv ?_
    dsimp [P, Y]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; ring_nf
  have heq := congrArg (· * (exp (-f s) • (1 : Mat[n,n]))) (eq_transitionMatrix_mul hP hY t s)
  dsimp [Y] at heq
  rw [smul_mul_smul, one_mul, ← exp_add,
    show f t + -f s = c * (t - s) + t * cos t - s * cos s + sin s - sin t by dsimp [f]; ring,
    Matrix.mul_assoc, smul_mul_smul, one_mul, ← exp_add, add_neg_cancel, exp_zero, one_smul,
    Matrix.mul_one] at heq
  rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), norm_one_eq_one_st, mul_one]

private theorem abs_tCosSubSin_le_st (r τ : ℝ) :
    |r * cos r - τ * cos τ + sin τ - sin r| ≤ |r - τ| + 2 * |τ| + 2 := by
  have heq : r * cos r - τ * cos τ + sin τ - sin r =
      (r - τ) * cos r + τ * (cos r - cos τ) + (sin τ - sin r) := by ring
  have h1 : |(r - τ) * cos r| ≤ |r - τ| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one r))
  have h2 : |τ * (cos r - cos τ)| ≤ 2 * |τ| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [Real.abs_cos_le_one r, Real.abs_cos_le_one τ]))
      (abs_nonneg _)
  have h3 : |sin τ - sin r| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one τ, Real.abs_sin_le_one r])
  rw [heq]; exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)).trans (by linarith)

/-- Genuine non-uniform `Fin 2` witness satisfying all hypotheses of `nucc_of_nuestab_exp_bound`
with bounded constant state feedback $F(t) = 8 I_2$ ($\lambda = 0$) while failing uniform bounded
growth, and exhibiting both `IsNUCO (dualMatrix A) (dualMatrix B)` (via `fig1_step2_dual_nuco`)
and `IsNUCC A B`. -/
theorem fin_two_nuestab_implies_nucc_witness :
    let A : ℝ → Mat[Fin 2,Fin 2] := fun t ↦ (4 - t * sin t) • 1
    let B : ℝ → Mat[Fin 2,Fin 2] := fun _ ↦ 1
    let F : ℝ → Mat[Fin 2,Fin 2] := fun _ ↦ (8 : ℝ) • 1
    Continuous A ∧ Continuous B ∧ Continuous F ∧
      HasNonUniformBoundedGrowth A ∧ ¬ HasUniformBoundedGrowth A ∧
      IsNUESBackwardWith A (exp 2) 3 2 ∧ (2 : ℝ) < 3 ∧
      IsNUEStabWith A B F ∧
      IsNUESForwardWith (fun t ↦ A t - B t * F t) (exp 2) 3 2 ∧ (2 : ℝ) < 3 ∧
      (∀ t, ‖(B t)ᵀ‖ ≤ 1 * exp (0 * |t|)) ∧
      (∀ t, ‖(F t)ᵀ‖ ≤ 8 * exp (0 * |t|)) ∧
      IsNUCO (dualMatrix A) (dualMatrix B) ∧
      IsNUCC A B := by
  intro A B F
  have hA : Continuous A :=
    (continuous_const.sub (continuous_id.mul Real.continuous_sin)).smul continuous_const
  have hB : Continuous B := continuous_const
  have hF : Continuous F := continuous_const
  have hBG : HasNonUniformBoundedGrowth A := by
    rw [hasNonUniformBoundedGrowth_iff]; refine ⟨exp 2, 5, 2, ?_⟩
    rw [hasNonUniformBoundedGrowthWith_iff]
    refine ⟨exp_pos 2, by positivity, two_pos, fun r τ ↦ ?_⟩
    rw [norm_transitionMatrix_shiftedSin_one_st 4 r τ]
    have hosc := (le_abs_self _).trans (abs_tCosSubSin_le_st r τ)
    have hexp : 4 * (r - τ) + r * cos r - τ * cos τ + sin τ - sin r ≤
        2 + 2 * |τ| + 5 * |r - τ| := by linarith [le_abs_self (r - τ)]
    exact (exp_le_exp.mpr hexp).trans_eq (by rw [exp_add, exp_add])
  have hnotUBG : ¬ HasUniformBoundedGrowth A := by
    rw [hasUniformBoundedGrowth_iff]; rintro ⟨K, b, hK, hb, hbound⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (K * exp (b * (π / 2)) / (2 * π))
    let t : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * π; let s : ℝ := 3 * π / 2 + 2 * (n : ℝ) * π
    have hts : |t - s| = π / 2 := by
      rw [show t - s = π / 2 by dsimp [t, s]; push_cast; ring, abs_of_pos (half_pos Real.pi_pos)]
    have hct : cos t = 1 := by
      rw [show t = ((n + 1 : ℕ) : ℝ) * (2 * π) by dsimp [t]; ring,
        Real.cos_periodic.nat_mul_eq, Real.cos_zero]
    have hst : sin t = 0 := by
      rw [show t = ((n + 1 : ℕ) : ℝ) * (2 * π) by dsimp [t]; ring,
        Real.sin_periodic.nat_mul_eq, Real.sin_zero]
    have hcs : cos s = 0 := by
      rw [show s = 3 * π / 2 + (n : ℕ) * (2 * π) by dsimp [s]; ring,
        Real.cos_periodic.nat_mul n _,
        show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hss : sin s = -1 := by
      rw [show s = 3 * π / 2 + (n : ℕ) * (2 * π) by dsimp [s]; ring,
        Real.sin_periodic.nat_mul n _,
        show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    have hnorm : ‖Φ[A,t,s]‖ = exp (2 * π + 2 * ((n + 1 : ℕ) : ℝ) * π - 1) := by
      rw [norm_transitionMatrix_shiftedSin_one_st 4 t s, hct, hst, hcs, hss]
      congr 1; dsimp [t, s]; push_cast; ring
    have hle := hbound t s; rw [hts, hnorm] at hle
    have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    have hlin : 2 * ((n + 1 : ℕ) : ℝ) * π ≤ K * exp (b * (π / 2)) :=
      (Real.add_one_le_exp (2 * π + 2 * ((n + 1 : ℕ) : ℝ) * π - 1)).trans' (by linarith)
        |>.trans hle
    have hlt : K * exp (b * (π / 2)) < 2 * π * (n : ℝ) := (div_lt_iff₀' Real.two_pi_pos).mp hn
    have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
    push_cast at hlin; nlinarith
  have hBW : IsNUESBackwardWith A (exp 2) 3 2 := by
    rw [isNUESBackwardWith_iff]
    refine ⟨one_le_exp zero_le_two, by norm_num, two_pos, fun s r hrs ↦ ?_⟩
    rw [norm_transitionMatrix_shiftedSin_one_st 4 r s]
    have hosc := (le_abs_self _).trans (abs_tCosSubSin_le_st r s)
    have habs : |r - s| = s - r := (abs_of_nonpos (sub_nonpos.mpr hrs)).trans (by ring)
    exact (exp_le_exp.mpr (by linarith : 4 * (r - s) + r * cos r - s * cos s + sin s - sin r ≤
      2 + 2 * |s| + 3 * (r - s))).trans_eq (by rw [exp_add, exp_add])
  have hFW : IsNUESForwardWith (fun t ↦ A t - B t * F t) (exp 2) 3 2 := by
    rw [isNUESForwardWith_iff]
    refine ⟨one_le_exp zero_le_two, by norm_num, zero_le_two, fun s r hsr ↦ ?_⟩
    have hE : (fun t ↦ A t - B t * F t) = fun t ↦ (-4 - t * sin t) • (1 : Mat[Fin 2,Fin 2]) := by
      ext t i j; simp [A, B, F]; ring
    rw [hE, norm_transitionMatrix_shiftedSin_one_st (-4) r s]
    have hosc := (le_abs_self _).trans (abs_tCosSubSin_le_st r s)
    have habs : |r - s| = r - s := abs_of_nonneg (sub_nonneg.mpr hsr)
    exact (exp_le_exp.mpr (by linarith : (-4 : ℝ) * (r - s) + r * cos r - s * cos s +
      sin s - sin r ≤ 2 + 2 * |s| + (-3 : ℝ) * (r - s))).trans_eq (by rw [exp_add, exp_add])
  have hStab : IsNUEStabWith A B F := by
    rw [isNUEStabWith_iff, isNUESForward_iff]; exact ⟨exp 2, 3, 2, hFW⟩
  have hB_bd : ∀ t, ‖(B t)ᵀ‖ ≤ 1 * exp (0 * |t|) := fun t ↦ by
    dsimp [B]; rw [Matrix.transpose_one, norm_one_eq_one_st, zero_mul, exp_zero, mul_one]
  have hF_bd : ∀ t, ‖(F t)ᵀ‖ ≤ 8 * exp (0 * |t|) := fun t ↦ by
    rw [norm_transpose]; dsimp [F]
    rw [norm_smul, norm_one_eq_one_st, mul_one, zero_mul, exp_zero, mul_one]
    norm_num
  have hAd_eq : dualMatrix A = A := by
    funext t; simp [A, dualMatrix_apply, Matrix.transpose_smul, Matrix.transpose_one]
  have hBWd : IsNUESBackwardWith (dualMatrix A) (exp 2) 3 2 := by
    rw [hAd_eq]; exact hBW
  have hNUEDd := (fig1_step1_dual_stability hA hB hF hBW (by norm_num) hFW (by norm_num)).2.2.2
  have hDualNUCO : IsNUCO (dualMatrix A) (dualMatrix B) :=
    fig1_step2_dual_nuco hA hB hF hBG hBWd (by norm_num) hNUEDd zero_le_one le_rfl hB_bd
      (by norm_num) hF_bd
  have hNUCC := nucc_of_nuestab_exp_bound hA hB hF hBG hBW (by norm_num) hStab zero_le_one le_rfl
    hB_bd (by norm_num) hF_bd
  exact ⟨hA, hB, hF, hBG, hnotUBG, hBW, by norm_num, hStab, hFW, by norm_num, hB_bd, hF_bd,
    hDualNUCO, hNUCC⟩

end FinTwoWitness

end Papers.arxiv_2512_13589
