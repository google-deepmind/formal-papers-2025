module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2509_12220.Defs
public import TauCeti.Analysis.Semigroups.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# One-Step Local Error Analysis and Substepped Reference Diagnostics for RELift

Formalizes timestep selection for $(q+1)$-st order coarse local truncation, forward-Euler coarse
consistency and second-order local truncation on bounded sets, the one-step local approximation
error decomposition `stepError ≤ stepErrorA + stepErrorB`, Phase 2 loss bounds, and $\nu$-substepped
coarse reference diagnostics ($e_n, r_n, b_n, \tau_n$) for `arXiv:2509.12220` (`2026-03-13`
revision) under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section VI.A--C (`main.tex:1268--1576`,
  Eqs. (9), (11), (12)).
-/

public section

namespace Papers.arxiv_2509_12220

open scoped BigOperators NNReal Topology

/-! ### Timestep Selection for Coarse Numerical Truncation -/

/-- Choosing `dt ≤ (ε / C) ^ (1 / (q + 1))` forces any `(q + 1)`-st order local coarse truncation
bound `C * dt ^ (q + 1)` below a prescribed tolerance `ε > 0`. -/
theorem coarse_truncation_le_of_dt_le {U_c : Type*} [SeminormedAddCommGroup U_c]
    {P_c_exact P_c : U_c → U_c} {u : U_c} {ε C dt : ℝ} {q : ℕ}
    (hε : 0 < ε) (hC : 0 < C) (hdt₀ : 0 ≤ dt)
    (hdt : dt ≤ (ε / C) ^ ((1 : ℝ) / ((q : ℝ) + 1)))
    (htrunc : ‖P_c_exact u - P_c u‖ ≤ C * dt ^ (q + 1)) :
    ‖P_c_exact u - P_c u‖ ≤ ε := by
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hdt_pow : dt ^ ((q : ℝ) + 1) = dt ^ (q + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hrpow := Real.rpow_le_rpow hdt₀ hdt hq.le
  rw [hdt_pow, ← Real.rpow_mul (div_nonneg hε.le hC.le), one_div_mul_cancel hq.ne',
    Real.rpow_one] at hrpow
  exact htrunc.trans ((mul_le_mul_of_nonneg_left hrpow hC.le).trans_eq (mul_div_cancel₀ ε hC.ne'))

/-- Horizon-uniform coarse truncation tolerance along a coarse trajectory `u_c` over
`0 ≤ n ≤ M`. -/
theorem coarse_trajectory_truncation_le_of_dt_le {U_c : Type*} [SeminormedAddCommGroup U_c]
    {P_c_exact P_c : U_c → U_c} {u_c : ℕ → U_c} {M q : ℕ} {ε C dt : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hdt₀ : 0 ≤ dt)
    (hdt : dt ≤ (ε / C) ^ ((1 : ℝ) / ((q : ℝ) + 1)))
    (htrunc : ∀ n ≤ M, ‖P_c_exact (u_c n) - P_c (u_c n)‖ ≤ C * dt ^ (q + 1)) :
    ∀ n ≤ M, ‖P_c_exact (u_c n) - P_c (u_c n)‖ ≤ ε :=
  fun n hn ↦ coarse_truncation_le_of_dt_le hε hC hdt₀ hdt (htrunc n hn)


/-! ### Semi-Discrete Linear ODE Instantiation of Coarse Assumptions -/

/-- Forward-Euler one-step linear coarse propagator `id + dt • L_c`. -/
@[expose] noncomputable def eulerPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + dt • L_c

/-- Unapplied operator definition of `eulerPropagator`. -/
theorem eulerPropagator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) :
    eulerPropagator L_c dt = ContinuousLinearMap.id ℝ E + dt • L_c := by rfl

/-- Pointwise evaluation of `eulerPropagator`. -/
@[simp, grind =]
theorem eulerPropagator_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) (w : E) :
    eulerPropagator L_c dt w = w + dt • L_c w := by rfl

/-- Induced operator norm bound `‖eulerPropagator L_c dt‖ ≤ 1 + |dt| * ‖L_c‖`. -/
theorem norm_eulerPropagator_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) :
    ‖eulerPropagator L_c dt‖ ≤ 1 + |dt| * ‖L_c‖ := by
  rw [eulerPropagator_def]
  have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc
    ‖ContinuousLinearMap.id ℝ E + dt • L_c‖
        ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖dt • L_c‖ := norm_add_le _ _
    _ ≤ 1 + |dt| * ‖L_c‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith

/-- `ℝ≥0` operator norm bound for `eulerPropagator`. -/
theorem nnnorm_eulerPropagator_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) :
    ‖eulerPropagator L_c dt‖₊ ≤ 1 + ‖dt‖₊ * ‖L_c‖₊ := by
  exact_mod_cast norm_eulerPropagator_le L_c dt

/-- Global `(1 + ‖dt‖₊ * ‖L_c‖₊)`-Lipschitz continuity of `eulerPropagator L_c dt`. -/
theorem lipschitzWith_eulerPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) :
    LipschitzWith (1 + ‖dt‖₊ * ‖L_c‖₊) (eulerPropagator L_c dt) :=
  (eulerPropagator L_c dt).lipschitzWith.weaken (nnnorm_eulerPropagator_le L_c dt)

/-- Local `(1 + ‖dt‖₊ * ‖L_c‖₊)`-Lipschitz continuity of `eulerPropagator L_c dt` on `D`. -/
theorem lipschitzOnWith_eulerPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) (dt : ℝ) (D : Set E) :
    LipschitzOnWith (1 + ‖dt‖₊ * ‖L_c‖₊) (eulerPropagator L_c dt) D :=
  (lipschitzWith_eulerPropagator L_c dt).lipschitzOnWith

/-- As `dt → 0`, the forward-Euler coarse Lipschitz bound `1 + |dt| * ‖L_c‖` converges to `1`. -/
theorem tendsto_eulerPropagator_lipConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_c : E →L[ℝ] E) :
    Filter.Tendsto (fun dt : ℝ ↦ (1 : ℝ) + |dt| * ‖L_c‖) (nhds 0) (nhds 1) := by
  have h0 : (1 : ℝ) = 1 + |0| * ‖L_c‖ := by simp
  nth_rw 2 [h0]
  exact tendsto_const_nhds.add ((continuous_abs.tendsto 0).mul tendsto_const_nhds)

/-- Explicit second-order local truncation error bound comparing `expPropagator L_c dt` against
`eulerPropagator L_c dt` on a complete real normed space `E`. -/
theorem norm_expPropagator_sub_eulerPropagator_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L_c : E →L[ℝ] E) (dt : ℝ) (w : E) :
    ‖expPropagator L_c dt w - eulerPropagator L_c dt w‖ ≤
      ‖L_c‖ ^ 2 * Real.exp (|dt| * ‖L_c‖) * ‖w‖ * |dt| ^ 2 := by
  let F : ℝ → (E →L[ℝ] E) := fun t ↦ NormedSpace.exp (t • L_c) - (1 + t • L_c)
  let G : ℝ → (E →L[ℝ] E) := fun t ↦ NormedSpace.exp (t • L_c) * L_c - L_c
  let G' : ℝ → (E →L[ℝ] E) := fun t ↦ (NormedSpace.exp (t • L_c) * L_c) * L_c
  let M : ℝ := ‖L_c‖ ^ 2 * Real.exp (|dt| * ‖L_c‖)
  have hF_deriv : ∀ t ∈ Set.uIcc 0 dt, HasDerivWithinAt F (G t) (Set.uIcc 0 dt) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : E →L[ℝ] E) + u • L_c) L_c t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const L_c).const_add (1 : E →L[ℝ] E)
    exact ((hasDerivAt_exp_smul_const L_c t).sub hlin).hasDerivWithinAt
  have hG_deriv : ∀ t ∈ Set.uIcc 0 dt, HasDerivWithinAt G (G' t) (Set.uIcc 0 dt) t := fun t _ ↦
    (((hasDerivAt_exp_smul_const L_c t).mul_const L_c).sub_const L_c).hasDerivWithinAt
  have habs_uIcc : ∀ s ∈ Set.uIcc 0 dt, |s| ≤ |dt| := fun s hs ↦ by
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have hG'_bound : ∀ s ∈ Set.uIcc 0 dt, ‖G' s‖ ≤ M := fun s hs ↦ by
    have hexp_le : ‖NormedSpace.exp (s • L_c)‖ ≤ Real.exp (|dt| * ‖L_c‖) := by
      have h1 := TauCeti.norm_exp_smul_le
        (ContinuousLinearMap.norm_id_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1) L_c s
      rw [Real.norm_eq_abs, mul_comm] at h1
      exact h1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (habs_uIcc s hs) (norm_nonneg L_c)))
    calc
      ‖(NormedSpace.exp (s • L_c) * L_c) * L_c‖
          ≤ ‖NormedSpace.exp (s • L_c) * L_c‖ * ‖L_c‖ := norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp (s • L_c)‖ * ‖L_c‖) * ‖L_c‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (Real.exp (|dt| * ‖L_c‖) * ‖L_c‖) * ‖L_c‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) (norm_nonneg _)
      _ = M := by dsimp [M]; ring
  have hG_bound : ∀ t ∈ Set.uIcc 0 dt, ‖G t‖ ≤ M * |dt| := fun t ht ↦ by
    have hG0 : G 0 = 0 := by simp [G]
    have hstep := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hG_deriv hG'_bound (convex_uIcc (0 : ℝ) dt) Set.left_mem_uIcc ht
    rw [hG0, sub_zero, sub_zero, Real.norm_eq_abs] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (habs_uIcc t ht) (by dsimp [M]; positivity))
  have hF0 : F 0 = 0 := by simp [F]
  have hF_step := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hF_deriv hG_bound (convex_uIcc (0 : ℝ) dt) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hF0, sub_zero, sub_zero, Real.norm_eq_abs] at hF_step
  have hop : expPropagator L_c dt - eulerPropagator L_c dt = F dt := by
    rw [expPropagator_def, eulerPropagator_def]; rfl
  calc
    ‖expPropagator L_c dt w - eulerPropagator L_c dt w‖
        = ‖(expPropagator L_c dt - eulerPropagator L_c dt) w‖ := by rfl
    _ ≤ ‖F dt‖ * ‖w‖ := by
      rw [← hop]; exact (expPropagator L_c dt - eulerPropagator L_c dt).le_opNorm w
    _ ≤ (M * |dt| * |dt|) * ‖w‖ := mul_le_mul_of_nonneg_right hF_step (norm_nonneg w)
    _ = ‖L_c‖ ^ 2 * Real.exp (|dt| * ‖L_c‖) * ‖w‖ * |dt| ^ 2 := by dsimp [M]; ring

/-- Uniform positive truncation constant `C > 0` for `eulerPropagator` (`q = 1`) across any
bounded coarse domain `D` and timestep range `[0, dt_max]`. -/
theorem exists_eulerPropagator_truncation_on_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L_c : E →L[ℝ] E) {D : Set E} (hD : Bornology.IsBounded D) (dt_max : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ dt ∈ Set.Icc 0 dt_max, ∀ w ∈ D,
      ‖expPropagator L_c dt w - eulerPropagator L_c dt w‖ ≤ C * dt ^ (1 + 1) := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : E)
  let R_pos : ℝ := max 0 R
  let C : ℝ := max 1 (‖L_c‖ ^ 2 * Real.exp (dt_max * ‖L_c‖) * R_pos)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun dt hdt w hw ↦ ?_⟩
  have hdt0 : 0 ≤ dt := hdt.1
  have hw_norm : ‖w‖ ≤ R_pos := by
    have hball := hR hw
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    exact hball.trans (le_max_right 0 R)
  have hexp_le : Real.exp (|dt| * ‖L_c‖) ≤ Real.exp (dt_max * ‖L_c‖) := by
    rw [abs_of_nonneg hdt0]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdt.2 (norm_nonneg L_c))
  have hR_nonneg : 0 ≤ R_pos := le_max_left 0 R
  calc
    ‖expPropagator L_c dt w - eulerPropagator L_c dt w‖
        ≤ (‖L_c‖ ^ 2 * Real.exp (|dt| * ‖L_c‖) * ‖w‖) * dt ^ (1 + 1) := by
      simpa only [sq_abs] using norm_expPropagator_sub_eulerPropagator_le L_c dt w
    _ ≤ (‖L_c‖ ^ 2 * Real.exp (dt_max * ‖L_c‖) * R_pos) * dt ^ (1 + 1) := by gcongr
    _ ≤ C * dt ^ (1 + 1) := mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hdt0 2)

/-! ### One-Step Local Error Decomposition and Fine-Tuning Objective Bound -/

/-- One-step local approximation error `‖P_f u - effectivePropagator N_θ P_c P u‖`. -/
@[expose] noncomputable def stepError {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) : ℝ :=
  ‖P_f u - effectivePropagator N_θ P_c P u‖

/-- Unapplied definition of `stepError`. -/
theorem stepError_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) :
    stepError P_f N_θ P_c P = fun u ↦ ‖P_f u - effectivePropagator N_θ P_c P u‖ := by rfl

/-- Pointwise evaluation of `stepError`. -/
@[simp, grind =]
theorem stepError_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) :
    stepError P_f N_θ P_c P u = ‖P_f u - effectivePropagator N_θ P_c P u‖ := by rfl

/-- Super-resolution model approximation error `‖P_f u - N_θ (P_c_exact (P u))‖`. -/
@[expose] noncomputable def stepErrorA {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c_exact : U_c → U_c) (P : U_f → U_c) (u : U_f) : ℝ :=
  ‖P_f u - N_θ (P_c_exact (P u))‖

/-- Unapplied definition of `stepErrorA`. -/
theorem stepErrorA_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c_exact : U_c → U_c) (P : U_f → U_c) :
    stepErrorA P_f N_θ P_c_exact P = fun u ↦ ‖P_f u - N_θ (P_c_exact (P u))‖ := by rfl

/-- Pointwise evaluation of `stepErrorA`. -/
@[simp, grind =]
theorem stepErrorA_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c_exact : U_c → U_c) (P : U_f → U_c) (u : U_f) :
    stepErrorA P_f N_θ P_c_exact P u = ‖P_f u - N_θ (P_c_exact (P u))‖ := by rfl

/-- Coarse numerical integration error `‖N_θ (P_c_exact (P u)) - N_θ (P_c (P u))‖`. -/
@[expose] noncomputable def stepErrorB {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (N_θ : U_c → U_f) (P_c_exact P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) : ℝ :=
  ‖N_θ (P_c_exact (P u)) - N_θ (P_c (P u))‖

/-- Unapplied definition of `stepErrorB`. -/
theorem stepErrorB_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (N_θ : U_c → U_f) (P_c_exact P_c : U_c → U_c) (P : U_f → U_c) :
    stepErrorB N_θ P_c_exact P_c P =
      fun u ↦ ‖N_θ (P_c_exact (P u)) - N_θ (P_c (P u))‖ := by rfl

/-- Pointwise evaluation of `stepErrorB`. -/
@[simp, grind =]
theorem stepErrorB_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (N_θ : U_c → U_f) (P_c_exact P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) :
    stepErrorB N_θ P_c_exact P_c P u = ‖N_θ (P_c_exact (P u)) - N_θ (P_c (P u))‖ := by rfl

/-- Triangle-inequality decomposition of `stepError` into `stepErrorA + stepErrorB`. -/
theorem stepError_le_add {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c_exact P_c : U_c → U_c)
    (P : U_f → U_c) (u : U_f) :
    stepError P_f N_θ P_c P u ≤
      stepErrorA P_f N_θ P_c_exact P u + stepErrorB N_θ P_c_exact P_c P u := by
  rw [stepError_apply, effectivePropagator_apply, stepErrorA_apply, stepErrorB_apply]
  exact norm_sub_le_norm_sub_add_norm_sub (P_f u) (N_θ (P_c_exact (P u))) (N_θ (P_c (P u)))

/-- Under `L_N`-Lipschitz regularity of `N_θ` and `(q + 1)`-st order coarse truncation,
`stepErrorB` is bounded by `C * L_N * dt ^ (q + 1)`. -/
theorem stepErrorB_le {U_f U_c : Type*} [SeminormedAddCommGroup U_f] [SeminormedAddCommGroup U_c]
    {N_θ : U_c → U_f} {P_c_exact P_c : U_c → U_c} {P : U_f → U_c} {u : U_f}
    {L_N : ℝ≥0} {C dt : ℝ} {q : ℕ}
    (hN : LipschitzWith L_N N_θ)
    (htrunc : ‖P_c_exact (P u) - P_c (P u)‖ ≤ C * dt ^ (q + 1)) :
    stepErrorB N_θ P_c_exact P_c P u ≤ C * (L_N : ℝ) * dt ^ (q + 1) := by
  rw [stepErrorB_apply, ← dist_eq_norm]
  calc
    dist (N_θ (P_c_exact (P u))) (N_θ (P_c (P u)))
        ≤ (L_N : ℝ) * ‖P_c_exact (P u) - P_c (P u)‖ := by
      simpa [dist_eq_norm] using hN.dist_le_mul (P_c_exact (P u)) (P_c (P u))
    _ ≤ (L_N : ℝ) * (C * dt ^ (q + 1)) := mul_le_mul_of_nonneg_left htrunc L_N.coe_nonneg
    _ = C * (L_N : ℝ) * dt ^ (q + 1) := by ring

/-- Master one-step local approximation error bound `stepErrorA + C * L_N * dt ^ (q + 1)`. -/
theorem stepError_le_stepErrorA_add {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [SeminormedAddCommGroup U_c]
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c_exact P_c : U_c → U_c} {P : U_f → U_c}
    {u : U_f} {L_N : ℝ≥0} {C dt : ℝ} {q : ℕ}
    (hN : LipschitzWith L_N N_θ)
    (htrunc : ‖P_c_exact (P u) - P_c (P u)‖ ≤ C * dt ^ (q + 1)) :
    stepError P_f N_θ P_c P u ≤
      stepErrorA P_f N_θ P_c_exact P u + C * (L_N : ℝ) * dt ^ (q + 1) :=
  (stepError_le_add P_f N_θ P_c_exact P_c P u).trans (add_le_add le_rfl (stepErrorB_le hN htrunc))

/-- Trajectory-wise one-step error bound across a finite horizon `0 ≤ n ≤ M`. -/
theorem stepError_trajectory_le_stepErrorA_add {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [SeminormedAddCommGroup U_c]
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c_exact P_c : U_c → U_c} {P : U_f → U_c}
    {u_f : ℕ → U_f} {M q : ℕ} {L_N : ℝ≥0} {C dt : ℝ}
    (hN : LipschitzWith L_N N_θ)
    (htrunc : ∀ n ≤ M, ‖P_c_exact (P (u_f n)) - P_c (P (u_f n))‖ ≤ C * dt ^ (q + 1)) :
    ∀ n ≤ M, stepError P_f N_θ P_c P (u_f n) ≤
      stepErrorA P_f N_θ P_c_exact P (u_f n) + C * (L_N : ℝ) * dt ^ (q + 1) :=
  fun n hn ↦ stepError_le_stepErrorA_add hN (htrunc n hn)

/-- The coarse numerical integration bound `C * L_N * dt ^ (q + 1)` vanishes as `dt → 0`. -/
theorem tendsto_coarse_integ_bound_zero (C : ℝ) (L_N : ℝ≥0) (q : ℕ) :
    Filter.Tendsto (fun dt : ℝ ↦ C * (L_N : ℝ) * dt ^ (q + 1)) (nhds 0) (nhds 0) := by
  have h0 : (0 : ℝ) = C * (L_N : ℝ) * (0 : ℝ) ^ (q + 1) := by simp
  nth_rw 2 [h0]
  exact tendsto_const_nhds.mul ((continuous_pow (q + 1)).tendsto 0)

/-- `phase2Loss` equals the normalized sum of `stepError` across the training snapshots. -/
theorem phase2Loss_eq_sum_stepError {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (K : ℕ) (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (u_f : Fin (K + 1) → U_f) :
    phase2Loss K P_f N_θ P_c P u_f =
      (K : ℝ)⁻¹ * ∑ i : Fin (K + 1), stepError P_f N_θ P_c P (u_f i) := by
  simp only [phase2Loss_def, stepError_apply]

/-- Upper bound on `phase2Loss` for `0 < K` in terms of `stepErrorA` plus an $O(\Delta t^{q+1})$
coarse integration term. -/
theorem phase2Loss_le_sum_stepErrorA_add {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f] [SeminormedAddCommGroup U_c]
    {K : ℕ} (hK : 0 < K) {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c_exact P_c : U_c → U_c}
    {P : U_f → U_c} {u_f : Fin (K + 1) → U_f} {L_N : ℝ≥0} {C dt : ℝ} {q : ℕ}
    (hN : LipschitzWith L_N N_θ)
    (htrunc : ∀ i : Fin (K + 1), ‖P_c_exact (P (u_f i)) - P_c (P (u_f i))‖ ≤ C * dt ^ (q + 1)) :
    phase2Loss K P_f N_θ P_c P u_f ≤
      (K : ℝ)⁻¹ * (∑ i : Fin (K + 1), stepErrorA P_f N_θ P_c_exact P (u_f i)) +
        (((K : ℝ) + 1) / (K : ℝ)) * (C * (L_N : ℝ) * dt ^ (q + 1)) := by
  rw [phase2Loss_eq_sum_stepError]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    stepError_le_stepErrorA_add (P_f := P_f) hN (htrunc i)
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

/-! ### Substepped Reference Surrogate and Per-Step Diagnostics -/

/-- $\nu$-substepped coarse reference state `z_ref(u) = (P_c (dt / ν))^[ν] (P u)`. -/
@[expose] noncomputable def refCoarseStep {U_f U_c : Type*}
    (P_c : ℝ → U_c → U_c) (P : U_f → U_c) (dt : ℝ) (ν : ℕ) (u : U_f) : U_c :=
  (P_c (dt / (ν : ℝ)))^[ν] (P u)

/-- Unapplied definition of `refCoarseStep`. -/
theorem refCoarseStep_def {U_f U_c : Type*}
    (P_c : ℝ → U_c → U_c) (P : U_f → U_c) (dt : ℝ) (ν : ℕ) :
    refCoarseStep P_c P dt ν = fun u ↦ (P_c (dt / (ν : ℝ)))^[ν] (P u) := by rfl

/-- Pointwise evaluation of `refCoarseStep`. -/
@[simp, grind =]
theorem refCoarseStep_apply {U_f U_c : Type*}
    (P_c : ℝ → U_c → U_c) (P : U_f → U_c) (dt : ℝ) (ν : ℕ) (u : U_f) :
    refCoarseStep P_c P dt ν u = (P_c (dt / (ν : ℝ)))^[ν] (P u) := by rfl

/-- Diagnostic per-step total prediction error $e_n$ along `rollout P_f u₀ n`. -/
@[expose] noncomputable def diagErrorE {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (u₀ : U_f) (n : ℕ) : ℝ :=
  ‖P_f (rollout P_f u₀ n) - N_θ (P_c dt (P (rollout P_f u₀ n)))‖

/-- Unapplied definition of `diagErrorE`. -/
theorem diagErrorE_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (u₀ : U_f) :
    diagErrorE P_f N_θ P_c P dt u₀ =
      fun n ↦ ‖P_f (rollout P_f u₀ n) - N_θ (P_c dt (P (rollout P_f u₀ n)))‖ := by rfl

/-- Pointwise evaluation of `diagErrorE`. -/
@[simp, grind =]
theorem diagErrorE_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (u₀ : U_f) (n : ℕ) :
    diagErrorE P_f N_θ P_c P dt u₀ n =
      ‖P_f (rollout P_f u₀ n) - N_θ (P_c dt (P (rollout P_f u₀ n)))‖ := by rfl

/-- Diagnostic super-resolution residual $r_n$ evaluated against `refCoarseStep`. -/
@[expose] noncomputable def diagResidualR {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) : ℝ :=
  ‖P_f (rollout P_f u₀ n) - N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n))‖

/-- Unapplied definition of `diagResidualR`. -/
theorem diagResidualR_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) :
    diagResidualR P_f N_θ P_c P dt ν u₀ =
      fun n ↦ ‖P_f (rollout P_f u₀ n) - N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n))‖ := by
  rfl

/-- Pointwise evaluation of `diagResidualR`. -/
@[simp, grind =]
theorem diagResidualR_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    diagResidualR P_f N_θ P_c P dt ν u₀ n =
      ‖P_f (rollout P_f u₀ n) - N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n))‖ := by rfl

/-- Diagnostic numerical integration discrepancy $b_n$. -/
@[expose] noncomputable def diagIntegErrorB {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) : ℝ :=
  ‖N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n)) - N_θ (P_c dt (P (rollout P_f u₀ n)))‖

/-- Unapplied definition of `diagIntegErrorB`. -/
theorem diagIntegErrorB_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) :
    diagIntegErrorB P_f N_θ P_c P dt ν u₀ = fun n ↦
      ‖N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n)) -
        N_θ (P_c dt (P (rollout P_f u₀ n)))‖ := by rfl

/-- Pointwise evaluation of `diagIntegErrorB`. -/
@[simp, grind =]
theorem diagIntegErrorB_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    diagIntegErrorB P_f N_θ P_c P dt ν u₀ n =
      ‖N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n)) -
        N_θ (P_c dt (P (rollout P_f u₀ n)))‖ := by rfl

/-- Local bound tightness ratio $\tau_n = e_n / (r_n + b_n)$. -/
@[expose] noncomputable def tightnessRatio {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) : ℝ :=
  diagErrorE P_f N_θ P_c P dt u₀ n /
    (diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n)

/-- Unapplied definition of `tightnessRatio`. -/
theorem tightnessRatio_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) :
    tightnessRatio P_f N_θ P_c P dt ν u₀ = fun n ↦
      diagErrorE P_f N_θ P_c P dt u₀ n /
        (diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n) := by
  rfl

/-- Pointwise evaluation of `tightnessRatio`. -/
@[simp, grind =]
theorem tightnessRatio_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    tightnessRatio P_f N_θ P_c P dt ν u₀ n =
      diagErrorE P_f N_θ P_c P dt u₀ n /
        (diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n) := by
  rfl

/-- `diagErrorE` coincides with `stepError` evaluated at `rollout P_f u₀ n`. -/
theorem diagErrorE_eq_stepError {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (u₀ : U_f) (n : ℕ) :
    diagErrorE P_f N_θ P_c P dt u₀ n = stepError P_f N_θ (P_c dt) P (rollout P_f u₀ n) := by
  simp only [diagErrorE_apply, stepError_apply, effectivePropagator_apply]

/-- Nonnegativity of $e_n$. -/
theorem diagErrorE_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (u₀ : U_f) (n : ℕ) : 0 ≤ diagErrorE P_f N_θ P_c P dt u₀ n := norm_nonneg _

/-- Nonnegativity of $r_n$. -/
theorem diagResidualR_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    0 ≤ diagResidualR P_f N_θ P_c P dt ν u₀ n := norm_nonneg _

/-- Nonnegativity of $b_n$. -/
theorem diagIntegErrorB_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    0 ≤ diagIntegErrorB P_f N_θ P_c P dt ν u₀ n := norm_nonneg _

/-- Diagnostic triangle bound $e_n \le r_n + b_n$. -/
theorem diagErrorE_le_add {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    diagErrorE P_f N_θ P_c P dt u₀ n ≤
      diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n := by
  simpa only [diagErrorE_apply, diagResidualR_apply, diagIntegErrorB_apply, refCoarseStep_apply,
    stepError_apply, stepErrorA_apply, stepErrorB_apply, effectivePropagator_apply] using
    stepError_le_add P_f N_θ (fun w ↦ (P_c (dt / (ν : ℝ)))^[ν] w) (P_c dt) P (rollout P_f u₀ n)

/-- Reverse triangle bound $r_n - b_n \le e_n$. -/
theorem sub_le_diagErrorE {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    diagResidualR P_f N_θ P_c P dt ν u₀ n - diagIntegErrorB P_f N_θ P_c P dt ν u₀ n ≤
      diagErrorE P_f N_θ P_c P dt u₀ n := by
  rw [sub_le_iff_le_add, diagResidualR_apply, diagErrorE_apply, diagIntegErrorB_apply]
  have h := norm_sub_le_norm_sub_add_norm_sub (P_f (rollout P_f u₀ n))
    (N_θ (P_c dt (P (rollout P_f u₀ n)))) (N_θ (refCoarseStep P_c P dt ν (rollout P_f u₀ n)))
  rwa [norm_sub_rev (N_θ (P_c dt (P (rollout P_f u₀ n))))] at h

/-- The tightness ratio $\tau_n$ always lies in $[0, 1]$. -/
theorem tightnessRatio_mem_Icc {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : ℝ → U_c → U_c) (P : U_f → U_c)
    (dt : ℝ) (ν : ℕ) (u₀ : U_f) (n : ℕ) :
    tightnessRatio P_f N_θ P_c P dt ν u₀ n ∈ Set.Icc 0 1 := by
  rw [tightnessRatio_apply]
  have hsum := add_nonneg (diagResidualR_nonneg P_f N_θ P_c P dt ν u₀ n)
    (diagIntegErrorB_nonneg P_f N_θ P_c P dt ν u₀ n)
  refine ⟨div_nonneg (diagErrorE_nonneg P_f N_θ P_c P dt u₀ n) hsum, ?_⟩
  rcases hsum.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (diagErrorE_le_add P_f N_θ P_c P dt ν u₀ n)

/-- Guarded tightness characterization: for `0 < r_n + b_n`, $\tau_n = 1 \iff e_n = r_n + b_n$. -/
theorem tightnessRatio_eq_one_iff {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {dt : ℝ} {ν : ℕ} {u₀ : U_f} {n : ℕ}
    (hpos : 0 < diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n) :
    tightnessRatio P_f N_θ P_c P dt ν u₀ n = 1 ↔
      diagErrorE P_f N_θ P_c P dt u₀ n =
        diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n := by
  rw [tightnessRatio_apply, div_eq_one_iff_eq hpos.ne']

/-- Quantitative tightness defect bound `1 - τ_n ≤ 2 * b_n / (r_n + b_n)` when `0 < r_n + b_n`. -/
theorem one_sub_tightnessRatio_le {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {dt : ℝ} {ν : ℕ} {u₀ : U_f} {n : ℕ}
    (hpos : 0 < diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n) :
    1 - tightnessRatio P_f N_θ P_c P dt ν u₀ n ≤
      2 * diagIntegErrorB P_f N_θ P_c P dt ν u₀ n /
        (diagResidualR P_f N_θ P_c P dt ν u₀ n + diagIntegErrorB P_f N_θ P_c P dt ν u₀ n) := by
  rw [tightnessRatio_apply, one_sub_div hpos.ne', div_le_div_iff_of_pos_right hpos]
  linarith [sub_le_diagErrorE P_f N_θ P_c P dt ν u₀ n]

/-- When $b_n = 0$ and $0 < r_n$, the local bound is exact ($\tau_n = 1$). -/
theorem tightnessRatio_eq_one_of_diagIntegErrorB_eq_zero {U_f U_c : Type*}
    [SeminormedAddCommGroup U_f]
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : ℝ → U_c → U_c} {P : U_f → U_c}
    {dt : ℝ} {ν : ℕ} {u₀ : U_f} {n : ℕ}
    (hb : diagIntegErrorB P_f N_θ P_c P dt ν u₀ n = 0)
    (hr : 0 < diagResidualR P_f N_θ P_c P dt ν u₀ n) :
    tightnessRatio P_f N_θ P_c P dt ν u₀ n = 1 := by
  have hpos : 0 < diagResidualR P_f N_θ P_c P dt ν u₀ n +
      diagIntegErrorB P_f N_θ P_c P dt ν u₀ n := by linarith
  have hle1 := (tightnessRatio_mem_Icc P_f N_θ P_c P dt ν u₀ n).2
  have hle2 := one_sub_tightnessRatio_le hpos
  rw [hb, mul_zero, zero_div] at hle2; linarith

private theorem iterate_semigroup_mul {U_c : Type*} (P_c_exact : ℝ → U_c → U_c)
    (h0 : ∀ w, P_c_exact 0 w = w)
    (hadd : ∀ s t w, 0 ≤ s → 0 ≤ t → P_c_exact (s + t) w = P_c_exact s (P_c_exact t w))
    {h : ℝ} (hh : 0 ≤ h) :
    ∀ k : ℕ, ∀ w : U_c, P_c_exact ((k : ℝ) * h) w = (P_c_exact h)^[k] w
  | 0, w => by simp [h0]
  | k + 1, w => by
    have hsplit : ((k + 1 : ℕ) : ℝ) * h = h + (k : ℝ) * h := by push_cast; ring
    rw [hsplit, hadd h ((k : ℝ) * h) w hh (mul_nonneg (Nat.cast_nonneg k) hh),
      iterate_semigroup_mul P_c_exact h0 hadd hh k w, Function.iterate_succ_apply']

private theorem norm_iterate_sub_iterate_nonexpansive {U_c : Type*} [SeminormedAddCommGroup U_c]
    {F G : U_c → U_c} {ε : ℝ} (hF : LipschitzWith 1 F) (w : U_c) :
    ∀ k : ℕ, (∀ j < k, ‖F (G^[j] w) - G (G^[j] w)‖ ≤ ε) →
      ‖F^[k] w - G^[k] w‖ ≤ (k : ℝ) * ε
  | 0, _ => by simp
  | k + 1, hstep => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : ‖F (F^[k] w) - F (G^[k] w)‖ ≤ ‖F^[k] w - G^[k] w‖ := by
      simpa [dist_eq_norm] using hF.dist_le_mul (F^[k] w) (G^[k] w)
    have hih := norm_iterate_sub_iterate_nonexpansive hF w k
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    calc
      ‖F (F^[k] w) - G (G^[k] w)‖
          ≤ ‖F (F^[k] w) - F (G^[k] w)‖ + ‖F (G^[k] w) - G (G^[k] w)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (k : ℝ) * ε + ε := add_le_add (h1.trans hih) (hstep k (Nat.lt_succ_self k))
      _ = ((k + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- Uniform $\nu$-substepping error reduction: for a nonexpansive exact coarse semigroup and a
$q$-th order coarse integrator `P_c`, $\nu$ substeps of step `dt / ν` reduce the coarse error to
`C * dt ^ (q + 1) / ν ^ q` whenever local truncation holds along the $\nu$ substep iterates. -/
theorem norm_substep_error_le {U_c : Type*} [SeminormedAddCommGroup U_c]
    {P_c_exact P_c : ℝ → U_c → U_c} {dt C : ℝ} {ν q : ℕ}
    (h0 : ∀ w, P_c_exact 0 w = w)
    (hadd : ∀ s t w, 0 ≤ s → 0 ≤ t → P_c_exact (s + t) w = P_c_exact s (P_c_exact t w))
    (hdt : 0 ≤ dt) (hν : 0 < ν)
    (hnonexp : LipschitzWith 1 (P_c_exact (dt / (ν : ℝ)))) (w : U_c)
    (htrunc : ∀ j < ν,
      ‖P_c_exact (dt / (ν : ℝ)) ((P_c (dt / (ν : ℝ)))^[j] w) -
        P_c (dt / (ν : ℝ)) ((P_c (dt / (ν : ℝ)))^[j] w)‖ ≤ C * (dt / (ν : ℝ)) ^ (q + 1)) :
    ‖P_c_exact dt w - (P_c (dt / (ν : ℝ)))^[ν] w‖ ≤ C * dt ^ (q + 1) / (ν : ℝ) ^ q := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hh : 0 ≤ dt / (ν : ℝ) := div_nonneg hdt hν_pos.le
  have hdt_eq : (ν : ℝ) * (dt / (ν : ℝ)) = dt := mul_div_cancel₀ dt hν_pos.ne'
  rw [← hdt_eq, iterate_semigroup_mul P_c_exact h0 hadd hh ν w, hdt_eq]
  refine (norm_iterate_sub_iterate_nonexpansive hnonexp w ν htrunc).trans_eq ?_
  have hν_ne : (ν : ℝ) ≠ 0 := hν_pos.ne'
  rw [div_pow, pow_succ]; field_simp; ring

/-- For any integrator order `q ≥ 1`, `C * dt ^ (q + 1) / ν ^ q → 0` as `ν → ∞`. -/
theorem tendsto_substep_bound_zero (C dt : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto (fun ν : ℕ ↦ C * dt ^ (q + 1) / (ν : ℝ) ^ q) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun ν : ℕ ↦ ((ν : ℝ) ^ q)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((Filter.tendsto_pow_atTop (Nat.ne_of_gt hq)).comp tendsto_natCast_atTop_atTop)
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

/-- Substepping error reduction specialized to any `TauCeti.Semigroups.ContractionSemigroup` `S`
on a normed space `U_c`: since `‖S.realOperator t‖ ≤ 1`, `ν` substeps of a $q$-th order coarse
integrator reduce the coarse integration error to `C * dt ^ (q + 1) / ν ^ q` along any iterate
orbit satisfying the local truncation bound. -/
theorem norm_substep_error_contractionSemigroup_le {U_c : Type*}
    [NormedAddCommGroup U_c] [NormedSpace ℝ U_c]
    (S : TauCeti.Semigroups.ContractionSemigroup U_c)
    {P_c : ℝ → U_c → U_c} {dt C : ℝ} {ν q : ℕ}
    (hdt : 0 ≤ dt) (hν : 0 < ν) (w : U_c)
    (htrunc : ∀ j < ν,
      ‖S.realOperator (dt / (ν : ℝ)) ((P_c (dt / (ν : ℝ)))^[j] w) -
        P_c (dt / (ν : ℝ)) ((P_c (dt / (ν : ℝ)))^[j] w)‖ ≤ C * (dt / (ν : ℝ)) ^ (q + 1)) :
    ‖S.realOperator dt w - (P_c (dt / (ν : ℝ)))^[ν] w‖ ≤ C * dt ^ (q + 1) / (ν : ℝ) ^ q := by
  have hnonexp : LipschitzWith 1 (fun u : U_c ↦ S.realOperator (dt / (ν : ℝ)) u) :=
    (S.realOperator (dt / (ν : ℝ))).lipschitzWith.weaken
      (by exact_mod_cast S.contracting_real (dt / (ν : ℝ)))
  exact norm_substep_error_le (P_c_exact := fun t u ↦ S.realOperator t u)
    S.realOperator_zero_apply
    (fun s t u hs ht ↦ S.realOperator_add_apply s t hs ht u)
    hdt hν hnonexp w htrunc

private theorem expPropagator_neg_id (N : ℕ) [Fact (0 < N)] (t : ℝ) :
    expPropagator (-ContinuousLinearMap.id ℝ (AvgL1Grid N)) t =
      Real.exp (-t) • ContinuousLinearMap.id ℝ (AvgL1Grid N) := by
  let instRat : NormedAlgebra ℚ (AvgL1Grid N →L[ℝ] AvgL1Grid N) :=
    NormedAlgebra.restrictScalars ℚ ℝ (AvgL1Grid N →L[ℝ] AvgL1Grid N)
  have hsmul : t • (-ContinuousLinearMap.id ℝ (AvgL1Grid N)) =
      algebraMap ℝ (AvgL1Grid N →L[ℝ] AvgL1Grid N) (-t) := by
    ext u i; simp [Algebra.algebraMap_eq_smul_one]
  have hmap : algebraMap ℝ (AvgL1Grid N →L[ℝ] AvgL1Grid N) (NormedSpace.exp (-t)) =
      NormedSpace.exp (algebraMap ℝ (AvgL1Grid N →L[ℝ] AvgL1Grid N) (-t)) :=
    NormedSpace.map_exp (algebraMap ℝ (AvgL1Grid N →L[ℝ] AvgL1Grid N))
      (continuous_algebraMap ℝ _) (-t)
  rw [expPropagator_def, hsmul, ← hmap, ← congrFun Real.exp_eq_exp_ℝ (-t)]
  ext u i; simp [Algebra.algebraMap_eq_smul_one]

/-- Non-vacuity witness showing `norm_substep_error_le` is inhabited by a non-exact linear
dissipative exponential semigroup `expPropagator (-id)` and forward Euler `eulerPropagator (-id)`
on `AvgL1Grid 2` with `C > 0`, `ν = 2`, `q = 1`, `dt = 1`, and `w ≠ 0`. -/
theorem exists_norm_substep_error_witness :
    ∃ (L_c : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2) (C : ℝ) (w : AvgL1Grid 2),
      0 < C ∧ w ≠ 0 ∧
      expPropagator L_c (1 / 2) w ≠ eulerPropagator L_c (1 / 2) w ∧
      (∀ t ≥ (0 : ℝ), LipschitzWith 1 (fun u ↦ expPropagator L_c t u)) ∧
      (∀ j < 2,
        ‖expPropagator L_c (1 / (2 : ℕ)) ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w) -
          eulerPropagator L_c (1 / (2 : ℕ)) ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w)‖ ≤
          C * (1 / (2 : ℕ)) ^ (1 + 1)) ∧
      ‖expPropagator L_c 1 w - (eulerPropagator L_c (1 / (2 : ℕ)))^[2] w‖ ≤
        C * 1 ^ (1 + 1) / (2 : ℝ) ^ 1 := by
  obtain ⟨L_c, hL_c⟩ :
      ∃ L : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2, L = -ContinuousLinearMap.id ℝ (AvgL1Grid 2) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ v : AvgL1Grid 2, v = AvgL1Grid.ofFn ![1, 0] := ⟨_, rfl⟩
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : AvgL1Grid 2 ↦ v 0) h; rw [hw] at h0; norm_num at h0
  have hnonexp : ∀ t ≥ (0 : ℝ), LipschitzWith 1 (fun u ↦ expPropagator L_c t u) := by
    intro t ht
    have hnorm_le : ‖expPropagator L_c t‖ ≤ 1 := by
      rw [hL_c, expPropagator_neg_id 2 t, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hnorm1 : ‖ContinuousLinearMap.id ℝ (AvgL1Grid 2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) hnorm1).trans hexp_le
    exact (expPropagator L_c t).lipschitzWith.weaken (by exact_mod_cast hnorm_le)
  have hne_step : expPropagator L_c (1 / 2) w ≠ eulerPropagator L_c (1 / 2) w := by
    intro h
    have h0 := congrArg (fun v : AvgL1Grid 2 ↦ v 0) h
    rw [hL_c, expPropagator_neg_id 2 (1 / 2)] at h0
    simp [hw, eulerPropagator_apply] at h0
    have hlt := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
    linarith
  obtain ⟨C, hC_eq⟩ : ∃ c : ℝ, c = ‖L_c‖ ^ 2 * Real.exp ((1 / 2 : ℝ) * ‖L_c‖) * ‖w‖ := ⟨_, rfl⟩
  have hL_pos : 0 < ‖L_c‖ := by
    rw [norm_pos_iff]; intro h0
    have := congrArg (fun T : AvgL1Grid 2 →L[ℝ] AvgL1Grid 2 ↦ T w) h0
    rw [hL_c] at this
    exact hw_ne (neg_eq_zero.mp this)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have hE_norm : ‖eulerPropagator L_c (1 / (2 : ℕ)) w‖ ≤ ‖w‖ := by
    have hhalf : eulerPropagator L_c (1 / (2 : ℕ)) w = (1 / 2 : ℝ) • w := by
      ext i; rw [hL_c]; simp [eulerPropagator_apply]; ring
    rw [hhalf, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg w]
  have htrunc : ∀ j < 2,
      ‖expPropagator L_c (1 / (2 : ℕ)) ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w) -
        eulerPropagator L_c (1 / (2 : ℕ)) ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w)‖ ≤
        C * (1 / (2 : ℕ)) ^ (1 + 1) := by
    intro j hj
    have hj_norm : ‖(eulerPropagator L_c (1 / (2 : ℕ)))^[j] w‖ ≤ ‖w‖ := by
      interval_cases j
      · exact le_rfl
      · simpa only [Function.iterate_one] using hE_norm
    have hbase := norm_expPropagator_sub_eulerPropagator_le L_c (1 / (2 : ℕ))
      ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w)
    have habs : |(1 / (2 : ℕ) : ℝ)| = 1 / 2 := by norm_num
    rw [habs] at hbase
    have hcoeff_nonneg : 0 ≤ ‖L_c‖ ^ 2 * Real.exp ((1 / 2 : ℝ) * ‖L_c‖) := by positivity
    calc
      ‖expPropagator L_c (1 / (2 : ℕ)) ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w) -
          eulerPropagator L_c (1 / (2 : ℕ)) ((eulerPropagator L_c (1 / (2 : ℕ)))^[j] w)‖
          ≤ ‖L_c‖ ^ 2 * Real.exp ((1 / 2 : ℝ) * ‖L_c‖) *
              ‖(eulerPropagator L_c (1 / (2 : ℕ)))^[j] w‖ * (1 / 2) ^ 2 := hbase
      _ ≤ ‖L_c‖ ^ 2 * Real.exp ((1 / 2 : ℝ) * ‖L_c‖) * ‖w‖ * (1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_norm hcoeff_nonneg)
            (by norm_num)
      _ = C * (1 / (2 : ℕ)) ^ (1 + 1) := by rw [hC_eq]; norm_num
  have hfinal := norm_substep_error_le
    (P_c_exact := fun t u ↦ expPropagator L_c t u)
    (P_c := fun t u ↦ eulerPropagator L_c t u)
    (dt := 1) (C := C) (ν := 2) (q := 1)
    (fun u ↦ by simp [expPropagator_zero])
    (fun s t u _ _ ↦ by rw [expPropagator_add]; rfl)
    (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hnonexp (1 / 2) (by norm_num))
    w (by simpa only [Nat.cast_ofNat] using htrunc)
  refine ⟨L_c, C, w, hC_pos, hw_ne, hne_step, hnonexp, htrunc, ?_⟩
  simpa only [Nat.cast_ofNat] using hfinal

end Papers.arxiv_2509_12220
