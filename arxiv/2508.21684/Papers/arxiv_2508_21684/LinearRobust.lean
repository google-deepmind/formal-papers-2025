module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21684.LinearLQR

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Lyapunov Redesign and Practical Stability

Formalization of Section II-B (Proposition 1 on strict Lyapunov dissipation, exponential stability,
and sliding-mode finite-time/asymptotic convergence under Lyapunov-redesign disturbance rejection,
and Remark 2 on regularized Lyapunov-redesign dissipation and practical stability) of:
Anant A. Joshi, Saviz Mowlavi, and Mouhacine Benosman, *A Dual Ensemble Kalman Filter Approach to
Robust Control of Nonlinear Systems: An Application to Partial Differential Equations*,
`arXiv:2508.21684`.

## Main declarations

- `mulVec_linearRobustTerm_eq`: cancellation identity `B *ᵥ u_d = -(λ / ‖P x‖) • (P x)` under full
  row rank of `B` (`main.tex:275`).
- `linear_lyapunov_redesign_dissipation`: strict instantaneous Lyapunov dissipation
  `V'(x(t)) ≤ (‖d(t, x(t))‖ - λ(t, x(t))) ‖P x(t)‖ < 0` along Proposition 1 (`main.tex:259-276`).
- `linear_care_redesign_exp_stability`: Lyapunov stability and global exponential convergence of
  the linear robust controller when `P` solves the CARE (`main.tex:259-276`).
- `linear_lyapunov_redesign_asymptotic_stability`: Lyapunov stability and finite-time/asymptotic
  convergence for sliding-mode trajectories (`IsSlidingControlAffineTrajectory`) under
  `V̇_undist ≤ 0` and a uniform disturbance margin `δ > 0` (`README.md`, `## Formalization Notes`).
- `linear_regularized_dissipation`: instantaneous dissipation `V'(x(t)) ≤ -δ * r < 0` outside the
  boundary layer `‖P x‖ ≥ r` for the regularized robust controller (`main.tex:277-279`).
- `linear_regularized_practical_stability`: Remark 2 practical stability — finite-time entry and
  forward invariance of an explicit Euclidean ball around the origin (`main.tex:277-279`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.21684v1`, Section II-B,
lines 218–279):
- Assumption 2 and Proposition 1 (`main.tex:218-276`): `mulVec_linearRobustTerm_eq`,
  `linear_lyapunov_redesign_dissipation`, `linear_care_redesign_exp_stability`,
  `linear_lyapunov_redesign_asymptotic_stability`.
- Remark 2 (`main.tex:277-279`): `linear_regularized_dissipation`,
  `linear_regularized_practical_stability`.

## Formalization notes

See `Papers/arxiv_2508_21684/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2508_21684/Counterexamples.lean` regarding exponential stability under the CARE vs.
the uniform disturbance-margin hypothesis `∃ δ > 0, ∀ t ≥ 0, ∀ z, ‖d(t, z)‖ + δ ≤ λ(t, z)` when
only `V̇_undist ≤ 0` is assumed, and the wide pseudoinverse identity `B * B.pinv = 1` when `m > n`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

/-! ### Proposition 1 and Remark 2: Linear Lyapunov Redesign -/

section LinearRobustControl

variable {n m n₁ : Type*}

/-- Cancellation identity `B *ᵥ linearRobustTerm B P lam t x = -(λ(t, x) / ‖P *ᵥ x‖) • (P *ᵥ x)`
when `B` has full row rank and `P *ᵥ x ≠ 0` (`main.tex:275`). -/
theorem mulVec_linearRobustTerm_eq [Fintype n] [Fintype m]
    {B : Matrix n m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    (hB : B.rank = Fintype.card n) {t : ℝ} {x : n → ℝ} (hPx : P *ᵥ x ≠ 0) :
    B *ᵥ linearRobustTerm B P lam t x =
      -(lam t x / euclidNorm (P *ᵥ x)) • (P *ᵥ x) := by
  rw [linearRobustTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hPx), Matrix.mulVec_smul,
    mulVec_pinv_eq_self_of_rank hB]

private lemma linear_robust_lyapunov_deriv_bound [Fintype n] [Fintype m] [DecidableEq m]
    {sys : LTISystem n m} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    {lam : ℝ → (n → ℝ) → ℝ}
    (hP_symm : P.IsSymm)
    (hcl_nonpos : ∀ z : n → ℝ, (P *ᵥ z) ⬝ᵥ (Matrix.careClosedLoop sys.A sys.B R P *ᵥ z) ≤ 0)
    (hB : sys.B.rank = Fintype.card n) {x : ℝ → (n → ℝ)} {t : ℝ}
    (hdx : HasDerivAt x
      (sys.toControlAffine.a (x t) +
        sys.toControlAffine.b (x t) *ᵥ linearRobustControl sys.B R P lam t (x t) +
        sys.toControlAffine.d t (x t)) t)
    (hPx_ne : P *ᵥ x t ≠ 0) :
    ∃ dV : ℝ,
      HasDerivAt (fun τ ↦ linearQuadraticLyapunov P (x τ)) dV t ∧
      dV ≤ (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (P *ᵥ x t) := by
  refine ⟨_, hasDerivAt_linearQuadraticLyapunov hP_symm hdx, ?_⟩
  have hvec :
      sys.toControlAffine.a (x t) +
          sys.toControlAffine.b (x t) *ᵥ linearRobustControl sys.B R P lam t (x t) +
          sys.toControlAffine.d t (x t) =
        Matrix.careClosedLoop sys.A sys.B R P *ᵥ x t +
          sys.B *ᵥ linearRobustTerm sys.B P lam t (x t) + sys.d t (x t) := by
    simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
      LTISystem.toControlAffine_d, linearRobustControl_def, Matrix.careClosedLoop_def,
      Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [hvec, dotProduct_add, dotProduct_add, mulVec_linearRobustTerm_eq hB hPx_ne,
    dotProduct_smul, smul_eq_mul, ← euclidNorm_sq]
  have hcl := hcl_nonpos (x t)
  have hd_cs := dotProduct_le_euclidNorm (P *ᵥ x t) (sys.d t (x t))
  have hnorm_ne : euclidNorm (P *ᵥ x t) ≠ 0 := (euclidNorm_pos_of_ne_zero hPx_ne).ne'
  have hcancel :
      -(lam t (x t) / euclidNorm (P *ᵥ x t)) * euclidNorm (P *ᵥ x t) ^ 2 =
        -lam t (x t) * euclidNorm (P *ᵥ x t) := by
    field_simp
  linarith

private lemma care_robust_lyapunov_deriv_bound [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    {m₀ p₁ : ℝ} (hm₀ : 0 < m₀) (hp₁ : 0 < p₁)
    (hm₀_bound : ∀ z : n → ℝ,
      m₀ * euclidNorm z ^ 2 ≤
        z ⬝ᵥ (((sys.Bᵀ * P)ᴴ * R⁻¹ * (sys.Bᵀ * P)) *ᵥ z))
    (hp₁_bound : ∀ z : n → ℝ, z ⬝ᵥ (P *ᵥ z) ≤ p₁ * euclidNorm z ^ 2)
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P)
    (hP : P.PosDef) (hassn : IsLinearRobustAssumptions sys lam)
    {x : ℝ → (n → ℝ)} {t : ℝ} (ht : 0 ≤ t)
    (hdx : HasDerivAt x
      (sys.toControlAffine.a (x t) +
        sys.toControlAffine.b (x t) *ᵥ linearRobustControl sys.B R P lam t (x t) +
        sys.toControlAffine.d t (x t)) t)
    (hxt : x t ≠ 0) :
    ∃ dV : ℝ,
      HasDerivAt (fun τ ↦ linearQuadraticLyapunov P (x τ)) dV t ∧
      dV ≤ -(m₀ / p₁) * linearQuadraticLyapunov P (x t) := by
  have hPx_ne : P *ᵥ x t ≠ 0 := mulVec_ne_zero_of_posDef hP hxt
  refine ⟨_, hasDerivAt_linearQuadraticLyapunov hcare.1 hdx, ?_⟩
  have hvec :
      sys.toControlAffine.a (x t) +
          sys.toControlAffine.b (x t) *ᵥ linearRobustControl sys.B R P lam t (x t) +
          sys.toControlAffine.d t (x t) =
        Matrix.careClosedLoop sys.A sys.B R P *ᵥ x t +
          sys.B *ᵥ linearRobustTerm sys.B P lam t (x t) + sys.d t (x t) := by
    simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
      LTISystem.toControlAffine_d, linearRobustControl_def, Matrix.careClosedLoop_def,
      Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [hvec, dotProduct_add, dotProduct_add, mulVec_linearRobustTerm_eq hassn.rank_B hPx_ne,
    dotProduct_smul, smul_eq_mul, ← euclidNorm_sq]
  have hd_cs := dotProduct_le_euclidNorm (P *ᵥ x t) (sys.d t (x t))
  have hnorm_ne : euclidNorm (P *ᵥ x t) ≠ 0 := (euclidNorm_pos_of_ne_zero hPx_ne).ne'
  have hcancel :
      -(lam t (x t) / euclidNorm (P *ᵥ x t)) * euclidNorm (P *ᵥ x t) ^ 2 =
        -lam t (x t) * euclidNorm (P *ᵥ x t) := by
    field_simp
  have hmargin : euclidNorm (sys.d t (x t)) - lam t (x t) < 0 :=
    sub_neg.mpr (hassn.disturbance_bound t ht (x t)).2
  have hrob_neg :
      (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (P *ᵥ x t) ≤ 0 :=
    le_of_lt (mul_neg_of_neg_of_pos hmargin (euclidNorm_pos_of_ne_zero hPx_ne))
  have hcl_eq := care_closedLoop_quadForm_eq hcare (x t)
  have hM_quad :
      x t ⬝ᵥ (((sys.Bᵀ * P)ᴴ * R⁻¹ * (sys.Bᵀ * P)) *ᵥ x t) =
        (sys.Bᵀ *ᵥ (P *ᵥ x t)) ⬝ᵥ (R⁻¹ *ᵥ (sys.Bᵀ *ᵥ (P *ᵥ x t))) := by
    have hconj : (sys.Bᵀ * P)ᴴ = (sys.Bᵀ * P)ᵀ :=
      Matrix.conjTranspose_eq_transpose_of_trivial _
    rw [hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
    simp only [Matrix.mulVec_mulVec]
  have hm₀_x := hm₀_bound (x t)
  rw [hM_quad] at hm₀_x
  have hc_nonneg : 0 ≤ euclidNorm (C *ᵥ x t) ^ 2 := sq_nonneg _
  have hp₁_x := hp₁_bound (x t)
  have hk_mul : (m₀ / p₁) * linearQuadraticLyapunov P (x t) ≤
      (1 / 2 : ℝ) * (m₀ * euclidNorm (x t) ^ 2) := by
    rw [linearQuadraticLyapunov_apply]
    have h1 : (m₀ / p₁) * (x t ⬝ᵥ (P *ᵥ x t)) ≤ (m₀ / p₁) * (p₁ * euclidNorm (x t) ^ 2) :=
      mul_le_mul_of_nonneg_left hp₁_x (by positivity)
    have h2 : (m₀ / p₁) * (p₁ * euclidNorm (x t) ^ 2) = m₀ * euclidNorm (x t) ^ 2 := by
      rw [← mul_assoc, div_mul_cancel₀ m₀ hp₁.ne']
    linarith
  linarith

private lemma care_input_gramian_posDef [Fintype n] [Fintype m] [DecidableEq m]
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hB : B.rank = Fintype.card n) (hR : R.PosDef) (hP : P.PosDef) :
    ((Bᵀ * P)ᴴ * R⁻¹ * (Bᵀ * P)).PosDef := by
  have hBt_rank : Bᵀ.rank = Fintype.card n := by
    rw [Matrix.rank_transpose, hB]
  have hBt_inj : Function.Injective Bᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Bᵀ).mp hBt_rank
  have hinj_BtP : Function.Injective (Bᵀ * P).mulVec := by
    intro x y hxy
    apply hP.mulVec_injective
    apply hBt_inj
    simpa only [Matrix.mulVec_mulVec] using hxy
  exact hR.inv.conjTranspose_mul_mul_same hinj_BtP

private lemma mul_euclidNorm_le_mulVec_of_lower [Fintype n]
    {P : Matrix n n ℝ} {p₀ : ℝ}
    (hbound : ∀ z : n → ℝ, p₀ * euclidNorm z ^ 2 ≤ z ⬝ᵥ (P *ᵥ z)) (z : n → ℝ) :
    p₀ * euclidNorm z ≤ euclidNorm (P *ᵥ z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < euclidNorm z := euclidNorm_pos_of_ne_zero hz
    have hcs : z ⬝ᵥ (P *ᵥ z) ≤ euclidNorm z * euclidNorm (P *ᵥ z) :=
      dotProduct_le_euclidNorm z (P *ᵥ z)
    have h1 : p₀ * euclidNorm z ^ 2 ≤ euclidNorm z * euclidNorm (P *ᵥ z) :=
      (hbound z).trans hcs
    have h2 : p₀ * euclidNorm z * euclidNorm z ≤ euclidNorm (P *ᵥ z) * euclidNorm z := by
      linarith [show p₀ * euclidNorm z ^ 2 = p₀ * euclidNorm z * euclidNorm z by ring,
        show euclidNorm z * euclidNorm (P *ᵥ z) = euclidNorm (P *ᵥ z) * euclidNorm z by ring]
    exact le_of_mul_le_mul_right h2 hpos

private lemma exists_sqrt_lyapunov_le_mulVec [Fintype n] [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ z : n → ℝ, c₀ * Real.sqrt (linearQuadraticLyapunov P z) ≤ euclidNorm (P *ᵥ z) := by
  obtain ⟨p₀, hp₀, hbound⟩ := posDef_lower_quad hP
  refine ⟨Real.sqrt (2 * p₀), Real.sqrt_pos.mpr (by linarith), fun z ↦ ?_⟩
  have hnorm_bound := mul_euclidNorm_le_mulVec_of_lower hbound z
  have hcs := dotProduct_le_euclidNorm z (P *ᵥ z)
  have hV_le : 2 * p₀ * linearQuadraticLyapunov P z ≤ euclidNorm (P *ᵥ z) ^ 2 := by
    have h1 : p₀ * (z ⬝ᵥ (P *ᵥ z)) ≤ p₀ * (euclidNorm z * euclidNorm (P *ᵥ z)) :=
      mul_le_mul_of_nonneg_left hcs hp₀.le
    have h2 : (p₀ * euclidNorm z) * euclidNorm (P *ᵥ z) ≤
        euclidNorm (P *ᵥ z) * euclidNorm (P *ᵥ z) :=
      mul_le_mul_of_nonneg_right hnorm_bound (euclidNorm_nonneg _)
    rw [linearQuadraticLyapunov_apply]
    linarith [show p₀ * (euclidNorm z * euclidNorm (P *ᵥ z)) =
        (p₀ * euclidNorm z) * euclidNorm (P *ᵥ z) by ring,
      show euclidNorm (P *ᵥ z) * euclidNorm (P *ᵥ z) = euclidNorm (P *ᵥ z) ^ 2 by ring]
  rw [← Real.sqrt_mul (by linarith)]
  exact (Real.sqrt_le_sqrt hV_le).trans (Real.sqrt_sq (euclidNorm_nonneg (P *ᵥ z))).le

private lemma continuous_linearQuadraticLyapunov [Fintype n] (P : Matrix n n ℝ) :
    Continuous (linearQuadraticLyapunov P) := by
  have h : linearQuadraticLyapunov P = fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z)) :=
    funext (linearQuadraticLyapunov_def P)
  rw [h]
  dsimp only [dotProduct, Matrix.mulVec]
  fun_prop

private lemma antitoneOn_of_nonneg_pos_hasDerivAt_nonpos {g : ℝ → ℝ}
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_nonpos : ∀ t : ℝ, 0 ≤ t → 0 < g t → ∃ dg : ℝ, HasDerivAt g dg t ∧ dg ≤ 0) :
    AntitoneOn g (Set.Ici 0) := by
  classical
  intro t₀ ht₀ t₁ ht₁ ht₀₁
  by_contra! hlt
  have ht₀_lt_t₁ : t₀ < t₁ :=
    lt_of_le_of_ne ht₀₁ (fun h ↦ by subst h; exact lt_irrefl _ hlt)
  let S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | g s ≤ g t₀}
  have hg_cont_Icc : ContinuousOn g (Set.Icc t₀ t₁) :=
    hg_cont.mono (fun _ hs ↦ le_trans ht₀ hs.1)
  have hS_closed : IsClosed S :=
    hg_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have ht_star_mem : sSup S ∈ S :=
    hS_compact.sSup_mem ⟨t₀, ⟨⟨le_rfl, ht₀₁⟩, le_refl (g t₀)⟩⟩
  set t_star : ℝ := sSup S
  have hts : g t_star ≤ g t₀ := ht_star_mem.2
  have ht_star_lt_t₁ : t_star < t₁ :=
    lt_of_le_of_ne ht_star_mem.1.2 (fun h ↦ by linarith [h ▸ hts])
  have hg_pos_on_Ioo : ∀ s ∈ Set.Ioo t_star t₁, 0 < g s := by
    intro s hs
    by_contra! hle
    have hs_mem : s ∈ S :=
      ⟨⟨le_trans ht_star_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩,
        hle.trans (hg_nonneg t₀)⟩
    linarith [le_csSup hS_compact.bddAbove hs_mem, hs.1]
  let dg_fn : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Ioo t_star t₁ then
      Classical.choose (hg_nonpos s
        (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1))) (hg_pos_on_Ioo s hs))
    else 0
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope g dg_fn ht_star_lt_t₁
      (hg_cont_Icc.mono (Set.Icc_subset_Icc_left ht_star_mem.1.1))
      (fun s hs ↦ by
        simp only [dg_fn, hs, dite_true]
        exact (Classical.choose_spec (hg_nonpos s
          (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1)))
          (hg_pos_on_Ioo s hs))).1)
  have hdgc_nonpos : dg_fn c ≤ 0 := by
    simp only [dg_fn, hc_mem, dite_true]
    exact (Classical.choose_spec (hg_nonpos c
      (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hc_mem.1)))
      (hg_pos_on_Ioo c hc_mem))).2
  have hslope_pos : 0 < (g t₁ - g t_star) / (t₁ - t_star) :=
    div_pos (by linarith) (sub_pos.mpr ht_star_lt_t₁)
  linarith

/-- **Proposition 1 (Strict Lyapunov Dissipation, `main.tex:259-276`)**:
Under Assumption 2, along any closed-loop sliding-mode or classical trajectory of the linear robust
controller `u(t, x) = -K x + u_d(t, x)`, whenever `x(t) ≠ 0` (`t ≥ 0`), the derivative of
`V(x(t)) = (1/2) x(t)ᵀ P x(t)` satisfies
`V'(x(t)) ≤ (‖d(t, x(t))‖ - λ(t, x(t))) ‖P x(t)‖ < 0`. -/
theorem linear_lyapunov_redesign_dissipation [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P)
    (hR : R.PosDef) (hP : P.PosDef) (hassn : IsLinearRobustAssumptions sys lam)
    {x : ℝ → (n → ℝ)}
    (hx : IsSlidingControlAffineTrajectory sys.toControlAffine
      (linearRobustControl sys.B R P lam) x)
    {t : ℝ} (ht : 0 ≤ t) (hxt : x t ≠ 0) :
    ∃ dV : ℝ,
      HasDerivAt (fun τ ↦ linearQuadraticLyapunov P (x τ)) dV t ∧
      dV ≤ (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (P *ᵥ x t) ∧
      (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (P *ᵥ x t) < 0 := by
  have hPx_ne : P *ᵥ x t ≠ 0 := mulVec_ne_zero_of_posDef hP hxt
  obtain ⟨dV, hderiv, hle⟩ := linear_robust_lyapunov_deriv_bound hcare.1
    (care_closedLoop_quadForm_nonpos hcare hR) hassn.rank_B
    ((isSlidingControlAffineTrajectory_iff.mp hx).2 t ht hxt) hPx_ne
  refine ⟨dV, hderiv, hle, ?_⟩
  have hmargin : euclidNorm (sys.d t (x t)) - lam t (x t) < 0 :=
    sub_neg.mpr (hassn.disturbance_bound t ht (x t)).2
  exact mul_neg_of_neg_of_pos hmargin (euclidNorm_pos_of_ne_zero hPx_ne)

/-- **Proposition 1 (Exponential and Lyapunov Stability for CARE Solutions, `main.tex:259-276`)**:
When `P` solves the continuous algebraic Riccati equation with `P.PosDef`, `R.PosDef`, and
`IsLinearRobustAssumptions sys lam` (`rank B = n` and `0 ≤ ‖d(t, x)‖ < λ(t, x)`), the closed-loop
linear robust controller is both Lyapunov stable and globally exponentially stable across all
sliding-mode and classical trajectories `IsSlidingControlAffineTrajectory` (without requiring a
uniform margin `δ > 0` on `λ - ‖d‖`):
1. Lyapunov stability: for every `ε > 0`, there exists `δ > 0` such that `euclidNorm (x 0) < δ`
   implies `euclidNorm (x t) < ε` for all `t ≥ 0`.
2. Exponential convergence: there exist `C_exp > 0` and `α > 0` such that
   `euclidNorm (x t) ≤ C_exp * Real.exp (-α * t) * euclidNorm (x 0)` for all `t ≥ 0`, and
   `Tendsto x atTop (𝓝 0)`. -/
theorem linear_care_redesign_exp_stability [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P)
    (hR : R.PosDef) (hP : P.PosDef) (hassn : IsLinearRobustAssumptions sys lam) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys.toControlAffine
          (linearRobustControl sys.B R P lam) x →
        euclidNorm (x 0) < δ → ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) < ε) ∧
    (∃ C_exp α : ℝ, 0 < C_exp ∧ 0 < α ∧
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys.toControlAffine
          (linearRobustControl sys.B R P lam) x →
        ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) ≤ C_exp * Real.exp (-α * t) * euclidNorm (x 0)) ∧
    (∀ x : ℝ → (n → ℝ),
      IsSlidingControlAffineTrajectory sys.toControlAffine
        (linearRobustControl sys.B R P lam) x →
      Tendsto x atTop (𝓝 0)) := by
  by_cases hn : IsEmpty n
  · have hzero : ∀ x : ℝ → (n → ℝ), x = fun _ ↦ 0 := fun x ↦
      funext fun t ↦ funext fun i ↦ (hn.false i).elim
    refine ⟨fun ε hε ↦ ⟨1, zero_lt_one, fun x _ _ t _ ↦ ?_⟩,
      ⟨1, 1, zero_lt_one, zero_lt_one, fun x _ t _ ↦ ?_⟩,
      fun x _ ↦ ?_⟩
    · rw [hzero x, (euclidNorm_eq_zero_iff 0).mpr rfl]; exact hε
    · rw [hzero x, (euclidNorm_eq_zero_iff 0).mpr rfl, mul_zero]
    · rw [hzero x]; exact tendsto_const_nhds
  · rw [not_isEmpty_iff] at hn
    classical
    obtain ⟨m₀, hm₀, hm₀_bound⟩ :=
      posDef_lower_quad (care_input_gramian_posDef hassn.rank_B hR hP)
    obtain ⟨p₀, hp₀, hp₀_bound⟩ := posDef_lower_quad hP
    obtain ⟨p₁, hp₁, hp₁_bound⟩ := posDef_upper_quad hP
    let k : ℝ := m₀ / p₁
    have hk_pos : 0 < k := div_pos hm₀ hp₁
    let C_exp : ℝ := Real.sqrt (p₁ / p₀)
    have hC_pos : 0 < C_exp := Real.sqrt_pos.mpr (div_pos hp₁ hp₀)
    let α : ℝ := k / 2
    have hα_pos : 0 < α := half_pos hk_pos
    have hexp_bound :
        ∀ x : ℝ → (n → ℝ),
          IsSlidingControlAffineTrajectory sys.toControlAffine
            (linearRobustControl sys.B R P lam) x →
          ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) ≤ C_exp * Real.exp (-α * t) * euclidNorm (x 0) := by
      intro x hx t ht
      let v : ℝ → ℝ := fun τ ↦ linearQuadraticLyapunov P (x τ)
      have hv_nonneg : ∀ τ : ℝ, 0 ≤ v τ := fun τ ↦ by
        dsimp only [v]
        rw [linearQuadraticLyapunov_apply]
        have : 0 ≤ x τ ⬝ᵥ (P *ᵥ x τ) := by
          simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (x τ)
        linarith
      have hv_cont : ContinuousOn v (Set.Ici 0) :=
        (continuous_linearQuadraticLyapunov P).comp_continuousOn
          (isSlidingControlAffineTrajectory_iff.mp hx).1
      let g : ℝ → ℝ := fun τ ↦ Real.exp (k * τ) * v τ
      have hg_nonneg : ∀ τ : ℝ, 0 ≤ g τ := fun τ ↦
        mul_nonneg (Real.exp_pos _).le (hv_nonneg τ)
      have hg_cont : ContinuousOn g (Set.Ici 0) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hv_cont
      have hg_nonpos : ∀ τ : ℝ, 0 ≤ τ → 0 < g τ →
          ∃ dg : ℝ, HasDerivAt g dg τ ∧ dg ≤ 0 := by
        intro τ hτ hgτ
        have hvτ_pos : 0 < v τ := pos_of_mul_pos_right hgτ (Real.exp_pos _).le
        have hxτ : x τ ≠ 0 := by
          intro hzero
          have hvτ0 : v τ = 0 := by simp [v, hzero]
          linarith
        obtain ⟨dv, hd, hdv_le⟩ := care_robust_lyapunov_deriv_bound hm₀ hp₁ hm₀_bound hp₁_bound
          hcare hP hassn hτ ((isSlidingControlAffineTrajectory_iff.mp hx).2 τ hτ hxτ) hxτ
        have hexp_d : HasDerivAt (fun s ↦ Real.exp (k * s)) (Real.exp (k * τ) * k) τ := by
          simpa [mul_one] using ((hasDerivAt_id τ).const_mul k).exp
        refine ⟨_, hexp_d.mul hd, ?_⟩
        have hdg_eq :
            Real.exp (k * τ) * k * v τ + Real.exp (k * τ) * dv =
              Real.exp (k * τ) * (dv + k * v τ) := by ring
        rw [hdg_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hg_anti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_nonneg_pos_hasDerivAt_nonpos hg_nonneg hg_cont hg_nonpos
      have hgt : g t ≤ g 0 := hg_anti self_mem_Ici ht ht
      dsimp only [g, v] at hgt
      rw [mul_zero, Real.exp_zero, one_mul] at hgt
      have hvt_le : linearQuadraticLyapunov P (x t) ≤
          Real.exp (-k * t) * linearQuadraticLyapunov P (x 0) := by
        have hneg : Real.exp (-k * t) = (Real.exp (k * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
        rw [hneg]
        exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hgt)
      have hlow := hp₀_bound (x t)
      have hhigh := hp₁_bound (x 0)
      have hsq_bound :
          euclidNorm (x t) ^ 2 ≤ (C_exp * Real.exp (-α * t) * euclidNorm (x 0)) ^ 2 := by
        have hC_sq : C_exp ^ 2 = p₁ / p₀ := Real.sq_sqrt (div_nonneg hp₁.le hp₀.le)
        have hexp_sq : Real.exp (-α * t) ^ 2 = Real.exp (-k * t) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp only [α]; ring
        have hlin :
            p₀ * euclidNorm (x t) ^ 2 ≤ Real.exp (-k * t) * (p₁ * euclidNorm (x 0) ^ 2) := by
          rw [linearQuadraticLyapunov_apply, linearQuadraticLyapunov_apply] at hvt_le
          have h1 : Real.exp (-k * t) * (x 0 ⬝ᵥ (P *ᵥ x 0)) ≤
              Real.exp (-k * t) * (p₁ * euclidNorm (x 0) ^ 2) :=
            mul_le_mul_of_nonneg_left hhigh (Real.exp_pos _).le
          linarith
        have hdiv :
            euclidNorm (x t) ^ 2 ≤ (p₁ / p₀) * Real.exp (-k * t) * euclidNorm (x 0) ^ 2 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hp₀]
          linarith
        calc
          euclidNorm (x t) ^ 2
            ≤ (p₁ / p₀) * Real.exp (-k * t) * euclidNorm (x 0) ^ 2 := hdiv
          _ = C_exp ^ 2 * Real.exp (-α * t) ^ 2 * euclidNorm (x 0) ^ 2 := by rw [hC_sq, hexp_sq]
          _ = (C_exp * Real.exp (-α * t) * euclidNorm (x 0)) ^ 2 := by ring
      have hrhs_nonneg : 0 ≤ C_exp * Real.exp (-α * t) * euclidNorm (x 0) :=
        mul_nonneg (mul_nonneg hC_pos.le (Real.exp_pos _).le) (euclidNorm_nonneg _)
      nlinarith [euclidNorm_nonneg (x t)]
    refine ⟨?_, ⟨C_exp, α, hC_pos, hα_pos, hexp_bound⟩, ?_⟩
    · intro ε hε
      refine ⟨ε / C_exp, div_pos hε hC_pos, fun x hx hx0 t ht ↦ ?_⟩
      have hb := hexp_bound x hx t ht
      have hexp_le_one : Real.exp (-α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) ht)
      have h1 : C_exp * Real.exp (-α * t) * euclidNorm (x 0) ≤ C_exp * 1 * euclidNorm (x 0) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le_one hC_pos.le) (euclidNorm_nonneg _)
      have h2 : C_exp * euclidNorm (x 0) < ε := (lt_div_iff₀' hC_pos).mp hx0
      linarith
    · intro x hx
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlim : Tendsto (fun t : ℝ ↦ C_exp * Real.exp (-α * t) * euclidNorm (x 0))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)
        have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp h1
        simpa using (h2.const_mul C_exp).mul_const (euclidNorm (x 0))
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨T, hT⟩ := hlim ε hε
      refine ⟨max 0 T, fun t ht ↦ ?_⟩
      rw [dist_zero_right]
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have hb := hexp_bound x hx t ht0
      have hT_t := hT t (le_trans (le_max_right _ _) ht)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (mul_nonneg hC_pos.le (Real.exp_pos _).le)
          (euclidNorm_nonneg _))] at hT_t
      exact (norm_le_euclidNorm (x t)).trans_lt (hb.trans_lt hT_t)

/-- **Proposition 1 (Lyapunov and Finite-Time/Asymptotic Stability under Relaxed
`V̇_undist ≤ 0` and Uniform Margin, `main.tex:213, 259-276`)**:
When only nonpositivity `(P *ᵥ z) ⬝ᵥ (careClosedLoop sys.A sys.B R P *ᵥ z) ≤ 0` is assumed along
the undisturbed system, strengthening Assumption 2 with a uniform disturbance margin
`∃ δ > 0, ∀ t ≥ 0, ∀ z, ‖d(t, z)‖ + δ ≤ λ(t, z)` (`README.md`, `## Formalization Notes`)
guarantees both `(ε, η)` Lyapunov stability and finite-time/asymptotic convergence
`Tendsto x atTop (𝓝 0)` for all sliding-mode closed-loop trajectories
`IsSlidingControlAffineTrajectory`. -/
theorem linear_lyapunov_redesign_asymptotic_stability [Fintype n] [Fintype m] [DecidableEq m]
    {sys : LTISystem n m} {R : Matrix m m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    (hcl_nonpos : ∀ z : n → ℝ, (P *ᵥ z) ⬝ᵥ (Matrix.careClosedLoop sys.A sys.B R P *ᵥ z) ≤ 0)
    (hP : P.PosDef) (hassn : IsLinearRobustAssumptions sys lam)
    (hmargin : ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ z : n → ℝ, euclidNorm (sys.d t z) + δ ≤ lam t z) :
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys.toControlAffine
          (linearRobustControl sys.B R P lam) x →
        euclidNorm (x 0) < η → ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) < ε) ∧
    (∀ x : ℝ → (n → ℝ),
      IsSlidingControlAffineTrajectory sys.toControlAffine
        (linearRobustControl sys.B R P lam) x →
      Tendsto x atTop (𝓝 0)) := by
  by_cases hn : IsEmpty n
  · have hzero : ∀ x : ℝ → (n → ℝ), x = fun _ ↦ 0 := fun x ↦
      funext fun t ↦ funext fun i ↦ (hn.false i).elim
    refine ⟨fun ε hε ↦ ⟨1, zero_lt_one, fun x _ _ t _ ↦ ?_⟩, fun x _ ↦ ?_⟩
    · rw [hzero x, (euclidNorm_eq_zero_iff 0).mpr rfl]; exact hε
    · rw [hzero x]; exact tendsto_const_nhds
  · rw [not_isEmpty_iff] at hn
    obtain ⟨δ, hδ, hmargin_all⟩ := hmargin
    obtain ⟨c₀, hc₀, hc₀_bound⟩ := exists_sqrt_lyapunov_le_mulVec hP
    obtain ⟨p₀, hp₀, hp₀_bound⟩ := posDef_lower_quad hP
    obtain ⟨p₁, hp₁, hp₁_bound⟩ := posDef_upper_quad hP
    have htraj_props :
        ∀ x : ℝ → (n → ℝ),
          IsSlidingControlAffineTrajectory sys.toControlAffine
            (linearRobustControl sys.B R P lam) x →
          AntitoneOn (fun t ↦ linearQuadraticLyapunov P (x t)) (Set.Ici 0) ∧
          Tendsto x atTop (𝓝 0) := by
      intro x hx
      let v : ℝ → ℝ := fun t ↦ linearQuadraticLyapunov P (x t)
      have hv_nonneg : ∀ t : ℝ, 0 ≤ v t := fun t ↦ by
        dsimp only [v]; rw [linearQuadraticLyapunov_apply]
        have : 0 ≤ x t ⬝ᵥ (P *ᵥ x t) := by
          simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (x t)
        linarith
      have hv_eq_zero_iff : ∀ t : ℝ, v t = 0 ↔ x t = 0 := fun t ↦ by
        dsimp only [v]; rw [linearQuadraticLyapunov_apply]
        constructor
        · intro h0
          have hdot0 : x t ⬝ᵥ (P *ᵥ x t) = 0 := by linarith
          have hPx0 : P *ᵥ x t = 0 := by
            simpa using hP.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hdot0)
          exact hP.mulVec_injective (hPx0.trans (Matrix.mulVec_zero P).symm)
        · intro h0; simp [h0]
      have hv_cont : ContinuousOn v (Set.Ici 0) :=
        (continuous_linearQuadraticLyapunov P).comp_continuousOn
          (isSlidingControlAffineTrajectory_iff.mp hx).1
      have hv_neg_of_pos :
          ∀ t : ℝ, 0 ≤ t → 0 < v t →
            ∃ dv : ℝ, HasDerivAt v dv t ∧ dv ≤ -(δ * c₀) * Real.sqrt (v t) ∧ dv < 0 := by
        intro t ht hvt
        have hxt : x t ≠ 0 := (hv_eq_zero_iff t).not.mp (ne_of_gt hvt)
        have hPx_ne : P *ᵥ x t ≠ 0 := mulVec_ne_zero_of_posDef hP hxt
        obtain ⟨dV, hdV, hle⟩ := linear_robust_lyapunov_deriv_bound hP.1
          hcl_nonpos hassn.rank_B ((isSlidingControlAffineTrajectory_iff.mp hx).2 t ht hxt) hPx_ne
        have hm : euclidNorm (sys.d t (x t)) - lam t (x t) ≤ -δ := by
          linarith [hmargin_all t ht (x t)]
        have h1 :
            (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (P *ᵥ x t) ≤
              (-δ) * euclidNorm (P *ᵥ x t) :=
          mul_le_mul_of_nonneg_right hm (euclidNorm_nonneg _)
        have h2 : (-δ) * euclidNorm (P *ᵥ x t) ≤ -(δ * c₀) * Real.sqrt (v t) := by
          nlinarith [hc₀_bound (x t)]
        have h3 : -(δ * c₀) * Real.sqrt (v t) < 0 :=
          mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hδ hc₀)) (Real.sqrt_pos.mpr hvt)
        exact ⟨dV, hdV, hle.trans (h1.trans h2), hle.trans_lt ((h1.trans h2).trans_lt h3)⟩
      have hv_absorb : ∀ t₀ : ℝ, 0 ≤ t₀ → v t₀ = 0 → ∀ t : ℝ, t₀ ≤ t → v t = 0 := by
        intro t₀ ht₀ hvt₀ t₁ ht₁
        by_contra hne
        have hvt₁_pos : 0 < v t₁ := lt_of_le_of_ne (hv_nonneg t₁) (Ne.symm hne)
        have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁ (fun h ↦ hne (h ▸ hvt₀))
        let S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | v s = 0}
        have hv_cont_Icc : ContinuousOn v (Set.Icc t₀ t₁) :=
          hv_cont.mono (fun _ hs ↦ le_trans ht₀ hs.1)
        have hS_closed : IsClosed S :=
          hv_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        have hS_compact : IsCompact S :=
          isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
        have ht_star_mem : sSup S ∈ S :=
          hS_compact.sSup_mem ⟨t₀, ⟨⟨le_rfl, le_of_lt ht₀_lt_t₁⟩, hvt₀⟩⟩
        set t_star : ℝ := sSup S
        have ht_star_lt_t₁ : t_star < t₁ :=
          lt_of_le_of_ne ht_star_mem.1.2 (fun h ↦ hne (h ▸ ht_star_mem.2))
        have hv_pos_on_Ioo : ∀ s ∈ Set.Ioo t_star t₁, 0 < v s := by
          intro s hs
          refine lt_of_le_of_ne (hv_nonneg s) (fun hvs0 ↦ ?_)
          have hs_mem : s ∈ S :=
            ⟨⟨le_trans ht_star_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩, hvs0.symm⟩
          linarith [le_csSup hS_compact.bddAbove hs_mem, hs.1]
        let dv_fn : ℝ → ℝ := fun s ↦
          if hs : s ∈ Set.Ioo t_star t₁ then
            Classical.choose (hv_neg_of_pos s
              (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1))) (hv_pos_on_Ioo s hs))
          else 0
        obtain ⟨c, hc_mem, hc_slope⟩ :=
          exists_hasDerivAt_eq_slope v dv_fn ht_star_lt_t₁
            (hv_cont_Icc.mono (Set.Icc_subset_Icc_left ht_star_mem.1.1))
            (fun s hs ↦ by
              simp only [dv_fn, hs, dite_true]
              exact (Classical.choose_spec (hv_neg_of_pos s
                (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1)))
                (hv_pos_on_Ioo s hs))).1)
        have hdvc_neg : dv_fn c < 0 := by
          simp only [dv_fn, hc_mem, dite_true]
          exact (Classical.choose_spec (hv_neg_of_pos c
            (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hc_mem.1)))
            (hv_pos_on_Ioo c hc_mem))).2.2
        rw [ht_star_mem.2, sub_zero] at hc_slope
        have hslope_pos : 0 < v t₁ / (t₁ - t_star) :=
          div_pos hvt₁_pos (sub_pos.mpr ht_star_lt_t₁)
        linarith
      have hv_anti : AntitoneOn v (Set.Ici 0) := by
        intro t₀ ht₀ t₁ ht₁ ht₀₁
        by_contra! hlt
        by_cases hvt₀ : v t₀ = 0
        · exact absurd (hv_absorb t₀ ht₀ hvt₀ t₁ ht₀₁) (by linarith)
        · have hvt₀_pos : 0 < v t₀ := lt_of_le_of_ne (hv_nonneg t₀) (Ne.symm hvt₀)
          have ht₀_lt_t₁ : t₀ < t₁ :=
            lt_of_le_of_ne ht₀₁ (fun h ↦ by subst h; exact lt_irrefl _ hlt)
          let S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | v s ≤ v t₀}
          have hv_cont_Icc : ContinuousOn v (Set.Icc t₀ t₁) :=
            hv_cont.mono (fun _ hs ↦ le_trans ht₀ hs.1)
          have hS_closed : IsClosed S :=
            hv_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hS_compact : IsCompact S :=
            isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
          have ht_star_mem : sSup S ∈ S :=
            hS_compact.sSup_mem ⟨t₀, ⟨⟨le_rfl, ht₀₁⟩, le_refl (v t₀)⟩⟩
          set t_star : ℝ := sSup S
          have hts : v t_star ≤ v t₀ := ht_star_mem.2
          have ht_star_lt_t₁ : t_star < t₁ :=
            lt_of_le_of_ne ht_star_mem.1.2 (fun h ↦ by linarith [h ▸ hts])
          have hv_pos_on_Ioo : ∀ s ∈ Set.Ioo t_star t₁, 0 < v s := by
            intro s hs
            by_contra! hle
            have hs_mem : s ∈ S :=
              ⟨⟨le_trans ht_star_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩,
                hle.trans hvt₀_pos.le⟩
            linarith [le_csSup hS_compact.bddAbove hs_mem, hs.1]
          let dv_fn : ℝ → ℝ := fun s ↦
            if hs : s ∈ Set.Ioo t_star t₁ then
              Classical.choose (hv_neg_of_pos s
                (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1))) (hv_pos_on_Ioo s hs))
            else 0
          obtain ⟨c, hc_mem, hc_slope⟩ :=
            exists_hasDerivAt_eq_slope v dv_fn ht_star_lt_t₁
              (hv_cont_Icc.mono (Set.Icc_subset_Icc_left ht_star_mem.1.1))
              (fun s hs ↦ by
                simp only [dv_fn, hs, dite_true]
                exact (Classical.choose_spec (hv_neg_of_pos s
                  (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1)))
                  (hv_pos_on_Ioo s hs))).1)
          have hdvc_neg : dv_fn c < 0 := by
            simp only [dv_fn, hc_mem, dite_true]
            exact (Classical.choose_spec (hv_neg_of_pos c
              (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hc_mem.1)))
              (hv_pos_on_Ioo c hc_mem))).2.2
          have hslope_pos : 0 < (v t₁ - v t_star) / (t₁ - t_star) :=
            div_pos (by linarith) (sub_pos.mpr ht_star_lt_t₁)
          linarith
      set κ : ℝ := δ * c₀ / 2
      have hκ : 0 < κ := by dsimp only [κ]; positivity
      set T_star : ℝ := Real.sqrt (v 0) / κ + 1
      have hT_star_pos : 0 < T_star := by
        dsimp only [T_star]
        linarith [div_nonneg (Real.sqrt_nonneg (v 0)) (le_of_lt hκ)]
      have hex_zero : ∃ t₀ ∈ Set.Icc (0 : ℝ) T_star, v t₀ = 0 := by
        by_contra hall_ne
        push Not at hall_ne
        have hall_pos : ∀ t ∈ Set.Icc (0 : ℝ) T_star, 0 < v t := fun t ht ↦
          lt_of_le_of_ne (hv_nonneg t) (Ne.symm (hall_ne t ht))
        let w : ℝ → ℝ := fun t ↦ Real.sqrt (v t)
        have hw_cont : ContinuousOn w (Set.Icc 0 T_star) :=
          (hv_cont.mono (show Set.Icc 0 T_star ⊆ Set.Ici 0 from fun _ hs ↦ hs.1)).sqrt
        have hw_deriv_ex :
            ∀ s ∈ Set.Ioo (0 : ℝ) T_star,
              ∃ dw : ℝ, HasDerivAt w dw s ∧ dw ≤ -κ := by
          intro s hs
          have hvs : 0 < v s := hall_pos s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
          obtain ⟨dv_s, hdvs, hdvs_le, _⟩ := hv_neg_of_pos s (le_of_lt hs.1) hvs
          have hsqrt_deriv : HasDerivAt w (dv_s / (2 * Real.sqrt (v s))) s := by
            refine ((Real.hasDerivAt_sqrt hvs.ne').comp s hdvs).congr_deriv ?_
            ring
          refine ⟨dv_s / (2 * Real.sqrt (v s)), hsqrt_deriv, ?_⟩
          have hsqrt_pos : 0 < Real.sqrt (v s) := Real.sqrt_pos.mpr hvs
          rw [div_le_iff₀ (by linarith)]
          dsimp only [κ]
          nlinarith
        let dw_fn : ℝ → ℝ := fun s ↦
          if hs : s ∈ Set.Ioo (0 : ℝ) T_star then Classical.choose (hw_deriv_ex s hs) else 0
        obtain ⟨c, hc_mem, hc_slope⟩ :=
          exists_hasDerivAt_eq_slope w dw_fn hT_star_pos hw_cont
            (fun s hs ↦ by
              simp only [dw_fn, hs, dite_true]
              exact (Classical.choose_spec (hw_deriv_ex s hs)).1)
        have hwc_le : dw_fn c ≤ -κ := by
          simp only [dw_fn, hc_mem, dite_true]
          exact (Classical.choose_spec (hw_deriv_ex c hc_mem)).2
        rw [sub_zero, eq_div_iff hT_star_pos.ne'] at hc_slope
        have hwT_nonneg : 0 ≤ w T_star := Real.sqrt_nonneg _
        have hmul_eq : κ * T_star = w 0 + κ := by
          dsimp only [T_star, w]; field_simp
        nlinarith
      obtain ⟨t₀, ht₀_mem, hvt₀⟩ := hex_zero
      refine ⟨hv_anti, tendsto_atTop_of_eventually_const (i₀ := T_star) fun t ht ↦ ?_⟩
      exact (hv_eq_zero_iff t).mp (hv_absorb t₀ ht₀_mem.1 hvt₀ t (le_trans ht₀_mem.2 ht))
    refine ⟨?_, fun x hx ↦ (htraj_props x hx).2⟩
    intro ε hε
    let C_lyap : ℝ := Real.sqrt (p₁ / p₀)
    have hC_pos : 0 < C_lyap := Real.sqrt_pos.mpr (div_pos hp₁ hp₀)
    refine ⟨ε / C_lyap, div_pos hε hC_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hvt_le : linearQuadraticLyapunov P (x t) ≤ linearQuadraticLyapunov P (x 0) :=
      (htraj_props x hx).1 self_mem_Ici ht ht
    have hlow := hp₀_bound (x t)
    have hhigh := hp₁_bound (x 0)
    rw [linearQuadraticLyapunov_apply, linearQuadraticLyapunov_apply] at hvt_le
    have hC_sq : C_lyap ^ 2 = p₁ / p₀ := Real.sq_sqrt (div_nonneg hp₁.le hp₀.le)
    have hsq : euclidNorm (x t) ^ 2 ≤ (C_lyap * euclidNorm (x 0)) ^ 2 := by
      have hdiv : euclidNorm (x t) ^ 2 ≤ (p₁ / p₀) * euclidNorm (x 0) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp₀]; linarith
      calc euclidNorm (x t) ^ 2 ≤ (p₁ / p₀) * euclidNorm (x 0) ^ 2 := hdiv
        _ = C_lyap ^ 2 * euclidNorm (x 0) ^ 2 := by rw [hC_sq]
        _ = (C_lyap * euclidNorm (x 0)) ^ 2 := by ring
    have hle : euclidNorm (x t) ≤ C_lyap * euclidNorm (x 0) := by
      have hrhs : 0 ≤ C_lyap * euclidNorm (x 0) := mul_nonneg hC_pos.le (euclidNorm_nonneg (x 0))
      nlinarith [euclidNorm_nonneg (x t)]
    have hlt : C_lyap * euclidNorm (x 0) < ε := (lt_div_iff₀' hC_pos).mp hx0
    linarith

/-- **Remark 2 (Instantaneous Dissipation of the Regularized Controller, `main.tex:277-279`)**:
For `0 < r` and `0 < δ`, along the regularized robust controller
`u(t, x) = -(careGain B R P *ᵥ x) + linearRegularizedRobustTerm B P lam r t x`,
whenever `r ≤ euclidNorm (P *ᵥ x t)` and `euclidNorm (sys.d t (x t)) + δ ≤ lam t (x t)`,
the Lyapunov derivative at `t ≥ 0` satisfies `V'(x(t)) ≤ -δ * r < 0`. -/
theorem linear_regularized_dissipation [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    {r δ : ℝ} (hr_pos : 0 < r) (hδ_pos : 0 < δ)
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P) (hR : R.PosDef)
    (hB : sys.B.rank = Fintype.card n)
    {x : ℝ → (n → ℝ)}
    (hx : IsControlAffineTrajectory sys.toControlAffine
      (fun τ z ↦ -(Matrix.careGain sys.B R P *ᵥ z) +
        linearRegularizedRobustTerm sys.B P lam r τ z) x)
    {t : ℝ} (ht : 0 ≤ t) (hr_le : r ≤ euclidNorm (P *ᵥ x t))
    (hmargin : euclidNorm (sys.d t (x t)) + δ ≤ lam t (x t)) :
    ∃ dV : ℝ,
      HasDerivAt (fun τ ↦ linearQuadraticLyapunov P (x τ)) dV t ∧
      dV ≤ -δ * r ∧
      -δ * r < 0 := by
  have hPx_pos : 0 < euclidNorm (P *ᵥ x t) := lt_of_lt_of_le hr_pos hr_le
  have hPx_ne : P *ᵥ x t ≠ 0 := (euclidNorm_eq_zero_iff _).not.mp hPx_pos.ne'
  have hdx := isControlAffineTrajectory_iff.mp hx t ht
  refine ⟨_, hasDerivAt_linearQuadraticLyapunov hcare.1 hdx, ?_, by nlinarith⟩
  have hreg_eq :
      linearRegularizedRobustTerm sys.B P lam r t (x t) =
        linearRobustTerm sys.B P lam t (x t) := by
    rw [linearRegularizedRobustTerm_def, linearRobustTerm_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hPx_ne), max_eq_left hr_le]
  have hvec :
      sys.toControlAffine.a (x t) +
          sys.toControlAffine.b (x t) *ᵥ
            (-(Matrix.careGain sys.B R P *ᵥ x t) +
              linearRegularizedRobustTerm sys.B P lam r t (x t)) +
          sys.toControlAffine.d t (x t) =
        Matrix.careClosedLoop sys.A sys.B R P *ᵥ x t +
          sys.B *ᵥ linearRobustTerm sys.B P lam t (x t) + sys.d t (x t) := by
    rw [hreg_eq]
    simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
      LTISystem.toControlAffine_d, Matrix.careClosedLoop_def, Matrix.mulVec_add,
      Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [hvec, dotProduct_add, dotProduct_add, mulVec_linearRobustTerm_eq hB hPx_ne,
    dotProduct_smul, smul_eq_mul, ← euclidNorm_sq]
  have hcl := care_closedLoop_quadForm_nonpos hcare hR (x t)
  have hd_cs := dotProduct_le_euclidNorm (P *ᵥ x t) (sys.d t (x t))
  have hnorm_ne : euclidNorm (P *ᵥ x t) ≠ 0 := hPx_pos.ne'
  have hcancel :
      -(lam t (x t) / euclidNorm (P *ᵥ x t)) * euclidNorm (P *ᵥ x t) ^ 2 =
        -lam t (x t) * euclidNorm (P *ᵥ x t) := by
    field_simp
  have hm : euclidNorm (sys.d t (x t)) - lam t (x t) ≤ -δ := by linarith
  nlinarith

/-- **Remark 2 (Practical Stability of the Regularized Controller, `main.tex:277-279`)**:
For `0 < r`, along any closed-loop trajectory of the regularized robust controller
`u(t, x) = -(careGain B R P *ᵥ x) + linearRegularizedRobustTerm B P lam r t x`
under the CARE and Assumption 2, there exists a uniform ball radius `R_ball > 0`
such that every trajectory enters and remains inside `{z | euclidNorm z ≤ R_ball}` in finite
time. -/
theorem linear_regularized_practical_stability [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} {lam : ℝ → (n → ℝ) → ℝ}
    {r : ℝ} (hr_pos : 0 < r)
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P)
    (hR : R.PosDef) (hP : P.PosDef) (hassn : IsLinearRobustAssumptions sys lam) :
    ∃ R_ball : ℝ, 0 < R_ball ∧
      ∀ x : ℝ → (n → ℝ),
        IsControlAffineTrajectory sys.toControlAffine
          (fun τ z ↦ -(Matrix.careGain sys.B R P *ᵥ z) +
            linearRegularizedRobustTerm sys.B P lam r τ z) x →
        ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → euclidNorm (x t) ≤ R_ball := by
  by_cases hn : IsEmpty n
  · refine ⟨1, zero_lt_one, fun x _ ↦ ⟨0, le_rfl, fun t _ ↦ ?_⟩⟩
    have hx0 : x t = 0 := funext fun i ↦ (hn.false i).elim
    rw [hx0, (euclidNorm_eq_zero_iff 0).mpr rfl]
    exact zero_le_one
  · rw [not_isEmpty_iff] at hn
    classical
    obtain ⟨m₀, hm₀, hm₀_bound⟩ :=
      posDef_lower_quad (care_input_gramian_posDef hassn.rank_B hR hP)
    obtain ⟨p₀, hp₀, hp₀_bound⟩ := posDef_lower_quad hP
    obtain ⟨p₁, hp₁, hp₁_bound⟩ := posDef_upper_quad hP
    let k : ℝ := m₀ / p₁
    have hk_pos : 0 < k := div_pos hm₀ hp₁
    let c_r : ℝ := (1 / 2 : ℝ) * p₁ * (r / p₀) ^ 2 + 1
    have hcr_pos : 0 < c_r := by dsimp only [c_r]; positivity
    let R_ball : ℝ := Real.sqrt (2 * c_r / p₀) + 1
    have hR_pos : 0 < R_ball := by
      dsimp only [R_ball]
      linarith [Real.sqrt_nonneg (2 * c_r / p₀)]
    have hcr_imp_r : ∀ z : n → ℝ, c_r ≤ linearQuadraticLyapunov P z → r < euclidNorm (P *ᵥ z) := by
      intro z hVz
      have hp₁_z := hp₁_bound z
      rw [linearQuadraticLyapunov_apply] at hVz
      have hsq_lt : (r / p₀) ^ 2 < euclidNorm z ^ 2 := by
        have h1 : (1 / 2 : ℝ) * p₁ * (r / p₀) ^ 2 < (1 / 2 : ℝ) * p₁ * euclidNorm z ^ 2 := by
          dsimp only [c_r] at hVz
          linarith
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have hdiv_lt : r / p₀ < euclidNorm z := by
        nlinarith [div_nonneg hr_pos.le hp₀.le, euclidNorm_nonneg z]
      have hp₀_mul : r < p₀ * euclidNorm z := by
        rw [mul_comm]
        exact (div_lt_iff₀ hp₀).mp hdiv_lt
      exact hp₀_mul.trans_le (mul_euclidNorm_le_mulVec_of_lower hp₀_bound z)
    refine ⟨R_ball, hR_pos, fun x hx ↦ ?_⟩
    let v : ℝ → ℝ := fun τ ↦ linearQuadraticLyapunov P (x τ)
    have hv_deriv_all : ∀ τ : ℝ, 0 ≤ τ → ∃ dv : ℝ, HasDerivAt v dv τ := fun τ hτ ↦
      ⟨_, hasDerivAt_linearQuadraticLyapunov hcare.1 (isControlAffineTrajectory_iff.mp hx τ hτ)⟩
    have hv_cont : ContinuousOn v (Set.Ici 0) := fun τ hτ ↦
      (Classical.choose_spec (hv_deriv_all τ hτ)).continuousAt.continuousWithinAt
    have hv_outside_deriv :
        ∀ τ : ℝ, 0 ≤ τ → c_r ≤ v τ →
          ∃ dv : ℝ, HasDerivAt v dv τ ∧ dv ≤ -(k * c_r) := by
      intro τ hτ hvτ
      have hr_lt : r < euclidNorm (P *ᵥ x τ) := hcr_imp_r (x τ) hvτ
      have hPx_ne : P *ᵥ x τ ≠ 0 :=
        (euclidNorm_eq_zero_iff _).not.mp (lt_trans hr_pos hr_lt).ne'
      have hxτ : x τ ≠ 0 := fun h0 ↦ hPx_ne (by rw [h0, Matrix.mulVec_zero])
      have hreg_eq :
          linearRegularizedRobustTerm sys.B P lam r τ (x τ) =
            linearRobustTerm sys.B P lam τ (x τ) := by
        rw [linearRegularizedRobustTerm_def, linearRobustTerm_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hPx_ne), max_eq_left hr_lt.le]
      have hdx_rob :
          HasDerivAt x
            (sys.toControlAffine.a (x τ) +
              sys.toControlAffine.b (x τ) *ᵥ linearRobustControl sys.B R P lam τ (x τ) +
              sys.toControlAffine.d τ (x τ)) τ := by
        convert isControlAffineTrajectory_iff.mp hx τ hτ using 2
        rw [linearRobustControl_def, hreg_eq]
      obtain ⟨dv, hd, hdv_le⟩ := care_robust_lyapunov_deriv_bound hm₀ hp₁ hm₀_bound hp₁_bound
        hcare hP hassn hτ hdx_rob hxτ
      refine ⟨dv, hd, ?_⟩
      have hkc : k * c_r ≤ k * v τ := mul_le_mul_of_nonneg_left hvτ hk_pos.le
      dsimp only [k, v] at hkc ⊢
      linarith
    have hv_inv : ∀ t₀ : ℝ, 0 ≤ t₀ → v t₀ ≤ c_r → ∀ t : ℝ, t₀ ≤ t → v t ≤ c_r := by
      intro t₀ ht₀ hvt₀ t₁ ht₁
      by_contra! hgt
      have ht₀_lt_t₁ : t₀ < t₁ :=
        lt_of_le_of_ne ht₁ (fun h ↦ by subst h; linarith)
      let S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | v s ≤ c_r}
      have hv_cont_Icc : ContinuousOn v (Set.Icc t₀ t₁) :=
        hv_cont.mono (fun _ hs ↦ le_trans ht₀ hs.1)
      have hS_closed : IsClosed S :=
        hv_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_compact : IsCompact S :=
        isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
      have ht_star_mem : sSup S ∈ S :=
        hS_compact.sSup_mem ⟨t₀, ⟨⟨le_rfl, ht₁⟩, hvt₀⟩⟩
      set t_star : ℝ := sSup S
      have hts : v t_star ≤ c_r := ht_star_mem.2
      have ht_star_lt_t₁ : t_star < t₁ :=
        lt_of_le_of_ne ht_star_mem.1.2 (fun h ↦ by linarith [h ▸ hts])
      have hv_gt_on_Ioo : ∀ s ∈ Set.Ioo t_star t₁, c_r < v s := by
        intro s hs
        by_contra! hle
        have hs_mem : s ∈ S :=
          ⟨⟨le_trans ht_star_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩, hle⟩
        linarith [le_csSup hS_compact.bddAbove hs_mem, hs.1]
      let dv_fn : ℝ → ℝ := fun s ↦
        if hs : s ∈ Set.Ioo t_star t₁ then
          Classical.choose (hv_outside_deriv s
            (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1))) (hv_gt_on_Ioo s hs).le)
        else 0
      obtain ⟨c, hc_mem, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope v dv_fn ht_star_lt_t₁
          (hv_cont_Icc.mono (Set.Icc_subset_Icc_left ht_star_mem.1.1))
          (fun s hs ↦ by
            simp only [dv_fn, hs, dite_true]
            exact (Classical.choose_spec (hv_outside_deriv s
              (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1)))
              (hv_gt_on_Ioo s hs).le)).1)
      have hdvc_le : dv_fn c ≤ -(k * c_r) := by
        simp only [dv_fn, hc_mem, dite_true]
        exact (Classical.choose_spec (hv_outside_deriv c
          (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hc_mem.1)))
          (hv_gt_on_Ioo c hc_mem).le)).2
      have hkc_pos : 0 < k * c_r := mul_pos hk_pos hcr_pos
      have hslope_pos : 0 < (v t₁ - v t_star) / (t₁ - t_star) :=
        div_pos (by linarith) (sub_pos.mpr ht_star_lt_t₁)
      linarith
    have hkc_pos : 0 < k * c_r := mul_pos hk_pos hcr_pos
    set T : ℝ := max 0 ((v 0 - c_r) / (k * c_r) + 1)
    have hT_nonneg : 0 ≤ T := le_max_left _ _
    have hex_entry : ∃ t₀ ∈ Set.Icc (0 : ℝ) T, v t₀ ≤ c_r := by
      by_contra hall_gt
      push Not at hall_gt
      have hT_pos : 0 < T := by
        refine lt_of_le_of_ne hT_nonneg (fun hT0 ↦ ?_)
        have hle0 : (v 0 - c_r) / (k * c_r) + 1 ≤ 0 :=
          (le_max_right (0 : ℝ) ((v 0 - c_r) / (k * c_r) + 1)).trans_eq hT0.symm
        have h0_gt : c_r < v 0 := hall_gt 0 ⟨le_rfl, hT_nonneg⟩
        have hdiv_nn : 0 ≤ (v 0 - c_r) / (k * c_r) := div_nonneg (by linarith) hkc_pos.le
        linarith
      let dv_fn : ℝ → ℝ := fun s ↦
        if hs : s ∈ Set.Ioo (0 : ℝ) T then
          Classical.choose (hv_outside_deriv s hs.1.le
            (hall_gt s ⟨hs.1.le, hs.2.le⟩).le)
        else 0
      obtain ⟨c, hc_mem, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope v dv_fn hT_pos
          (hv_cont.mono (fun _ hs ↦ hs.1))
          (fun s hs ↦ by
            simp only [dv_fn, hs, dite_true]
            exact (Classical.choose_spec (hv_outside_deriv s hs.1.le
              (hall_gt s ⟨hs.1.le, hs.2.le⟩).le)).1)
      have hdvc_le : dv_fn c ≤ -(k * c_r) := by
        simp only [dv_fn, hc_mem, dite_true]
        exact (Classical.choose_spec (hv_outside_deriv c hc_mem.1.le
          (hall_gt c ⟨hc_mem.1.le, hc_mem.2.le⟩).le)).2
      rw [sub_zero, eq_div_iff hT_pos.ne'] at hc_slope
      have hT_ge : (v 0 - c_r) / (k * c_r) + 1 ≤ T := le_max_right _ _
      have hmul_ge : (v 0 - c_r) + k * c_r ≤ (k * c_r) * T := by
        have h1 := mul_le_mul_of_nonneg_left hT_ge hkc_pos.le
        have h2 : (k * c_r) * ((v 0 - c_r) / (k * c_r) + 1) = (v 0 - c_r) + k * c_r := by
          field_simp
        linarith
      have hT_gt : c_r < v T := hall_gt T ⟨hT_nonneg, le_rfl⟩
      nlinarith
    obtain ⟨t₀, ht₀_mem, hvt₀⟩ := hex_entry
    refine ⟨T, hT_nonneg, fun t ht ↦ ?_⟩
    have hvt_le : v t ≤ c_r := hv_inv t₀ ht₀_mem.1 hvt₀ t (le_trans ht₀_mem.2 ht)
    have hp₀_t := hp₀_bound (x t)
    dsimp only [v] at hvt_le
    rw [linearQuadraticLyapunov_apply] at hvt_le
    have hsq_le : euclidNorm (x t) ^ 2 ≤ Real.sqrt (2 * c_r / p₀) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hp₀]
      linarith
    have hnorm_le : euclidNorm (x t) ≤ Real.sqrt (2 * c_r / p₀) := by
      nlinarith [euclidNorm_nonneg (x t), Real.sqrt_nonneg (2 * c_r / p₀)]
    dsimp only [R_ball]
    linarith

end LinearRobustControl

end Papers.arxiv_2508_21684
