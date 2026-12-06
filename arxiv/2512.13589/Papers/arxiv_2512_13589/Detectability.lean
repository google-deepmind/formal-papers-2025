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

public import Papers.arxiv_2512_13589.NonUniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Detectability Implies Observability, Liouville Obstruction, and Non-Vacuous Repairs

Formalization of Section 5 of Ignacio Huerta and Pablo Monzón, *"Reciprocal relationship between
detectability and observability in a non-uniform setting"* (`arXiv:2512.13589v1`,
`JDE-observability.tex`), proved under standard Lean axioms:

* Determinant-operator-norm inequality `norm_det_le_opNorm_pow` (`|\det M| \le \|M\|_2^{|n|}`).
* **Liouville obstruction**: `not_joint_nues_backward_nued_exp_decay` and
  `reciprocodetectabilidadyobservabilidad_vacuous` show that on `[Nonempty n]`, backward NUES of
  $A$ ($\mu < \alpha$), forward NUES of $A - LC$, $\|C(t)\| \le C_{\mathrm{bd}} e^{\gamma |t|}$,
  and $\|L(t)\| \le L_{\mathrm{bd}} e^{-\ell |t|}$ with $\gamma < \ell$ (hence literal
  Theorem 9 (`JDE-observability.tex:2419-2431`) with $\ell > \gamma + \varepsilon$) are
  mutually inconsistent via Liouville's determinant formula.
* **Closed-loop Gramian lower bound**: `hasLowerBound_gramianM_closedLoop_of_nues_exp_decay`
  proves the lower estimate on $M_{A - LC}(t, t + \sigma)$ (non-vacuous when $\ell \le \gamma$).
* **Sharp non-vacuous theorem and decaying-gain specialization**: `nuco_of_nued_exp_bound` proves
  `IsNUCO A C` under `HasNonUniformBoundedGrowth A`, backward NUES ($\mu < \alpha$),
  `IsNUEDWith A C L`, and general exponential gain bounds
  $\|L(t)\| \le L_{\mathrm{bd}} e^{\lambda |t|}$ ($\lambda \in \mathbb{R}$), and
  `reciprocodetectabilidadyobservabilidad` is its non-vacuous specialization to $\lambda = -\ell$
  omitting the conflicting decay inequalities ($\alpha + \mu < \ell$ and
  $\gamma + \varepsilon < \ell$).
* **Genuine `Fin 2` witness**: `fin_two_nued_implies_nuco_witness` verifies joint satisfiability
  on $A(t) = (4 - t \sin t) I_2$, $C(t) = I_2$, $L(t) = 6 I_2$ ($\lambda = 0$).

## Main declarations

* `norm_det_le_opNorm_pow`: determinant bound by $L^2$ operator norm raised to dimension.
* `not_joint_nues_backward_nued_exp_decay`, `reciprocodetectabilidadyobservabilidad_vacuous`:
  Liouville obstruction and vacuity of the literal decay hypotheses on nonempty state spaces.
* `hasLowerBound_gramianM_closedLoop_of_nues_exp_decay`: closed-loop Gramian lower bound.
* `nuco_of_nued_exp_bound`: sharp non-vacuous NUED-to-NUCO theorem for any exponential gain rate.
* `reciprocodetectabilidadyobservabilidad`: non-vacuous $\lambda = -\ell$ specialization omitting
  the conflicting decay inequalities.
* `fin_two_nued_implies_nuco_witness`: non-uniform `Fin 2` witness with bounded observer gain.
-/

public section
namespace Papers.arxiv_2512_13589
open Set MeasureTheory intervalIntegral Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Real RealInnerProductSpace

local notation "Mat[" m "," n "]" => Matrix m n ℝ
local notation "EucS[" n "]" => EuclideanSpace ℝ n
local notation "Euc[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) M
local notation "Φ[" A "," t "," s "]" => transitionMatrix A t s
local notation "M[" A "," C "," a "," b "]" => observabilityGramianM A C a b

section DeterminantAndHelpers

/-- For any real square matrix $M$, $|\det M| \le \|M\|_2^{|n|}$. -/
theorem norm_det_le_opNorm_pow {n : Type*} [Fintype n] [DecidableEq n] (M : Mat[n,n]) :
    |M.det| ≤ ‖M‖ ^ Fintype.card n := by
  rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ) M, ← finrank_euclideanSpace (𝕜 := ℝ) (ι := n),
    ← Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := ℝ) M]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).abs_det_le_opNorm_pow

private theorem norm_one_eq_one_of_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Mat[n,n])‖ = 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := ℝ) 1]
  have hid : Euc[(1 : Mat[n,n])] = ContinuousLinearMap.id ℝ EucS[n] := by ext v i; simp
  rw [hid, ContinuousLinearMap.norm_id]

private noncomputable def leftMulEucCLM {n : Type*} [Fintype n] (P : Mat[n,n]) (v : EucS[n]) :
    Mat[n,n] →L[ℝ] EucS[n] :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun X ↦ eucApply (P * X) v, fun X Y ↦ by simp [Matrix.mul_add]⟩,
      fun c X ↦ by simp [Matrix.mul_smul]⟩

private theorem norm_sub_eucApply_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {P₁ P₂ : ℝ → Mat[n,n]} (hP₁ : Continuous P₁) (hP₂ : Continuous P₂)
    (A : ℝ → Mat[n,n]) {t σ : ℝ} (hσ : 0 ≤ σ) (v : EucS[n]) :
    ‖eucApply (Φ[A,t,t + σ] * Φ[P₂,t + σ,t]) v - eucApply (Φ[A,t,t + σ] * Φ[P₁,t + σ,t]) v‖ ≤
      ∫ s in t..(t + σ),
        ‖eucApply (Φ[A,t,t + σ] * Φ[P₁,t + σ,s] * (P₂ s - P₁ s) * Φ[P₂,s,t]) v‖ := by
  let T := leftMulEucCLM Φ[A,t,t + σ] v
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
  have heq : eucApply (Φ[A,t,t + σ] * Φ[P₂,t + σ,t]) v -
      eucApply (Φ[A,t,t + σ] * Φ[P₁,t + σ,t]) v =
      ∫ s in t..(t + σ),
        eucApply (Φ[A,t,t + σ] * Φ[P₁,t + σ,s] * (P₂ s - P₁ s) * Φ[P₂,s,t]) v :=
    hsub.trans (integral_congr fun s _ ↦ by
      dsimp [T, leftMulEucCLM]; simp only [Matrix.mul_assoc])
  rw [heq]
  exact intervalIntegral.norm_integral_le_integral_norm (le_add_of_nonneg_right hσ)

private theorem norm_transitionMatrix_backward_step {n : Type*} [Fintype n] [DecidableEq n]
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

private theorem norm_eucApply_backward_forward_le_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A E : ℝ → Mat[n,n]} {K α μ K_e α_e μ_e k : ℝ}
    (hBW : ∀ s r, r ≤ s → ‖Φ[A,r,s]‖ ≤ K * exp (μ * |s|) * exp (α * (r - s)))
    (hFW : ∀ s r, s ≤ r → ‖Φ[E,r,s]‖ ≤ K_e * exp (μ_e * |s|) * exp (-α_e * (r - s)))
    (hK : 0 < K) (hμ : 0 ≤ μ) (hKe : 0 < K_e) (hden : 0 < α - μ + α_e) (hk : 0 < k)
    {t σ : ℝ} (hσ : 0 ≤ σ)
    (hσ_log : (log (k * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e) ≤ σ)
    {v : EucS[n]} (hv : ‖v‖ = 1) :
    ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v‖ ≤ 1 / k := by
  have hA_bd := norm_transitionMatrix_backward_step hBW hK.le hμ t hσ
  have hE_bd : ‖Φ[E,t + σ,t]‖ ≤ K_e * exp (μ_e * |t| - α_e * σ) := by
    refine (hFW t (t + σ) (le_add_of_nonneg_right hσ)).trans_eq ?_
    rw [mul_assoc, ← exp_add]; congr 2; ring
  have hexp_le : exp ((μ + μ_e) * |t| - (α - μ + α_e) * σ) ≤ (k * K * K_e)⁻¹ := by
    have harg : (μ + μ_e) * |t| - (α - μ + α_e) * σ ≤ -log (k * K * K_e) := by
      linarith [(div_le_iff₀' hden).mp hσ_log]
    exact (exp_le_exp.mpr harg).trans_eq (by rw [exp_neg, exp_log (by positivity)])
  calc ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v‖
      ≤ ‖Φ[A,t,t + σ] * Φ[E,t + σ,t]‖ * ‖v‖ := norm_eucApply_le _ _
    _ ≤ ‖Φ[A,t,t + σ]‖ * ‖Φ[E,t + σ,t]‖ := by rw [hv, mul_one]; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (K * exp (μ * |t| - (α - μ) * σ)) * (K_e * exp (μ_e * |t| - α_e * σ)) :=
        mul_le_mul hA_bd hE_bd (norm_nonneg _) (by positivity)
    _ = K * K_e * exp ((μ + μ_e) * |t| - (α - μ + α_e) * σ) := by
        rw [show (K * exp (μ * |t| - (α - μ) * σ)) * (K_e * exp (μ_e * |t| - α_e * σ)) =
          K * K_e * (exp (μ * |t| - (α - μ) * σ) * exp (μ_e * |t| - α_e * σ)) by ring,
          ← exp_add]; congr 2; ring
    _ ≤ K * K_e * (k * K * K_e)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 1 / k := by field_simp [hk.ne', hK.ne', hKe.ne']

private theorem abs_le_abs_add_of_mem_Icc {t s σ : ℝ} (hs : s ∈ Icc t (t + σ)) :
    |s| ≤ |t| + σ := by
  have hst : |s - t| ≤ σ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
  calc |s| = |t + (s - t)| := by ring_nf
    _ ≤ |t| + |s - t| := abs_add_le _ _
    _ ≤ |t| + σ := by linarith

end DeterminantAndHelpers

section LiouvilleObstruction

/-- Liouville determinant obstruction: on any nonempty state space, backward NUES ($\mu < \alpha$)
for $A$ is incompatible with forward NUES for $A - LC$ whenever
$\|C(t)\| \le C_{\mathrm{bd}} e^{\gamma |t|}$ and $\|L(t)\| \le L_{\mathrm{bd}} e^{-\ell |t|}$
with $\gamma < \ell$. -/
theorem not_joint_nues_backward_nued_exp_decay {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {L : ℝ → Mat[n,m]} (hL : Continuous L)
    {K α μ : ℝ} (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hNUED : IsNUEDWith A C L)
    {C_bd γ L_bd ℓ : ℝ}
    (hC_le : ∀ t, ‖C t‖ ≤ C_bd * exp (γ * |t|))
    (hL_le : ∀ t, ‖L t‖ ≤ L_bd * exp (-ℓ * |t|))
    (hγℓ : γ < ℓ) : False := by
  rw [isNUESBackwardWith_iff] at hBW; obtain ⟨hK, hα, hμ, hBW_bd⟩ := hBW
  rw [isNUEDWith_iff, isNUESForward_iff] at hNUED; obtain ⟨K_e, α_e, μ_e, hFW⟩ := hNUED
  rw [isNUESForwardWith_iff] at hFW; obtain ⟨hKe, hαe, hμe, hFW_bd⟩ := hFW
  let E : ℝ → Mat[n,n] := fun t ↦ A t - L t * C t
  have hE : Continuous E := hA.sub (hL.matrix_mul hC)
  have hC_bd : 0 ≤ C_bd := (norm_nonneg (C 0)).trans (by simpa using hC_le 0)
  have hL_bd : 0 ≤ L_bd := (norm_nonneg (L 0)).trans (by simpa using hL_le 0)
  let N : ℕ := Fintype.card n; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let p : ℝ := ℓ - γ; have hp : 0 < p := sub_pos.mpr hγℓ
  let c : ℝ := N * (α - μ + α_e); have hc : 0 < c := mul_pos hN_pos (by linarith)
  let B : ℝ := (K * K_e) ^ N * exp (N * L_bd * C_bd / p)
  let t : ℝ := max 0 (B / c); have ht0 : 0 ≤ t := le_max_left 0 _
  have hΦA_norm : ‖Φ[A,0,t]‖ ≤ K * exp (-(α - μ) * t) := by
    have h1 := hBW_bd t 0 ht0; rw [abs_of_nonneg ht0] at h1
    exact h1.trans_eq (by rw [mul_assoc, ← exp_add]; congr 2; ring)
  have hΦE_norm : ‖Φ[E,t,0]‖ ≤ K_e * exp (-α_e * t) := by
    simpa only [abs_zero, mul_zero, exp_zero, mul_one, sub_zero] using hFW_bd 0 t ht0
  have hdetA_pos : 0 < Φ[A,0,t].det := det_transitionMatrix_pos hA 0 t
  have hdetE_pos : 0 < Φ[E,t,0].det := det_transitionMatrix_pos hE t 0
  have hdetA_le : Φ[A,0,t].det ≤ K ^ N * exp (-(N : ℝ) * (α - μ) * t) :=
    (abs_of_pos hdetA_pos).symm.trans_le ((norm_det_le_opNorm_pow _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hΦA_norm N).trans_eq
        (by rw [mul_pow, ← exp_nat_mul]; congr 2; ring)))
  have hdetE_le : Φ[E,t,0].det ≤ K_e ^ N * exp (-(N : ℝ) * α_e * t) :=
    (abs_of_pos hdetE_pos).symm.trans_le ((norm_det_le_opNorm_pow _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hΦE_norm N).trans_eq
        (by rw [mul_pow, ← exp_nat_mul]; congr 2; ring)))
  have hprod_le : Φ[A,0,t].det * Φ[E,t,0].det ≤ (K * K_e) ^ N * exp (-(c * t)) := by
    refine (mul_le_mul hdetA_le hdetE_le hdetE_pos.le (by positivity)).trans_eq ?_
    rw [show K ^ N * exp (-(N : ℝ) * (α - μ) * t) * (K_e ^ N * exp (-(N : ℝ) * α_e * t)) =
      (K ^ N * K_e ^ N) * (exp (-(N : ℝ) * (α - μ) * t) * exp (-(N : ℝ) * α_e * t)) by ring,
      ← mul_pow, ← exp_add]; congr 2; dsimp [c]; ring
  have htr_eq : Φ[A,0,t].det * Φ[E,t,0].det = exp (-∫ τ in (0 : ℝ)..t, (L τ * C τ).trace) := by
    have hmul : Φ[A,0,t].det * Φ[A,t,0].det = 1 := by
      rw [← Matrix.det_mul, transitionMatrix_mul_swap hA 0 t, Matrix.det_one]
    have hsub_int : ∫ τ in (0 : ℝ)..t, (E τ).trace =
        (∫ τ in (0 : ℝ)..t, (A τ).trace) - ∫ τ in (0 : ℝ)..t, (L τ * C τ).trace := by
      simp only [E, Matrix.trace_sub]
      exact integral_sub ((Continuous.matrix_trace hA).intervalIntegrable 0 t)
        ((Continuous.matrix_trace (hL.matrix_mul hC)).intervalIntegrable 0 t)
    rw [det_transitionMatrix hE t 0, hsub_int, sub_eq_add_neg, exp_add,
      ← det_transitionMatrix hA t 0, ← mul_assoc, hmul, one_mul]
  have htr_le : ∫ τ in (0 : ℝ)..t, (L τ * C τ).trace ≤ N * L_bd * C_bd / p := by
    have hint1 : IntervalIntegrable (fun τ ↦ (L τ * C τ).trace) volume 0 t :=
      (Continuous.matrix_trace (hL.matrix_mul hC)).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun τ ↦ (N : ℝ) * L_bd * C_bd * exp (-p * τ)) volume 0 t :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on ht0 hint1 hint2 fun τ hτ ↦ by
      have h3 : ‖L τ * C τ‖ ≤ L_bd * C_bd * exp (-p * τ) := by
        refine (Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_mul (hL_le τ) (hC_le τ) (norm_nonneg _) (by positivity)).trans_eq ?_)
        rw [abs_of_nonneg hτ.1, show L_bd * exp (-ℓ * τ) * (C_bd * exp (γ * τ)) =
          L_bd * C_bd * (exp (-ℓ * τ) * exp (γ * τ)) by ring, ← exp_add]
        congr 2; dsimp [p]; ring
      exact ((le_abs_self _).trans (Matrix.norm_trace_le_card_mul_l2_opNorm (L τ * C τ))
        |>.trans (mul_le_mul_of_nonneg_left h3 hN_pos.le)).trans_eq (by ring)
    have hint_exp : ∫ τ in (0 : ℝ)..t, exp (-p * τ) = (1 - exp (-p * t)) / p := by
      have hF : ∀ τ, HasDerivAt (fun x ↦ -(exp (-p * x) / p)) (exp (-p * τ)) τ := fun τ ↦
        ((Real.hasDerivAt_exp (-p * τ)).comp τ ((hasDerivAt_id τ).const_mul (-p))).div_const p
          |>.neg.congr_deriv (by field_simp [hp.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
      simp only [mul_zero, exp_zero]; ring
    have hle_inv : (1 - exp (-p * t)) / p ≤ 1 / p :=
      div_le_div_of_nonneg_right (by linarith [exp_pos (-p * t)]) hp.le
    calc ∫ τ in (0 : ℝ)..t, (L τ * C τ).trace
        ≤ N * L_bd * C_bd * ∫ τ in (0 : ℝ)..t, exp (-p * τ) :=
          hmono.trans_eq (intervalIntegral.integral_const_mul _ _)
      _ ≤ N * L_bd * C_bd * (1 / p) := by
          rw [hint_exp]; exact mul_le_mul_of_nonneg_left hle_inv (by positivity)
      _ = N * L_bd * C_bd / p := by ring
  have hlow : exp (-(N * L_bd * C_bd / p)) ≤ (K * K_e) ^ N * exp (-(c * t)) :=
    (exp_le_exp.mpr (neg_le_neg htr_le)).trans (htr_eq ▸ hprod_le)
  have hexp_le_B : exp (c * t) ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlow (exp_pos (N * L_bd * C_bd / p)).le) (exp_pos (c * t)).le
    rw [← exp_add, neg_add_cancel, exp_zero, mul_one] at h1
    exact h1.trans_eq (by
      rw [show exp (c * t) * ((K * K_e) ^ N * exp (-(c * t)) * exp (N * L_bd * C_bd / p)) =
        (K * K_e) ^ N * ((exp (c * t) * exp (-(c * t))) * exp (N * L_bd * C_bd / p)) by ring,
        ← exp_add, add_neg_cancel, exp_zero, one_mul])
  have hct : B ≤ c * t := (div_le_iff₀' hc).mp (le_max_right 0 _)
  linarith [Real.add_one_le_exp (c * t)]

/-- Mutually inconsistent exponential-decay detectability hypotheses whenever the state space is
nonempty (without
needing the auxiliary sign bounds $0 \le C_{\mathrm{bd}}, 0 \le \gamma, 0 \le L_{\mathrm{bd}}$ or
$\alpha + \mu < \ell$). -/
theorem reciprocodetectabilidadyobservabilidad_vacuous {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {L : ℝ → Mat[n,m]} (hL : Continuous L)
    {K₀ a ε K α μ C_bd γ L_bd ℓ : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε)
    (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hNUED : IsNUEDWith A C L)
    (hC_le : ∀ t, ‖C t‖ ≤ C_bd * exp (γ * |t|))
    (hL_le : ∀ t, ‖L t‖ ≤ L_bd * exp (-ℓ * |t|))
    (hℓ₂ : γ + ε < ℓ) : False := by
  rw [hasNonUniformBoundedGrowthWith_iff] at hBG
  exact not_joint_nues_backward_nued_exp_decay hA hC hL hBW hμα hNUED hC_le hL_le
    (by linarith [hBG.2.2.1])

end LiouvilleObstruction

section ClosedLoopLowerBound

/-- Lower bound on the closed-loop observability Gramian $M_{A - LC}(t, t + \sigma)$ via the
$t < 0$ and $t \ge 0$ integral estimates under backward NUES ($\mu < \alpha$), closed-loop
forward NUES, and $\alpha + \mu < \ell$ decay of $L$ (non-vacuous when $\ell \le \gamma$). -/
theorem hasLowerBound_gramianM_closedLoop_of_nues_exp_decay {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {L : ℝ → Mat[n,m]} (hL : Continuous L)
    {K α μ K_e α_e μ_e L_bd ℓ : ℝ}
    (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hFW : IsNUESForwardWith (fun t ↦ A t - L t * C t) K_e α_e μ_e)
    (hL_bd : 0 ≤ L_bd) (hℓ : α + μ < ℓ)
    (hL_le : ∀ t, ‖L t‖ ≤ L_bd * exp (-ℓ * |t|)) :
    ∃ ϑ₀ > 0, ∀ t : ℝ, ∃ σ₀ > 0, ∀ σ ≥ σ₀,
      (exp (-2 * α * |t|) * ϑ₀) • (1 : Mat[n,n]) ≤
        M[(fun t ↦ A t - L t * C t),C,t,t + σ] := by
  rw [isNUESBackwardWith_iff] at hBW; obtain ⟨hK, hα, hμ, hBW_bd⟩ := hBW
  rw [isNUESForwardWith_iff] at hFW; obtain ⟨hKe, hαe, hμe, hFW_bd⟩ := hFW
  let E : ℝ → Mat[n,n] := fun t ↦ A t - L t * C t
  have hE : Continuous E := hA.sub (hL.matrix_mul hC)
  let L₀ : ℝ := L_bd + 1
  have hL₀_pos : 0 < L₀ := by linarith
  have hL_le' : ∀ t, ‖L t‖ ≤ L₀ * exp (-ℓ * |t|) := fun t ↦
    (hL_le t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  let q : ℝ := ℓ - μ
  have hq : 0 < q := by linarith
  let ϑ₀ : ℝ := 4 * q / (9 * K ^ 2 * L₀ ^ 2)
  have hϑ₀ : 0 < ϑ₀ := by positivity
  refine ⟨ϑ₀, hϑ₀, fun t ↦ ?_⟩
  let σ₀ : ℝ := max 1 (max ((log (3 * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e)) (1 - t))
  have hσ₀ : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσ)
  have hts_pos : 0 < t + σ := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hσ; linarith
  have hσ_log : (log (3 * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e) ≤ σ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hσ
  have hsymm := isSymm_observabilityGramianM hE hC t (t + σ)
  refine (smul_one_le_iff_forall_norm_eq_one hsymm _).mpr fun v hv ↦ ?_
  rw [inner_observabilityGramianM hE hC t (t + σ) v]
  let Mval : ℝ := ∫ s in t..(t + σ), ‖eucApply (C s * Φ[E,s,t]) v‖ ^ 2
  have hM_nonneg : 0 ≤ Mval := integral_nonneg (le_add_of_nonneg_right hσ_pos.le) fun s _ ↦
    sq_nonneg _
  have hDuhamel := norm_sub_eucApply_mul_le hA hE A (t := t) hσ_pos.le v
  rw [show eucApply (Φ[A,t,t + σ] * Φ[A,t + σ,t]) v = v by
    rw [transitionMatrix_mul_swap hA t (t + σ), eucApply_one]] at hDuhamel
  have hv_le : 1 ≤ ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v‖ +
      ∫ s in t..(t + σ),
        ‖eucApply (Φ[A,t,t + σ] * Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t]) v‖ := by
    have htr := norm_sub_le (eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v)
      (eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v - v)
    rw [sub_sub_cancel, hv] at htr
    exact htr.trans (add_le_add le_rfl hDuhamel)
  have hterm1 : ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v‖ ≤ 1 / 3 :=
    norm_eucApply_backward_forward_le_inv hBW_bd hFW_bd (by positivity) hμ.le (by positivity)
      (by linarith) (by norm_num) hσ_pos.le hσ_log hv
  have hInt_norm : ∀ s ∈ Icc t (t + σ),
      ‖eucApply (Φ[A,t,t + σ] * Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t]) v‖ ≤
        K * L₀ * exp (-q * |s|) * ‖eucApply (C s * Φ[E,s,t]) v‖ := fun s hs ↦ by
    have hmat : Φ[A,t,t + σ] * Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t] =
        -(Φ[A,t,s] * L s * (C s * Φ[E,s,t])) := by
      rw [transitionMatrix_mul_transitionMatrix hA t (t + σ) s]
      simp only [E, sub_sub_cancel_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hmat, eucApply_neg_left, norm_neg, eucApply_mul]
    have hA_bd : ‖Φ[A,t,s]‖ ≤ K * exp (μ * |s|) := by
      have hts : exp (α * (t - s)) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hs.1))
      calc ‖Φ[A,t,s]‖ ≤ K * exp (μ * |s|) * exp (α * (t - s)) := hBW_bd s t hs.1
        _ ≤ K * exp (μ * |s|) * 1 := mul_le_mul_of_nonneg_left hts (by positivity)
        _ = K * exp (μ * |s|) := mul_one _
    have h3 : ‖Φ[A,t,s] * L s‖ ≤ K * L₀ * exp (-q * |s|) := by
      refine (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul hA_bd (hL_le' s) (norm_nonneg _) (by positivity)).trans_eq ?_)
      rw [show K * exp (μ * |s|) * (L₀ * exp (-ℓ * |s|)) =
        K * L₀ * (exp (μ * |s|) * exp (-ℓ * |s|)) by ring, ← exp_add]
      congr 2; dsimp [q]; ring
    exact (norm_eucApply_le _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  have hΦE_cont : Continuous (fun s ↦ Φ[E,s,t]) :=
    (continuous_transitionMatrix hE).comp (continuous_id.prodMk continuous_const)
  have hCe_cont : Continuous (fun s ↦ ‖eucApply (C s * Φ[E,s,t]) v‖) :=
    (continuous_eucApply.comp ((hC.matrix_mul hΦE_cont).prodMk continuous_const)).norm
  have hΦA_cont : Continuous (fun s ↦ Φ[A,t + σ,s]) :=
    (continuous_transitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  have hint_lhs : IntervalIntegrable
      (fun s ↦ ‖eucApply (Φ[A,t,t + σ] * Φ[A,t + σ,s] * (E s - A s) * Φ[E,s,t]) v‖)
      volume t (t + σ) :=
    (continuous_eucApply.comp (((continuous_const.matrix_mul hΦA_cont).matrix_mul
      (hE.sub hA)).matrix_mul hΦE_cont |>.prodMk continuous_const)).norm.intervalIntegrable
      t (t + σ)
  have hint_rhs : IntervalIntegrable
      (fun s ↦ K * L₀ * exp (-q * |s|) * ‖eucApply (C s * Φ[E,s,t]) v‖) volume t (t + σ) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      hCe_cont).intervalIntegrable t (t + σ)
  have hInt_mono := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hσ_pos.le)
    hint_lhs hint_rhs hInt_norm
  have hCS := intervalIntegral_mul_le_sqrt (a := t) (f := fun s ↦ exp (-q * |s|))
    (le_add_of_nonneg_right hσ_pos.le)
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
    hCe_cont.continuousOn
  have hExp_int : ∫ s in t..(t + σ), exp (-q * |s|) ^ 2 ≤ 1 / q := by
    rw [show (fun s : ℝ ↦ exp (-q * |s|) ^ 2) = fun s ↦ exp (-2 * q * |s|) by
      ext s; rw [← exp_nat_mul]; congr 1; push_cast; ring]
    have hpos_int : ∀ a b, ∫ s in a..b, exp (-2 * q * s) =
        (exp (-2 * q * a) - exp (-2 * q * b)) / (2 * q) := fun a b ↦ by
      have hdp : ∀ s, HasDerivAt (fun x ↦ -(exp (-2 * q * x) / (2 * q))) (exp (-2 * q * s)) s :=
        fun s ↦ ((Real.hasDerivAt_exp (-2 * q * s)).comp s
          ((hasDerivAt_id s).const_mul (-2 * q))).div_const (2 * q)
            |>.neg.congr_deriv (by field_simp [hq.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdp s)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
      ring
    by_cases ht : t < 0
    · have hca : Continuous (fun s : ℝ ↦ exp (-2 * q * |s|)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_abs)
      have hsplit := (integral_add_adjacent_intervals
        (hca.intervalIntegrable (μ := volume) t 0)
        (hca.intervalIntegrable (μ := volume) 0 (t + σ))).symm
      have hI1 : ∫ s in t..0, exp (-2 * q * |s|) ≤ 1 / (2 * q) := by
        have heq : ∫ s in t..0, exp (-2 * q * |s|) = ∫ s in t..0, exp (2 * q * s) :=
          integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.le] at hs; rw [abs_of_nonpos hs.2]; congr 1; ring
        have hdn : ∀ s, HasDerivAt (fun x ↦ exp (2 * q * x) / (2 * q)) (exp (2 * q * s)) s :=
          fun s ↦ ((Real.hasDerivAt_exp (2 * q * s)).comp s
            ((hasDerivAt_id s).const_mul (2 * q))).div_const (2 * q)
              |>.congr_deriv (by field_simp [hq.ne'])
        rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdn s)
          ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).intervalIntegrable t 0), mul_zero, exp_zero]
        have : 0 ≤ exp (2 * q * t) / (2 * q) := by positivity
        linarith
      have hI2 : ∫ s in (0 : ℝ)..(t + σ), exp (-2 * q * |s|) ≤ 1 / (2 * q) := by
        have heq : ∫ s in (0 : ℝ)..(t + σ), exp (-2 * q * |s|) =
            ∫ s in (0 : ℝ)..(t + σ), exp (-2 * q * s) :=
          integral_congr fun s hs ↦ by rw [uIcc_of_le hts_pos.le] at hs; rw [abs_of_nonneg hs.1]
        rw [heq, hpos_int, mul_zero, exp_zero]
        exact div_le_div_of_nonneg_right
          (by linarith [exp_pos (-2 * q * (t + σ))]) (by positivity)
      rw [hsplit]
      calc (∫ s in t..0, exp (-2 * q * |s|)) + ∫ s in (0 : ℝ)..(t + σ), exp (-2 * q * |s|)
          ≤ 1 / (2 * q) + 1 / (2 * q) := add_le_add hI1 hI2
        _ = 1 / q := by field_simp [hq.ne']; norm_num
    · have ht0 : 0 ≤ t := not_lt.mp ht
      have heq : ∫ s in t..(t + σ), exp (-2 * q * |s|) = ∫ s in t..(t + σ), exp (-2 * q * s) :=
        integral_congr fun s hs ↦ by
          rw [uIcc_of_le (le_add_of_nonneg_right hσ_pos.le)] at hs
          rw [abs_of_nonneg (ht0.trans hs.1)]
      rw [heq, hpos_int]
      have hexp_le1 : exp (-2 * q * t) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0)
      have hle : (exp (-2 * q * t) - exp (-2 * q * (t + σ))) / (2 * q) ≤ 1 / (2 * q) :=
        div_le_div_of_nonneg_right (by linarith [exp_pos (-2 * q * (t + σ))]) (by positivity)
      exact hle.trans (div_le_div_of_nonneg_left zero_le_one hq (by linarith))
  have h23 : 2 / 3 ≤ K * L₀ * sqrt (1 / q) * sqrt Mval := by
    have hmul_eq :
        (∫ s in t..(t + σ), K * L₀ * exp (-q * |s|) * ‖eucApply (C s * Φ[E,s,t]) v‖) =
        K * L₀ * ∫ s in t..(t + σ), exp (-q * |s|) * ‖eucApply (C s * Φ[E,s,t]) v‖ := by
      rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun s _ ↦ ?_; ring
    have hbound2 := hCS.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hExp_int) (sqrt_nonneg _))
    have hprod2 := (mul_le_mul_of_nonneg_left hbound2 (by positivity : 0 ≤ K * L₀)).trans_eq
      (by ring : K * L₀ * (sqrt (1 / q) * sqrt Mval) = K * L₀ * sqrt (1 / q) * sqrt Mval)
    linarith [hInt_mono.trans_eq hmul_eq]
  have hsq_M : ϑ₀ ≤ Mval := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) h23 2
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (div_nonneg zero_le_one hq.le),
      sq_sqrt hM_nonneg] at hsq
    have hcoeff : 0 < K ^ 2 * L₀ ^ 2 * (1 / q) := by positivity
    refine le_trans ?_ ((div_le_iff₀' hcoeff).mpr hsq)
    dsimp [ϑ₀]; field_simp [hq.ne', (by positivity : K ≠ 0), hL₀_pos.ne']; norm_num
  have hexp1 : exp (-2 * α * |t|) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg t))
  exact (mul_le_mul_of_nonneg_right hexp1 hϑ₀.le).trans_eq (one_mul _) |>.trans hsq_M

end ClosedLoopLowerBound

section MainDetectabilityTheorem

/-- Sharp non-vacuous reciprocal theorem: for any continuous system $(A, C)$ with non-uniform
bounded growth and backward NUES ($\mu < \alpha$), if $(A, C)$ is non-uniformly exponentially
detectable via a continuous observer gain $L$ satisfying
$\|L(t)\| \le L_{\mathrm{bd}} e^{\lambda |t|}$ for an arbitrary real rate
$\lambda \in \mathbb{R}$, and $\|C(t)\| \le C_{\mathrm{bd}} e^{\gamma |t|}$, then $(A, C)$ is
non-uniformly completely observable (`IsNUCO A C`). -/
theorem nuco_of_nued_exp_bound {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {L : ℝ → Mat[n,m]} (hL : Continuous L)
    (hBG : HasNonUniformBoundedGrowth A)
    {K α μ : ℝ} (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hNUED : IsNUEDWith A C L)
    {C_bd γ : ℝ} (hC_bd : 0 ≤ C_bd) (hγ : 0 ≤ γ) (hC_le : ∀ t, ‖C t‖ ≤ C_bd * exp (γ * |t|))
    {L_bd lam : ℝ} (hL_bd : 0 ≤ L_bd) (hL_le : ∀ t, ‖L t‖ ≤ L_bd * exp (lam * |t|)) :
    IsNUCO A C := by
  have hKal : HasNonUniformKalman A := hasNonUniformKalman_of_hasNonUniformBoundedGrowth hBG
  rw [hasNonUniformBoundedGrowth_iff] at hBG; obtain ⟨K₀, a, η, hBGW⟩ := hBG
  rw [hasNonUniformBoundedGrowthWith_iff] at hBGW; obtain ⟨hK₀, ha, hη, hBG_bd⟩ := hBGW
  rw [isNUESBackwardWith_iff] at hBW; obtain ⟨hK, hα, hμ, hBW_bd⟩ := hBW
  rw [isNUEDWith_iff, isNUESForward_iff] at hNUED; obtain ⟨K_e, α_e, μ_e, hFW⟩ := hNUED
  rw [isNUESForwardWith_iff] at hFW; obtain ⟨hKe, hαe, hμe, hFW_bd⟩ := hFW
  let E : ℝ → Mat[n,n] := fun t ↦ A t - L t * C t
  have hE : Continuous E := hA.sub (hL.matrix_mul hC)
  let C₀ : ℝ := C_bd + 1; have hC₀_pos : 0 < C₀ := by linarith
  have hC_le' : ∀ t, ‖C t‖ ≤ C₀ * exp (γ * |t|) := fun t ↦
    (hC_le t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  let L₀ : ℝ := L_bd + 1; have hL₀_pos : 0 < L₀ := by linarith
  have hL_le' : ∀ t, ‖L t‖ ≤ L₀ * exp (|lam| * |t|) := fun t ↦
    (hL_le t).trans (mul_le_mul (by linarith) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self lam) (abs_nonneg t))) (exp_pos _).le hL₀_pos.le)
  let c : ℝ := μ + μ_e + |lam|; let d : ℝ := η + γ
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  let R : ℝ := K * K_e * L₀; have hR_pos : 0 < R := by positivity
  let f : ℝ → ℝ := fun s ↦ (4 * R ^ 2 * (s + 1) * exp (2 * (μ_e + |lam|) * s))⁻¹
  let g : ℝ → ℝ := fun s ↦ (s + 1) * (C₀ * K₀) ^ 2 * exp (2 * (a + γ) * s)
  have hf_pos : IsPosOnNonneg f := fun s hs ↦ by positivity
  have hg_pos : IsPosOnNonneg g := fun s hs ↦ by positivity
  have hM : HasNUCOBoundM A C := by
    rw [hasNUCOBoundM_iff]
    refine ⟨c, d, hc, hd, f, g, hf_pos, hg_pos, fun t ↦ ?_⟩
    let σ₀ : ℝ := max 1 ((log (2 * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e))
    have hσ₀ : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨σ₀, hσ₀, fun σ hσ ↦ ?_⟩
    have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσ)
    have hσ_log : (log (2 * K * K_e) + (μ + μ_e) * |t|) / (α - μ + α_e) ≤ σ :=
      (le_max_right _ _).trans hσ
    have hsymm := isSymm_observabilityGramianM hA hC t (t + σ)
    refine ⟨(smul_one_le_iff_forall_norm_eq_one hsymm _).mpr fun v hv ↦ ?_,
        (le_smul_one_iff_forall_norm_eq_one hsymm _).mpr fun v hv ↦ ?_⟩
    · rw [inner_observabilityGramianM hA hC t (t + σ) v]
      let Mval : ℝ := ∫ s in t..(t + σ), ‖eucApply (C s * Φ[A,s,t]) v‖ ^ 2
      have hM_nonneg : 0 ≤ Mval := integral_nonneg (le_add_of_nonneg_right hσ_pos.le) fun s _ ↦
        sq_nonneg _
      have hDuhamel := norm_sub_eucApply_mul_le hE hA A (t := t) hσ_pos.le v
      rw [show eucApply (Φ[A,t,t + σ] * Φ[A,t + σ,t]) v = v by
        rw [transitionMatrix_mul_swap hA t (t + σ), eucApply_one]] at hDuhamel
      have hv_le : 1 ≤ ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v‖ +
          ∫ s in t..(t + σ),
            ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,s] * (A s - E s) * Φ[A,s,t]) v‖ := by
        have htr := norm_add_le (eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v)
          (v - eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v)
        rw [add_sub_cancel, hv] at htr
        exact htr.trans (add_le_add le_rfl hDuhamel)
      have hterm1 : ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,t]) v‖ ≤ 1 / 2 :=
        norm_eucApply_backward_forward_le_inv hBW_bd hFW_bd (by positivity) hμ.le (by positivity)
          (by linarith) two_pos hσ_pos.le hσ_log hv
      have hA_bd' : ‖Φ[A,t,t + σ]‖ ≤ K * exp (μ * |t|) := by
        have hstep := norm_transitionMatrix_backward_step hBW_bd (by positivity) hμ.le t hσ_pos.le
        have hdrop : exp (μ * |t| - (α - μ) * σ) ≤ exp (μ * |t|) :=
          exp_le_exp.mpr (by nlinarith [hμα, hσ_pos])
        exact hstep.trans (mul_le_mul_of_nonneg_left hdrop (by positivity))
      have hInt_norm : ∀ s ∈ Icc t (t + σ),
          ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,s] * (A s - E s) * Φ[A,s,t]) v‖ ≤
            R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) * ‖eucApply (C s * Φ[A,s,t]) v‖ :=
          fun s hs ↦ by
        have hmat : Φ[A,t,t + σ] * Φ[E,t + σ,s] * (A s - E s) * Φ[A,s,t] =
            (Φ[A,t,t + σ] * Φ[E,t + σ,s] * L s) * (C s * Φ[A,s,t]) := by
          simp only [E, sub_sub_cancel, Matrix.mul_assoc]
        rw [hmat, eucApply_mul]
        have hs_abs := abs_le_abs_add_of_mem_Icc hs
        have hE_bd : ‖Φ[E,t + σ,s]‖ ≤ K_e * exp (μ_e * (|t| + σ)) := by
          have hdec : exp (-α_e * (t + σ - s)) ≤ 1 := exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.2))
          have hmu : exp (μ_e * |s|) ≤ exp (μ_e * (|t| + σ)) :=
            exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs hμe)
          calc ‖Φ[E,t + σ,s]‖ ≤ K_e * exp (μ_e * |s|) * exp (-α_e * (t + σ - s)) :=
                hFW_bd s (t + σ) hs.2
            _ ≤ K_e * exp (μ_e * |s|) * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
            _ ≤ K_e * exp (μ_e * (|t| + σ)) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left hmu (by positivity)
        have hL_bd' : ‖L s‖ ≤ L₀ * exp (|lam| * (|t| + σ)) :=
          (hL_le' s).trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs (abs_nonneg lam))) hL₀_pos.le)
        have hprod : ‖Φ[A,t,t + σ] * Φ[E,t + σ,s] * L s‖ ≤
            R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) := by
          have h12 : ‖Φ[A,t,t + σ] * Φ[E,t + σ,s] * L s‖ ≤
              ‖Φ[A,t,t + σ]‖ * ‖Φ[E,t + σ,s]‖ * ‖L s‖ :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          have hmul3 := mul_le_mul
            (mul_le_mul hA_bd' hE_bd (norm_nonneg _) (by positivity)) hL_bd'
            (norm_nonneg _) (by positivity)
          refine h12.trans (hmul3.trans_eq ?_)
          have hexp_eq : exp (μ * |t|) * exp (μ_e * (|t| + σ)) * exp (|lam| * (|t| + σ)) =
              exp (c * |t|) * exp ((μ_e + |lam|) * σ) := by
            rw [← exp_add, ← exp_add, ← exp_add]; congr 1; dsimp [c]; ring
          rw [show K * exp (μ * |t|) * (K_e * exp (μ_e * (|t| + σ))) *
            (L₀ * exp (|lam| * (|t| + σ))) = K * K_e * L₀ *
              (exp (μ * |t|) * exp (μ_e * (|t| + σ)) * exp (|lam| * (|t| + σ))) by ring,
            hexp_eq]
          dsimp [R]; ring
        exact (norm_eucApply_le _ _).trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))
      have hΦA_cont : Continuous (fun s ↦ Φ[A,s,t]) :=
        (continuous_transitionMatrix hA).comp (continuous_id.prodMk continuous_const)
      have hΦE_cont : Continuous (fun s ↦ Φ[E,t + σ,s]) :=
        (continuous_transitionMatrix hE).comp (continuous_const.prodMk continuous_id)
      have hCa_cont : Continuous (fun s ↦ ‖eucApply (C s * Φ[A,s,t]) v‖) :=
        (continuous_eucApply.comp ((hC.matrix_mul hΦA_cont).prodMk continuous_const)).norm
      have hint_lhs : IntervalIntegrable
          (fun s ↦ ‖eucApply (Φ[A,t,t + σ] * Φ[E,t + σ,s] * (A s - E s) * Φ[A,s,t]) v‖)
          volume t (t + σ) :=
        (continuous_eucApply.comp (((continuous_const.matrix_mul hΦE_cont).matrix_mul
          (hA.sub hE)).matrix_mul hΦA_cont |>.prodMk continuous_const)).norm.intervalIntegrable
          t (t + σ)
      have hint_rhs : IntervalIntegrable
          (fun s ↦ R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) *
            ‖eucApply (C s * Φ[A,s,t]) v‖) volume t (t + σ) :=
        (continuous_const.mul hCa_cont).intervalIntegrable t (t + σ)
      have hInt_mono := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hσ_pos.le)
        hint_lhs hint_rhs hInt_norm
      have hCS := intervalIntegral_mul_le_sqrt (a := t) (f := fun _ ↦ (1 : ℝ))
        (le_add_of_nonneg_right hσ_pos.le) continuousOn_const hCa_cont.continuousOn
      have hhalf : 1 / 2 ≤ R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) *
          (sqrt σ * sqrt Mval) := by
        rw [show (∫ _ in t..(t + σ), (1 : ℝ) ^ 2) = σ by simp] at hCS
        have h1 : (∫ s in t..(t + σ),
            R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) * ‖eucApply (C s * Φ[A,s,t]) v‖) =
            R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) *
              ∫ s in t..(t + σ), 1 * ‖eucApply (C s * Φ[A,s,t]) v‖ := by
          rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun s _ ↦ ?_; ring
        have h2 := mul_le_mul_of_nonneg_left hCS (by positivity :
          0 ≤ R * exp (c * |t|) * exp ((μ_e + |lam|) * σ))
        linarith [hInt_mono.trans_eq h1]
      have hsq : (1 / 4 : ℝ) ≤
          R ^ 2 * exp (2 * c * |t|) * exp (2 * (μ_e + |lam|) * σ) * (σ * Mval) := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 2
        have hrew : (R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) * (√σ * √Mval)) ^ 2 =
            R ^ 2 * exp (2 * c * |t|) * exp (2 * (μ_e + |lam|) * σ) * (σ * Mval) := by
          rw [show (R * exp (c * |t|) * exp ((μ_e + |lam|) * σ) * (√σ * √Mval)) ^ 2 =
            R ^ 2 * exp (c * |t|) ^ 2 * exp ((μ_e + |lam|) * σ) ^ 2 *
              (√σ ^ 2 * √Mval ^ 2) by ring, sq_sqrt hσ_pos.le, sq_sqrt hM_nonneg,
            ← exp_nat_mul, ← exp_nat_mul, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc]
          ring_nf
        linarith
      have hsq' : (1 / 4 : ℝ) ≤
          R ^ 2 * exp (2 * c * |t|) * exp (2 * (μ_e + |lam|) * σ) * (σ + 1) * Mval :=
        (hsq.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : σ ≤ σ + 1) (by positivity)) hM_nonneg)
      have hexp_eq : exp (-2 * c * |t|) = (exp (2 * c * |t|))⁻¹ := by
        rw [← exp_neg]; congr 1; ring
      calc exp (-2 * c * |t|) * f σ
          = (4 * R ^ 2 * exp (2 * c * |t|) * exp (2 * (μ_e + |lam|) * σ) * (σ + 1))⁻¹ := by
            dsimp [f]; rw [hexp_eq, ← mul_inv]; congr 1; ring
        _ ≤ Mval := by rw [inv_le_iff_one_le_mul₀' (by positivity)]; linarith
    · rw [inner_observabilityGramianM hA hC t (t + σ) v]
      have hΦA_cont : Continuous (fun s ↦ Φ[A,s,t]) :=
        (continuous_transitionMatrix hA).comp (continuous_id.prodMk continuous_const)
      have hint_lhs : IntervalIntegrable (fun s ↦ ‖eucApply (C s * Φ[A,s,t]) v‖ ^ 2)
          volume t (t + σ) :=
        ((continuous_eucApply.comp
          ((hC.matrix_mul hΦA_cont).prodMk continuous_const)).norm.pow 2).intervalIntegrable
          t (t + σ)
      have hInt_bd : ∀ s ∈ Icc t (t + σ),
          ‖eucApply (C s * Φ[A,s,t]) v‖ ^ 2 ≤
            exp (2 * d * |t|) * ((C₀ * K₀) ^ 2 * exp (2 * (a + γ) * σ)) := fun s hs ↦ by
        have hs_abs := abs_le_abs_add_of_mem_Icc hs
        have hst_le : |s - t| ≤ σ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
        have hC_s : ‖C s‖ ≤ C₀ * exp (γ * (|t| + σ)) :=
          (hC_le' s).trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs hγ)) hC₀_pos.le)
        have hΦ_s : ‖Φ[A,s,t]‖ ≤ K₀ * exp (η * |t| + a * σ) :=
          ((hBG_bd s t).trans (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst_le ha.le)) (by positivity))).trans_eq
            (by rw [mul_assoc, ← exp_add])
        have hnorm_le : ‖eucApply (C s * Φ[A,s,t]) v‖ ≤
            C₀ * K₀ * exp (d * |t| + (a + γ) * σ) := by
          have h1 : ‖eucApply (C s * Φ[A,s,t]) v‖ ≤ ‖C s‖ * ‖Φ[A,s,t]‖ := by
            simpa only [hv, mul_one] using (norm_eucApply_le (C s * Φ[A,s,t]) v).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg v))
          refine h1.trans ((mul_le_mul hC_s hΦ_s (norm_nonneg _) (by positivity)).trans_eq ?_)
          rw [show (C₀ * exp (γ * (|t| + σ))) * (K₀ * exp (η * |t| + a * σ)) =
            C₀ * K₀ * (exp (γ * (|t| + σ)) * exp (η * |t| + a * σ)) by ring, ← exp_add]
          congr 2; dsimp [d]; ring
        refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq ?_
        rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat,
          show 2 * (d * |t| + (a + γ) * σ) = 2 * d * |t| + 2 * (a + γ) * σ by ring, exp_add]
        ring
      have hmono := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hσ_pos.le) hint_lhs
        (continuous_const.intervalIntegrable t (t + σ)) hInt_bd
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_right (by linarith : σ ≤ σ + 1)
        (by positivity)).trans_eq (by dsimp [g]; ring))
  have hN : HasNUCOBoundN A C :=
    hasNUCOBoundN_of_hasNonUniformKalman_of_hasNUCOBoundM hA hC hKal hM
  exact (isNUCO_iff_hasNUCOBoundM_and_hasNUCOBoundN A C).mpr ⟨hM, hN⟩

/-- Non-vacuous reciprocal detectability-to-observability theorem
(Theorem 9, `JDE-observability.tex:2419-2431`, specialized to $\lambda = -\ell$, omitting the
conflicting decay inequalities $\alpha + \mu < \ell$ and $\gamma + \varepsilon < \ell$ that render
the literal hypotheses vacuous on nonempty state spaces; see
`reciprocodetectabilidadyobservabilidad_vacuous`). -/
theorem reciprocodetectabilidadyobservabilidad {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : ℝ → Mat[n,n]} (hA : Continuous A)
    {C : ℝ → Mat[m,n]} (hC : Continuous C)
    {L : ℝ → Mat[n,m]} (hL : Continuous L)
    {K₀ a ε K α μ C_bd γ L_bd ℓ : ℝ}
    (hBG : HasNonUniformBoundedGrowthWith A K₀ a ε)
    (hBW : IsNUESBackwardWith A K α μ) (hμα : μ < α)
    (hNUED : IsNUEDWith A C L)
    (hC_bd : 0 ≤ C_bd) (hγ : 0 ≤ γ) (hC_le : ∀ t, ‖C t‖ ≤ C_bd * exp (γ * |t|))
    (hL_bd : 0 ≤ L_bd) (hL_le : ∀ t, ‖L t‖ ≤ L_bd * exp (-ℓ * |t|)) : IsNUCO A C :=
  nuco_of_nued_exp_bound hA hC hL ((hasNonUniformBoundedGrowth_iff A).mpr ⟨K₀, a, ε, hBG⟩)
    hBW hμα hNUED hC_bd hγ hC_le hL_bd hL_le

end MainDetectabilityTheorem

section FinTwoWitness

private theorem norm_transitionMatrix_shiftedSin_one {n : Type*} [Fintype n] [DecidableEq n]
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
  rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), norm_one_eq_one_of_nonempty,
    mul_one]

private theorem abs_tCosSubSin_le (r τ : ℝ) :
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

/-- Genuine non-uniform `Fin 2` witness satisfying all hypotheses of `nuco_of_nued_exp_bound`
with bounded constant observer gain $L(t) = 6 I_2$ ($\lambda = 0$) while failing uniform bounded
growth. -/
theorem fin_two_nued_implies_nuco_witness :
    let A : ℝ → Mat[Fin 2,Fin 2] := fun t ↦ (4 - t * sin t) • 1
    let C : ℝ → Mat[Fin 2,Fin 2] := fun _ ↦ 1
    let L : ℝ → Mat[Fin 2,Fin 2] := fun _ ↦ (6 : ℝ) • 1
    Continuous A ∧ Continuous C ∧ Continuous L ∧
      HasNonUniformBoundedGrowth A ∧ ¬ HasUniformBoundedGrowth A ∧
      IsNUESBackwardWith A (exp 2) 3 2 ∧ (2 : ℝ) < 3 ∧
      IsNUEDWith A C L ∧
      (∀ t, ‖C t‖ ≤ 1 * exp (0 * |t|)) ∧
      (∀ t, ‖L t‖ ≤ 6 * exp (0 * |t|)) ∧
      IsNUCO A C := by
  intro A C L
  have hA : Continuous A :=
    (continuous_const.sub (continuous_id.mul Real.continuous_sin)).smul continuous_const
  have hC : Continuous C := continuous_const
  have hL : Continuous L := continuous_const
  have hBG : HasNonUniformBoundedGrowth A := by
    rw [hasNonUniformBoundedGrowth_iff]; refine ⟨exp 2, 5, 2, ?_⟩
    rw [hasNonUniformBoundedGrowthWith_iff]
    refine ⟨exp_pos 2, by positivity, two_pos, fun r τ ↦ ?_⟩
    rw [norm_transitionMatrix_shiftedSin_one 4 r τ]
    have hosc := (le_abs_self _).trans (abs_tCosSubSin_le r τ)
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
      rw [norm_transitionMatrix_shiftedSin_one 4 t s, hct, hst, hcs, hss]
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
    rw [norm_transitionMatrix_shiftedSin_one 4 r s]
    have hosc := (le_abs_self _).trans (abs_tCosSubSin_le r s)
    have habs : |r - s| = s - r := (abs_of_nonpos (sub_nonpos.mpr hrs)).trans (by ring)
    exact (exp_le_exp.mpr (by linarith : 4 * (r - s) + r * cos r - s * cos s + sin s - sin r ≤
      2 + 2 * |s| + 3 * (r - s))).trans_eq (by rw [exp_add, exp_add])
  have hNUED : IsNUEDWith A C L := by
    rw [isNUEDWith_iff, isNUESForward_iff]; refine ⟨exp 2, 1, 2, ?_⟩
    rw [isNUESForwardWith_iff]
    refine ⟨one_le_exp zero_le_two, zero_lt_one, zero_le_two, fun s r hsr ↦ ?_⟩
    have hE : (fun t ↦ A t - L t * C t) = fun t ↦ (-2 - t * sin t) • (1 : Mat[Fin 2,Fin 2]) := by
      ext t i j; simp [A, C, L]; ring
    rw [hE, norm_transitionMatrix_shiftedSin_one (-2) r s]
    have hosc := (le_abs_self _).trans (abs_tCosSubSin_le r s)
    have habs : |r - s| = r - s := abs_of_nonneg (sub_nonneg.mpr hsr)
    exact (exp_le_exp.mpr (by linarith : (-2 : ℝ) * (r - s) + r * cos r - s * cos s +
      sin s - sin r ≤ 2 + 2 * |s| + (-1 : ℝ) * (r - s))).trans_eq (by rw [exp_add, exp_add])
  have hC_bd : ∀ t, ‖C t‖ ≤ 1 * exp (0 * |t|) := fun t ↦ by
    dsimp [C]; rw [norm_one_eq_one_of_nonempty, zero_mul, exp_zero, mul_one]
  have hL_bd : ∀ t, ‖L t‖ ≤ 6 * exp (0 * |t|) := fun t ↦ by
    dsimp [L]; rw [norm_smul, norm_one_eq_one_of_nonempty, mul_one, zero_mul, exp_zero, mul_one]
    norm_num
  have hNUCO := nuco_of_nued_exp_bound hA hC hL hBG hBW (by norm_num) hNUED zero_le_one le_rfl
    hC_bd (by norm_num) hL_bd
  exact ⟨hA, hC, hL, hBG, hnotUBG, hBW, by norm_num, hNUED, hC_bd, hL_bd, hNUCO⟩

end FinTwoWitness

end Papers.arxiv_2512_13589
