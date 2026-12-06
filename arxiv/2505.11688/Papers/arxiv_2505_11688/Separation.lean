module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2505_11688.Dynamics

/-!
# Finite-Memory Output Separation, State-Norm Bounds, and Basis Decompositions

Finite-memory output separation, Borel measurability, deterministic horizon state-norm bounds, and
linearly parameterized basis decompositions for Jihun Kim, Yuchen Fang, and Javad Lavaei, *On the
Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks* (`arXiv:2505.11688v3`):
- Decomposition of `disturbedOutput` into `cleanOutput`, `disturbanceResidual`, and
  `pastStateResidual` with exponential decay bounds and Borel measurability.
- Pointwise and horizon-summed Euclidean state-norm bounds along `disturbedRollout`.
- Truncated `ℓ₂` input windows `inputWindow`, stacked feature maps `basisMap`, and `approxError`.

## Main declarations

- `cleanOutput`, `disturbanceResidual`, `pastStateResidual`,
  `disturbanceResidual_eq_zero_of_window_zero`, `pastStateResidual_eq_zero_of_state_zero`,
  `norm_disturbedOutput_sub_cleanOutput_le`, `disturbedOutput_eq_cleanOutput_add_residuals`,
  `norm_disturbanceResidual_le`, `norm_pastStateResidual_le`, `exists_output_separation`.
- `measurable_iterStep`, `measurable_disturbedRollout`, `measurable_disturbedOutput`,
  `measurable_cleanOutput`, `measurable_disturbanceResidual`, `measurable_pastStateResidual`,
  `continuous_imp_measurable_ioResiduals`.
- `norm_disturbedRollout_le`, `sum_norm_disturbedRollout_le`,
  `sum_norm_disturbedRollout_le_of_one_le`.
- `inputWindow`, `norm_inputWindow_sq`, `norm_inputWindow_le_sum`, `measurable_inputWindow`,
  `basisMap`, `norm_basisMap_sq`, `norm_basisMap_sub_le`, `measurable_basisMap`, `approxError`,
  `cleanOutput_eq_linear_basisMap_add_approxError`,
  `disturbedOutput_eq_linear_basisMap_add_residuals`, `measurable_approxError`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Lemma 2.3`, `Eq. (30)`, `Eq. (31)` (Section 2 Step 2 and Appendix C): `cleanOutput`,
  `disturbanceResidual`, `pastStateResidual`,
  `norm_disturbedOutput_sub_cleanOutput_le`, `disturbedOutput_eq_cleanOutput_add_residuals`,
  `norm_disturbanceResidual_le`, `norm_pastStateResidual_le`,
  `disturbanceResidual_eq_zero_of_window_zero`, `exists_output_separation`.
- Rollout norm and sum bounds (Appendix D, deterministic step of `Lemma D.9`):
  `norm_disturbedRollout_le`, `sum_norm_disturbedRollout_le`,
  `sum_norm_disturbedRollout_le_of_one_le`.
- `Eq. (7)`, `Eq. (8)` and the finite-memory basis decomposition (Section 2 Steps 3–4):
  `inputWindow`, `norm_inputWindow_sq`, `norm_inputWindow_le_sum`, `basisMap`, `approxError`,
  `cleanOutput_eq_linear_basisMap_add_approxError`,
  `disturbedOutput_eq_linear_basisMap_add_residuals`.
-/

public section

namespace Papers.arxiv_2505_11688

/-! ### 1. Finite-memory output separation and measurability -/

section OutputSeparation

private lemma norm_sub_le_sum_range {E : Type*} [SeminormedAddCommGroup E] (seq : ℕ → E)
    (m_end : ℕ) : ‖seq 0 - seq m_end‖ ≤ ∑ s ∈ Finset.range m_end, ‖seq s - seq (s + 1)‖ := by
  induction m_end with
  | zero => simp
  | succ m_end ih =>
    rw [Finset.sum_range_succ,
      show seq 0 - seq (m_end + 1) = (seq 0 - seq m_end) + (seq m_end - seq (m_end + 1)) by abel]
    exact (norm_add_le _ _).trans (add_le_add ih le_rfl)

private lemma sum_range_sub_eq_sum_Icc {τ t : ℕ} (hτ : τ ≤ t) (ρ : ℝ) (h : ℕ → ℝ) :
    ∑ s ∈ Finset.range τ, ρ ^ (τ - s) * h (t - τ + s) =
      ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * h (t - k) := by
  refine Finset.sum_bij (fun s _ ↦ τ - s) ?_ ?_ ?_ ?_
  · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
  · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_range] at hs₁ hs₂; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨τ - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro s hs; rw [Finset.mem_range] at hs; congr 2; omega

section ResidualDefs
variable {n m d r : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))

/-- Auxiliary clean finite-memory output at time `t` obtained by setting the oldest state at `t - τ`
and all disturbances on `[t - τ, t - 1]` to zero along controls `u (t - τ), ..., u t`. -/
def cleanOutput (u : ℕ → EuclideanSpace ℝ (Fin m)) (τ t : ℕ) : EuclideanSpace ℝ (Fin r) :=
  g (iterStep f τ 0 (fun j ↦ u (t - τ + j.val)) 0) (u t)

theorem cleanOutput_def (u : ℕ → EuclideanSpace ℝ (Fin m)) (τ : ℕ) :
    cleanOutput f g u τ = fun t ↦ g (iterStep f τ 0 (fun j ↦ u (t - τ + j.val)) 0) (u t) := by rfl

@[simp, grind =] lemma cleanOutput_apply (u : ℕ → EuclideanSpace ℝ (Fin m)) (τ t : ℕ) :
    cleanOutput f g u τ t = g (iterStep f τ 0 (fun j ↦ u (t - τ + j.val)) 0) (u t) := by rfl

/-- Canonical disturbance residual `W_t^{(τ)}` proportionally attributing `disturbedOutput -
cleanOutput` to the weighted window disturbance sum (`0` when the denominator vanishes). -/
noncomputable def disturbanceResidual (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (τ t : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  let wSum := ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖
  let denom := ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ + wSum
  if denom = 0 then 0 else (wSum / denom) • (disturbedOutput f g x₀ u w t - cleanOutput f g u τ t)

theorem disturbanceResidual_def (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (τ t : ℕ) :
    disturbanceResidual f g ρ x₀ u w τ t =
      let wSum := ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖
      let denom := ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ + wSum
      if denom = 0 then 0
      else (wSum / denom) • (disturbedOutput f g x₀ u w t - cleanOutput f g u τ t) := by rfl

/-- Canonical past-state residual `x_t^{(τ)}` proportionally attributing `disturbedOutput -
cleanOutput` to the weighted past state at `t - τ` (`0` when the denominator vanishes). -/
noncomputable def pastStateResidual (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (τ t : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  let xTerm := ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖
  let denom := xTerm + ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖
  if denom = 0 then 0 else (xTerm / denom) • (disturbedOutput f g x₀ u w t - cleanOutput f g u τ t)

theorem pastStateResidual_def (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (τ t : ℕ) :
    pastStateResidual f g ρ x₀ u w τ t =
      let xTerm := ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖
      let denom := xTerm + ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖
      if denom = 0 then 0
      else (xTerm / denom) • (disturbedOutput f g x₀ u w t - cleanOutput f g u τ t) := by rfl

/-- If no attack occurs during the `τ` preceding steps (`w (t - k) = 0` for `1 ≤ k ≤ τ`), then
`disturbanceResidual` vanishes identically. -/
theorem disturbanceResidual_eq_zero_of_window_zero (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ}
    (hw : ∀ k ∈ Finset.Icc 1 τ, w (t - k) = 0) :
    disturbanceResidual f g ρ x₀ u w τ t = 0 := by
  rw [disturbanceResidual_def]
  have hwSum : ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖ = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hw k hk, norm_zero, mul_zero]
  dsimp only; rw [hwSum]; split_ifs <;> simp

/-- If the past state at time `t - τ` is zero, then `pastStateResidual` vanishes identically. -/
theorem pastStateResidual_eq_zero_of_state_zero (ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ}
    (hx : disturbedRollout f x₀ u w (t - τ) = 0) :
    pastStateResidual f g ρ x₀ u w τ t = 0 := by
  rw [pastStateResidual_def]; dsimp only; rw [hx, norm_zero, mul_zero]; split_ifs <;> simp

end ResidualDefs

section SeparationBounds
variable {n m d r : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
  {C L ρ : ℝ}

/-- Telescoping bound on `‖disturbedOutput - cleanOutput‖` for `1 ≤ τ ≤ t` under
`IsContractiveIOModel`. -/
theorem norm_disturbedOutput_sub_cleanOutput_le (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ} (hτ_pos : 1 ≤ τ) (hτ : τ ≤ t)
    (hu : ∀ s, t - τ ≤ s → s ≤ t → u s ∈ U) :
    ‖disturbedOutput f g x₀ u w t - cleanOutput f g u τ t‖ ≤
      C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ +
        C * L * ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖ := by
  let uWin : Fin τ → EuclideanSpace ℝ (Fin m) := fun j ↦ u (t - τ + j.val)
  have huWin : ∀ j : Fin τ, uWin j ∈ U := fun j ↦ hu (t - τ + j.val) (by omega) (by omega)
  have hut : u t ∈ U := hu t (by omega) le_rfl
  let wTrunc : ℕ → Fin τ → EuclideanSpace ℝ (Fin d) :=
    fun s j ↦ if j.val < s then 0 else w (t - τ + j.val)
  let ySeq : ℕ → EuclideanSpace ℝ (Fin r) := fun s ↦
    g (iterStep f τ (if s = 0 then disturbedRollout f x₀ u w (t - τ) else 0) uWin (wTrunc s)) (u t)
  have hy0 : ySeq 0 = disturbedOutput f g x₀ u w t := by
    simp only [ySeq, uWin, wTrunc, Nat.not_lt_zero, ↓reduceIte,
      disturbedOutput_eq_iterStep_sub f g x₀ u w hτ]
  have hyτ : ySeq τ = cleanOutput f g u τ t := by
    simp only [ySeq, cleanOutput_apply, Nat.ne_of_gt hτ_pos, ↓reduceIte]
    exact congrArg (fun z ↦ g z (u t)) (iterStep_congr rfl (fun _ ↦ rfl) fun j ↦ ite_eq_left j.isLt)
  have hStep0 : ‖ySeq 0 - ySeq 1‖ ≤
      C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ + C * L * ρ ^ τ * ‖w (t - τ)‖ := by
    have hLip := hM.lipschitz_output
      (iterStep f τ (disturbedRollout f x₀ u w (t - τ)) uWin (wTrunc 0))
      (iterStep f τ 0 uWin (wTrunc 1)) (u t) hut (u t) hut
    rw [sub_self, norm_zero, add_zero] at hLip
    have hIter := hM.norm_iterStep_sub_le hτ_pos (disturbedRollout f x₀ u w (t - τ)) 0
      huWin huWin (w := wTrunc 0) (w' := wTrunc 1) (fun _ _ ↦ rfl)
      (fun j hj ↦ by simp only [wTrunc, Nat.not_lt_zero, ↓reduceIte]; rw [ite_eq_right (by omega)])
    have hIter' : ‖iterStep f τ (disturbedRollout f x₀ u w (t - τ)) uWin (wTrunc 0) -
        iterStep f τ 0 uWin (wTrunc 1)‖ ≤
        C * ρ ^ τ * (‖disturbedRollout f x₀ u w (t - τ)‖ + ‖w (t - τ)‖) := by
      simpa [wTrunc] using hIter
    exact hLip.trans <| (mul_le_mul_of_nonneg_left hIter' hM.L_pos.le).trans_eq (by ring)
  have hStepPos : ∀ s : ℕ, 1 ≤ s → s < τ →
      ‖ySeq s - ySeq (s + 1)‖ ≤ C * L * ρ ^ (τ - s) * ‖w (t - τ + s)‖ := by
    intro s hs1 hsτ
    have hSplit : ∀ m_idx : ℕ, s ≤ m_idx → iterStep f τ 0 uWin (wTrunc m_idx) =
        iterStep f (τ - s) (iterStep f s 0 (fun i : Fin s ↦ u (t - τ + i.val)) 0)
          (fun j : Fin (τ - s) ↦ u (t - τ + (s + j.val)))
          (fun j : Fin (τ - s) ↦ wTrunc m_idx ⟨s + j.val, by omega⟩) := fun m_idx hm_idx ↦ by
      rw [iterStep_eq_split f (by omega : s + (τ - s) = τ)]
      exact iterStep_congr
        (iterStep_congr rfl (fun _ ↦ rfl) fun i ↦ ite_eq_left (lt_of_lt_of_le i.isLt hm_idx))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hLip := hM.lipschitz_output (iterStep f τ 0 uWin (wTrunc s))
      (iterStep f τ 0 uWin (wTrunc (s + 1))) (u t) hut (u t) hut
    rw [sub_self, norm_zero, add_zero] at hLip
    have hIter : ‖iterStep f τ 0 uWin (wTrunc s) - iterStep f τ 0 uWin (wTrunc (s + 1))‖ ≤
        C * ρ ^ (τ - s) * ‖w (t - τ + s)‖ := by
      rw [hSplit s le_rfl, hSplit (s + 1) (Nat.le_succ s)]
      exact (hM.norm_iterStep_sub_le (by omega) _ _
        (fun j ↦ hu (t - τ + (s + j.val)) (by omega) (by omega))
        (fun j ↦ hu (t - τ + (s + j.val)) (by omega) (by omega)) (fun _ _ ↦ rfl)
        (fun j hj ↦ by simp only [wTrunc]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
        ).trans_eq (by simp [wTrunc])
    simp only [ySeq, show s ≠ 0 by omega, show s + 1 ≠ 0 by omega, ↓reduceIte]
    exact hLip.trans <| (mul_le_mul_of_nonneg_left hIter hM.L_pos.le).trans_eq (by ring)
  have hRange : Finset.range τ = insert 0 (Finset.Ico 1 τ) := by ext s; simp; omega
  have hSum : ∑ s ∈ Finset.range τ, ‖ySeq s - ySeq (s + 1)‖ ≤
      C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ +
        ∑ s ∈ Finset.range τ, C * L * ρ ^ (τ - s) * ‖w (t - τ + s)‖ := by
    rw [hRange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, add_zero]
    linarith [Finset.sum_le_sum fun s hs ↦
      hStepPos s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2]
  rw [← hy0, ← hyτ]
  refine (norm_sub_le_sum_range ySeq τ).trans (hSum.trans_eq ?_)
  simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_range_sub_eq_sum_Icc hτ ρ (fun idx ↦ ‖w idx‖)]

/-- Exact decomposition of `disturbedOutput` into `cleanOutput`, `disturbanceResidual`, and
`pastStateResidual` under `IsContractiveIOModel` for `1 ≤ τ ≤ t`. -/
theorem disturbedOutput_eq_cleanOutput_add_residuals (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ} (hτ_pos : 1 ≤ τ) (hτ : τ ≤ t)
    (hu : ∀ s, t - τ ≤ s → s ≤ t → u s ∈ U) :
    disturbedOutput f g x₀ u w t = cleanOutput f g u τ t +
        disturbanceResidual f g ρ x₀ u w τ t + pastStateResidual f g ρ x₀ u w τ t := by
  have hdiff := norm_disturbedOutput_sub_cleanOutput_le hM x₀ u w hτ_pos hτ hu
  rw [disturbanceResidual_def, pastStateResidual_def]; dsimp only
  set wSum := ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖
  set xTerm := ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖
  by_cases hden : xTerm + wSum = 0
  · simp only [hden, ↓reduceIte, add_zero]
    have h0 : C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ + C * L * wSum = 0 := by
      linear_combination C * L * hden
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (hdiff.trans_eq h0))
  · simp only [hden, ↓reduceIte]
    rw [add_assoc, ← add_smul, ← add_div, add_comm wSum xTerm, div_self hden, one_smul,
      add_sub_cancel]

private lemma norm_proportionalResidual_le {a b K : ℝ} {v : EuclideanSpace ℝ (Fin r)}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hv : ‖v‖ ≤ K * (a + b)) :
    ‖(if a + b = 0 then (0 : EuclideanSpace ℝ (Fin r)) else (a / (a + b)) • v)‖ ≤ K * a := by
  by_cases hden : a + b = 0
  · simp only [hden, ↓reduceIte, norm_zero]; exact mul_nonneg hK ha
  · simp only [hden, ↓reduceIte, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hden)
    rw [abs_of_nonneg (div_nonneg ha hpos.le)]
    exact (mul_le_mul_of_nonneg_left hv (div_nonneg ha hpos.le)).trans_eq (by field_simp [hden])

private lemma norm_proportionalResidual_right_le {a b K : ℝ} {v : EuclideanSpace ℝ (Fin r)}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hv : ‖v‖ ≤ K * (a + b)) :
    ‖(if a + b = 0 then (0 : EuclideanSpace ℝ (Fin r)) else (b / (a + b)) • v)‖ ≤ K * b := by
  rw [add_comm a b]; exact norm_proportionalResidual_le hb ha hK (hv.trans_eq (by ring))

/-- Norm bound `‖disturbanceResidual ...‖ ≤ C * L * ∑_{k=1}^τ ρ^k ‖w_{t-k}‖` under
`IsContractiveIOModel` for `1 ≤ τ ≤ t`. -/
theorem norm_disturbanceResidual_le (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ} (hτ_pos : 1 ≤ τ) (hτ : τ ≤ t)
    (hu : ∀ s, t - τ ≤ s → s ≤ t → u s ∈ U) :
    ‖disturbanceResidual f g ρ x₀ u w τ t‖ ≤
      C * L * ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖ := by
  rw [disturbanceResidual_def]
  exact norm_proportionalResidual_right_le (mul_nonneg (pow_nonneg hM.ρ_pos.le τ) (norm_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hM.ρ_pos.le k) (norm_nonneg _))
    (mul_nonneg hM.C_pos.le hM.L_pos.le)
    ((norm_disturbedOutput_sub_cleanOutput_le hM x₀ u w hτ_pos hτ hu).trans_eq (by ring))

/-- Norm bound `‖pastStateResidual ...‖ ≤ C * L * ρ ^ τ * ‖x_{t-τ}‖` under `IsContractiveIOModel`
for `1 ≤ τ ≤ t`. -/
theorem norm_pastStateResidual_le (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ} (hτ_pos : 1 ≤ τ) (hτ : τ ≤ t)
    (hu : ∀ s, t - τ ≤ s → s ≤ t → u s ∈ U) :
    ‖pastStateResidual f g ρ x₀ u w τ t‖ ≤
      C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ := by
  rw [pastStateResidual_def, mul_assoc]
  exact norm_proportionalResidual_le (mul_nonneg (pow_nonneg hM.ρ_pos.le τ) (norm_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hM.ρ_pos.le k) (norm_nonneg _))
    (mul_nonneg hM.C_pos.le hM.L_pos.le)
    ((norm_disturbedOutput_sub_cleanOutput_le hM x₀ u w hτ_pos hτ hu).trans_eq (by ring))

/-- Existential output-separation theorem under `IsContractiveIOModel` for `1 ≤ τ ≤ t`. -/
theorem exists_output_separation (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {τ t : ℕ} (hτ_pos : 1 ≤ τ) (hτ : τ ≤ t)
    (hu : ∀ s, t - τ ≤ s → s ≤ t → u s ∈ U) :
    ∃ W_res x_res : EuclideanSpace ℝ (Fin r),
      disturbedOutput f g x₀ u w t = cleanOutput f g u τ t + W_res + x_res ∧
      ‖W_res‖ ≤ C * L * ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖w (t - k)‖ ∧
      ‖x_res‖ ≤ C * L * ρ ^ τ * ‖disturbedRollout f x₀ u w (t - τ)‖ := by
  exact ⟨disturbanceResidual f g ρ x₀ u w τ t, pastStateResidual f g ρ x₀ u w τ t,
    disturbedOutput_eq_cleanOutput_add_residuals hM x₀ u w hτ_pos hτ hu,
    norm_disturbanceResidual_le hM x₀ u w hτ_pos hτ hu,
    norm_pastStateResidual_le hM x₀ u w hτ_pos hτ hu⟩

end SeparationBounds

/-- Measurability of `iterStep` along measurable initial states, controls, and disturbances. -/
theorem measurable_iterStep {Ω S U_sp W : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace U_sp] [MeasurableSpace W] {f : S → U_sp → W → S}
    (hf : Measurable (fun p : S × U_sp × W ↦ f p.1 p.2.1 p.2.2)) (k : ℕ) {X : Ω → S}
    (hX : Measurable X) {U_fin : Fin k → Ω → U_sp} (hU : ∀ j, Measurable (U_fin j))
    {W_fin : Fin k → Ω → W} (hW : ∀ j, Measurable (W_fin j)) :
    Measurable (fun ω ↦ iterStep f k (X ω) (fun j ↦ U_fin j ω) (fun j ↦ W_fin j ω)) := by
  induction k generalizing X with
  | zero => simpa only [iterStep_zero] using hX
  | succ k ih =>
    simp only [iterStep_succ]
    exact ih (hf.comp (hX.prodMk ((hU 0).prodMk (hW 0)))) (fun i ↦ hU i.succ) (fun i ↦ hW i.succ)

/-- Measurability of `disturbedRollout` along measurable initial states, controls, and
disturbances. -/
theorem measurable_disturbedRollout {Ω S U_sp W : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace U_sp] [MeasurableSpace W] {f : S → U_sp → W → S}
    (hf : Measurable (fun p : S × U_sp × W ↦ f p.1 p.2.1 p.2.2)) {X₀ : Ω → S} (hX₀ : Measurable X₀)
    {U_seq : ℕ → Ω → U_sp} (hU : ∀ s, Measurable (U_seq s))
    {W_seq : ℕ → Ω → W} (hW : ∀ s, Measurable (W_seq s)) (t : ℕ) :
    Measurable (fun ω ↦ disturbedRollout f (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) t) := by
  induction t with
  | zero => simpa only [disturbedRollout_zero] using hX₀
  | succ t ih => simp only [disturbedRollout_succ]; exact hf.comp (ih.prodMk ((hU t).prodMk (hW t)))

/-- Measurability of `disturbedOutput` along measurable initial states, controls, and
disturbances. -/
theorem measurable_disturbedOutput {Ω S U_sp W Y : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace U_sp] [MeasurableSpace W] [MeasurableSpace Y]
    {f : S → U_sp → W → S} {g : S → U_sp → Y}
    (hf : Measurable (fun p : S × U_sp × W ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : S × U_sp ↦ g p.1 p.2)) {X₀ : Ω → S} (hX₀ : Measurable X₀)
    {U_seq : ℕ → Ω → U_sp} (hU : ∀ s, Measurable (U_seq s))
    {W_seq : ℕ → Ω → W} (hW : ∀ s, Measurable (W_seq s)) (t : ℕ) :
    Measurable (fun ω ↦ disturbedOutput f g (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) t) := by
  simp only [disturbedOutput_apply]
  exact hg.comp ((measurable_disturbedRollout hf hX₀ hU hW t).prodMk (hU t))

section EuclideanMeasurability
variable {Ω : Type*} [MeasurableSpace Ω] {n m d r : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}

/-- Measurability of `cleanOutput` on Euclidean spaces along measurable controls. -/
theorem measurable_cleanOutput
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2))
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s)) (τ t : ℕ) :
    Measurable (fun ω ↦ cleanOutput f g (fun s ↦ U_seq s ω) τ t) := by
  simp only [cleanOutput_apply]
  exact hg.comp ((measurable_iterStep hf τ measurable_const
    (fun j ↦ hU (t - τ + j.val)) (fun _ ↦ measurable_const)).prodMk (hU t))

private lemma measurable_proportionalResidual {num den : Ω → ℝ} {v : Ω → EuclideanSpace ℝ (Fin r)}
    (hnum : Measurable num) (hden : Measurable den) (hv : Measurable v) :
    Measurable (fun ω ↦ if den ω = 0 then 0 else (num ω / den ω) • v ω) := by
  exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const
    (continuous_smul.measurable.comp ((hnum.div hden).prodMk hv))

private lemma measurable_residualWeights
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (ρ : ℝ) {X₀ : Ω → EuclideanSpace ℝ (Fin n)} (hX₀ : Measurable X₀)
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s))
    {W_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ s, Measurable (W_seq s)) (τ t : ℕ) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 τ, ρ ^ k * ‖W_seq (t - k) ω‖) ∧
    Measurable (fun ω ↦ ρ ^ τ *
      ‖disturbedRollout f (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) (t - τ)‖) :=
  ⟨Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (continuous_norm.measurable.comp (hW (t - k))),
    measurable_const.mul
      (continuous_norm.measurable.comp (measurable_disturbedRollout hf hX₀ hU hW (t - τ)))⟩

/-- Measurability of `disturbanceResidual` when `f` and `g` are jointly Borel measurable. -/
theorem measurable_disturbanceResidual
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2))
    (ρ : ℝ) {X₀ : Ω → EuclideanSpace ℝ (Fin n)} (hX₀ : Measurable X₀)
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s))
    {W_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ s, Measurable (W_seq s)) (τ t : ℕ) :
    Measurable (fun ω ↦
      disturbanceResidual f g ρ (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) τ t) := by
  simp only [disturbanceResidual_def]
  obtain ⟨hwSum, hxTerm⟩ := measurable_residualWeights hf ρ hX₀ hU hW τ t
  exact measurable_proportionalResidual hwSum (hxTerm.add hwSum)
    (continuous_sub.measurable.comp ((measurable_disturbedOutput hf hg hX₀ hU hW t).prodMk
      (measurable_cleanOutput hf hg hU τ t)))

/-- Measurability of `pastStateResidual` when `f` and `g` are jointly Borel measurable. -/
theorem measurable_pastStateResidual
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2))
    (ρ : ℝ) {X₀ : Ω → EuclideanSpace ℝ (Fin n)} (hX₀ : Measurable X₀)
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s))
    {W_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ s, Measurable (W_seq s)) (τ t : ℕ) :
    Measurable (fun ω ↦
      pastStateResidual f g ρ (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) τ t) := by
  simp only [pastStateResidual_def]
  obtain ⟨hwSum, hxTerm⟩ := measurable_residualWeights hf ρ hX₀ hU hW τ t
  exact measurable_proportionalResidual hxTerm (hxTerm.add hwSum)
    (continuous_sub.measurable.comp ((measurable_disturbedOutput hf hg hX₀ hU hW t).prodMk
      (measurable_cleanOutput hf hg hU τ t)))

/-- Continuity-to-measurability specialization for `disturbedRollout`, `disturbedOutput`,
`cleanOutput`, `disturbanceResidual`, and `pastStateResidual` on Euclidean spaces. -/
theorem continuous_imp_measurable_ioResiduals
    (hf : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2))
    (ρ : ℝ) {X₀ : Ω → EuclideanSpace ℝ (Fin n)} (hX₀ : Measurable X₀)
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s))
    {W_seq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW : ∀ s, Measurable (W_seq s)) (τ t : ℕ) :
    Measurable (fun ω ↦ disturbedRollout f (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) t) ∧
    Measurable (fun ω ↦ disturbedOutput f g (X₀ ω) (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) t) ∧
    Measurable (fun ω ↦ cleanOutput f g (fun s ↦ U_seq s ω) τ t) ∧
    Measurable (fun ω ↦ disturbanceResidual f g ρ (X₀ ω)
      (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) τ t) ∧
    Measurable (fun ω ↦ pastStateResidual f g ρ (X₀ ω)
      (fun s ↦ U_seq s ω) (fun s ↦ W_seq s ω) τ t) := by
  exact ⟨measurable_disturbedRollout hf.measurable hX₀ hU hW t,
    measurable_disturbedOutput hf.measurable hg.measurable hX₀ hU hW t,
    measurable_cleanOutput hf.measurable hg.measurable hU τ t,
    measurable_disturbanceResidual hf.measurable hg.measurable ρ hX₀ hU hW τ t,
    measurable_pastStateResidual hf.measurable hg.measurable ρ hX₀ hU hW τ t⟩

end EuclideanMeasurability
end OutputSeparation

/-! ### 2. Deterministic state-norm and horizon-sum bounds -/

section StateNormSumBound
variable {n m d r : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
  {C L ρ : ℝ}

/-- Pointwise state-norm bound along `disturbedRollout` for `1 ≤ t` under `IsContractiveIOModel`
and admissible controls `u i ∈ U` (`i < t`). -/
theorem norm_disturbedRollout_le (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (hu : ∀ i < t, u i ∈ U) :
    ‖disturbedRollout f x₀ u w t‖ ≤
      C * ρ ^ t * ‖x₀‖ + C * ∑ i ∈ Finset.range t, ρ ^ (t - i) * (‖u i‖ + ‖w i‖) := by
  let uTrunc : ℕ → Fin t → EuclideanSpace ℝ (Fin m) := fun s j ↦ if j.val < s then 0 else u j.val
  let wTrunc : ℕ → Fin t → EuclideanSpace ℝ (Fin d) := fun s j ↦ if j.val < s then 0 else w j.val
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ iterStep f t (if s = 0 then x₀ else 0) (uTrunc s) (wTrunc s)
  have hx0 : xSeq 0 = disturbedRollout f x₀ u w t := by
    simp only [xSeq, uTrunc, wTrunc, Nat.not_lt_zero, ↓reduceIte, disturbedRollout_eq_iterStep]
  have hxt : xSeq t = 0 := by
    simp only [xSeq, Nat.ne_of_gt ht, ↓reduceIte]
    rw [show uTrunc t = 0 from funext fun j ↦ ite_eq_left j.isLt,
      show wTrunc t = 0 from funext fun j ↦ ite_eq_left j.isLt]
    exact iterStep_zero_of_map_zero hM.map_zero t
  have huTrunc_mem : ∀ s (j : Fin t), uTrunc s j ∈ U := fun s j ↦ by
    by_cases h : j.val < s <;> simp [uTrunc, h, hM.zero_mem, hu j.val j.isLt]
  have hStep0 : ‖xSeq 0 - xSeq 1‖ ≤ C * ρ ^ t * ‖x₀‖ + C * ρ ^ t * (‖u 0‖ + ‖w 0‖) := by
    have hIter := hM.norm_iterStep_sub_le ht x₀ 0 (huTrunc_mem 0) (huTrunc_mem 1)
      (w := wTrunc 0) (w' := wTrunc 1)
      (fun j hj ↦ by simp only [uTrunc, Nat.not_lt_zero, ↓reduceIte]; rw [ite_eq_right (by omega)])
      (fun j hj ↦ by simp only [wTrunc, Nat.not_lt_zero, ↓reduceIte]; rw [ite_eq_right (by omega)])
    have hIter' : ‖xSeq 0 - xSeq 1‖ ≤ C * ρ ^ t * (‖x₀‖ + ‖u 0‖ + ‖w 0‖) := by
      simpa [xSeq, uTrunc, wTrunc] using hIter
    exact hIter'.trans_eq (by ring)
  have hStepPos : ∀ s : ℕ, 1 ≤ s → s < t →
      ‖xSeq s - xSeq (s + 1)‖ ≤ C * ρ ^ (t - s) * (‖u s‖ + ‖w s‖) := by
    intro s hs1 hst
    have hSplit : ∀ m_idx : ℕ, s ≤ m_idx → iterStep f t 0 (uTrunc m_idx) (wTrunc m_idx) =
        iterStep f (t - s) 0 (fun j : Fin (t - s) ↦ uTrunc m_idx ⟨s + j.val, by omega⟩)
          (fun j : Fin (t - s) ↦ wTrunc m_idx ⟨s + j.val, by omega⟩) := fun m_idx hm_idx ↦ by
      rw [iterStep_eq_split f (by omega : s + (t - s) = t)]
      refine iterStep_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hZeroInit : iterStep f s 0 (fun i : Fin s ↦ uTrunc m_idx ⟨i.val, by omega⟩)
          (fun i : Fin s ↦ wTrunc m_idx ⟨i.val, by omega⟩) = iterStep f s 0 0 0 :=
        iterStep_congr rfl (fun i ↦ ite_eq_left (lt_of_lt_of_le i.isLt hm_idx))
          (fun i ↦ ite_eq_left (lt_of_lt_of_le i.isLt hm_idx))
      rw [hZeroInit, iterStep_zero_of_map_zero hM.map_zero]
    simp only [xSeq, show s ≠ 0 by omega, show s + 1 ≠ 0 by omega, ↓reduceIte]
    rw [hSplit s le_rfl, hSplit (s + 1) (Nat.le_succ s)]
    exact (hM.norm_iterStep_sub_le (by omega) 0 0
      (fun j ↦ huTrunc_mem s _) (fun j ↦ huTrunc_mem (s + 1) _)
      (fun j hj ↦ by simp only [uTrunc]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun j hj ↦ by simp only [wTrunc]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      ).trans_eq (by simp [uTrunc, wTrunc])
  have hRange : Finset.range t = insert 0 (Finset.Ico 1 t) := by ext s; simp; omega
  have hSum : ∑ s ∈ Finset.range t, ‖xSeq s - xSeq (s + 1)‖ ≤
      C * ρ ^ t * ‖x₀‖ + ∑ s ∈ Finset.range t, C * ρ ^ (t - s) * (‖u s‖ + ‖w s‖) := by
    rw [hRange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; simp only [Nat.sub_zero]
    linarith [Finset.sum_le_sum fun s hs ↦
      hStepPos s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2]
  rw [show ‖disturbedRollout f x₀ u w t‖ = ‖xSeq 0 - xSeq t‖ by rw [hx0, hxt, sub_zero]]
  refine (norm_sub_le_sum_range xSeq t).trans (hSum.trans_eq ?_)
  simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sum_geom_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ρ ^ k ≤ 1 / (1 - ρ) := by
  rw [le_div_iff₀ (sub_pos.mpr hρ1)]; linarith [geom_sum_mul ρ K, pow_nonneg hρ0 K]

private lemma double_sum_geom_conv_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (N : ℕ) :
    ∑ t ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range t, ρ ^ (t - i) * a i ≤
      (1 / (1 - ρ)) * ∑ i ∈ Finset.range (N - 1), a i := by
  have hRewrite : ∑ t ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range t, ρ ^ (t - i) * a i =
      ∑ t ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range (N - 1),
        if i < t then ρ ^ (t - i) * a i else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht; rw [← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hRewrite, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (ha i)
  let s := (Finset.Ico 1 N).filter (i < ·)
  have hInj : Set.InjOn (fun t ↦ t - i) ↑s := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂; dsimp only at heq; omega
  have hSubRange : s.image (fun t ↦ t - i) ⊆ Finset.range N := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, s] at ht; rw [Finset.mem_range]; omega
  exact (Finset.sum_image hInj).symm.trans_le <|
    (Finset.sum_le_sum_of_subset_of_nonneg hSubRange fun k _ _ ↦ pow_nonneg hρ0 k).trans
      (sum_geom_le_inv_one_sub hρ0 hρ1 N)

private lemma sum_norm_disturbedRollout_le_sub_aux (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {N : ℕ} (hu : ∀ i < N - 1, u i ∈ U) :
    ∑ t ∈ Finset.range N, ‖disturbedRollout f x₀ u w t‖ ≤
      max 1 C / (1 - ρ) * (‖x₀‖ + ∑ i ∈ Finset.range (N - 1), (‖u i‖ + ‖w i‖)) := by
  set M := max 1 C
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : C ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, add_zero]
    exact mul_nonneg (div_nonneg hM_pos.le hM.one_sub_ρ_pos.le) (norm_nonneg _)
  · have hRange : Finset.range N = insert 0 (Finset.Ico 1 N) := by ext t; simp; omega
    rw [hRange, Finset.sum_insert (by simp), disturbedRollout_zero]
    have hPointwise : ∑ t ∈ Finset.Ico 1 N, ‖disturbedRollout f x₀ u w t‖ ≤
        ∑ t ∈ Finset.Ico 1 N,
          (M * ρ ^ t * ‖x₀‖ + M * ∑ i ∈ Finset.range t, ρ ^ (t - i) * (‖u i‖ + ‖w i‖)) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht
      have ht_le := norm_disturbedRollout_le hM x₀ u w ht.1 (fun i hi ↦ hu i (by omega))
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMC (pow_nonneg hM.ρ_pos.le t)) (norm_nonneg x₀)
      have h2 : C * ∑ i ∈ Finset.range t, ρ ^ (t - i) * (‖u i‖ + ‖w i‖) ≤
          M * ∑ i ∈ Finset.range t, ρ ^ (t - i) * (‖u i‖ + ‖w i‖) :=
        mul_le_mul_of_nonneg_right hMC (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (pow_nonneg hM.ρ_pos.le (t - i))
            (add_nonneg (norm_nonneg (u i)) (norm_nonneg (w i))))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hPointwise
    have h0_le : ‖x₀‖ ≤ M * ρ ^ 0 * ‖x₀‖ := by rw [pow_zero, mul_one]; nlinarith [norm_nonneg x₀]
    have hGeomPart : M * ρ ^ 0 * ‖x₀‖ + ∑ t ∈ Finset.Ico 1 N, M * ρ ^ t * ‖x₀‖ =
        M * (∑ t ∈ Finset.range N, ρ ^ t) * ‖x₀‖ := by
      rw [hRange, Finset.sum_insert (by simp), ← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hGeomBound : M * (∑ t ∈ Finset.range N, ρ ^ t) * ‖x₀‖ ≤ M / (1 - ρ) * ‖x₀‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sum_geom_le_inv_one_sub hM.ρ_pos.le hM.ρ_lt_one N) hM_pos.le)
        (norm_nonneg _)).trans_eq (by ring)
    have hConvBound : M * ∑ t ∈ Finset.Ico 1 N, ∑ i ∈ Finset.range t,
        ρ ^ (t - i) * (‖u i‖ + ‖w i‖) ≤ M / (1 - ρ) * ∑ i ∈ Finset.range (N - 1), (‖u i‖ + ‖w i‖) :=
      (mul_le_mul_of_nonneg_left (double_sum_geom_conv_le hM.ρ_pos.le hM.ρ_lt_one
        (fun i ↦ add_nonneg (norm_nonneg (u i)) (norm_nonneg (w i))) N) hM_pos.le).trans_eq
        (by ring)
    rw [mul_add]; linarith

/-- Deterministic horizon state-norm sum bound over `Finset.range N` under `IsContractiveIOModel`
and admissible controls `u i ∈ U` (`i < N`). -/
theorem sum_norm_disturbedRollout_le (hM : IsContractiveIOModel U f g C L ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {N : ℕ} (hu : ∀ i < N, u i ∈ U) :
    ∑ t ∈ Finset.range N, ‖disturbedRollout f x₀ u w t‖ ≤
      max 1 C / (1 - ρ) * (‖x₀‖ + ∑ i ∈ Finset.range N, (‖u i‖ + ‖w i‖)) := by
  have hSub := sum_norm_disturbedRollout_le_sub_aux hM x₀ u w (N := N) (fun i hi ↦ hu i (by omega))
  have hMono := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N 1))
    fun i _ _ ↦ add_nonneg (norm_nonneg (u i)) (norm_nonneg (w i))
  exact hSub.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMono)
    (div_nonneg (zero_le_one.trans (le_max_left 1 C)) hM.one_sub_ρ_pos.le))

/-- Specialization of the deterministic horizon state-norm sum bound when `1 ≤ C`, yielding the
prefactor `C / (1 - ρ)` and truncated input-disturbance sum over `Finset.range (N - 1)`. -/
theorem sum_norm_disturbedRollout_le_of_one_le (hM : IsContractiveIOModel U f g C L ρ)
    (hC : 1 ≤ C) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {N : ℕ} (hu : ∀ i < N - 1, u i ∈ U) :
    ∑ t ∈ Finset.range N, ‖disturbedRollout f x₀ u w t‖ ≤
      C / (1 - ρ) * (‖x₀‖ + ∑ i ∈ Finset.range (N - 1), (‖u i‖ + ‖w i‖)) := by
  simpa [max_eq_right hC] using sum_norm_disturbedRollout_le_sub_aux hM x₀ u w hu

end StateNormSumBound

/-! ### 3. Truncated input windows and linearly parameterized basis decompositions -/

section BasisDecomposition

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section InputWindows
variable {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (τ t : ℕ)

/-- Truncated input window `U_t^{(τ)} = (u_t, u_{t-1}, ..., u_{t-τ})` in the Euclidean `ℓ₂`-product
`PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))`. -/
def inputWindow : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (fun i ↦ u (t - i.val))

theorem inputWindow_def : inputWindow u τ t = WithLp.toLp 2 (fun i ↦ u (t - i.val)) := by rfl

@[simp, grind =]
lemma inputWindow_ofLp (i : Fin (τ + 1)) : (inputWindow u τ t).ofLp i = u (t - i.val) := by rfl

/-- Squared Euclidean norm `‖inputWindow u τ t‖ ^ 2 = ∑ i : Fin (τ + 1), ‖u (t - i.val)‖ ^ 2`. -/
theorem norm_inputWindow_sq : ‖inputWindow u τ t‖ ^ 2 = ∑ i : Fin (τ + 1), ‖u (t - i.val)‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))
    (inputWindow u τ t)

/-- Subadditive `ℓ₁`-majorization `‖inputWindow u τ t‖ ≤ ∑ i : Fin (τ + 1), ‖u (t - i.val)‖`. -/
theorem norm_inputWindow_le_sum : ‖inputWindow u τ t‖ ≤ ∑ i : Fin (τ + 1), ‖u (t - i.val)‖ := by
  have hsq : ‖inputWindow u τ t‖ ^ 2 ≤ (∑ i : Fin (τ + 1), ‖u (t - i.val)‖) ^ 2 := by
    rw [norm_inputWindow_sq]; exact sum_sq_le_sq_sum Finset.univ fun i _ ↦ norm_nonneg _
  have hsum0 : 0 ≤ ∑ i : Fin (τ + 1), ‖u (t - i.val)‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  nlinarith [norm_nonneg (inputWindow u τ t)]

end InputWindows

/-- Measurability of `inputWindow` along measurable control sequences. -/
theorem measurable_inputWindow {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s)) (τ t : ℕ) :
    Measurable (fun ω ↦ inputWindow (fun s ↦ U_seq s ω) τ t) := by
  simp only [inputWindow_def]
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i : Fin (τ + 1) ↦ hU (t - i.val))

section BasisFeatures
variable {m M τ : ℕ} (φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ)
  (v : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)))

/-- Stacked basis feature vector `Φ(v) = [φ_1(v), ..., φ_M(v)]^T ∈ ℝ^M` on input windows. -/
def basisMap : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun i ↦ φ i v)

theorem basisMap_def : basisMap φ v = WithLp.toLp 2 (fun i ↦ φ i v) := by rfl

@[simp, grind =] lemma basisMap_ofLp (i : Fin M) : (basisMap φ v).ofLp i = φ i v := by rfl

/-- Squared Euclidean norm `‖basisMap φ v‖ ^ 2 = ∑ i : Fin M, (φ i v) ^ 2`. -/
theorem norm_basisMap_sq : ‖basisMap φ v‖ ^ 2 = ∑ i : Fin M, (φ i v) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [basisMap_ofLp, Real.norm_eq_abs, sq_abs]

end BasisFeatures

/-- Coordinatewise `Lφ`-Lipschitz basis functions induce a `√M * Lφ`-Lipschitz stacked `basisMap`
on any subset `S` of the input-window space. -/
theorem norm_basisMap_sub_le {m M τ : ℕ}
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {S : Set (PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)))} {Lφ : ℝ}
    (hLφ : 0 ≤ Lφ) (hLip : ∀ i, ∀ v ∈ S, ∀ v' ∈ S, |φ i v - φ i v'| ≤ Lφ * ‖v - v'‖)
    {v v' : PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))}
    (hv : v ∈ S) (hv' : v' ∈ S) :
    ‖basisMap φ v - basisMap φ v'‖ ≤ Real.sqrt M * Lφ * ‖v - v'‖ := by
  have hsq : ‖basisMap φ v - basisMap φ v'‖ ^ 2 ≤ (Real.sqrt M * Lφ * ‖v - v'‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin M, ‖(basisMap φ v - basisMap φ v').ofLp i‖ ^ 2
        = ∑ i : Fin M, |φ i v - φ i v'| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin M, (Lφ * ‖v - v'‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hLip i v hv v' hv') 2
      _ = (M : ℝ) * (Lφ * ‖v - v'‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt M * Lφ * ‖v - v'‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]; ring
  have hRHS0 : 0 ≤ Real.sqrt M * Lφ * ‖v - v'‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hLφ) (norm_nonneg _)
  nlinarith [norm_nonneg (basisMap φ v - basisMap φ v')]

/-- Measurability of `basisMap` along measurable basis functions and input windows. -/
theorem measurable_basisMap {Ω : Type*} [MeasurableSpace Ω] {m M τ : ℕ}
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    (hφ : ∀ i, Measurable (φ i))
    {V : Ω → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m))} (hV : Measurable V) :
    Measurable (fun ω ↦ basisMap φ (V ω)) := by
  simp only [basisMap_def]
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i : Fin M ↦ (hφ i).comp hV)

section ApproxError
variable {n m d r M τ : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
  (φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ)
  (GStar : Matrix (Fin r) (Fin M) ℝ)

/-- Approximation error `ε_t = cleanOutput(t) - G^* Φ(U_t^{(τ)})` relative to `G^* ∈ ℝ^{r × M}`. -/
noncomputable def approxError (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  cleanOutput f g u τ t - GStar.toEuclideanLin (basisMap φ (inputWindow u τ t))

theorem approxError_def (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    approxError f g φ GStar u t =
      cleanOutput f g u τ t - GStar.toEuclideanLin (basisMap φ (inputWindow u τ t)) := by rfl

/-- Linearly parameterized basis decomposition of `cleanOutput` up to `approxError`. -/
theorem cleanOutput_eq_linear_basisMap_add_approxError (u : ℕ → EuclideanSpace ℝ (Fin m))
    (t : ℕ) : cleanOutput f g u τ t =
      GStar.toEuclideanLin (basisMap φ (inputWindow u τ t)) + approxError f g φ GStar u t := by
  rw [approxError_def, add_sub_cancel]

end ApproxError

/-- Full linearly parameterized finite-memory representation of `disturbedOutput` for `1 ≤ τ ≤ t`
under `IsContractiveIOModel`: `y_t = G^* Φ(U_t^{(τ)}) + W_t^{(τ)} + x_t^{(τ)} + ε_t`. -/
theorem disturbedOutput_eq_linear_basisMap_add_residuals {n m d r M τ : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} (hM : IsContractiveIOModel U f g C L ρ)
    (φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ)
    (GStar : Matrix (Fin r) (Fin M) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (w : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hτ_pos : 1 ≤ τ) (hτ : τ ≤ t) (hu : ∀ s, t - τ ≤ s → s ≤ t → u s ∈ U) :
    disturbedOutput f g x₀ u w t =
      GStar.toEuclideanLin (basisMap φ (inputWindow u τ t)) +
        disturbanceResidual f g ρ x₀ u w τ t + pastStateResidual f g ρ x₀ u w τ t +
        approxError f g φ GStar u t := by
  rw [disturbedOutput_eq_cleanOutput_add_residuals hM x₀ u w hτ_pos hτ hu,
    cleanOutput_eq_linear_basisMap_add_approxError f g φ GStar u t]; abel

/-- Measurability of `approxError` along measurable controls when `f`, `g`, and all basis
functions `φ i` are Borel measurable. -/
theorem measurable_approxError {Ω : Type*} [MeasurableSpace Ω] {n m d r M τ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2))
    {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    (hφ : ∀ i, Measurable (φ i)) (GStar : Matrix (Fin r) (Fin M) ℝ)
    {U_seq : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hU : ∀ s, Measurable (U_seq s)) (t : ℕ) :
    Measurable (fun ω ↦ approxError f g φ GStar (fun s ↦ U_seq s ω) t) := by
  simp only [approxError_def]
  have hLin : Measurable (fun ω ↦ GStar.toEuclideanLin
      (basisMap φ (inputWindow (fun s ↦ U_seq s ω) τ t))) :=
    GStar.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (measurable_basisMap hφ (measurable_inputWindow hU τ t))
  exact continuous_sub.measurable.comp ((measurable_cleanOutput hf hg hU τ t).prodMk hLin)

end BasisDecomposition

end Papers.arxiv_2505_11688
