module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Nguyen, "How to Set $β_1, β_2$ in
   Adam: An Online Learning Perspective", arXiv:2510.03478 (v1),
   https://arxiv.org/abs/2510.03478v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03478.Basic

/-!
# General FTRL Regret Decomposition and Telescoping Potential Bounds (`arXiv:2510.03478v1`)

Formalizes the Follow-the-Regularized-Leader (FTRL) regret decomposition and per-step potential
bounds used in Sections 2.2 and 3 of Quan Nguyen, *How to Set $\beta_1, \beta_2$ in Adam: An
Online Learning Perspective* (`arXiv:2510.03478v1`).

## Main declarations

- **FTRL regret decomposition**: `Papers.arxiv_2510_03478.ftrlRegret_le_potential_plus_sum`,
  `Papers.arxiv_2510_03478.ftrlObjective_step_diff_le_two_mul_maxUpdateNorm`,
  `Papers.arxiv_2510_03478.ftrlObjective_deriv_mul_nonneg`,
  `Papers.arxiv_2510_03478.ftrlObjective_step_diff_le_half_eta_mul_sq`,
  `Papers.arxiv_2510_03478.ftrlRegret_le_sum_min`.
- **Telescoping potential bounds**: `Papers.arxiv_2510_03478.prefixMaxAbs`,
  `Papers.arxiv_2510_03478.prefixWeightedSqSum`,
  `Papers.arxiv_2510_03478.sum_min_bound_le_sqrt`,
  `Papers.arxiv_2510_03478.sum_min_bound_ge_sqrt`.

## Source correspondence

Corresponds to `alt2026-sample.tex`:
- Section 2.2, Equations `(9)`–`(20)` (FTRL decomposition and two-case telescoping analysis for
  `p ≤ 1`).
- Section 3, Equations `(29)`–`(36)` (two-case telescoping analysis for `p ≥ 1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_03478

/-! ### Prefix maxima and weighted squared-gradient sums -/

/-- Running maximum magnitude `max_{0 ≤ s ≤ k} |v_s|`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prefixMaxAbs (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' (nonempty_range_succ k) (fun s ↦ |v s|)

/-- Definitional unfolding of `prefixMaxAbs`. -/
theorem prefixMaxAbs_def (v : ℕ → ℝ) (k : ℕ) :
    prefixMaxAbs v k = (Finset.range (k + 1)).sup' (nonempty_range_succ k) (fun s ↦ |v s|) := rfl

/-- Nonnegativity of `prefixMaxAbs v k`. -/
theorem prefixMaxAbs_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ prefixMaxAbs v k :=
  (abs_nonneg (v 0)).trans (Finset.le_sup' (fun s ↦ |v s|) (Finset.mem_range.mpr (Nat.succ_pos k)))

/-- `|v s| ≤ prefixMaxAbs v k` whenever `s ≤ k`. -/
theorem abs_le_prefixMaxAbs (v : ℕ → ℝ) {s k : ℕ} (hsk : s ≤ k) :
    |v s| ≤ prefixMaxAbs v k :=
  Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hsk))

/-- Monotonicity `prefixMaxAbs v a ≤ prefixMaxAbs v b` whenever `a ≤ b`. -/
theorem prefixMaxAbs_mono (v : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    prefixMaxAbs v a ≤ prefixMaxAbs v b := by
  unfold prefixMaxAbs
  rw [Finset.sup'_le_iff]
  intro s hs
  exact abs_le_prefixMaxAbs v ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)).trans hab)

/-- Telescoping sum `∑_{t=1}^T (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) ≤ prefixMaxAbs v T`. -/
theorem sum_prefixMaxAbs_sub_le (v : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) ≤ prefixMaxAbs v T := by
  induction T with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    exact prefixMaxAbs_nonneg v 0
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      linarith [prefixMaxAbs_nonneg v 0]
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, show m + 2 - 1 = m + 1 by omega]
      linarith

/-- Running weighted squared sum `Q_k = ∑_{s=0}^k (p^s v_s)²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def prefixWeightedSqSum (p : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (k + 1), (p ^ s * v s) ^ 2

/-- Definitional unfolding of `prefixWeightedSqSum`. -/
theorem prefixWeightedSqSum_def (p : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    prefixWeightedSqSum p v k = ∑ s ∈ Finset.range (k + 1), (p ^ s * v s) ^ 2 := rfl

/-- Nonnegativity of `prefixWeightedSqSum p v k`. -/
theorem prefixWeightedSqSum_nonneg (p : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    0 ≤ prefixWeightedSqSum p v k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Recurrence `Q_t = Q_{t-1} + (p^t v_t)²` for `1 ≤ t`. -/
theorem prefixWeightedSqSum_eq_add (p : ℝ) (v : ℕ → ℝ) :
    ∀ {t : ℕ}, 1 ≤ t →
      prefixWeightedSqSum p v t =
        ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 + (p ^ t * v t) ^ 2 := by
  intro t _
  unfold prefixWeightedSqSum
  exact Finset.sum_range_succ (fun s ↦ (p ^ s * v s) ^ 2) t

/-- For `1 ≤ t`, `prefixWeightedSqSum p v (t - 1) = ∑_{s=0}^{t-1} (p^s v_s)²`. -/
theorem prefixWeightedSqSum_pred (p : ℝ) (v : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    prefixWeightedSqSum p v (t - 1) = ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 := by
  unfold prefixWeightedSqSum
  rw [Nat.sub_add_cancel ht]

/-- Strict positivity of `prefixWeightedSqSum p v k` when `v 0 ≠ 0`. -/
theorem prefixWeightedSqSum_pos (p : ℝ) {v : ℕ → ℝ} (hv0 : v 0 ≠ 0) (k : ℕ) :
    0 < prefixWeightedSqSum p v k := by
  unfold prefixWeightedSqSum
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  exact lt_of_lt_of_le (by simpa using sq_pos_of_ne_zero hv0)
    (Finset.single_le_sum (f := fun s ↦ (p ^ s * v s) ^ 2) (fun _ _ ↦ sq_nonneg _) h0_mem)

/-- Telescoping sum `∑_{t=1}^T (√Q_t - √Q_{t-1}) ≤ √Q_T - √Q_0`. -/
theorem sum_sqrt_prefixWeightedSqSum_sub_le (p : ℝ) (v : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        (Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1))) ≤
      Real.sqrt (prefixWeightedSqSum p v T) - Real.sqrt (prefixWeightedSqSum p v 0) := by
  induction T with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, sub_self, le_rfl]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, le_rfl]
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, show m + 2 - 1 = m + 1 by omega]
      linarith

/-! ### Standard FTRL regret decomposition and two per-step bounds -/

/-- Exact telescoping identity for FTRL regularized objectives:
`∑_{t=1}^T (F_t(Δ_t) - F_{t+1}(Δ_{t+1}) + v_t Δ_t) =
F_1(Δ_1) - F_{T+1}(Δ_{T+1}) + ∑_{t=1}^T v_t Δ_t`. -/
theorem sum_ftrlObjective_step_diff_eq (p : ℝ) (α : ℕ → ℝ) (v Δ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        (ftrlObjective p α v t (Δ t) - ftrlObjective p α v (t + 1) (Δ (t + 1)) + v t * Δ t) =
      ftrlObjective p α v 1 (Δ 1) - ftrlObjective p α v (T + 1) (Δ (T + 1)) +
        ∑ t ∈ Finset.Icc 1 T, v t * Δ t := by
  induction T with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    ring
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih]
      ring

private lemma sum_range_succ_eq_zero_add_Icc (v : ℕ → ℝ) (T : ℕ) :
    ∑ s ∈ Finset.range (T + 1), v s = v 0 + ∑ t ∈ Finset.Icc 1 T, v t := by
  induction T with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [Finset.sum_range_succ]
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_range_succ, ih, hsplit, Finset.sum_insert hnotmem]
      ring

/-- Standard FTRL regret upper bound (Equations 9–10 / Orabona Lemma 7.1):
when `Δ_{T+1}` minimizes `F_{T+1}` on `𝒳`, `u ∈ 𝒳`, and `0 < η_{T+1} ≤ η_1`,
`R_T(u) ≤ u² / η_{T+1} + η_1 v_0² + ∑_{t=1}^T (F_t(Δ_t) - F_{t+1}(Δ_{t+1}) + v_t Δ_t)`. -/
theorem ftrlRegret_le_potential_plus_sum {p : ℝ} {α : ℕ → ℝ} {v Δ : ℕ → ℝ} {𝒳 : Set ℝ}
    {T : ℕ} {u : ℝ} (hu : u ∈ 𝒳)
    (hminT1 : IsMinOn (ftrlObjective p α v (T + 1)) 𝒳 (Δ (T + 1)))
    (hηT1_pos : 0 < ftrlLearningRate p α v (T + 1))
    (hη_anti : ftrlLearningRate p α v (T + 1) ≤ ftrlLearningRate p α v 1) :
    ftrlRegret v Δ T u ≤
      u ^ 2 / ftrlLearningRate p α v (T + 1) + ftrlLearningRate p α v 1 * (v 0) ^ 2 +
        ∑ t ∈ Finset.Icc 1 T,
          (ftrlObjective p α v t (Δ t) - ftrlObjective p α v (t + 1) (Δ (t + 1)) + v t * Δ t) := by
  have htel := sum_ftrlObjective_step_diff_eq p α v Δ T
  have hFT1 : ftrlObjective p α v (T + 1) (Δ (T + 1)) ≤ ftrlObjective p α v (T + 1) u :=
    hminT1 hu
  have hFT1_eq : ftrlObjective p α v (T + 1) u =
      u ^ 2 / (2 * ftrlLearningRate p α v (T + 1)) + v 0 * u +
        ∑ t ∈ Finset.Icc 1 T, v t * u := by
    rw [ftrlObjective_def, sum_range_succ_eq_zero_add_Icc, add_mul, Finset.sum_mul]
    ring
  have hreg_eq : ftrlRegret v Δ T u =
      (∑ t ∈ Finset.Icc 1 T, v t * Δ t) - ∑ t ∈ Finset.Icc 1 T, v t * u := by
    rw [ftrlRegret_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  set η₁ := ftrlLearningRate p α v 1
  set ηT1 := ftrlLearningRate p α v (T + 1)
  have hη1_pos : 0 < η₁ := lt_of_lt_of_le hηT1_pos hη_anti
  have hF1_lower : -(η₁ * (v 0) ^ 2 / 2) ≤ ftrlObjective p α v 1 (Δ 1) := by
    rw [ftrlObjective_def]
    have hsq : 0 ≤ (Δ 1 + η₁ * v 0) ^ 2 / (2 * η₁) := div_nonneg (sq_nonneg _) (by linarith)
    have hid : Δ 1 ^ 2 / (2 * η₁) + (∑ s ∈ Finset.range 1, v s) * Δ 1 + η₁ * (v 0) ^ 2 / 2 =
        (Δ 1 + η₁ * v 0) ^ 2 / (2 * η₁) := by
      simp only [Finset.range_one, Finset.sum_singleton]
      field_simp [hη1_pos.ne']
      ring
    linarith
  have hvu_bound : v 0 * u ≤ u ^ 2 / (2 * ηT1) + ηT1 * (v 0) ^ 2 / 2 := by
    have hsq : 0 ≤ (u - ηT1 * v 0) ^ 2 / (2 * ηT1) := div_nonneg (sq_nonneg _) (by linarith)
    have hid : u ^ 2 / (2 * ηT1) + ηT1 * (v 0) ^ 2 / 2 - v 0 * u =
        (u - ηT1 * v 0) ^ 2 / (2 * ηT1) := by
      field_simp [hηT1_pos.ne']
      ring
    linarith
  have hv0_mono : ηT1 * (v 0) ^ 2 / 2 ≤ η₁ * (v 0) ^ 2 / 2 := by
    nlinarith only [hη_anti, sq_nonneg (v 0)]
  have hhalf_eq : u ^ 2 / (2 * ηT1) + u ^ 2 / (2 * ηT1) = u ^ 2 / ηT1 := by
    field_simp [hηT1_pos.ne']
    ring
  rw [hreg_eq]
  linarith

/-- First per-step bound (Equation 11): when `0 < η_{t+1} ≤ η_t`, `F_t(Δ_t) ≤ F_t(Δ_{t+1})`, and
`|Δ_t - Δ_{t+1}| ≤ 2 * D_T`, we have `F_t(Δ_t) - F_{t+1}(Δ_{t+1}) + v_t Δ_t ≤ 2 * D_T * |v_t|`. -/
theorem ftrlObjective_step_diff_le_two_mul_maxUpdateNorm {p : ℝ} {α : ℕ → ℝ} {v Δ : ℕ → ℝ}
    {t : ℕ} {D_T : ℝ}
    (hmin : ftrlObjective p α v t (Δ t) ≤ ftrlObjective p α v t (Δ (t + 1)))
    (hη_pos : 0 < ftrlLearningRate p α v (t + 1))
    (hη_anti : ftrlLearningRate p α v (t + 1) ≤ ftrlLearningRate p α v t)
    (hdiff : |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    ftrlObjective p α v t (Δ t) - ftrlObjective p α v (t + 1) (Δ (t + 1)) + v t * Δ t ≤
      2 * D_T * |v t| := by
  have hFt1 : ftrlObjective p α v (t + 1) (Δ (t + 1)) =
      ftrlObjective p α v t (Δ (t + 1)) -
        (Δ (t + 1)) ^ 2 / (2 * ftrlLearningRate p α v t) +
        (Δ (t + 1)) ^ 2 / (2 * ftrlLearningRate p α v (t + 1)) +
        v t * Δ (t + 1) := by
    rw [ftrlObjective_def, ftrlObjective_def, Finset.sum_range_succ]
    ring
  have hquad : (Δ (t + 1)) ^ 2 / (2 * ftrlLearningRate p α v t) ≤
      (Δ (t + 1)) ^ 2 / (2 * ftrlLearningRate p α v (t + 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have hv_bound : v t * (Δ t - Δ (t + 1)) ≤ 2 * D_T * |v t| := by
    calc
      v t * (Δ t - Δ (t + 1)) ≤ |v t * (Δ t - Δ (t + 1))| := le_abs_self _
      _ = |v t| * |Δ t - Δ (t + 1)| := abs_mul _ _
      _ ≤ |v t| * (2 * D_T) :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = 2 * D_T * |v t| := by ring
  linarith

/-- First-order variational optimality condition for minimizing `ftrlObjective` over a convex
set `𝒳 ⊆ ℝ`: if `Δ ∈ 𝒳` minimizes `F_t` on `𝒳` and `0 < η_t`, then
`0 ≤ (Δ / η_t + ∑_{s=0}^{t-1} v_s) * (y - Δ)` for every `y ∈ 𝒳`. -/
theorem ftrlObjective_deriv_mul_nonneg {p : ℝ} {α : ℕ → ℝ} {v : ℕ → ℝ} {t : ℕ}
    {𝒳 : Set ℝ} (hconv : Convex ℝ 𝒳) {Δ y : ℝ} (hΔ : Δ ∈ 𝒳) (hy : y ∈ 𝒳)
    (hmin : IsMinOn (ftrlObjective p α v t) 𝒳 Δ) (hη : 0 < ftrlLearningRate p α v t) :
    0 ≤ (Δ / ftrlLearningRate p α v t + ∑ s ∈ Finset.range t, v s) * (y - Δ) := by
  by_contra hneg
  push Not at hneg
  set η := ftrlLearningRate p α v t
  set grad := Δ / η + ∑ s ∈ Finset.range t, v s
  set L := -(grad * (y - Δ))
  have hL : 0 < L := neg_pos.mpr hneg
  set denom := (y - Δ) ^ 2 + 1
  have hdenom : 0 < denom := by positivity
  set θ := min (1 / 2) (η * L / denom)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (mul_pos hη hL) hdenom)
  have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ_le : θ ≤ η * L / denom := min_le_right _ _
  have hmem : Δ + θ * (y - Δ) ∈ 𝒳 := by
    have hcomb : (1 - θ) • Δ + θ • y = Δ + θ * (y - Δ) := by
      simp only [smul_eq_mul]; ring
    rw [← hcomb]
    exact hconv hΔ hy (by linarith) hθ_pos.le (by linarith)
  have hopt : ftrlObjective p α v t Δ ≤ ftrlObjective p α v t (Δ + θ * (y - Δ)) := hmin hmem
  have hsub : ftrlObjective p α v t (Δ + θ * (y - Δ)) - ftrlObjective p α v t Δ =
      grad * (θ * (y - Δ)) + (θ * (y - Δ)) ^ 2 / (2 * η) := by
    have h1 := ftrlObjective_sub_eq p α v t (Δ + θ * (y - Δ)) Δ
    rwa [add_sub_cancel_left] at h1
  have hgrad_mul : grad * (θ * (y - Δ)) = -θ * L := by
    dsimp only [L]; ring
  have hquad_lt : (θ * (y - Δ)) ^ 2 / (2 * η) < θ * L := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : θ * denom ≤ η * L := (le_div_iff₀ hdenom).mp hθ_le
    have h2 : (y - Δ) ^ 2 ≤ 2 * denom := by
      dsimp only [denom]; nlinarith only [sq_nonneg (y - Δ)]
    nlinarith only [h1, h2, hθ_pos]
  linarith

/-- Second per-step bound (Equation 12): for any convex domain `𝒳 ⊆ ℝ`, when `Δ_t, Δ_{t+1} ∈ 𝒳`,
`Δ_t` minimizes `F_t` on `𝒳`, and `0 < η_{t+1} ≤ η_t`, we have
`F_t(Δ_t) - F_{t+1}(Δ_{t+1}) + v_t Δ_t ≤ η_t v_t² / 2`. -/
theorem ftrlObjective_step_diff_le_half_eta_mul_sq {p : ℝ} {α : ℕ → ℝ} {v Δ : ℕ → ℝ} {t : ℕ}
    {𝒳 : Set ℝ} (hconv : Convex ℝ 𝒳) (hΔt : Δ t ∈ 𝒳) (hΔt1 : Δ (t + 1) ∈ 𝒳)
    (hmin : IsMinOn (ftrlObjective p α v t) 𝒳 (Δ t))
    (hηt_pos : 0 < ftrlLearningRate p α v t)
    (hηt1_pos : 0 < ftrlLearningRate p α v (t + 1))
    (hη_anti : ftrlLearningRate p α v (t + 1) ≤ ftrlLearningRate p α v t) :
    ftrlObjective p α v t (Δ t) - ftrlObjective p α v (t + 1) (Δ (t + 1)) + v t * Δ t ≤
      ftrlLearningRate p α v t * (v t) ^ 2 / 2 := by
  have hvar := ftrlObjective_deriv_mul_nonneg hconv hΔt hΔt1 hmin hηt_pos
  set η := ftrlLearningRate p α v t
  have hsub : ftrlObjective p α v t (Δ (t + 1)) - ftrlObjective p α v t (Δ t) =
      (Δ t / η + ∑ s ∈ Finset.range t, v s) * (Δ (t + 1) - Δ t) +
        (Δ (t + 1) - Δ t) ^ 2 / (2 * η) :=
    ftrlObjective_sub_eq p α v t (Δ (t + 1)) (Δ t)
  have hFt1 : ftrlObjective p α v (t + 1) (Δ (t + 1)) =
      ftrlObjective p α v t (Δ (t + 1)) -
        (Δ (t + 1)) ^ 2 / (2 * η) +
        (Δ (t + 1)) ^ 2 / (2 * ftrlLearningRate p α v (t + 1)) +
        v t * Δ (t + 1) := by
    rw [ftrlObjective_def, ftrlObjective_def, Finset.sum_range_succ]
    ring
  have hquad_η : (Δ (t + 1)) ^ 2 / (2 * η) ≤
      (Δ (t + 1)) ^ 2 / (2 * ftrlLearningRate p α v (t + 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have hsq : 0 ≤ (Δ t - Δ (t + 1) - η * v t) ^ 2 / (2 * η) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have hcomp : v t * (Δ t - Δ (t + 1)) - (Δ (t + 1) - Δ t) ^ 2 / (2 * η) =
      η * (v t) ^ 2 / 2 - (Δ t - Δ (t + 1) - η * v t) ^ 2 / (2 * η) := by
    field_simp [hηt_pos.ne']
    ring
  linarith

/-- Combined FTRL regret bound (Equation 13):
`R_T(u) ≤ u² / η_{T+1} + η_1 v_0² + ∑_{t=1}^T min { η_t v_t² / 2, 2 D_T |v_t| }`. -/
theorem ftrlRegret_le_sum_min {p : ℝ} {α : ℕ → ℝ} {v Δ : ℕ → ℝ} {𝒳 : Set ℝ}
    {T : ℕ} (hT : 1 ≤ T) {u D_T : ℝ} (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (ftrlObjective p α v t) 𝒳 (Δ t))
    (hη_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < ftrlLearningRate p α v t)
    (hη_anti : ∀ t ∈ Finset.Icc 1 T, ftrlLearningRate p α v (t + 1) ≤ ftrlLearningRate p α v t)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    ftrlRegret v Δ T u ≤
      u ^ 2 / ftrlLearningRate p α v (T + 1) + ftrlLearningRate p α v 1 * (v 0) ^ 2 +
        ∑ t ∈ Finset.Icc 1 T,
          min (ftrlLearningRate p α v t * (v t) ^ 2 / 2) (2 * D_T * |v t|) := by
  have hη_anti_1T1 : ftrlLearningRate p α v (T + 1) ≤ ftrlLearningRate p α v 1 := by
    have h_step : ∀ k, 1 ≤ k → k ≤ T + 1 →
        ftrlLearningRate p α v k ≤ ftrlLearningRate p α v 1 := by
      intro k hk1 hkT
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · rw [hm]
        · have hm1 : 1 ≤ m := by omega
          exact (hη_anti m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).trans (ih hm1 (by omega))
    exact h_step (T + 1) (by omega) le_rfl
  have hbase := ftrlRegret_le_potential_plus_sum hu
    (hmin (T + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    (hη_pos (T + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    hη_anti_1T1
  refine hbase.trans ?_
  gcongr with t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have ht_mem : t ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨ht1, by omega⟩
  have ht1_mem : t + 1 ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine le_min ?_ ?_
  · exact ftrlObjective_step_diff_le_half_eta_mul_sq hconv (hmem t ht_mem) (hmem (t + 1) ht1_mem)
      (hmin t ht_mem) (hη_pos t ht_mem) (hη_pos (t + 1) ht1_mem) (hη_anti t ht)
  · exact ftrlObjective_step_diff_le_two_mul_maxUpdateNorm
      (hmin t ht_mem (hmem (t + 1) ht1_mem))
      (hη_pos (t + 1) ht1_mem) (hη_anti t ht) (hdiff t ht)

/-! ### Telescoping potential inequalities for large and small steps -/

/-- Elementary square-root inequality for small increments `x² ≤ (6 - 2√6) y` (`0 < y`):
`(1 / 2) * (x² / √y) ≤ (√6 / 2) * (√(x² + y) - √y)`. -/
private lemma half_sq_div_sqrt_le_sqrt_six {x y : ℝ} (hy : 0 < y)
    (hx : x ^ 2 ≤ (6 - 2 * Real.sqrt 6) * y) :
    (1 / 2) * (x ^ 2 / Real.sqrt y) ≤
      (Real.sqrt 6 / 2) * (Real.sqrt (x ^ 2 + y) - Real.sqrt y) := by
  have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  set r := x ^ 2 / y
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg x) hy.le
  have hr_le : r ≤ 6 - 2 * Real.sqrt 6 := (div_le_iff₀ hy).mpr hx
  have hr_sq : r ^ 2 ≤ (6 - 2 * Real.sqrt 6) * r := by nlinarith only [hr0, hr_le]
  have hsq_le : (r + Real.sqrt 6) ^ 2 ≤ (Real.sqrt (6 * (1 + r))) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    calc
      (r + Real.sqrt 6) ^ 2 = r ^ 2 + 2 * Real.sqrt 6 * r + (Real.sqrt 6) ^ 2 := by ring
      _ ≤ (6 - 2 * Real.sqrt 6) * r + 2 * Real.sqrt 6 * r + 6 := by
          rw [Real.sq_sqrt (by norm_num)]; linarith
      _ = 6 * (1 + r) := by ring
  have hlin : r + Real.sqrt 6 ≤ Real.sqrt (6 * (1 + r)) := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
  rw [Real.sqrt_mul (by norm_num)] at hlin
  have hmul : (r + Real.sqrt 6) * Real.sqrt y ≤
      Real.sqrt 6 * (Real.sqrt (1 + r) * Real.sqrt y) := by
    nlinarith only [hlin, hsy_pos]
  have h1r : Real.sqrt (1 + r) * Real.sqrt y = Real.sqrt (x ^ 2 + y) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    dsimp only [r]
    field_simp [hy.ne']
    ring
  rw [h1r] at hmul
  have hr_mul : r * Real.sqrt y = x ^ 2 / Real.sqrt y := by
    dsimp only [r]
    rw [div_mul_eq_mul_div]
    calc
      x ^ 2 * Real.sqrt y / y = x ^ 2 * Real.sqrt y / (Real.sqrt y * Real.sqrt y) := by
        rw [Real.mul_self_sqrt hy.le]
      _ = x ^ 2 / Real.sqrt y := by field_simp [hsy_pos.ne']
  linarith

/-- Lower bound on `√(x² + y) - √y` when `x² > (6 - 2√6) y` and `x² < (49 / 25) y`:
`(2 / 5) * |x| ≤ √(x² + y) - √y`. -/
private lemma two_fifths_abs_le_sqrt_sub {x y : ℝ} (hy : 0 < y)
    (hx_low : (6 - 2 * Real.sqrt 6) * y < x ^ 2) (_hx_high : x ^ 2 < (49 / 25) * y) :
    (2 / 5) * |x| ≤ Real.sqrt (x ^ 2 + y) - Real.sqrt y := by
  have h24_lt : 2 * Real.sqrt 6 < 49 / 10 := by
    have h1 : (2 * Real.sqrt 6) ^ 2 < (49 / 10 : ℝ) ^ 2 := by
      calc
        (2 * Real.sqrt 6) ^ 2 = 4 * (Real.sqrt 6) ^ 2 := by ring
        _ = 24 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        _ < (49 / 10 : ℝ) ^ 2 := by norm_num
    nlinarith only [h1, Real.sqrt_nonneg 6]
  have hx_ge_y : y ≤ x ^ 2 := by nlinarith only [hy, hx_low, h24_lt]
  have hsy_le_x : Real.sqrt y ≤ |x| := by
    calc
      Real.sqrt y ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hx_ge_y
      _ = |x| := Real.sqrt_sq_eq_abs x
  have hdiff_id : (Real.sqrt (x ^ 2 + y) - Real.sqrt y) *
      (Real.sqrt (x ^ 2 + y) + Real.sqrt y) = x ^ 2 := by
    have hsq : (Real.sqrt (x ^ 2 + y)) ^ 2 - (Real.sqrt y) ^ 2 = x ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hy.le]
      ring
    linarith
  have hsum_pos : 0 < Real.sqrt (x ^ 2 + y) + Real.sqrt y :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg y)
  have hsum_le : Real.sqrt (x ^ 2 + y) + Real.sqrt y ≤ (5 / 2) * |x| := by
    have h1 : Real.sqrt (x ^ 2 + y) ≤ (3 / 2) * |x| := by
      have hsq : x ^ 2 + y ≤ ((3 / 2) * |x|) ^ 2 := by
        rw [mul_pow, sq_abs]
        linarith
      calc
        Real.sqrt (x ^ 2 + y) ≤ Real.sqrt (((3 / 2) * |x|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (3 / 2) * |x| := Real.sqrt_sq (by positivity)
    linarith
  rw [le_sub_iff_add_le]
  have hmul_le : ((2 / 5) * |x| + Real.sqrt y) * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) ≤
      Real.sqrt (x ^ 2 + y) * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) := by
    calc
      ((2 / 5) * |x| + Real.sqrt y) * (Real.sqrt (x ^ 2 + y) + Real.sqrt y)
        = (2 / 5) * |x| * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) +
            Real.sqrt y * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) := by ring
      _ ≤ (2 / 5) * |x| * ((5 / 2) * |x|) +
            Real.sqrt y * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) := by gcongr
      _ = |x| ^ 2 + Real.sqrt y * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) := by ring
      _ = x ^ 2 + Real.sqrt y * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) := by rw [sq_abs]
      _ = Real.sqrt (x ^ 2 + y) * (Real.sqrt (x ^ 2 + y) + Real.sqrt y) := by linarith
  exact le_of_mul_le_mul_right hmul_le hsum_pos

/-- Excess bound on the intermediate band `x² < (49 / 25) y` (`0 < y`):
`(1 / 2) * (x² / √y) ≤ (√6 / 2) * (√(x² + y) - √y) + (3 / 40) * |x|`. -/
private lemma intermediate_band_excess {x y : ℝ} (hy : 0 < y)
    (hx_high : x ^ 2 < (49 / 25) * y) :
    (1 / 2) * (x ^ 2 / Real.sqrt y) ≤
      (Real.sqrt 6 / 2) * (Real.sqrt (x ^ 2 + y) - Real.sqrt y) + (3 / 40) * |x| := by
  have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  set A := Real.sqrt (x ^ 2 + y)
  set B := Real.sqrt y
  have hdiff_id : (A - B) * (A + B) = x ^ 2 := by
    have hsq : A ^ 2 - B ^ 2 = x ^ 2 := by
      dsimp only [A, B]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hy.le]
      ring
    linarith
  have hdiff_nonneg : 0 ≤ A - B :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
  have hsum_ge : 2 * B ≤ A + B := by
    have h1 : B ≤ A := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
    linarith
  have habs_le : |x| ≤ (7 / 5) * B := by
    have hsq : x ^ 2 ≤ ((7 / 5) * B) ^ 2 := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt hy.le]; linarith
    calc
      |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ ≤ Real.sqrt (((7 / 5) * B) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (7 / 5) * B := Real.sqrt_sq (by positivity)
  have hs6_ge : (2449 / 1000 : ℝ) ≤ Real.sqrt 6 := by
    have h1 : ((2449 / 1000 : ℝ)) ^ 2 ≤ (Real.sqrt 6) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [h1, Real.sqrt_nonneg 6]
  have hfactor : (1 / 2) * (x ^ 2 / B) - (Real.sqrt 6 / 2) * (A - B) =
      ((A + B - Real.sqrt 6 * B) / (2 * B)) * (A - B) := by
    calc
      (1 / 2) * (x ^ 2 / B) - (Real.sqrt 6 / 2) * (A - B)
        = (1 / 2) * (((A - B) * (A + B)) / B) - (Real.sqrt 6 / 2) * (A - B) := by
            rw [hdiff_id]
      _ = ((A + B - Real.sqrt 6 * B) / (2 * B)) * (A - B) := by
            field_simp [hsy_pos.ne']
  rw [← sub_le_iff_le_add']
  rw [hfactor]
  by_cases hmid : x ^ 2 ≤ (3 / 2) * y
  · have htop_le : A ≤ (1582 / 1000) * B := by
      have hsq : x ^ 2 + y ≤ ((1582 / 1000) * B) ^ 2 := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt hy.le]; nlinarith only [hy, hmid]
      calc
        A ≤ Real.sqrt (((1582 / 1000) * B) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (1582 / 1000) * B := Real.sqrt_sq (by positivity)
    have hdiff_le : A - B ≤ (7 / 10) * |x| := by
      have hmul : (A - B) * (2 * B) ≤ ((7 / 10) * |x|) * (2 * B) := by
        calc
          (A - B) * (2 * B) ≤ (A - B) * (A + B) := mul_le_mul_of_nonneg_left hsum_ge hdiff_nonneg
          _ = x ^ 2 := hdiff_id
          _ = |x| * |x| := (sq_abs x).symm.trans (sq |x|)
          _ ≤ |x| * ((7 / 5) * B) := mul_le_mul_of_nonneg_left habs_le (abs_nonneg x)
          _ = ((7 / 10) * |x|) * (2 * B) := by ring
      exact le_of_mul_le_mul_right hmul (by linarith)
    have hcoeff_le : (A + B - Real.sqrt 6 * B) / (2 * B) ≤ 133 / 2000 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [htop_le, hs6_ge, hsy_pos]
    rcases le_or_gt 0 ((A + B - Real.sqrt 6 * B) / (2 * B)) with hpos | hneg
    · have h1 := mul_le_mul hcoeff_le hdiff_le hdiff_nonneg (by norm_num)
      nlinarith only [h1, abs_nonneg x]
    · have hle0 : ((A + B - Real.sqrt 6 * B) / (2 * B)) * (A - B) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le hdiff_nonneg
      have hpos2 : (0 : ℝ) ≤ (3 / 40) * |x| := by positivity
      linarith
  · push Not at hmid
    have htop_le : A ≤ (1721 / 1000) * B := by
      have hsq : x ^ 2 + y ≤ ((1721 / 1000) * B) ^ 2 := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt hy.le]; nlinarith only [hy, hx_high]
      calc
        A ≤ Real.sqrt (((1721 / 1000) * B) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (1721 / 1000) * B := Real.sqrt_sq (by positivity)
    have hbot_ge : (1581 / 1000) * B ≤ A := by
      have hsq : ((1581 / 1000) * B) ^ 2 ≤ x ^ 2 + y := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt hy.le]; nlinarith only [hy, hmid]
      calc
        (1581 / 1000) * B = Real.sqrt (((1581 / 1000) * B) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ A := Real.sqrt_le_sqrt hsq
    have hdiff_le : A - B ≤ (1400 / 2581) * |x| := by
      have hmul : (A - B) * ((2581 / 1000) * B) ≤ ((1400 / 2581) * |x|) * ((2581 / 1000) * B) := by
        calc
          (A - B) * ((2581 / 1000) * B)
            ≤ (A - B) * (A + B) :=
                mul_le_mul_of_nonneg_left (by linarith) hdiff_nonneg
          _ = x ^ 2 := hdiff_id
          _ = |x| * |x| := (sq_abs x).symm.trans (sq |x|)
          _ ≤ |x| * ((7 / 5) * B) := mul_le_mul_of_nonneg_left habs_le (abs_nonneg x)
          _ = ((1400 / 2581) * |x|) * ((2581 / 1000) * B) := by ring
      exact le_of_mul_le_mul_right hmul (by positivity)
    have hcoeff_le : (A + B - Real.sqrt 6 * B) / (2 * B) ≤ 17 / 125 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [htop_le, hs6_ge, hsy_pos]
    rcases le_or_gt 0 ((A + B - Real.sqrt 6 * B) / (2 * B)) with hpos | hneg
    · have h1 := mul_le_mul hcoeff_le hdiff_le hdiff_nonneg (by norm_num)
      nlinarith only [h1, abs_nonneg x]
    · have hle0 : ((A + B - Real.sqrt 6 * B) / (2 * B)) * (A - B) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le hdiff_nonneg
      have hpos2 : (0 : ℝ) ≤ (3 / 40) * |x| := by positivity
      linarith

/-- Unified scalar bound for the intermediate band `(6 - 2√6) y_prev < x_t²` and
`p_prev * v_abs < (7 / 5) * √y_prev`, covering both `p ≤ 1` and `p ≥ 1`. -/
private lemma intermediate_band_step_le
    {p p_prev p_t α D_T M_α x_t y_prev y_curr v_abs M_prev M_curr : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hp_prev : 0 < p_prev) (hp_t : 0 < p_t)
    (hp_rel : p_t = p * p_prev) (hα : 0 < α) (hDT : 0 ≤ D_T) (hMα : 0 ≤ M_α)
    (hy_prev : 0 < y_prev) (hy_curr : x_t ^ 2 + y_prev ≤ y_curr)
    (hx_sq : x_t ^ 2 = (p_t * v_abs) ^ 2)
    (hy_lt : p_prev * v_abs < (7 / 5) * Real.sqrt y_prev)
    (hx_gt : (6 - 2 * Real.sqrt 6) * y_prev < x_t ^ 2)
    (hQ_ge_M : p_prev * M_prev ≤ Real.sqrt y_prev)
    (hM_prev : 0 ≤ M_prev) (hv_abs : 0 ≤ v_abs) (hv_le_M : v_abs ≤ M_curr)
    (hα_le_M : α ≤ M_α * p_t) :
    min ((α / (p * p_t)) * ((1 / 2) * (x_t ^ 2 / Real.sqrt y_prev))) (2 * D_T * v_abs) ≤
      (Real.sqrt 6 / (2 * p)) * M_α * (Real.sqrt y_curr - Real.sqrt y_prev) +
        7 * D_T * (M_curr - M_prev) := by
  have hsqrt_le : Real.sqrt (x_t ^ 2 + y_prev) ≤ Real.sqrt y_curr := Real.sqrt_le_sqrt hy_curr
  have hsqrt_diff_nonneg : 0 ≤ Real.sqrt y_curr - Real.sqrt y_prev :=
    sub_nonneg.mpr ((Real.sqrt_le_sqrt (by linarith [sq_nonneg x_t])).trans hsqrt_le)
  have hpt_le : p_t ≤ p_prev := by rw [hp_rel]; nlinarith only [hp1, hp_prev]
  have hxt_lt : x_t ^ 2 < (49 / 25) * y_prev := by
    have h1 : (p_t * v_abs) ^ 2 ≤ (p_prev * v_abs) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hp_t.le hv_abs) (mul_le_mul_of_nonneg_right hpt_le hv_abs) 2
    have h2 : (p_prev * v_abs) ^ 2 < ((7 / 5) * Real.sqrt y_prev) ^ 2 :=
      pow_lt_pow_left₀ hy_lt (mul_nonneg hp_prev.le hv_abs) (by norm_num)
    rw [mul_pow (7 / 5) (Real.sqrt y_prev) 2, Real.sq_sqrt hy_prev.le] at h2
    linarith
  have h24_lt : 2 * Real.sqrt 6 < 49 / 10 := by
    have h1 : (2 * Real.sqrt 6) ^ 2 < (49 / 10 : ℝ) ^ 2 := by
      calc
        (2 * Real.sqrt 6) ^ 2 = 4 * (Real.sqrt 6) ^ 2 := by ring
        _ = 24 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        _ < (49 / 10 : ℝ) ^ 2 := by norm_num
    nlinarith only [h1, Real.sqrt_nonneg 6]
  have hxt_gt_11 : (11 / 10) * y_prev < (p_t * v_abs) ^ 2 := by
    nlinarith only [hy_prev, hx_gt, hx_sq, h24_lt]
  have hvt_gt : (26 / 25) * M_prev < v_abs := by
    have h1 : (p_t * v_abs) ^ 2 ≤ (p_prev * v_abs) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hp_t.le hv_abs) (mul_le_mul_of_nonneg_right hpt_le hv_abs) 2
    have hsqM : (p_prev * M_prev) ^ 2 ≤ y_prev := by
      have h3 := pow_le_pow_left₀ (mul_nonneg hp_prev.le hM_prev) hQ_ge_M 2
      rwa [Real.sq_sqrt hy_prev.le] at h3
    have h4 : ((26 / 25) * (p_prev * M_prev)) ^ 2 < (p_prev * v_abs) ^ 2 := by
      have h5 : (676 / 625) * y_prev < (p_prev * v_abs) ^ 2 := by linarith
      nlinarith only [h5, hsqM]
    have h5 : p_prev * ((26 / 25) * M_prev) < p_prev * v_abs := by
      nlinarith only [h4, mul_nonneg hp_prev.le hM_prev, mul_nonneg hp_prev.le hv_abs]
    exact lt_of_mul_lt_mul_left h5 hp_prev.le
  have hxt_abs : |x_t| = p_t * v_abs := by
    have h1 : |x_t| ^ 2 = (p_t * v_abs) ^ 2 := (sq_abs x_t).trans hx_sq
    nlinarith only [h1, abs_nonneg x_t, mul_nonneg hp_t.le hv_abs]
  have htwo_fifths : (2 / 5) * (p_t * v_abs) ≤ Real.sqrt y_curr - Real.sqrt y_prev := by
    have h1 := (two_fifths_abs_le_sqrt_sub hy_prev hx_gt hxt_lt).trans
      (sub_le_sub_right hsqrt_le _)
    rwa [hxt_abs] at h1
  have hs6_nonneg : 0 ≤ Real.sqrt 6 / 2 :=
    div_nonneg (Real.sqrt_nonneg 6) (by norm_num : (0 : ℝ) ≤ 2)
  have hexc : (1 / 2) * (x_t ^ 2 / Real.sqrt y_prev) ≤
      (Real.sqrt 6 / 2) * (Real.sqrt y_curr - Real.sqrt y_prev) + (3 / 40) * (p_t * v_abs) := by
    have h1 := intermediate_band_excess hy_prev hxt_lt
    have h2 : (Real.sqrt 6 / 2) * (Real.sqrt (x_t ^ 2 + y_prev) - Real.sqrt y_prev) ≤
        (Real.sqrt 6 / 2) * (Real.sqrt y_curr - Real.sqrt y_prev) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hsqrt_le _) hs6_nonneg
    rw [hxt_abs] at h1
    linarith
  have hαt_le : α / (p * p_t) ≤ M_α / p := by
    have h1 : α / p_t ≤ M_α := (div_le_iff₀ hp_t).mpr hα_le_M
    rw [mul_comm p p_t, ← div_div]
    exact div_le_div_of_nonneg_right h1 hp0.le
  have hfirst_ge : (Real.sqrt 6 / (2 * p)) * M_α * ((2 / 5) * (p_t * v_abs)) ≤
      (Real.sqrt 6 / (2 * p)) * M_α * (Real.sqrt y_curr - Real.sqrt y_prev) :=
    mul_le_mul_of_nonneg_left htwo_fifths
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith)) hMα)
  have hfirst_lower : ((Real.sqrt 6 / 5) * (α / p)) * v_abs ≤
      (Real.sqrt 6 / (2 * p)) * M_α * (Real.sqrt y_curr - Real.sqrt y_prev) := by
    have h1 : ((Real.sqrt 6 / 5) * (α / p)) * v_abs ≤
        (Real.sqrt 6 / (2 * p)) * M_α * ((2 / 5) * (p_t * v_abs)) := by
      have hrew : (Real.sqrt 6 / (2 * p)) * M_α * ((2 / 5) * (p_t * v_abs)) =
          ((Real.sqrt 6 / 5) * ((M_α * p_t) / p)) * v_abs := by ring
      rw [hrew]
      have hdiv : α / p ≤ (M_α * p_t) / p := div_le_div_of_nonneg_right hα_le_M hp0.le
      have hcoeff : (Real.sqrt 6 / 5) * (α / p) ≤ (Real.sqrt 6 / 5) * ((M_α * p_t) / p) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      exact mul_le_mul_of_nonneg_right hcoeff hv_abs
    linarith
  have hL_le : (α / (p * p_t)) * ((1 / 2) * (x_t ^ 2 / Real.sqrt y_prev)) ≤
      (Real.sqrt 6 / (2 * p)) * M_α * (Real.sqrt y_curr - Real.sqrt y_prev) +
        ((3 / 40) * (α / p)) * v_abs := by
    have h1 := mul_le_mul_of_nonneg_left hexc (div_nonneg hα.le (mul_pos hp0 hp_t).le)
    have h2 : (α / (p * p_t)) * ((Real.sqrt 6 / 2) * (Real.sqrt y_curr - Real.sqrt y_prev)) ≤
        (Real.sqrt 6 / (2 * p)) * M_α * (Real.sqrt y_curr - Real.sqrt y_prev) := by
      have h3 := mul_le_mul_of_nonneg_right hαt_le (mul_nonneg hs6_nonneg hsqrt_diff_nonneg)
      linarith [show (M_α / p) * ((Real.sqrt 6 / 2) * (Real.sqrt y_curr - Real.sqrt y_prev)) =
          (Real.sqrt 6 / (2 * p)) * M_α * (Real.sqrt y_curr - Real.sqrt y_prev) by ring]
    have h3 : (α / (p * p_t)) * ((3 / 40) * (p_t * v_abs)) = ((3 / 40) * (α / p)) * v_abs := by
      field_simp [hp0.ne', hp_t.ne']
    linarith
  have hR_le : (7 / 52 : ℝ) * (2 * D_T * v_abs) ≤ 7 * D_T * (M_curr - M_prev) := by
    have hdiff_ge : (1 / 26) * v_abs ≤ M_curr - M_prev := by
      linarith [hvt_gt, hv_le_M, hM_prev]
    nlinarith only [hdiff_ge, hv_abs, hDT]
  have hmin_comb : min ((α / (p * p_t)) * ((1 / 2) * (x_t ^ 2 / Real.sqrt y_prev)))
      (2 * D_T * v_abs) ≤
      (45 / 52 : ℝ) * ((α / (p * p_t)) * ((1 / 2) * (x_t ^ 2 / Real.sqrt y_prev))) +
        (7 / 52 : ℝ) * (2 * D_T * v_abs) := by
    have h1 := min_le_left ((α / (p * p_t)) * ((1 / 2) * (x_t ^ 2 / Real.sqrt y_prev)))
      (2 * D_T * v_abs)
    have h2 := min_le_right ((α / (p * p_t)) * ((1 / 2) * (x_t ^ 2 / Real.sqrt y_prev)))
      (2 * D_T * v_abs)
    linarith
  have hs6_num : (45 / 52 : ℝ) * (3 / 40) ≤ (7 / 52 : ℝ) * (Real.sqrt 6 / 5) := by
    have hs6_gt : (2449 / 1000 : ℝ) ≤ Real.sqrt 6 := by
      have h1 : ((2449 / 1000 : ℝ)) ^ 2 ≤ (Real.sqrt 6) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [h1, Real.sqrt_nonneg 6]
    linarith
  have hcoeff_cancel : ((45 / 52 : ℝ) * (3 / 40)) * (α / p) * v_abs ≤
      ((7 / 52 : ℝ) * ((Real.sqrt 6 / 5) * (α / p))) * v_abs := by
    have h1 : ((45 / 52 : ℝ) * (3 / 40)) * (α / p) ≤
        (7 / 52 : ℝ) * ((Real.sqrt 6 / 5) * (α / p)) := by
      have hrew : (7 / 52 : ℝ) * ((Real.sqrt 6 / 5) * (α / p)) =
          ((7 / 52 : ℝ) * (Real.sqrt 6 / 5)) * (α / p) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hs6_num (div_nonneg hα.le hp0.le)
    exact mul_le_mul_of_nonneg_right h1 hv_abs
  linarith

/-- Telescoping sum bound for `p ≤ 1` (Section 2.2, Equations 14–20):
`∑_{t=1}^T min { (α_t / 2) p^{t-1} v_t² / √Q_{t-1}, 2 D_T |v_t| } ≤
(√6 / (2 p)) * (max_{t ∈ [T]} α_t / p^t) * (√Q_T - √Q_0) + 7 D_T * max_{0 ≤ t ≤ T} |v_t|`. -/
theorem sum_min_bound_le_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {α : ℕ → ℝ} {v : ℕ → ℝ}
    {T : ℕ} (hT : 1 ≤ T) {D_T : ℝ} (hDT : 0 ≤ D_T)
    (hα_pos : ∀ t ∈ Finset.Icc 1 T, 0 < α t) (hv0 : v 0 ≠ 0) :
    let M_α := (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ α t / p ^ t)
    ∑ t ∈ Finset.Icc 1 T,
        min ((α t / 2) * (p ^ (t - 1) * (v t) ^ 2 /
          Real.sqrt (prefixWeightedSqSum p v (t - 1)))) (2 * D_T * |v t|) ≤
      (Real.sqrt 6 / (2 * p)) * M_α *
        (Real.sqrt (prefixWeightedSqSum p v T) - Real.sqrt (prefixWeightedSqSum p v 0)) +
        7 * D_T * prefixMaxAbs v T := by
  intro M_α
  have hMα_nonneg : 0 ≤ M_α := by
    have h1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    exact (div_nonneg (hα_pos 1 h1).le (pow_nonneg hp0.le _)).trans
      (Finset.le_sup' (fun s ↦ α s / p ^ s) h1)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      min ((α t / 2) * (p ^ (t - 1) * (v t) ^ 2 /
        Real.sqrt (prefixWeightedSqSum p v (t - 1)))) (2 * D_T * |v t|) ≤
        (Real.sqrt 6 / (2 * p)) * M_α *
          (Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1))) +
        7 * D_T * (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hQ_prev_pos : 0 < prefixWeightedSqSum p v (t - 1) :=
      prefixWeightedSqSum_pos p hv0 (t - 1)
    have hsqrt_prev_pos : 0 < Real.sqrt (prefixWeightedSqSum p v (t - 1)) :=
      Real.sqrt_pos.mpr hQ_prev_pos
    have hQ_t_eq : prefixWeightedSqSum p v t =
        (p ^ t * v t) ^ 2 + prefixWeightedSqSum p v (t - 1) := by
      rw [prefixWeightedSqSum_eq_add p v ht1, prefixWeightedSqSum_pred p v ht1, add_comm]
    have hsqrt_diff_nonneg : 0 ≤
        Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1)) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by rw [hQ_t_eq]; linarith [sq_nonneg (p ^ t * v t)]))
    have hM_diff_nonneg : 0 ≤ prefixMaxAbs v t - prefixMaxAbs v (t - 1) :=
      sub_nonneg.mpr (prefixMaxAbs_mono v (Nat.sub_le t 1))
    have hQ_ge_M : p ^ (t - 1) * prefixMaxAbs v (t - 1) ≤
        Real.sqrt (prefixWeightedSqSum p v (t - 1)) := by
      have hsup : prefixMaxAbs v (t - 1) ≤
          Real.sqrt (prefixWeightedSqSum p v (t - 1)) / p ^ (t - 1) := by
        unfold prefixMaxAbs
        rw [Finset.sup'_le_iff]
        intro s hs
        have hs_le : s ≤ t - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hp_le : p ^ (t - 1) ≤ p ^ s := pow_le_pow_of_le_one hp0.le hp1 hs_le
        have hsq_le : (p ^ (t - 1) * |v s|) ^ 2 ≤ prefixWeightedSqSum p v (t - 1) := by
          have hs_mem : s ∈ Finset.range ((t - 1) + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le)
          calc
            (p ^ (t - 1) * |v s|) ^ 2 ≤ (p ^ s * |v s|) ^ 2 := by gcongr
            _ = (p ^ s * v s) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
            _ ≤ prefixWeightedSqSum p v (t - 1) :=
              Finset.single_le_sum (f := fun j ↦ (p ^ j * v j) ^ 2) (fun _ _ ↦ sq_nonneg _) hs_mem
        rw [le_div_iff₀ (pow_pos hp0 _), mul_comm]
        calc
          p ^ (t - 1) * |v s| = Real.sqrt ((p ^ (t - 1) * |v s|) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (pow_nonneg hp0.le _) (abs_nonneg _))).symm
          _ ≤ Real.sqrt (prefixWeightedSqSum p v (t - 1)) := Real.sqrt_le_sqrt hsq_le
      rwa [le_div_iff₀ (pow_pos hp0 _), mul_comm] at hsup
    by_cases hlarge : (7 / 5) * Real.sqrt (prefixWeightedSqSum p v (t - 1)) ≤ p ^ (t - 1) * |v t|
    · refine (min_le_right _ _).trans ?_
      have hvt_ge : (7 / 5) * prefixMaxAbs v (t - 1) ≤ |v t| :=
        le_of_mul_le_mul_left (a := p ^ (t - 1)) (by linarith) (pow_pos hp0 _)
      have hvt_le_Mt : |v t| ≤ prefixMaxAbs v t := abs_le_prefixMaxAbs v le_rfl
      have hlarge_bound : 2 * D_T * |v t| ≤
          7 * D_T * (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) := by
        nlinarith only [hDT, hvt_ge, hvt_le_Mt, prefixMaxAbs_nonneg v (t - 1)]
      have hfirst_nonneg : 0 ≤ (Real.sqrt 6 / (2 * p)) * M_α *
          (Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1))) :=
        mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith)) hMα_nonneg)
          hsqrt_diff_nonneg
      linarith
    · push Not at hlarge
      have hfirst_rewrite : (α t / 2) * (p ^ (t - 1) * (v t) ^ 2 /
          Real.sqrt (prefixWeightedSqSum p v (t - 1))) =
          (α t / (p * p ^ t)) * ((1 / 2) * ((p ^ t * v t) ^ 2 /
            Real.sqrt (prefixWeightedSqSum p v (t - 1)))) := by
        cases t with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          field_simp [hp0.ne']
          ring
      by_cases hsmall : (p ^ t * v t) ^ 2 ≤
          (6 - 2 * Real.sqrt 6) * prefixWeightedSqSum p v (t - 1)
      · refine (min_le_left _ _).trans ?_
        rw [hfirst_rewrite]
        have hsq6 := half_sq_div_sqrt_le_sqrt_six hQ_prev_pos hsmall
        have hαt_le : α t / (p * p ^ t) ≤ M_α / p := by
          have hle : α t / p ^ t ≤ M_α := Finset.le_sup' (fun s ↦ α s / p ^ s) ht
          rw [mul_comm p (p ^ t), ← div_div]
          exact div_le_div_of_nonneg_right hle hp0.le
        have h1 : (α t / (p * p ^ t)) * ((1 / 2) * ((p ^ t * v t) ^ 2 /
            Real.sqrt (prefixWeightedSqSum p v (t - 1)))) ≤
            (M_α / p) * ((Real.sqrt 6 / 2) *
              (Real.sqrt (prefixWeightedSqSum p v t) -
                Real.sqrt (prefixWeightedSqSum p v (t - 1)))) := by
          rw [hQ_t_eq]
          exact mul_le_mul hαt_le hsq6
            (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hsqrt_prev_pos.le))
            (div_nonneg hMα_nonneg hp0.le)
        have h2 : (M_α / p) * ((Real.sqrt 6 / 2) *
            (Real.sqrt (prefixWeightedSqSum p v t) -
              Real.sqrt (prefixWeightedSqSum p v (t - 1)))) =
            (Real.sqrt 6 / (2 * p)) * M_α *
              (Real.sqrt (prefixWeightedSqSum p v t) -
                Real.sqrt (prefixWeightedSqSum p v (t - 1))) := by ring
        linarith [mul_nonneg (by positivity : 0 ≤ 7 * D_T) hM_diff_nonneg]
      · push Not at hsmall
        rw [hfirst_rewrite]
        have hp_rel : p ^ t = p * p ^ (t - 1) := by
          cases t with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel, pow_succ']
        exact intermediate_band_step_le hp0 hp1 (pow_pos hp0 _) (pow_pos hp0 _) hp_rel
          (hα_pos t ht) hDT hMα_nonneg hQ_prev_pos (by linarith)
          (by simp only [mul_pow, sq_abs]) hlarge hsmall hQ_ge_M
          (prefixMaxAbs_nonneg v (t - 1)) (abs_nonneg _) (abs_le_prefixMaxAbs v le_rfl)
          ((div_le_iff₀ (pow_pos hp0 _)).mp (Finset.le_sup' (fun s ↦ α s / p ^ s) ht))
  calc
    ∑ t ∈ Finset.Icc 1 T,
        min ((α t / 2) * (p ^ (t - 1) * (v t) ^ 2 /
          Real.sqrt (prefixWeightedSqSum p v (t - 1)))) (2 * D_T * |v t|)
      ≤ ∑ t ∈ Finset.Icc 1 T,
          ((Real.sqrt 6 / (2 * p)) * M_α *
            (Real.sqrt (prefixWeightedSqSum p v t) -
              Real.sqrt (prefixWeightedSqSum p v (t - 1))) +
          7 * D_T * (prefixMaxAbs v t - prefixMaxAbs v (t - 1))) :=
        Finset.sum_le_sum hterm
    _ = (Real.sqrt 6 / (2 * p)) * M_α *
          ∑ t ∈ Finset.Icc 1 T,
            (Real.sqrt (prefixWeightedSqSum p v t) -
              Real.sqrt (prefixWeightedSqSum p v (t - 1))) +
        7 * D_T * ∑ t ∈ Finset.Icc 1 T, (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (Real.sqrt 6 / (2 * p)) * M_α *
          (Real.sqrt (prefixWeightedSqSum p v T) - Real.sqrt (prefixWeightedSqSum p v 0)) +
          7 * D_T * prefixMaxAbs v T := by
      gcongr
      · exact sum_sqrt_prefixWeightedSqSum_sub_le p v T
      · exact sum_prefixMaxAbs_sub_le v T

/-- Telescoping sum bound for `1 ≤ p` and `α_t = α / p^{t-1}` (Section 3, Equations 31–36):
`∑_{t=1}^T min { (α / 2) v_t² / √Q_{t-1}, 2 D_T |v_t| } ≤
(α √6 / 2) * (√Q_T - √Q_0) + 7 D_T * max_{0 ≤ t ≤ T} |v_t|`. -/
theorem sum_min_bound_ge_sqrt {p α : ℝ} (hp1 : 1 ≤ p) (hα : 0 < α) {v : ℕ → ℝ}
    {T : ℕ} {D_T : ℝ} (hDT : 0 ≤ D_T) (hv0 : v 0 ≠ 0) :
    ∑ t ∈ Finset.Icc 1 T,
        min ((α / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1))))
          (2 * D_T * |v t|) ≤
      (α * Real.sqrt 6 / 2) *
        (Real.sqrt (prefixWeightedSqSum p v T) - Real.sqrt (prefixWeightedSqSum p v 0)) +
        7 * D_T * prefixMaxAbs v T := by
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      min ((α / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1))))
        (2 * D_T * |v t|) ≤
        (α * Real.sqrt 6 / 2) *
          (Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1))) +
        7 * D_T * (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hQ_prev_pos : 0 < prefixWeightedSqSum p v (t - 1) :=
      prefixWeightedSqSum_pos p hv0 (t - 1)
    have hvt_sq_le : (v t) ^ 2 ≤ (p ^ t * v t) ^ 2 := by
      have hp_ge : 1 ≤ p ^ t := one_le_pow₀ hp1
      rw [mul_pow]
      nlinarith only [sq_nonneg (v t), one_le_pow₀ (n := 2) hp_ge]
    have hQ_t_ge : (v t) ^ 2 + prefixWeightedSqSum p v (t - 1) ≤ prefixWeightedSqSum p v t := by
      rw [prefixWeightedSqSum_eq_add p v ht1, prefixWeightedSqSum_pred p v ht1]
      linarith
    have hsqrt_le_Qt : Real.sqrt ((v t) ^ 2 + prefixWeightedSqSum p v (t - 1)) ≤
        Real.sqrt (prefixWeightedSqSum p v t) :=
      Real.sqrt_le_sqrt hQ_t_ge
    have hsqrt_diff_nonneg : 0 ≤
        Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1)) :=
      sub_nonneg.mpr ((Real.sqrt_le_sqrt (by linarith [sq_nonneg (v t)])).trans hsqrt_le_Qt)
    have hM_diff_nonneg : 0 ≤ prefixMaxAbs v t - prefixMaxAbs v (t - 1) :=
      sub_nonneg.mpr (prefixMaxAbs_mono v (Nat.sub_le t 1))
    have hQ_ge_M : prefixMaxAbs v (t - 1) ≤ Real.sqrt (prefixWeightedSqSum p v (t - 1)) := by
      unfold prefixMaxAbs
      rw [Finset.sup'_le_iff]
      intro s hs
      have hs_le : s ≤ t - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hs_mem : s ∈ Finset.range ((t - 1) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le)
      have hp_ge : 1 ≤ p ^ s := one_le_pow₀ hp1
      have hsq_le : |v s| ^ 2 ≤ prefixWeightedSqSum p v (t - 1) := by
        calc
          |v s| ^ 2 = (v s) ^ 2 := sq_abs _
          _ ≤ (p ^ s * v s) ^ 2 := by
              rw [mul_pow]; nlinarith only [sq_nonneg (v s), one_le_pow₀ (n := 2) hp_ge]
          _ ≤ prefixWeightedSqSum p v (t - 1) :=
            Finset.single_le_sum (f := fun j ↦ (p ^ j * v j) ^ 2) (fun _ _ ↦ sq_nonneg _) hs_mem
      calc
        |v s| = Real.sqrt (|v s| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt (prefixWeightedSqSum p v (t - 1)) := Real.sqrt_le_sqrt hsq_le
    by_cases hlarge : (7 / 5) * Real.sqrt (prefixWeightedSqSum p v (t - 1)) ≤ |v t|
    · refine (min_le_right _ _).trans ?_
      have hvt_ge : (7 / 5) * prefixMaxAbs v (t - 1) ≤ |v t| := by linarith
      have hvt_le_Mt : |v t| ≤ prefixMaxAbs v t := abs_le_prefixMaxAbs v le_rfl
      have hlarge_bound : 2 * D_T * |v t| ≤
          7 * D_T * (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) := by
        nlinarith only [hDT, hvt_ge, hvt_le_Mt, prefixMaxAbs_nonneg v (t - 1)]
      have hfirst_nonneg : 0 ≤ (α * Real.sqrt 6 / 2) *
          (Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1))) :=
        mul_nonneg (div_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg _)) (by norm_num))
          hsqrt_diff_nonneg
      linarith
    · push Not at hlarge
      by_cases hsmall : (v t) ^ 2 ≤ (6 - 2 * Real.sqrt 6) * prefixWeightedSqSum p v (t - 1)
      · refine (min_le_left _ _).trans ?_
        have hsq6 := half_sq_div_sqrt_le_sqrt_six hQ_prev_pos hsmall
        have h1 : (α / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1))) =
            α * ((1 / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1)))) := by ring
        rw [h1]
        have h2 : α * ((1 / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1)))) ≤
            (α * Real.sqrt 6 / 2) *
              (Real.sqrt (prefixWeightedSqSum p v t) -
                Real.sqrt (prefixWeightedSqSum p v (t - 1))) := by
          have h3 := mul_le_mul_of_nonneg_left hsq6 hα.le
          have hrew : α * ((Real.sqrt 6 / 2) *
              (Real.sqrt ((v t) ^ 2 + prefixWeightedSqSum p v (t - 1)) -
                Real.sqrt (prefixWeightedSqSum p v (t - 1)))) =
              (α * Real.sqrt 6 / 2) *
                (Real.sqrt ((v t) ^ 2 + prefixWeightedSqSum p v (t - 1)) -
                  Real.sqrt (prefixWeightedSqSum p v (t - 1))) := by ring
          have h4 : (α * Real.sqrt 6 / 2) *
              (Real.sqrt ((v t) ^ 2 + prefixWeightedSqSum p v (t - 1)) -
                Real.sqrt (prefixWeightedSqSum p v (t - 1))) ≤
              (α * Real.sqrt 6 / 2) *
                (Real.sqrt (prefixWeightedSqSum p v t) -
                  Real.sqrt (prefixWeightedSqSum p v (t - 1))) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hsqrt_le_Qt _)
              (div_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg _)) (by norm_num))
          linarith
        linarith [mul_nonneg (by positivity : 0 ≤ 7 * D_T) hM_diff_nonneg]
      · push Not at hsmall
        have hrew_lhs : (α / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1))) =
            (α / (1 * 1)) *
              ((1 / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1)))) := by
          ring
        have hrew_rhs : (α * Real.sqrt 6 / 2) *
            (Real.sqrt (prefixWeightedSqSum p v t) - Real.sqrt (prefixWeightedSqSum p v (t - 1))) =
            (Real.sqrt 6 / (2 * 1)) * α *
              (Real.sqrt (prefixWeightedSqSum p v t) -
                Real.sqrt (prefixWeightedSqSum p v (t - 1))) := by
          ring
        rw [hrew_lhs, hrew_rhs]
        exact intermediate_band_step_le zero_lt_one le_rfl zero_lt_one zero_lt_one (by norm_num)
          hα hDT hα.le hQ_prev_pos hQ_t_ge (by simp [sq_abs]) (by simpa using hlarge)
          hsmall (by simpa using hQ_ge_M) (prefixMaxAbs_nonneg v (t - 1)) (abs_nonneg _)
          (abs_le_prefixMaxAbs v le_rfl) (by linarith)
  calc
    ∑ t ∈ Finset.Icc 1 T,
        min ((α / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1)))) (2 * D_T * |v t|)
      ≤ ∑ t ∈ Finset.Icc 1 T,
          ((α * Real.sqrt 6 / 2) *
            (Real.sqrt (prefixWeightedSqSum p v t) -
              Real.sqrt (prefixWeightedSqSum p v (t - 1))) +
          7 * D_T * (prefixMaxAbs v t - prefixMaxAbs v (t - 1))) :=
        Finset.sum_le_sum hterm
    _ = (α * Real.sqrt 6 / 2) *
          ∑ t ∈ Finset.Icc 1 T,
            (Real.sqrt (prefixWeightedSqSum p v t) -
              Real.sqrt (prefixWeightedSqSum p v (t - 1))) +
        7 * D_T * ∑ t ∈ Finset.Icc 1 T, (prefixMaxAbs v t - prefixMaxAbs v (t - 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (α * Real.sqrt 6 / 2) *
          (Real.sqrt (prefixWeightedSqSum p v T) - Real.sqrt (prefixWeightedSqSum p v 0)) +
          7 * D_T * prefixMaxAbs v T := by
      gcongr
      · exact sum_sqrt_prefixWeightedSqSum_sub_le p v T
      · exact sum_prefixMaxAbs_sub_le v T

end Papers.arxiv_2510_03478
