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

public import Papers.arxiv_2510_03478.SmallBetaRatio

/-!
# Regret Bound for $\beta_1 \geq \sqrt{\beta_2}$ and Non-Oblivious Sub-Optimality
(`arXiv:2510.03478v1`)

Formalizes Section 3 and Section 4 of Quan Nguyen, *How to Set $\beta_1, \beta_2$ in
Adam: An Online Learning Perspective* (`arXiv:2510.03478v1`).

## Main declarations

- **Section 3 (`β₁ ≥ √β₂` with exponentially decaying `α_t = α / p^(t - 1)`)**:
  `Papers.arxiv_2510_03478.expDecayStepSize`,
  `Papers.arxiv_2510_03478.ftrlLearningRate_expDecay_eq`,
  `Papers.arxiv_2510_03478.ftrlLearningRate_expDecay_antitone`,
  `Papers.arxiv_2510_03478.adam_regret_bound_of_pRatio_ge_one_of_convex`,
  `Papers.arxiv_2510_03478.adam_regret_bound_of_pRatio_ge_one_bounded`,
  `Papers.arxiv_2510_03478.adam_regret_bound_of_pRatio_ge_one_unbounded`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_of_pRatio_ge_one`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_of_pRatio_ge_one_bounded`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_of_pRatio_ge_one_unbounded`,
  `Papers.arxiv_2510_03478.adam_oblivious_bound_ge_one_minimized_at_beta_eq`.
- **Section 4 (Non-oblivious adversary separation for `β₁ < √β₂` vs `β₁ = √β₂`)**:
  `Papers.arxiv_2510_03478.nonObliviousScale`,
  `Papers.arxiv_2510_03478.nonObliviousAlpha`,
  `Papers.arxiv_2510_03478.geomLossSeq`,
  `Papers.arxiv_2510_03478.perRoundRegretA`,
  `Papers.arxiv_2510_03478.perRoundRegretAPrime`,
  `Papers.arxiv_2510_03478.perRoundRegretA_lt_perRoundRegretAPrime`,
  `Papers.arxiv_2510_03478.nonOblivious_ftrlRegret_A_lt_APrime`,
  `Papers.arxiv_2510_03478.nonOblivious_witness_exists`.

## Source correspondence

Corresponds to `alt2026-sample.tex`:
- Section 3: Theorem 9 (Eq. 27) and Remark 10 (Eq. 28).
- Section 4: Theorem 11 (Eq. 37) and Lemma 12.

## Formalization notes

Two documented source discrepancies in `alt2026-sample.tex`
(`arXiv:2510.03478v1`):
1. Equation `(27)` in Theorem 9 (`alt2026-sample.tex:481`) writes
   `\sum_{t=1}^T \beta_2^{-t} g_t^2` instead of `\sum_{t=0}^T \beta_2^{-t} g_t^2` (as used in
   its proof at line 524, Equation 36, and Remark 10 at line 490, Equation 28); formalized here
   with the repaired `t = 0..T` sum (counterexamples in `ErrataAndWitnesses.lean`).
2. Theorem 11 (`alt2026-sample.tex:538,558-563`, Equation 37) omits the sufficient condition
   `a < b^2` introduced in Lemma 12 (`alt2026-sample.tex:589-592`); formalized here with `a < b^2`
   (counterexamples without `a < b^2` in `ErrataAndWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2510_03478

/-! ### Section 3: Exponentially decaying step sizes for `p ≥ 1` -/

/-- Exponentially decaying step-size schedule `α_t = α / p^(t - 1)` from Section 3. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expDecayStepSize (α p : ℝ) (t : ℕ) : ℝ :=
  α / p ^ (t - 1)

/-- Definitional unfolding of `expDecayStepSize`. -/
theorem expDecayStepSize_def (α p : ℝ) (t : ℕ) :
    expDecayStepSize α p t = α / p ^ (t - 1) := rfl

/-- Equation (26): with `α_t = α / p^(t - 1)` and `0 < p`, the FTRL learning rate simplifies to
`η_t = α / √(∑_{s=0}^{t-1} (p^s v_s)²)`. -/
theorem ftrlLearningRate_expDecay_eq {p : ℝ} (hp : 0 < p) (α : ℝ) (v : ℕ → ℝ) (t : ℕ) :
    ftrlLearningRate p (expDecayStepSize α p) v t =
      α / Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2) := by
  rw [ftrlLearningRate_def, expDecayStepSize_def]
  have hp_ne : p ^ (t - 1) ≠ 0 := pow_ne_zero (t - 1) hp.ne'
  field_simp [hp_ne]

/-- Positivity of `ftrlLearningRate p (expDecayStepSize α p) v t` for `0 < p`, `0 < α`, `1 ≤ t`,
and `v 0 ≠ 0`. -/
theorem ftrlLearningRate_expDecay_pos {p α : ℝ} (hp : 0 < p) (hα : 0 < α) {v : ℕ → ℝ}
    {t : ℕ} (ht : 1 ≤ t) (hv0 : v 0 ≠ 0) :
    0 < ftrlLearningRate p (expDecayStepSize α p) v t := by
  rw [ftrlLearningRate_expDecay_eq hp]
  refine div_pos hα (Real.sqrt_pos.mpr ?_)
  rw [← prefixWeightedSqSum_pred p v ht]
  exact prefixWeightedSqSum_pos p hv0 (t - 1)

/-- Non-increasing property of `η_t` under `expDecayStepSize α p` for `0 < p`, `0 ≤ α`, `1 ≤ t`,
and `v 0 ≠ 0`. -/
theorem ftrlLearningRate_expDecay_antitone {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α) {v : ℕ → ℝ}
    {t : ℕ} (ht : 1 ≤ t) (hv0 : v 0 ≠ 0) :
    ftrlLearningRate p (expDecayStepSize α p) v (t + 1) ≤
      ftrlLearningRate p (expDecayStepSize α p) v t := by
  rw [ftrlLearningRate_expDecay_eq hp, ftrlLearningRate_expDecay_eq hp]
  have hQ_pos : 0 < ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 := by
    rw [← prefixWeightedSqSum_pred p v ht]
    exact prefixWeightedSqSum_pos p hv0 (t - 1)
  have hQ_le : ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 ≤
      ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2 := by
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (p ^ t * v t)]
  exact div_le_div_of_nonneg_left hα (Real.sqrt_pos.mpr hQ_pos) (Real.sqrt_le_sqrt hQ_le)

/-- Step-difference bound `|Δ̄_t - Δ̄_{t+1}| ≤ 2 D_T` for unclipped updates under
`expDecayStepSize α p` (`1 ≤ p`, `0 < α`, `1 ≤ T`, `v 0 ≠ 0`). -/
theorem abs_ftrlUnclippedUpdate_expDecay_sub_succ_le {p α : ℝ} (hp1 : 1 ≤ p) (hα : 0 < α)
    {v : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hv0 : v 0 ≠ 0) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |ftrlUnclippedUpdate p (expDecayStepSize α p) v t -
        ftrlUnclippedUpdate p (expDecayStepSize α p) v (t + 1)| ≤
      2 * maxUpdateNorm (ftrlUnclippedUpdate p (expDecayStepSize α p) v) hT := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hαt_pos : 0 < expDecayStepSize α p t :=
    div_pos hα (pow_pos hp _)
  have hΔ1 : |ftrlUnclippedUpdate p (expDecayStepSize α p) v 1| = α := by
    rw [ftrlUnclippedUpdate_def, ftrlLearningRate_expDecay_eq hp]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      Real.sqrt_sq_eq_abs, abs_neg, abs_mul, abs_div, abs_abs]
    rw [abs_of_pos hα]
    have hv0_abs : |v 0| ≠ 0 := abs_ne_zero.mpr hv0
    field_simp [hv0_abs]
  set Q_prev := ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2
  set Q_curr := ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2
  have hQ_prev_pos : 0 < Q_prev := by
    have h1 : Q_prev = prefixWeightedSqSum p v (t - 1) := (prefixWeightedSqSum_pred p v ht1).symm
    rw [h1]
    exact prefixWeightedSqSum_pos p hv0 (t - 1)
  have hQ_le : Q_prev ≤ Q_curr := by
    dsimp only [Q_prev, Q_curr]
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (p ^ t * v t)]
  have hQ_curr_pos : 0 < Q_curr := lt_of_lt_of_le hQ_prev_pos hQ_le
  set c := Real.sqrt Q_prev / Real.sqrt Q_curr
  set w := -α * (v t / Real.sqrt Q_curr)
  have hc0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc1 : c ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr (Real.sqrt_le_sqrt hQ_le)
  have hw_le : |w| ≤ α := by
    dsimp only [w]
    rw [abs_mul, abs_neg, abs_of_pos hα, abs_div, abs_of_pos (Real.sqrt_pos.mpr hQ_curr_pos)]
    have hterm : (p ^ t * v t) ^ 2 ≤ Q_curr := by
      dsimp only [Q_curr]
      rw [Finset.sum_range_succ]
      linarith [show 0 ≤ ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 from
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    have hpt_ge : 1 ≤ p ^ t := one_le_pow₀ hp1
    have hvt_le : |v t| ≤ |p ^ t * v t| := by
      rw [abs_mul, abs_of_pos (pow_pos hp t)]
      exact le_mul_of_one_le_left (abs_nonneg _) hpt_ge
    have hdiv_le : |v t| / Real.sqrt Q_curr ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr
        (hvt_le.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hterm))
    nlinarith [div_nonneg (abs_nonneg (v t)) (Real.sqrt_nonneg Q_curr)]
  have hrec0 := ftrlUnclippedUpdate_succ_eq hp hαt_pos ht1 hv0 (α := expDecayStepSize α p) (v := v)
  dsimp only at hrec0
  have hc_ident : (expDecayStepSize α p (t + 1) / expDecayStepSize α p t) * p *
      (Real.sqrt Q_prev / Real.sqrt Q_curr) = c := by
    dsimp only [c, expDecayStepSize]
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hp.ne', hα.ne']
  have hw_ident : -expDecayStepSize α p (t + 1) * (p ^ t * v t / Real.sqrt Q_curr) = w := by
    dsimp only [w, expDecayStepSize]
    simp only [Nat.add_sub_cancel]
    field_simp [hp.ne']
  have hrec : ftrlUnclippedUpdate p (expDecayStepSize α p) v (t + 1) =
      c * ftrlUnclippedUpdate p (expDecayStepSize α p) v t + w := by
    rw [hrec0, hc_ident, hw_ident]
  set Δt := ftrlUnclippedUpdate p (expDecayStepSize α p) v t
  set Δt1 := ftrlUnclippedUpdate p (expDecayStepSize α p) v (t + 1)
  have hdiff_id : Δt - Δt1 = (1 - c) * Δt - w := by rw [hrec]; ring
  calc
    |Δt - Δt1| = |(1 - c) * Δt - w| := by rw [hdiff_id]
    _ ≤ |(1 - c) * Δt| + |w| := abs_sub _ _
    _ = (1 - c) * |Δt| + |w| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ 1 * |Δt| + α := by nlinarith [abs_nonneg Δt]
    _ = |ftrlUnclippedUpdate p (expDecayStepSize α p) v t| +
          |ftrlUnclippedUpdate p (expDecayStepSize α p) v 1| := by rw [one_mul, hΔ1]
    _ ≤ maxUpdateNorm (ftrlUnclippedUpdate p (expDecayStepSize α p) v) hT +
          maxUpdateNorm (ftrlUnclippedUpdate p (expDecayStepSize α p) v) hT :=
        add_le_add (abs_le_maxUpdateNorm _ hT ht) (abs_le_maxUpdateNorm _ hT h1_mem)
    _ = 2 * maxUpdateNorm (ftrlUnclippedUpdate p (expDecayStepSize α p) v) hT := by ring

/-- Clipped step-difference bound `|Δ_t - Δ_{t+1}| ≤ 2 D_T` on `[-D, D]` (`0 < D`) under
`expDecayStepSize α p` (`1 ≤ p`, `0 < α`, `1 ≤ T`, `v 0 ≠ 0`). -/
theorem abs_ftrlUpdate_expDecay_sub_succ_le {p D α : ℝ} (hp1 : 1 ≤ p) (hD : 0 < D) (hα : 0 < α)
    {v : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (hv0 : v 0 ≠ 0) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |ftrlUpdate p D (expDecayStepSize α p) v t -
        ftrlUpdate p D (expDecayStepSize α p) v (t + 1)| ≤
      2 * maxUpdateNorm (ftrlUpdate p D (expDecayStepSize α p) v) hT := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hαt_pos : 0 < expDecayStepSize α p t := div_pos hα (pow_pos hp _)
  have hΔbar1 : |ftrlUnclippedUpdate p (expDecayStepSize α p) v 1| = α := by
    rw [ftrlUnclippedUpdate_def, ftrlLearningRate_expDecay_eq hp]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      Real.sqrt_sq_eq_abs, abs_neg, abs_mul, abs_div, abs_abs]
    rw [abs_of_pos hα]
    have hv0_abs : |v 0| ≠ 0 := abs_ne_zero.mpr hv0
    field_simp [hv0_abs]
  rcases le_or_gt α D with hαD | hαD
  · have hΔ1_eq : ftrlUpdate p D (expDecayStepSize α p) v 1 =
        ftrlUnclippedUpdate p (expDecayStepSize α p) v 1 := by
      rw [ftrlUpdate_def]
      exact clipToRadius_eq_self (hΔbar1.le.trans hαD)
    have hΔ1_abs : |ftrlUpdate p D (expDecayStepSize α p) v 1| = α := by rw [hΔ1_eq, hΔbar1]
    by_cases hclip_t : |ftrlUnclippedUpdate p (expDecayStepSize α p) v t| ≤ D
    · have hΔt_eq : ftrlUpdate p D (expDecayStepSize α p) v t =
          ftrlUnclippedUpdate p (expDecayStepSize α p) v t := by
        rw [ftrlUpdate_def]; exact clipToRadius_eq_self hclip_t
      set Q_prev := ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2
      set Q_curr := ∑ s ∈ Finset.range (t + 1), (p ^ s * v s) ^ 2
      have hQ_prev_pos : 0 < Q_prev := by
        have h1 : Q_prev = prefixWeightedSqSum p v (t - 1) :=
          (prefixWeightedSqSum_pred p v ht1).symm
        rw [h1]; exact prefixWeightedSqSum_pos p hv0 (t - 1)
      have hQ_le : Q_prev ≤ Q_curr := by
        dsimp only [Q_prev, Q_curr]
        rw [Finset.sum_range_succ]
        linarith [sq_nonneg (p ^ t * v t)]
      have hQ_curr_pos : 0 < Q_curr := lt_of_lt_of_le hQ_prev_pos hQ_le
      set c := Real.sqrt Q_prev / Real.sqrt Q_curr
      set w := -α * (v t / Real.sqrt Q_curr)
      have hc0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc1 : c ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr (Real.sqrt_le_sqrt hQ_le)
      have hw_le : |w| ≤ α := by
        dsimp only [w]
        rw [abs_mul, abs_neg, abs_of_pos hα, abs_div, abs_of_pos (Real.sqrt_pos.mpr hQ_curr_pos)]
        have hterm : (p ^ t * v t) ^ 2 ≤ Q_curr := by
          dsimp only [Q_curr]; rw [Finset.sum_range_succ]
          linarith [show 0 ≤ ∑ s ∈ Finset.range t, (p ^ s * v s) ^ 2 from
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
        have hpt_ge : 1 ≤ p ^ t := one_le_pow₀ hp1
        have hvt_le : |v t| ≤ |p ^ t * v t| := by
          rw [abs_mul, abs_of_pos (pow_pos hp t)]
          exact le_mul_of_one_le_left (abs_nonneg _) hpt_ge
        have hdiv_le : |v t| / Real.sqrt Q_curr ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hQ_curr_pos)).mpr
            (hvt_le.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hterm))
        nlinarith [div_nonneg (abs_nonneg (v t)) (Real.sqrt_nonneg Q_curr)]
      have hrec0 := ftrlUnclippedUpdate_succ_eq hp hαt_pos ht1 hv0
        (α := expDecayStepSize α p) (v := v)
      dsimp only at hrec0
      have hc_ident : (expDecayStepSize α p (t + 1) / expDecayStepSize α p t) * p *
          (Real.sqrt Q_prev / Real.sqrt Q_curr) = c := by
        dsimp only [c, expDecayStepSize]
        cases t with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hp.ne', hα.ne']
      have hw_ident : -expDecayStepSize α p (t + 1) * (p ^ t * v t / Real.sqrt Q_curr) = w := by
        dsimp only [w, expDecayStepSize]; simp only [Nat.add_sub_cancel]; field_simp [hp.ne']
      have hrec : ftrlUnclippedUpdate p (expDecayStepSize α p) v (t + 1) =
          c * ftrlUnclippedUpdate p (expDecayStepSize α p) v t + w := by
        rw [hrec0, hc_ident, hw_ident]
      set Δbar_t := ftrlUnclippedUpdate p (expDecayStepSize α p) v t
      set Δbar_t1 := ftrlUnclippedUpdate p (expDecayStepSize α p) v (t + 1)
      calc
        |ftrlUpdate p D (expDecayStepSize α p) v t -
            ftrlUpdate p D (expDecayStepSize α p) v (t + 1)|
          ≤ |Δbar_t - Δbar_t1| := abs_clipToRadius_sub_le D _ _
        _ = |(1 - c) * Δbar_t - w| := by rw [show Δbar_t - Δbar_t1 = (1 - c) * Δbar_t - w by
            rw [hrec]; ring]
        _ ≤ |(1 - c) * Δbar_t| + |w| := abs_sub _ _
        _ = (1 - c) * |Δbar_t| + |w| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ |Δbar_t| + α := by nlinarith [abs_nonneg Δbar_t]
        _ = |ftrlUpdate p D (expDecayStepSize α p) v t| +
              |ftrlUpdate p D (expDecayStepSize α p) v 1| := by rw [hΔt_eq, hΔ1_abs]
        _ ≤ maxUpdateNorm (ftrlUpdate p D (expDecayStepSize α p) v) hT +
              maxUpdateNorm (ftrlUpdate p D (expDecayStepSize α p) v) hT :=
            add_le_add (abs_le_maxUpdateNorm _ hT ht) (abs_le_maxUpdateNorm _ hT h1_mem)
        _ = 2 * maxUpdateNorm (ftrlUpdate p D (expDecayStepSize α p) v) hT := by ring
    · push Not at hclip_t
      have hΔt_abs : |ftrlUpdate p D (expDecayStepSize α p) v t| = D := by
        rw [ftrlUpdate_def, clipToRadius_def]
        rcases le_or_gt 0 (ftrlUnclippedUpdate p (expDecayStepSize α p) v t) with hpos | hneg
        · have hgt : D < ftrlUnclippedUpdate p (expDecayStepSize α p) v t := by
            rwa [abs_of_nonneg hpos] at hclip_t
          rw [min_eq_left hgt.le, max_eq_right (by linarith), abs_of_pos hD]
        · have hlt : ftrlUnclippedUpdate p (expDecayStepSize α p) v t < -D := by
            linarith [abs_of_neg hneg]
          rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_neg, abs_of_pos hD]
      calc
        |ftrlUpdate p D (expDecayStepSize α p) v t -
            ftrlUpdate p D (expDecayStepSize α p) v (t + 1)|
          ≤ |ftrlUpdate p D (expDecayStepSize α p) v t| +
              |ftrlUpdate p D (expDecayStepSize α p) v (t + 1)| := abs_sub _ _
        _ ≤ D + D := add_le_add (abs_clipToRadius_le hD.le _) (abs_clipToRadius_le hD.le _)
        _ = 2 * |ftrlUpdate p D (expDecayStepSize α p) v t| := by rw [hΔt_abs]; ring
        _ ≤ 2 * maxUpdateNorm (ftrlUpdate p D (expDecayStepSize α p) v) hT := by
            gcongr; exact abs_le_maxUpdateNorm _ hT ht
  · have hΔ1_abs : |ftrlUpdate p D (expDecayStepSize α p) v 1| = D := by
      rw [ftrlUpdate_def, clipToRadius_def]
      rcases le_or_gt 0 (ftrlUnclippedUpdate p (expDecayStepSize α p) v 1) with hpos | hneg
      · have hgt : D < ftrlUnclippedUpdate p (expDecayStepSize α p) v 1 := by
          rw [abs_of_nonneg hpos] at hΔbar1; linarith
        rw [min_eq_left hgt.le, max_eq_right (by linarith), abs_of_pos hD]
      · have hlt : ftrlUnclippedUpdate p (expDecayStepSize α p) v 1 < -D := by
          linarith [abs_of_neg hneg]
        rw [min_eq_right (by linarith), max_eq_left hlt.le, abs_neg, abs_of_pos hD]
    calc
      |ftrlUpdate p D (expDecayStepSize α p) v t -
          ftrlUpdate p D (expDecayStepSize α p) v (t + 1)|
        ≤ |ftrlUpdate p D (expDecayStepSize α p) v t| +
            |ftrlUpdate p D (expDecayStepSize α p) v (t + 1)| := abs_sub _ _
      _ ≤ D + D := add_le_add (abs_clipToRadius_le hD.le _) (abs_clipToRadius_le hD.le _)
      _ = 2 * |ftrlUpdate p D (expDecayStepSize α p) v 1| := by rw [hΔ1_abs]; ring
      _ ≤ 2 * maxUpdateNorm (ftrlUpdate p D (expDecayStepSize α p) v) hT := by
          gcongr; exact abs_le_maxUpdateNorm _ hT h1_mem

/-! ### Theorem 9 and Remark 10 (`β₁ ≥ √β₂`) -/

/-- Theorem 9 (Equation 27) over
an arbitrary convex domain `𝒳 ⊆ ℝ` (`0 < β₁`, `0 < β₂`, `√β₂ ≤ β₁`, `α > 0`, `1 ≤ T`,
`α_t = α / p^(t - 1)`). -/
theorem adam_regret_bound_of_pRatio_ge_one_of_convex {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : Real.sqrt β₂ ≤ β₁) (hα : 0 < α) {g Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u D_T : ℝ} (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1),
      IsMinOn (adamObjective β₁ β₂ (expDecayStepSize α (pRatio β₁ β₂)) g t) 𝒳 (Δ t))
    (hg0 : g 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  set p := pRatio β₁ β₂
  set v := normalizedLoss β₁ g
  set α_seq := expDecayStepSize α p
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : 1 ≤ p := one_le_pRatio hβ₂ hβ
  have hv0 : v 0 ≠ 0 := by dsimp only [v]; rw [normalizedLoss_def]; simp [hg0]
  have hmin' : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (ftrlObjective p α_seq v t) 𝒳 (Δ t) := by
    intro t ht y hy
    have h1 := hmin t ht hy
    dsimp only [p, v]
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [← ftrlObjective_eq_adamObjective hβ₁ hβ₂ α_seq g t (Δ t),
      ← ftrlObjective_eq_adamObjective hβ₁ hβ₂ α_seq g t y] at h1
  have hη_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < ftrlLearningRate p α_seq v t := by
    intro t ht
    exact ftrlLearningRate_expDecay_pos hp0 hα (Finset.mem_Icc.mp ht).1 hv0
  have hη_anti : ∀ t ∈ Finset.Icc 1 T,
      ftrlLearningRate p α_seq v (t + 1) ≤ ftrlLearningRate p α_seq v t := by
    intro t ht
    exact ftrlLearningRate_expDecay_antitone hp0 hα.le (Finset.mem_Icc.mp ht).1 hv0
  have hbase := ftrlRegret_le_sum_min hT hconv hu hmem hmin' hη_pos hη_anti hdiff
  have hterm_eq : ∑ t ∈ Finset.Icc 1 T,
      min (ftrlLearningRate p α_seq v t * (v t) ^ 2 / 2) (2 * D_T * |v t|) =
      ∑ t ∈ Finset.Icc 1 T,
        min ((α / 2) * ((v t) ^ 2 / Real.sqrt (prefixWeightedSqSum p v (t - 1))))
          (2 * D_T * |v t|) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    congr 1
    rw [ftrlLearningRate_expDecay_eq hp0, prefixWeightedSqSum_pred p v ht1]
    ring
  have hsum_le := sum_min_bound_ge_sqrt hp1 hα (v := v) (T := T) hDT hv0
  have hQ0_sqrt : Real.sqrt (prefixWeightedSqSum p v 0) = |v 0| := by
    rw [prefixWeightedSqSum_def]
    simp [Real.sqrt_sq_eq_abs]
  have hv0_init : ftrlLearningRate p α_seq v 1 * (v 0) ^ 2 ≤
      (α * Real.sqrt 6 / 2) * Real.sqrt (prefixWeightedSqSum p v 0) := by
    have hη1 : ftrlLearningRate p α_seq v 1 * (v 0) ^ 2 = α * |v 0| := by
      rw [ftrlLearningRate_expDecay_eq hp0, ← prefixWeightedSqSum_pred p v le_rfl, Nat.sub_self,
        hQ0_sqrt, ← sq_abs]
      have hv0_abs : |v 0| ≠ 0 := abs_ne_zero.mpr hv0
      field_simp [hv0_abs]
    have hs6_ge : (1 : ℝ) ≤ Real.sqrt 6 / 2 := by
      have h1 : (2 : ℝ) ^ 2 ≤ (Real.sqrt 6) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [h1, Real.sqrt_nonneg 6]
    have hcoeff : α ≤ α * Real.sqrt 6 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hs6_ge hα.le
      linarith
    rw [hη1, hQ0_sqrt]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hpot : u ^ 2 / ftrlLearningRate p α_seq v (T + 1) =
      (u ^ 2 / α) * Real.sqrt (prefixWeightedSqSum p v T) := by
    rw [ftrlLearningRate_expDecay_eq hp0, prefixWeightedSqSum_def]
    field_simp [hα.ne']
  have hQ_eq : prefixWeightedSqSum p v T =
      ∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2 := by
    rw [prefixWeightedSqSum_def]
    exact Finset.sum_congr rfl fun t _ ↦ pRatio_pow_mul_normalizedLoss_sq hβ₁ hβ₂ g t
  have hmax_eq : prefixMaxAbs v T =
      (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
    rw [prefixMaxAbs_def]
    rfl
  rw [hterm_eq, hpot] at hbase
  have hcomb : ftrlRegret v Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) * Real.sqrt (prefixWeightedSqSum p v T) +
        7 * D_T * prefixMaxAbs v T := by
    linarith
  rwa [hQ_eq, hmax_eq] at hcomb

private lemma bounded_setup_ge_one {β₁ β₂ D α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : Real.sqrt β₂ ≤ β₁) (hD : 0 < D) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hg0 : g 0 ≠ 0) :
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUpdate β₁ β₂ D α_seq g
    let D_T := maxUpdateNorm Δ hT
    (∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ Set.Icc (-D) D) ∧
      (∀ t ∈ Finset.Icc 1 (T + 1),
        IsMinOn (adamObjective β₁ β₂ α_seq g t) (Set.Icc (-D) D) (Δ t)) ∧
      (0 ≤ D_T) ∧
      (∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) := by
  intro α_seq Δ D_T
  set p := pRatio β₁ β₂
  set v := normalizedLoss β₁ g
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : 1 ≤ p := one_le_pRatio hβ₂ hβ
  have hv0 : v 0 ≠ 0 := by dsimp only [v]; rw [normalizedLoss_def]; simp [hg0]
  have hΔ_eq : Δ = ftrlUpdate p D α_seq v := by
    ext t; exact (ftrlUpdate_eq_adamUpdate hβ₁ hβ₂ D α_seq g t).symm
  refine ⟨fun t _ ↦ ?_, fun t ht y hy ↦ ?_, maxUpdateNorm_nonneg Δ hT, fun t ht ↦ ?_⟩
  · dsimp only [Δ]; rw [adamUpdate_def]; exact clipToRadius_mem_Icc hD.le _
  · have hη : 0 < ftrlLearningRate p α_seq v t :=
      ftrlLearningRate_expDecay_pos hp0 hα (Finset.mem_Icc.mp ht).1 hv0
    have h1 := isMinOn_ftrlUpdate_Icc (D := D) hη hy
    dsimp only [p, v] at h1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [← hΔ_eq, ftrlObjective_eq_adamObjective hβ₁ hβ₂ α_seq g t (Δ t),
      ftrlObjective_eq_adamObjective hβ₁ hβ₂ α_seq g t y] at h1
  · dsimp only [D_T]; rw [hΔ_eq]
    exact abs_ftrlUpdate_expDecay_sub_succ_le hp1 hD hα hT hv0 ht

private lemma unbounded_setup_ge_one {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : Real.sqrt β₂ ≤ β₁) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hg0 : g 0 ≠ 0) :
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUnclippedUpdate β₁ β₂ α_seq g
    let D_T := maxUpdateNorm Δ hT
    (∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (adamObjective β₁ β₂ α_seq g t) Set.univ (Δ t)) ∧
      (0 ≤ D_T) ∧
      (∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) := by
  intro α_seq Δ D_T
  set p := pRatio β₁ β₂
  set v := normalizedLoss β₁ g
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : 1 ≤ p := one_le_pRatio hβ₂ hβ
  have hv0 : v 0 ≠ 0 := by dsimp only [v]; rw [normalizedLoss_def]; simp [hg0]
  have hΔ_eq : Δ = ftrlUnclippedUpdate p α_seq v := by
    ext t; exact (ftrlUnclippedUpdate_eq_adamUnclippedUpdate hβ₁ hβ₂ α_seq g t).symm
  refine ⟨fun t ht y hy ↦ ?_, maxUpdateNorm_nonneg Δ hT, fun t ht ↦ ?_⟩
  · have hη : 0 < ftrlLearningRate p α_seq v t :=
      ftrlLearningRate_expDecay_pos hp0 hα (Finset.mem_Icc.mp ht).1 hv0
    have h1 := isMinOn_ftrlUnclippedUpdate_univ hη hy
    dsimp only [p, v] at h1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [← hΔ_eq, ftrlObjective_eq_adamObjective hβ₁ hβ₂ α_seq g t (Δ t),
      ftrlObjective_eq_adamObjective hβ₁ hβ₂ α_seq g t y] at h1
  · dsimp only [D_T]; rw [hΔ_eq]
    exact abs_ftrlUnclippedUpdate_expDecay_sub_succ_le hp1 hα hT hv0 ht

/-- Theorem 9 specialized to the bounded domain
`𝒳 = [-D, D]`. -/
theorem adam_regret_bound_of_pRatio_ge_one_bounded {β₁ β₂ D α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : Real.sqrt β₂ ≤ β₁) (hD : 0 < D) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u : ℝ} (hu : u ∈ Set.Icc (-D) D) (hg0 : g 0 ≠ 0) :
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUpdate β₁ β₂ D α_seq g
    let D_T := maxUpdateNorm Δ hT
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  obtain ⟨hmem, hmin, hDT, hdiff⟩ := bounded_setup_ge_one hβ₁ hβ₂ hβ hD hα hT hg0
  exact adam_regret_bound_of_pRatio_ge_one_of_convex hβ₁ hβ₂ hβ hα hT (convex_Icc (-D) D) hu hmem
    hmin hg0 hDT hdiff

/-- Theorem 9 specialized to the unbounded domain
`𝒳 = ℝ`. -/
theorem adam_regret_bound_of_pRatio_ge_one_unbounded {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : Real.sqrt β₂ ≤ β₁) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (u : ℝ)
    (hg0 : g 0 ≠ 0) :
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUnclippedUpdate β₁ β₂ α_seq g
    let D_T := maxUpdateNorm Δ hT
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  obtain ⟨hmin, hDT, hdiff⟩ := unbounded_setup_ge_one hβ₁ hβ₂ hβ hα hT hg0
  exact adam_regret_bound_of_pRatio_ge_one_of_convex hβ₁ hβ₂ hβ hα hT convex_univ (Set.mem_univ u)
    (fun _ _ ↦ Set.mem_univ _) hmin hg0 hDT hdiff

/-- Remark 10: multiplying Theorem 9 by `β₁^T`
gives the `β₁`-discounted regret bound for `β₁ ≥ √β₂`. -/
theorem adam_discounted_regret_bound_of_pRatio_ge_one {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : Real.sqrt β₂ ≤ β₁) (hα : 0 < α) {g Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u D_T : ℝ} (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1),
      IsMinOn (adamObjective β₁ β₂ (expDecayStepSize α (pRatio β₁ β₂)) g t) 𝒳 (Δ t))
    (hg0 : g 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hthm := adam_regret_bound_of_pRatio_ge_one_of_convex hβ₁ hβ₂ hβ hα hT hconv hu hmem hmin
    hg0 hDT hdiff
  rw [discountedRegret_eq_mul_ftrlRegret]
  have hβ₁T_pos : 0 < β₁ ^ T := pow_pos hβ₁ T
  have hmul := mul_le_mul_of_nonneg_left hthm hβ₁T_pos.le
  have hsqrt_eq : β₁ ^ T * Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) =
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2) := by
    have hsq : β₁ ^ T = Real.sqrt ((β₁ ^ 2) ^ T) := by
      rw [← pow_mul, mul_comm 2 T, pow_mul, Real.sqrt_sq (pow_nonneg hβ₁.le T)]
    rw [hsq, ← Real.sqrt_mul (pow_nonneg (sq_nonneg β₁) T), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hsup_eq : β₁ ^ T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) =
      (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |β₁ ^ (T - t) * g t|) := by
    apply le_antisymm
    · rw [mul_comm, ← le_div_iff₀ hβ₁T_pos, Finset.sup'_le_iff]
      intro t ht
      rw [le_div_iff₀ hβ₁T_pos, mul_comm]
      have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hitem : β₁ ^ T * |(β₁ ^ t)⁻¹ * g t| = |β₁ ^ (T - t) * g t| := by
        rw [← abs_of_pos hβ₁T_pos, ← abs_mul, ← mul_assoc, ← pow_sub₀ β₁ hβ₁.ne' htT]
      rw [hitem]
      exact Finset.le_sup' (fun s ↦ |β₁ ^ (T - s) * g s|) ht
    · rw [Finset.sup'_le_iff]
      intro t ht
      have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hitem : |β₁ ^ (T - t) * g t| = β₁ ^ T * |(β₁ ^ t)⁻¹ * g t| := by
        rw [← abs_of_pos hβ₁T_pos, ← abs_mul, ← mul_assoc, ← pow_sub₀ β₁ hβ₁.ne' htT]
      rw [hitem]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun s ↦ |(β₁ ^ s)⁻¹ * g s|) ht) hβ₁T_pos.le
  rw [mul_add, show β₁ ^ T * ((u ^ 2 / α + α * Real.sqrt 6 / 2) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2)) =
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        (β₁ ^ T * Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2)) by ring,
    hsqrt_eq, show β₁ ^ T * (7 * D_T *
      (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |(β₁ ^ t)⁻¹ * g t|)) =
      7 * D_T * (β₁ ^ T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|)) by ring, hsup_eq] at hmul
  exact hmul

/-- Remark 10 specialized to the bounded domain
`𝒳 = [-D, D]`. -/
theorem adam_discounted_regret_bound_of_pRatio_ge_one_bounded {β₁ β₂ D α : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hβ : Real.sqrt β₂ ≤ β₁) (hD : 0 < D) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ}
    (hT : 1 ≤ T) {u : ℝ} (hu : u ∈ Set.Icc (-D) D) (hg0 : g 0 ≠ 0) :
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUpdate β₁ β₂ D α_seq g
    let D_T := maxUpdateNorm Δ hT
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  obtain ⟨hmem, hmin, hDT, hdiff⟩ := bounded_setup_ge_one hβ₁ hβ₂ hβ hD hα hT hg0
  exact adam_discounted_regret_bound_of_pRatio_ge_one hβ₁ hβ₂ hβ hα hT (convex_Icc (-D) D) hu hmem
    hmin hg0 hDT hdiff

/-- Remark 10 specialized to the unbounded domain
`𝒳 = ℝ`. -/
theorem adam_discounted_regret_bound_of_pRatio_ge_one_unbounded {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hβ : Real.sqrt β₂ ≤ β₁) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (u : ℝ) (hg0 : g 0 ≠ 0) :
    let α_seq := expDecayStepSize α (pRatio β₁ β₂)
    let Δ := adamUnclippedUpdate β₁ β₂ α_seq g
    let D_T := maxUpdateNorm Δ hT
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  obtain ⟨hmin, hDT, hdiff⟩ := unbounded_setup_ge_one hβ₁ hβ₂ hβ hα hT hg0
  exact adam_discounted_regret_bound_of_pRatio_ge_one hβ₁ hβ₂ hβ hα hT convex_univ (Set.mem_univ u)
    (fun _ _ ↦ Set.mem_univ _) hmin hg0 hDT hdiff

/-- Remark 10 optimality under an oblivious adversary: for `0 < β₁`, `0 < β₂ ≤ β₁²`, and `α > 0`,
the Remark 10 upper bound is minimized over `0 < β₂ ≤ β₁²` at `β₂ = β₁²`. -/
theorem adam_oblivious_bound_ge_one_minimized_at_beta_eq {β₁ β₂ α u D_T : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂0 : 0 < β₂) (hβ₂ : β₂ ≤ β₁ ^ 2) (hα : 0 < α) (g : ℕ → ℝ) (T : ℕ) :
    (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) ≤
    (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hβ₁_sq_pos : 0 < β₁ ^ 2 := sq_pos_of_pos hβ₁
  have hcoeff_nonneg : 0 ≤ u ^ 2 / α + α * Real.sqrt 6 / 2 := by positivity
  have hsum_le : ∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2 ≤
      ∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2 := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hpow_le : ((β₁ ^ 2) ^ t)⁻¹ ≤ (β₂ ^ t)⁻¹ :=
      inv_anti₀ (pow_pos hβ₂0 t) (pow_le_pow_left₀ hβ₂0.le hβ₂ t)
    have hrew : (β₁ ^ 2) ^ (T - t) = (β₁ ^ 2) ^ T * ((β₁ ^ 2) ^ t)⁻¹ :=
      pow_sub₀ (β₁ ^ 2) hβ₁_sq_pos.ne' htT
    rw [hrew]
    gcongr
  have hsqrt_le : Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) ≤
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ T * (β₂ ^ t)⁻¹ * (g t) ^ 2) :=
    Real.sqrt_le_sqrt hsum_le
  have hprod := mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nonneg
  linarith

/-! ### Section 4: Sub-optimality of `β₁ = √β₂` under a non-oblivious adversary -/

/-- Normalization scale `K = max { 1 / (1 - a), 1 / (1 - b) }` from Section 4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nonObliviousScale (a b : ℝ) : ℝ :=
  max (1 / (1 - a)) (1 / (1 - b))

/-- Definitional unfolding of `nonObliviousScale`. -/
theorem nonObliviousScale_def (a b : ℝ) :
    nonObliviousScale a b = max (1 / (1 - a)) (1 / (1 - b)) := rfl

/-- Constant step size `α = 1 / K` from Section 4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nonObliviousAlpha (a b : ℝ) : ℝ :=
  1 / nonObliviousScale a b

/-- Definitional unfolding of `nonObliviousAlpha`. -/
theorem nonObliviousAlpha_def (a b : ℝ) :
    nonObliviousAlpha a b = 1 / nonObliviousScale a b := rfl

/-- Geometric loss sequence `v_t = r^t * v` used by the non-oblivious adversary in Section 4. -/
@[expose, nolint defsWithUnderscore]
def geomLossSeq (r v : ℝ) (t : ℕ) : ℝ :=
  r ^ t * v

/-- Definitional unfolding of `geomLossSeq`. -/
theorem geomLossSeq_def (r v : ℝ) (t : ℕ) :
    geomLossSeq r v t = r ^ t * v := rfl

/-- Per-round regret `f_𝒜(t, -1) = v_t (Δ_t - (-1))` of algorithm `𝒜` (`p < 1`) in Section 4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perRoundRegretA (p a b v : ℝ) (t : ℕ) : ℝ :=
  geomLossSeq a v t *
    (ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v) t - (-1))

/-- Definitional unfolding of `perRoundRegretA`. -/
theorem perRoundRegretA_def (p a b v : ℝ) (t : ℕ) :
    perRoundRegretA p a b v t =
      geomLossSeq a v t *
        (ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v) t - (-1)) := rfl

/-- Per-round regret `f_{𝒜'}(t, -1) = v'_t (Δ'_t - (-1))` of algorithm `𝒜'` (`p' = 1`)
in Section 4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perRoundRegretAPrime (a b v : ℝ) (t : ℕ) : ℝ :=
  geomLossSeq b v t *
    (ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v) t - (-1))

/-- Definitional unfolding of `perRoundRegretAPrime`. -/
theorem perRoundRegretAPrime_def (a b v : ℝ) (t : ℕ) :
    perRoundRegretAPrime a b v t =
      geomLossSeq b v t *
        (ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v) t - (-1)) := rfl

/-- No-clipping bound (Section 4, Equation 40): for `p ∈ (0, 1]`, `r ∈ (0, 1)`,
`K ≥ 1 / (1 - r)`, `v > 0`, and `1 ≤ t`, the unclipped update satisfies `|Δ̄_t| ≤ 1`. -/
theorem abs_ftrlUnclippedUpdate_nonOblivious_le_one {p r K v : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hK : 1 / (1 - r) ≤ K) (hv : 0 < v) {t : ℕ} (ht : 1 ≤ t) :
    |ftrlUnclippedUpdate p (fun _ ↦ 1 / K) (geomLossSeq r v) t| ≤ 1 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos one_pos h1r) hK
  have hK_mul : 1 ≤ K * (1 - r) := (div_le_iff₀ h1r).mp hK
  have hpr0 : 0 < p * r := mul_pos hp0 hr0
  have hpr1 : p * r < 1 := by nlinarith only [hp0, hp1, hr0, hr1]
  have hpr_sq0 : 0 < p ^ 2 * r ^ 2 := by positivity
  have hpr_sq1 : p ^ 2 * r ^ 2 < 1 := by
    have h1 : (p * r) ^ 2 < 1 := pow_lt_one₀ hpr0.le hpr1 (by norm_num)
    linarith [show (p * r) ^ 2 = p ^ 2 * r ^ 2 by ring]
  have h1pr : 0 < 1 - p ^ 2 * r ^ 2 := sub_pos.mpr hpr_sq1
  have h1prt : 0 < 1 - (p ^ 2 * r ^ 2) ^ t :=
    sub_pos.mpr (pow_lt_one₀ hpr_sq0.le hpr_sq1 (by omega))
  have h1pr_le : 1 - p ^ 2 * r ^ 2 ≤ 1 - (p ^ 2 * r ^ 2) ^ t := by
    have h1 : (p ^ 2 * r ^ 2) ^ t ≤ (p ^ 2 * r ^ 2) ^ 1 :=
      pow_le_pow_of_le_one hpr_sq0.le hpr_sq1.le ht
    rw [pow_one] at h1
    linarith
  have hform : ftrlUnclippedUpdate p (fun _ ↦ 1 / K) (geomLossSeq r v) t =
      -(p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) * (1 - r ^ t)) /
        (K * (1 - r) * Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t)) := by
    have hseq : geomLossSeq r v = fun s ↦ r ^ s * v := rfl
    rw [hseq, ftrlUnclippedUpdate_geom hp0 hr0 hpr1.ne hr1.ne hv _ ht]
    have hfrac1 : (r ^ t - 1) / (r - 1) = (1 - r ^ t) / (1 - r) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hr1.ne) h1r.ne']
      ring
    have hfrac2 : (p ^ 2 * r ^ 2 - 1) / ((p ^ 2 * r ^ 2) ^ t - 1) =
        (1 - p ^ 2 * r ^ 2) / (1 - (p ^ 2 * r ^ 2) ^ t) := by
      have hne1 : (p ^ 2 * r ^ 2) ^ t - 1 ≠ 0 :=
        sub_ne_zero.mpr (pow_lt_one₀ hpr_sq0.le hpr_sq1 (by omega)).ne
      rw [div_eq_div_iff hne1 h1prt.ne']
      ring
    rw [hfrac1, hfrac2, Real.sqrt_div h1pr.le]
    field_simp [hK_pos.ne', h1r.ne', (Real.sqrt_pos.mpr h1prt).ne']
  rw [hform]
  have hnum_nonneg : 0 ≤ p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) * (1 - r ^ t) := by
    have h1 : 0 ≤ 1 - r ^ t := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
    positivity
  have hden_pos : 0 < K * (1 - r) * Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t) := by
    have h1 : 0 < Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t) := Real.sqrt_pos.mpr h1prt
    positivity
  have habs : |-(p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) * (1 - r ^ t)) /
      (K * (1 - r) * Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t))| =
      (p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) * (1 - r ^ t)) /
        (K * (1 - r) * Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t)) := by
    rw [abs_div, abs_neg, abs_of_nonneg hnum_nonneg, abs_of_pos hden_pos]
  rw [habs, div_le_one hden_pos]
  have hp_pow : p ^ (t - 1) ≤ 1 := pow_le_one₀ hp0.le hp1
  have hr_pow : 1 - r ^ t ≤ 1 := by
    have h1 : 0 ≤ r ^ t := pow_nonneg hr0.le t
    linarith
  have hsqrt_le : Real.sqrt (1 - p ^ 2 * r ^ 2) ≤ Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t) :=
    Real.sqrt_le_sqrt h1pr_le
  have hnum_le : p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) * (1 - r ^ t) ≤
      Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t) := by
    have h1 : p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) ≤ Real.sqrt (1 - p ^ 2 * r ^ 2) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hp_pow
    have h2 : p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) * (1 - r ^ t) ≤
        p ^ (t - 1) * Real.sqrt (1 - p ^ 2 * r ^ 2) :=
      mul_le_of_le_one_right (mul_nonneg (pow_nonneg hp0.le _) (Real.sqrt_nonneg _)) hr_pow
    linarith
  have hden_ge : Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t) ≤
      K * (1 - r) * Real.sqrt (1 - (p ^ 2 * r ^ 2) ^ t) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hK_mul
  linarith

/-- Closed-form per-round regret (Equation 41) for algorithm `𝒜` (`p ∈ (0, 1]`):
`f_𝒜(t, -1) = v a^t (1 - p^{t-1} √(1 - (pa)²) (1 - a^t) / (K (1 - a) √(1 - (pa)^{2t})))`. -/
theorem perRoundRegretA_eq {p a : ℝ} (b : ℝ) {v : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hv : 0 < v) {t : ℕ} (ht : 1 ≤ t) :
    let K := nonObliviousScale a b
    perRoundRegretA p a b v t =
      v * a ^ t * (1 - p ^ (t - 1) * Real.sqrt (1 - (p * a) ^ 2) * (1 - a ^ t) /
        (K * (1 - a) * Real.sqrt (1 - (p * a) ^ (2 * t)))) := by
  intro K
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hK_ge : 1 / (1 - a) ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos one_pos h1a) hK_ge
  have hnoclip : ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v) t =
      ftrlUnclippedUpdate p (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v) t := by
    rw [ftrlUpdate_def, nonObliviousAlpha_def]
    exact clipToRadius_eq_self
      (abs_ftrlUnclippedUpdate_nonOblivious_le_one hp0 hp1 ha0 ha1 hK_ge hv ht)
  have hpa0 : 0 < p * a := mul_pos hp0 ha0
  have hpa1 : p * a < 1 := by nlinarith only [hp0, hp1, ha0, ha1]
  have h1pa : 0 < 1 - (p * a) ^ 2 := sub_pos.mpr (pow_lt_one₀ hpa0.le hpa1 (by norm_num))
  have h1pat : 0 < 1 - (p * a) ^ (2 * t) :=
    sub_pos.mpr (pow_lt_one₀ hpa0.le hpa1 (by omega))
  rw [perRoundRegretA_def, hnoclip, nonObliviousAlpha_def, geomLossSeq_def]
  have hseq : geomLossSeq a v = fun s ↦ a ^ s * v := rfl
  rw [hseq, ftrlUnclippedUpdate_geom hp0 ha0 hpa1.ne ha1.ne hv _ ht]
  have hfrac1 : (a ^ t - 1) / (a - 1) = (1 - a ^ t) / (1 - a) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr ha1.ne) h1a.ne']
    ring
  have hfrac2 : (p ^ 2 * a ^ 2 - 1) / ((p ^ 2 * a ^ 2) ^ t - 1) =
      (1 - (p * a) ^ 2) / (1 - (p * a) ^ (2 * t)) := by
    have hsq : p ^ 2 * a ^ 2 = (p * a) ^ 2 := by ring
    rw [hsq, ← pow_mul]
    have hne1 : (p * a) ^ (2 * t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ hpa0.le hpa1 (by omega)).ne
    rw [div_eq_div_iff hne1 h1pat.ne']
    ring
  rw [hfrac1, hfrac2, Real.sqrt_div h1pa.le]
  dsimp only [K]
  field_simp [hK_pos.ne', h1a.ne', (Real.sqrt_pos.mpr h1pat).ne']; ring

/-- Closed-form per-round regret (Equation 42) for algorithm `𝒜'` (`p' = 1`):
`f_{𝒜'}(t, -1) = v b^t (1 - √(1 - b²) (1 - b^t) / (K (1 - b) √(1 - b^{2t})))`. -/
theorem perRoundRegretAPrime_eq (a : ℝ) {b v : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hv : 0 < v) {t : ℕ} (ht : 1 ≤ t) :
    let K := nonObliviousScale a b
    perRoundRegretAPrime a b v t =
      v * b ^ t * (1 - Real.sqrt (1 - b ^ 2) * (1 - b ^ t) /
        (K * (1 - b) * Real.sqrt (1 - b ^ (2 * t)))) := by
  intro K
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hK_ge : 1 / (1 - b) ≤ K := le_max_right _ _
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos one_pos h1b) hK_ge
  have hnoclip : ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v) t =
      ftrlUnclippedUpdate 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v) t := by
    rw [ftrlUpdate_def, nonObliviousAlpha_def]
    exact clipToRadius_eq_self
      (abs_ftrlUnclippedUpdate_nonOblivious_le_one zero_lt_one le_rfl hb0 hb1 hK_ge hv ht)
  have h1b2 : 0 < 1 - b ^ 2 := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by norm_num))
  have h1b2t : 0 < 1 - b ^ (2 * t) :=
    sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  rw [perRoundRegretAPrime_def, hnoclip, nonObliviousAlpha_def, geomLossSeq_def]
  have hseq : geomLossSeq b v = fun s ↦ b ^ s * v := rfl
  rw [hseq, ftrlUnclippedUpdate_geom zero_lt_one hb0 (by simpa using hb1.ne) hb1.ne hv _ ht]
  have hfrac1 : (b ^ t - 1) / (b - 1) = (1 - b ^ t) / (1 - b) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr hb1.ne) h1b.ne']
    ring
  have hfrac2 : (1 ^ 2 * b ^ 2 - 1) / ((1 ^ 2 * b ^ 2) ^ t - 1) =
      (1 - b ^ 2) / (1 - b ^ (2 * t)) := by
    simp only [one_pow, one_mul, ← pow_mul]
    have hne1 : b ^ (2 * t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ hb0.le hb1 (by omega)).ne
    rw [div_eq_div_iff hne1 h1b2t.ne']
    ring
  rw [hfrac1, hfrac2, Real.sqrt_div h1b2.le]
  simp only [one_pow]
  dsimp only [K]
  field_simp [hK_pos.ne', h1b.ne', (Real.sqrt_pos.mpr h1b2t).ne']; ring

/-- Lemma 12: for any `a, b ∈ (0, 1)` with `a < b²`, `p ∈ (0, 1)`, `v > 0`,
and `t ≥ 1`, the per-round regret of `𝒜` is strictly smaller than that of `𝒜'`:
`f_𝒜(t, -1) < f_{𝒜'}(t, -1)`. -/
theorem perRoundRegretA_lt_perRoundRegretAPrime {p a b v : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hab : a < b ^ 2) (hv : 0 < v)
    {t : ℕ} (ht : 1 ≤ t) :
    perRoundRegretA p a b v t < perRoundRegretAPrime a b v t := by
  have hb_sq_lt : b ^ 2 < b := by nlinarith only [hb0, hb1]
  have ha1 : a < 1 := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  set K := nonObliviousScale a b
  have hK_eq : K = 1 / (1 - b) := by
    dsimp only [K, nonObliviousScale]
    apply max_eq_right
    exact div_le_div_of_nonneg_left zero_le_one h1b (by linarith)
  have hK_pos : 0 < K := by rw [hK_eq]; exact div_pos one_pos h1b
  have hpa0 : 0 < p * a := mul_pos hp0 ha0
  have hpa1 : p * a < 1 := by nlinarith only [hp0, hp1, ha0, ha1]
  have h1pa : 0 < 1 - (p * a) ^ 2 := sub_pos.mpr (pow_lt_one₀ hpa0.le hpa1 (by norm_num))
  have h1pat : 0 < 1 - (p * a) ^ (2 * t) :=
    sub_pos.mpr (pow_lt_one₀ hpa0.le hpa1 (by omega))
  have h1b2 : 0 < 1 - b ^ 2 := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by norm_num))
  have h1b2t : 0 < 1 - b ^ (2 * t) :=
    sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have hA_le : perRoundRegretA p a b v t ≤ v * a ^ t := by
    rw [perRoundRegretA_eq b hp0 hp1.le ha0 ha1 hv ht]
    have hsub_nonneg : 0 ≤ p ^ (t - 1) * Real.sqrt (1 - (p * a) ^ 2) * (1 - a ^ t) /
        (K * (1 - a) * Real.sqrt (1 - (p * a) ^ (2 * t))) := by
      have h1 : 0 ≤ 1 - a ^ t := sub_nonneg.mpr (pow_le_one₀ ha0.le ha1.le)
      have h2 : 0 < Real.sqrt (1 - (p * a) ^ (2 * t)) := Real.sqrt_pos.mpr h1pat
      positivity
    have hvat : 0 ≤ v * a ^ t := mul_nonneg hv.le (pow_nonneg ha0.le t)
    nlinarith only [hvat, hsub_nonneg]
  have hat_lt_bt : v * a ^ t < v * b ^ (2 * t) := by
    have h1 : a ^ t < (b ^ 2) ^ t := pow_lt_pow_left₀ hab ha0.le (by omega)
    rw [← pow_mul] at h1
    exact mul_lt_mul_of_pos_left h1 hv
  have hb2t_eq : v * b ^ (2 * t) = v * b ^ t * (1 - (1 - b ^ t) / (K * (1 - b))) := by
    have hK1b : K * (1 - b) = 1 := by
      rw [hK_eq]; field_simp [h1b.ne']
    rw [hK1b, div_one, pow_mul, sq]
    ring
  have hsqrt_b_le : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - b ^ (2 * t)) := by
    apply Real.sqrt_le_sqrt
    have h1 : b ^ (2 * t) ≤ (b ^ 2) ^ 1 := by
      rw [pow_mul]
      exact pow_le_pow_of_le_one (sq_nonneg b) (pow_le_one₀ hb0.le hb1.le) ht
    rw [pow_one] at h1
    linarith
  have hB_ge : v * b ^ t * (1 - (1 - b ^ t) / (K * (1 - b))) ≤ perRoundRegretAPrime a b v t := by
    rw [perRoundRegretAPrime_eq a hb0 hb1 hv ht]
    have hfrac_le : Real.sqrt (1 - b ^ 2) * (1 - b ^ t) /
        (K * (1 - b) * Real.sqrt (1 - b ^ (2 * t))) ≤ (1 - b ^ t) / (K * (1 - b)) := by
      have hden_pos : 0 < K * (1 - b) * Real.sqrt (1 - b ^ (2 * t)) := by
        have h1 : 0 < Real.sqrt (1 - b ^ (2 * t)) := Real.sqrt_pos.mpr h1b2t
        positivity
      rw [div_le_div_iff₀ hden_pos (mul_pos hK_pos h1b)]
      have hprod_nonneg : 0 ≤ (1 - b ^ t) * (K * (1 - b)) :=
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hb0.le hb1.le)) (mul_nonneg hK_pos.le h1b.le)
      nlinarith only [hsqrt_b_le, hprod_nonneg]
    have hvbt : 0 ≤ v * b ^ t := mul_nonneg hv.le (pow_nonneg hb0.le t)
    nlinarith only [hvbt, hfrac_le]
  linarith

/-- Theorem 11: under the non-oblivious adversary of Section 4 with
`a, b ∈ (0, 1)`, `a < b²`, `p ∈ (0, 1)`, `v > 0`, and `u = -1`, for every `T ≥ 2`, algorithm `𝒜`
(`β₁ = p √β₂ < √β₂`) achieves strictly smaller cumulative regret than `𝒜'` (`β₁ = √β₂`):
`∑_{t=1}^T v_t (Δ_t - u) < ∑_{t=1}^T v'_t (Δ'_t - u)`. -/
theorem nonOblivious_ftrlRegret_A_lt_APrime {p a b v : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha0 : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hab : a < b ^ 2) (hv : 0 < v)
    {T : ℕ} (hT : 2 ≤ T) :
    ftrlRegret (geomLossSeq a v)
        (ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v)) T (-1) <
      ftrlRegret (geomLossSeq b v)
        (ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v)) T (-1) := by
  rw [ftrlRegret_def, ftrlRegret_def]
  have hne : (Finset.Icc 1 T).Nonempty := nonempty_Icc_one (by omega)
  refine Finset.sum_lt_sum_of_nonempty hne fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  simpa only [perRoundRegretA_def, perRoundRegretAPrime_def] using
    perRoundRegretA_lt_perRoundRegretAPrime hp0 hp1 ha0 hb0 hb1 hab hv ht1

/-- Concrete parameter witness (`p = 1 / 2`, `a = 1 / 5`, `b = 1 / 2`, `v = 1`) confirming
joint non-vacuity of Theorem 11. -/
theorem nonOblivious_witness_exists :
    ∃ (p a b v : ℝ), 0 < p ∧ p < 1 ∧ 0 < a ∧ 0 < b ∧ b < 1 ∧ a < b ^ 2 ∧ 0 < v ∧
      ∀ {T : ℕ}, 2 ≤ T →
        ftrlRegret (geomLossSeq a v)
            (ftrlUpdate p 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq a v)) T (-1) <
          ftrlRegret (geomLossSeq b v)
            (ftrlUpdate 1 1 (fun _ ↦ nonObliviousAlpha a b) (geomLossSeq b v)) T (-1) := by
  refine ⟨1 / 2, 1 / 5, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro T hT
  exact nonOblivious_ftrlRegret_A_lt_APrime (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT

end Papers.arxiv_2510_03478
