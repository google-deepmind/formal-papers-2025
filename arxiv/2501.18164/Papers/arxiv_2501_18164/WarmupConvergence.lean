module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v6), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18164.BatchSizeSchedules
public import Papers.arxiv_2501_18164.LearningRateSchedules
public import Papers.arxiv_2501_18164.UnderlyingAnalysis

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RSGD Convergence with Warm-Up Learning Rates (Cases (iii)–(iv), Theorems 5–6 and 8–9)

Formalization of Sections 3.3–3.4 (Theorems 5 and 6, `main.tex:233, 241`) and
Appendices D.4–D.5 (Theorems 8 and 9, `main.tex:904, 1101`)
of Kanata Oowada and Hideaki Iiduka, *Faster Convergence of Riemannian Stochastic Gradient Descent
with Increasing Batch Size*, `arXiv:2501.18164v6`, proved under standard Lean axioms:

1. **Concrete warm-up schedules (equations (7)–(8), `main.tex:222, 227`)**:
   block-ceiling identities `expGrowthLR_eq_zpow_mul_ceil_of_mem_Ico` and
   `polyGrowthLR_eq_mul_ceil_rpow_of_mem_Ico`, positivity, peak attainment `warmupSchedule_sub_one`
   ($\eta_{T_w - 1} = \eta_{\max}$), and bounds `hwarm_expGrowthLR`, `hwarm_polyGrowthLR`.
2. **Case (iii) — Theorems 5 & 8 (`main.tex:233, 904`)**:
   increasing batch size (`expGrowthBS` and `polyGrowthBS` with exact exponent $c$ via
   `(riemannZeta (c : ℂ)).re` for $a, b_0 > 0, c > 1$, plus floor-exponent $\lfloor c\rfloor$
   variants for $1 \leq \min(a, b_0)$) with general warm-ups and concrete `expGrowthLR` /
   `polyGrowthLR` schedules across all four decay parts (`constLR`, `diminishingLR`,
   `cosineAnnealingDecayFrom`, `polyDecayFrom`).
3. **Case (iv) — Theorems 6 & 9 (`main.tex:241, 1101`)**:
   constant batch size `constBS b` ($b > 0$) with general and concrete `expGrowthLR`/`polyGrowthLR`
   warm-up schedules across all four decay parts on $[T_w, T)$, in both full-horizon (from
   $f(x_0) - f^\star$) and post-warm-up window (from $\mathbb{E}[f(x_{T_w})] - f^\star$) forms.

## Main declarations

* Warm-up schedule API: `expGrowthLR_eq_zpow_mul_ceil_of_mem_Ico`,
  `polyGrowthLR_eq_mul_ceil_rpow_of_mem_Ico`, `expGrowthLR_pos`, `polyGrowthLR_pos`,
  `warmupSchedule_sub_one`, `hwarm_expGrowthLR`, `hwarm_polyGrowthLR`
* Case (iii) (`rsgd_warmup_expGrowthBS_*`, `rsgd_warmup_polyGrowthBS_*`,
  `rsgd_warmup_polyGrowthBS_*_natFloor`): `constLR`, `diminishingLR`,
  `cosineAnnealingDecayFrom`, `polyDecayFrom`; concrete `rsgd_expGrowthLR_expGrowthBS_*`,
  `rsgd_polyGrowthLR_polyGrowthBS_*` (all four decay schedules)
* Case (iv) (`rsgd_warmup_constBS_*`): `constLR`, `diminishingLR`, `cosineAnnealingDecayFrom`,
  `polyDecayFrom`; concrete `rsgd_expGrowthLR_constBS_*`, `rsgd_polyGrowthLR_constBS_*`
  (all four decay schedules)

## Source correspondence

* Section 3.3, eqs. (7)–(8) & `main.tex:232`: `expGrowthLR_eq_zpow_mul_ceil_of_mem_Ico`,
  `polyGrowthLR_eq_mul_ceil_rpow_of_mem_Ico`, `warmupSchedule_sub_one`, `hwarm_expGrowthLR`,
  `hwarm_polyGrowthLR`.
* Theorem 5 (`main.tex:233`) & Theorem 8 (`main.tex:904`):
  `rsgd_warmup_expGrowthBS_*`, `rsgd_warmup_polyGrowthBS_*`, `rsgd_expGrowthLR_expGrowthBS_*`,
  `rsgd_polyGrowthLR_polyGrowthBS_*`.
* Theorem 6 (`main.tex:241`) & Theorem 9 (`main.tex:1101`):
  `rsgd_warmup_constBS_*`, `rsgd_expGrowthLR_constBS_*`, `rsgd_polyGrowthLR_constBS_*`.

## Formalization notes

None for Theorems 5–6 and 8–9 themselves. Note two details in Appendix D.5
(`arXiv:2501.18164v6`): (1) proof displays at lines 1127, 1141, 1155, 1168 write
`f(x_0) - f^\star` without the $T$-independent warm-up variance accumulation over `[0, T_w)`
(relying on the informal comment at line 646 that $(\mathbb{E}[f(x_t)])$ is decreasing), so each
`rsgd_warmup_constBS_*` theorem proves both the rigorous full-horizon bound (with the
$T$-independent warm-up variance term $L_r \eta_{\max}^2 T_w \sigma^2 / b$, establishing Theorem 9
verbatim) and the exact post-warm-up window bound starting from $\mathbb{E}[f(x_{T_w})] - f^\star$;
and (2) line 1168 prints the looser factor $2 L_r (p + 1) \eta_{\max}^2$ in its second term,
implied by our sharper proved coefficient `L_r * (p + 1) * η_max ^ 2`.
-/

public section

open Bundle Finset Function Manifold Metric Real Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Warm-Up Growth Schedule Properties and Reduction Helpers -/

section WarmupScheduleProperties

/-- Block-ceiling identity for `expGrowthLR η₀ δ K'` on `[m * K', (m + 1) * K')` (`0 < K'`). -/
theorem expGrowthLR_eq_zpow_mul_ceil_of_mem_Ico (η₀ δ : ℝ) {K' m t : ℕ} (hK' : 0 < K')
    (ht : t ∈ Finset.Ico (m * K') ((m + 1) * K')) :
    expGrowthLR η₀ δ K' t = η₀ * δ ^ ((m : ℤ) * ⌈(t : ℝ) / (((m + 1) * K' : ℕ) : ℝ)⌉) := by
  rw [expGrowthLR_apply, div_eq_of_mem_Ico ht, mul_ceil_div_eq_of_mem_Ico hK' ht, zpow_natCast]

/-- Block-ceiling identity for `polyGrowthLR s η₀ q K'` on `[m * K', (m + 1) * K')` (`0 < K'`). -/
theorem polyGrowthLR_eq_mul_ceil_rpow_of_mem_Ico (s η₀ q : ℝ) {K' m t : ℕ} (hK' : 0 < K')
    (ht : t ∈ Finset.Ico (m * K') ((m + 1) * K')) :
    polyGrowthLR s η₀ q K' t =
      (s * (((m : ℤ) * ⌈(t : ℝ) / (((m + 1) * K' : ℕ) : ℝ)⌉ : ℤ) : ℝ) + η₀) ^ q := by
  rw [polyGrowthLR_apply, div_eq_of_mem_Ico ht, mul_ceil_div_eq_of_mem_Ico hK' ht, Int.cast_natCast]

/-- Strict positivity of `expGrowthLR η₀ δ K' t` when `0 < η₀` and `0 < δ`. -/
theorem expGrowthLR_pos {η₀ δ : ℝ} (hη₀ : 0 < η₀) (hδ : 0 < δ) (K' t : ℕ) :
    0 < expGrowthLR η₀ δ K' t := by
  rw [expGrowthLR_apply]; exact mul_pos hη₀ (pow_pos hδ _)

/-- Strict positivity of `polyGrowthLR s η₀ q K' t` when `0 ≤ s` and `0 < η₀`. -/
theorem polyGrowthLR_pos {s η₀ : ℝ} (hs : 0 ≤ s) (hη₀ : 0 < η₀) (q : ℝ) (K' t : ℕ) :
    0 < polyGrowthLR s η₀ q K' t := by
  rw [polyGrowthLR_apply]; exact Real.rpow_pos_of_pos (by positivity) q

/-- For `1 ≤ T_w`, `warmupSchedule η_warm η_decay T_w` attains `η_warm (T_w - 1)` at `T_w - 1`. -/
theorem warmupSchedule_sub_one (η_warm η_decay : ℕ → ℝ) {T_w : ℕ} (hTw1 : 1 ≤ T_w) :
    warmupSchedule η_warm η_decay T_w (T_w - 1) = η_warm (T_w - 1) :=
  warmupSchedule_of_lt η_warm η_decay (Nat.sub_lt hTw1 zero_lt_one)

/-- With `η_max := expGrowthLR η₀ δ K' (T_w - 1)`, `expGrowthLR η₀ δ K'` lies in `[0, η_max]` on
`t < T_w` (`0 ≤ η₀`, `1 ≤ δ`). -/
theorem hwarm_expGrowthLR {η₀ δ : ℝ} (hη₀ : 0 ≤ η₀) (hδ : 1 ≤ δ) (K' T_w : ℕ) :
    ∀ t < T_w, 0 ≤ expGrowthLR η₀ δ K' t ∧ expGrowthLR η₀ δ K' t ≤ expGrowthLR η₀ δ K' (T_w - 1) :=
  expGrowthLR_bounds_of_lt hη₀ hδ le_rfl

/-- With `η_max := polyGrowthLR s η₀ q K' (T_w - 1)`, `polyGrowthLR s η₀ q K'` lies in `[0, η_max]`
on `t < T_w` (`0 ≤ s`, `0 ≤ η₀`, `0 ≤ q`). -/
theorem hwarm_polyGrowthLR {s η₀ q : ℝ} (hs : 0 ≤ s) (hη₀ : 0 ≤ η₀) (hq : 0 ≤ q) (K' T_w : ℕ) :
    ∀ t < T_w,
      0 ≤ polyGrowthLR s η₀ q K' t ∧ polyGrowthLR s η₀ q K' t ≤ polyGrowthLR s η₀ q K' (T_w - 1) :=
  polyGrowthLR_bounds_of_lt hs hη₀ hq le_rfl

private lemma two_sub_mul_pos {L_r η_max : ℝ} (hLr : 0 < L_r) (hη_max : η_max < 2 / L_r) :
    0 < 2 - L_r * η_max := by
  have : L_r * η_max < 2 := (lt_div_iff₀' hLr).mp hη_max; linarith

private lemma pos_of_real_le_cast {b_real : ℝ} {b : ℕ} (hpos : 0 < b_real)
    (hle : b_real ≤ (b : ℝ)) : 0 < b :=
  Nat.cast_pos.mp (hpos.trans_le hle)

private lemma sum_sq_mul_inv_cast_le {s : Finset ℕ} {η b_real : ℕ → ℝ} {b : ℕ → ℕ} {η_max : ℝ}
    (hη : ∀ t ∈ s, 0 ≤ η t ∧ η t ≤ η_max)
    (hb_pos : ∀ t ∈ s, 0 < b_real t) (hb_le : ∀ t ∈ s, b_real t ≤ (b t : ℝ)) :
    (∑ t ∈ s, (η t) ^ 2 * (b t : ℝ)⁻¹) ≤ η_max ^ 2 * ∑ t ∈ s, (b_real t)⁻¹ :=
  (sum_sq_mul_le_of_le hη (fun t _ ↦ inv_nonneg.mpr (Nat.cast_nonneg (b t)))).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t ht ↦ inv_anti₀ (hb_pos t ht) (hb_le t ht)) (sq_nonneg η_max))

private lemma underlying_rhs_le_of_bounds {L_r σ f_init f_star η_max S_η S_var S_low S_high : ℝ}
    (hLr : 0 < L_r) (hf : f_star ≤ f_init) (hη_max : η_max < 2 / L_r)
    (hlow_pos : 0 < S_low) (hlow : S_low ≤ S_η) (hhigh : S_var ≤ S_high) (hSh : 0 ≤ S_high) :
    (2 * (f_init - f_star) / (2 - L_r * η_max)) * (1 / S_η) +
        (L_r * σ ^ 2 / (2 - L_r * η_max)) * (S_var / S_η) ≤
      (2 * (f_init - f_star) / (2 - L_r * η_max)) * (1 / S_low) +
        (L_r * σ ^ 2 / (2 - L_r * η_max)) * (S_high / S_low) := by
  have hdenom_pos : 0 < 2 - L_r * η_max := two_sub_mul_pos hLr hη_max
  have h1 : 1 / S_η ≤ 1 / S_low := one_div_le_one_div_of_le hlow_pos hlow
  have h2 : S_var / S_η ≤ S_high / S_low :=
    (div_le_div_of_nonneg_right hhigh (hlow_pos.trans_le hlow).le).trans
      (div_le_div_of_nonneg_left hSh hlow_pos hlow)
  exact add_le_add
    (mul_le_mul_of_nonneg_left h1
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hf)) hdenom_pos.le))
    (mul_le_mul_of_nonneg_left h2
      (div_nonneg (mul_nonneg hLr.le (sq_nonneg σ)) hdenom_pos.le))

end WarmupScheduleProperties

/-! ### 2. Case (iii): Increasing Batch Size; Warm-Up Decaying Learning Rate (Theorems 5 & 8) -/

section CaseIIIWarmupIncreasingBS

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ} {P : PMF (Fin N)} {R : (x : M) → TangentSpace I x → M}
  {f : M → ℝ} {f_comp : Fin N → M → ℝ} {L_r σ f_star : ℝ}

private lemma warmup_increasingBS_master {η_max c_low H_T B_inv : ℝ} (c_pref : ℝ) {T_w T : ℕ}
    {η_warm η_decay b_real : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hTw : T_w < T) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max)
    (hclow_pos : 0 < c_low) (hHT_pos : 0 < H_T)
    (hlow : c_low * H_T ≤ ∑ t ∈ Finset.Ico T_w T, η_decay t)
    (hpref : 1 / ((2 - L_r * η_max) * c_low) = c_pref)
    (hb_pos : ∀ t < T, 0 < b_real t) (hb_le : ∀ t < T, b_real t ≤ (b t : ℝ))
    (hB_nn : 0 ≤ B_inv) (hB : (∑ t ∈ Finset.range T, (b_real t)⁻¹) ≤ B_inv) :
    minExpectedGradNormSq I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ≤
        c_pref * (2 * (f x₀ - f_star) + L_r * η_max ^ 2 * B_inv * σ ^ 2) * (1 / H_T) := by
  let η := warmupSchedule η_warm η_decay T_w
  refine ⟨minExpectedGradNormSq_le_minExpectedGradNormSqFrom P R f f_comp x₀ η b hTw, ?_⟩
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hlow_pos : 0 < c_low * H_T := mul_pos hclow_pos hHT_pos
  have hη_bounds : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max := warmupSchedule_bounds hwarm hdecay
  have hlow' : c_low * H_T ≤ ∑ t ∈ Finset.Ico T_w T, η t := by
    dsimp only [η]; rwa [sum_Ico_warmupSchedule]
  have hhigh : (∑ t ∈ Finset.range T, (η t) ^ 2 * (b t : ℝ)⁻¹) ≤ η_max ^ 2 * B_inv :=
    (sum_sq_mul_inv_cast_le (fun t ht ↦ hη_bounds t (Finset.mem_range.mp ht))
      (fun t ht ↦ hb_pos t (Finset.mem_range.mp ht))
      (fun t ht ↦ hb_le t (Finset.mem_range.mp ht))).trans
      (mul_le_mul_of_nonneg_left hB (sq_nonneg η_max))
  have hbase := rsgd_underlying_analysis_from_full hsm hest hstar x₀ η b hTw hη_max hη_bounds
    (hlow_pos.trans_le hlow') (fun t ht ↦ pos_of_real_le_cast (hb_pos t ht) (hb_le t ht))
  refine hbase.trans ((underlying_rhs_le_of_bounds hsm.pos (hstar x₀) hη_max hlow_pos hlow' hhigh
    (mul_nonneg (sq_nonneg η_max) hB_nn)).trans_eq ?_)
  rw [← hpref]; field_simp [hdenom.ne', hclow_pos.ne', hHT_pos.ne']

private lemma warmup_expGrowthBS_master {η_max c_low H_T b₀ γ : ℝ} (c_pref : ℝ) {K T_w T : ℕ}
    {η_warm η_decay : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw : T_w < T) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max)
    (hclow_pos : 0 < c_low) (hHT_pos : 0 < H_T)
    (hlow : c_low * H_T ≤ ∑ t ∈ Finset.Ico T_w T, η_decay t)
    (hpref : 1 / ((2 - L_r * η_max) * c_low) = c_pref)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ≤
        c_pref * (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / H_T) := by
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hm := warmup_increasingBS_master c_pref hsm hest hstar x₀ hTw hη_max hwarm hdecay hclow_pos
    hHT_pos hlow hpref (fun t _ ↦ expGrowthBS_pos hb₀ (zero_lt_one.trans hγ) K t) hb
    (by positivity) (sum_range_inv_expGrowthBS_le hb₀ hγ hK T)
  refine ⟨hm.1, hm.2.trans_eq ?_⟩
  congr 1; congr 1; field_simp [hb₀.ne', hγ_sub.ne']

private lemma warmup_polyGrowthBS_master {η_max c_low H_T a b₀ c : ℝ} (c_pref : ℝ) {K T_w T : ℕ}
    {η_warm η_decay : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw : T_w < T) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max)
    (hclow_pos : 0 < c_low) (hHT_pos : 0 < H_T)
    (hlow : c_low * H_T ≤ ∑ t ∈ Finset.Ico T_w T, η_decay t)
    (hpref : 1 / ((2 - L_r * η_max) * c_low) = c_pref)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ≤
        c_pref *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / H_T) := by
  have hzeta := re_riemannZeta_pos hc
  have hrpow := Real.rpow_pos_of_pos (lt_min ha hb₀) c
  have hm := warmup_increasingBS_master c_pref hsm hest hstar x₀ hTw hη_max hwarm hdecay hclow_pos
    hHT_pos hlow hpref (fun t _ ↦ polyGrowthBS_pos ha.le hb₀ c K t) hb (by positivity)
    (sum_range_inv_polyGrowthBS_le ha hb₀ hc hK T)
  exact ⟨hm.1, hm.2.trans_eq (by ring)⟩

private lemma warmup_polyGrowthBS_natFloor_master {η_max c_low H_T a b₀ c : ℝ} (c_pref : ℝ)
    {K T_w T : ℕ} {η_warm η_decay : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K)
    (hTw : T_w < T) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max)
    (hclow_pos : 0 < c_low) (hHT_pos : 0 < H_T)
    (hlow : c_low * H_T ≤ ∑ t ∈ Finset.Ico T_w T, η_decay t)
    (hpref : 1 / ((2 - L_r * η_max) * c_low) = c_pref)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ (warmupSchedule η_warm η_decay T_w) b T_w T ≤
        c_pref *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ ⌊c⌋₊) *
          (1 / H_T) := by
  have hamin_pos : 0 < min a b₀ := zero_lt_one.trans_le hamin1
  have hzeta := re_riemannZeta_pos hc
  have hm := warmup_increasingBS_master c_pref hsm hest hstar x₀ hTw hη_max hwarm hdecay hclow_pos
    hHT_pos hlow hpref
    (fun t _ ↦ polyGrowthBS_pos (hamin_pos.trans_le (min_le_left a b₀)).le
      (hamin_pos.trans_le (min_le_right a b₀)) c K t)
    hb (by positivity) (sum_range_inv_polyGrowthBS_le_natFloor hamin1 hc hK T)
  exact ⟨hm.1, hm.2.trans_eq (by ring)⟩

/-! #### 2.1 Exponential Growth Batch Size with General Warm-Up Schedule -/

/-- **RSGD Warm-Up Convergence (Exponential Growth BS + Warm-Up + Constant Decay)**. -/
theorem rsgd_warmup_expGrowthBS_constLR {η_max b₀ γ : ℝ} {K T_w T : ℕ} {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (constLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        (1 / ((2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  warmup_expGrowthBS_master _ hsm hest hstar x₀ hb₀ hγ hK hTw hη_max hwarm
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw))
    (sum_Ico_constLR η_max T_w T).symm.le rfl hb

/-- **RSGD Warm-Up Convergence (Exponential Growth BS + Warm-Up + Diminishing Decay)**. -/
theorem rsgd_warmup_expGrowthBS_diminishingLR {η_max b₀ γ : ℝ} {K T_w T : ℕ} {η_warm : ℕ → ℝ}
    {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (diminishingLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        (1 / (2 * (2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  warmup_expGrowthBS_master _ hsm hest hstar x₀ hb₀ hγ hK hTw hη_max hwarm
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) (by positivity)
    (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith [Nat.cast_lt (α := ℝ).mpr hTw])))
    (le_sum_Ico_diminishingLR hη_pos.le hTw.le) (by congr 1; ring) hb

/-- **RSGD Warm-Up Convergence (Exponential Growth BS + Warm-Up + Cosine Annealing Decay)**. -/
theorem rsgd_warmup_expGrowthBS_cosineAnnealingDecayFrom {η_min η_max b₀ γ : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max)
    (hη_max : η_max < 2 / L_r) (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / ((T - T_w : ℕ) : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hsum_pos : 0 < η_max + η_min := by linarith
  exact warmup_expGrowthBS_master _ hsm hest hstar x₀ hb₀ hγ hK hTw hη_max hwarm
    (fun t _ ↦ cosineAnnealingDecayFrom_bounds hmin hη T_w T t) (by positivity)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)) (le_sum_Ico_cosineAnnealingDecayFrom hη T_w T)
    (by field_simp [hdenom.ne', hsum_pos.ne']) hb

/-- **RSGD Warm-Up Convergence (Exponential Growth BS + Warm-Up + Polynomial Decay)**. -/
theorem rsgd_warmup_expGrowthBS_polyDecayFrom {η_min η_max p b₀ γ : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max)
    (hη_max : η_max < 2 / L_r) (hp : 0 ≤ p) (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (polyDecayFrom η_min η_max p T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / ((T - T_w : ℕ) : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  exact warmup_expGrowthBS_master _ hsm hest hstar x₀ hb₀ hγ hK hTw hη_max hwarm
    (fun _ ht ↦ polyDecayFrom_bounds hmin hη hp T_w (Finset.mem_Ico.mp ht).2.le) (by positivity)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)) (le_sum_Ico_polyDecayFrom hη hp T_w T)
    (by field_simp [hdenom.ne', hp1.ne', hηp_pos.ne']) hb

/-! #### 2.2 Polynomial Growth Batch Size (Exact Exponent `c` and Floor Exponent `⌊c⌋₊`) -/

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Constant Decay, exact `c`)**. -/
theorem rsgd_warmup_polyGrowthBS_constLR {η_max a b₀ c : ℝ} {K T_w T : ℕ} {η_warm : ℕ → ℝ}
    {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (constLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        (1 / ((2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  warmup_polyGrowthBS_master _ hsm hest hstar x₀ ha hb₀ hc hK hTw hη_max hwarm
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw))
    (sum_Ico_constLR η_max T_w T).symm.le rfl hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Diminishing Decay, exact `c`)**. -/
theorem rsgd_warmup_polyGrowthBS_diminishingLR {η_max a b₀ c : ℝ} {K T_w T : ℕ} {η_warm : ℕ → ℝ}
    {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (diminishingLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        (1 / (2 * (2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  warmup_polyGrowthBS_master _ hsm hest hstar x₀ ha hb₀ hc hK hTw hη_max hwarm
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) (by positivity)
    (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith [Nat.cast_lt (α := ℝ).mpr hTw])))
    (le_sum_Ico_diminishingLR hη_pos.le hTw.le) (by congr 1; ring) hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Cosine Decay, exact `c`)**. -/
theorem rsgd_warmup_polyGrowthBS_cosineAnnealingDecayFrom {η_min η_max a b₀ c : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max)
    (hη_max : η_max < 2 / L_r) (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / ((T - T_w : ℕ) : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hsum_pos : 0 < η_max + η_min := by linarith
  exact warmup_polyGrowthBS_master _ hsm hest hstar x₀ ha hb₀ hc hK hTw hη_max hwarm
    (fun t _ ↦ cosineAnnealingDecayFrom_bounds hmin hη T_w T t) (by positivity)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)) (le_sum_Ico_cosineAnnealingDecayFrom hη T_w T)
    (by field_simp [hdenom.ne', hsum_pos.ne']) hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Polynomial Decay, exact `c`)**. -/
theorem rsgd_warmup_polyGrowthBS_polyDecayFrom {η_min η_max p a b₀ c : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max)
    (hη_max : η_max < 2 / L_r) (hp : 0 ≤ p) (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η := warmupSchedule η_warm (polyDecayFrom η_min η_max p T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
        ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / ((T - T_w : ℕ) : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  exact warmup_polyGrowthBS_master _ hsm hest hstar x₀ ha hb₀ hc hK hTw hη_max hwarm
    (fun _ ht ↦ polyDecayFrom_bounds hmin hη hp T_w (Finset.mem_Ico.mp ht).2.le) (by positivity)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)) (le_sum_Ico_polyDecayFrom hη hp T_w T)
    (by field_simp [hdenom.ne', hp1.ne', hηp_pos.ne']) hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Constant Decay, floor `⌊c⌋₊`)**. -/
theorem rsgd_warmup_polyGrowthBS_constLR_natFloor {η_max a b₀ c : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K)
    (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_fl := warmupSchedule η_warm (constLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η_fl b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ≤
        (1 / ((2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ ⌊c⌋₊) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  warmup_polyGrowthBS_natFloor_master _ hsm hest hstar x₀ hamin1 hc hK hTw hη_max hwarm
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw))
    (sum_Ico_constLR η_max T_w T).symm.le rfl hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Diminishing Decay, floor
`⌊c⌋₊`)**. -/
theorem rsgd_warmup_polyGrowthBS_diminishingLR_natFloor {η_max a b₀ c : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K)
    (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_fl := warmupSchedule η_warm (diminishingLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η_fl b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ≤
        (1 / (2 * (2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ ⌊c⌋₊) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  warmup_polyGrowthBS_natFloor_master _ hsm hest hstar x₀ hamin1 hc hK hTw hη_max hwarm
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) (by positivity)
    (sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith [Nat.cast_lt (α := ℝ).mpr hTw])))
    (le_sum_Ico_diminishingLR hη_pos.le hTw.le) (by congr 1; ring) hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Cosine Decay, floor `⌊c⌋₊`)**. -/
theorem rsgd_warmup_polyGrowthBS_cosineAnnealingDecayFrom_natFloor {η_min η_max a b₀ c : ℝ}
    {K T_w T : ℕ} {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K)
    (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max)
    (hη_max : η_max < 2 / L_r) (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_fl := warmupSchedule η_warm (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η_fl b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ≤
        (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ ⌊c⌋₊) *
          (1 / ((T - T_w : ℕ) : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hsum_pos : 0 < η_max + η_min := by linarith
  exact warmup_polyGrowthBS_natFloor_master _ hsm hest hstar x₀ hamin1 hc hK hTw hη_max hwarm
    (fun t _ ↦ cosineAnnealingDecayFrom_bounds hmin hη T_w T t) (by positivity)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)) (le_sum_Ico_cosineAnnealingDecayFrom hη T_w T)
    (by field_simp [hdenom.ne', hsum_pos.ne']) hb

/-- **RSGD Warm-Up Convergence (Polynomial Growth BS + Warm-Up + Polynomial Decay, floor
`⌊c⌋₊`)**. -/
theorem rsgd_warmup_polyGrowthBS_polyDecayFrom_natFloor {η_min η_max p a b₀ c : ℝ} {K T_w T : ℕ}
    {η_warm : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K)
    (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max)
    (hη_max : η_max < 2 / L_r) (hp : 0 ≤ p) (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_fl := warmupSchedule η_warm (polyDecayFrom η_min η_max p T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η_fl b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_fl b T_w T ≤
        ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ ⌊c⌋₊) *
          (1 / ((T - T_w : ℕ) : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  exact warmup_polyGrowthBS_natFloor_master _ hsm hest hstar x₀ hamin1 hc hK hTw hη_max hwarm
    (fun _ ht ↦ polyDecayFrom_bounds hmin hη hp T_w (Finset.mem_Ico.mp ht).2.le) (by positivity)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)) (le_sum_Ico_polyDecayFrom hη hp T_w T)
    (by field_simp [hdenom.ne', hp1.ne', hηp_pos.ne']) hb

/-! #### 2.3 Concrete `expGrowthLR` and `polyGrowthLR` Instantiations (`η_max = η_{T_w - 1}`) -/

/-- Concrete Case (iii) specialization with `expGrowthLR η₀ δ K'`, `expGrowthBS`, and `constLR`
(`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_expGrowthBS_constLR {η₀ δ b₀ γ : ℝ} {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ)
    (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K') (constLR η_max) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ≤
        (1 / ((2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  ⟨warmupSchedule_sub_one _ _ hTw1, rsgd_warmup_expGrowthBS_constLR hsm hest hstar x₀ hb₀ hγ hK
    hTw (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max
    (hwarm_expGrowthLR hη₀.le hδ K' T_w) hb⟩

/-- Concrete Case (iii) specialization with `expGrowthLR η₀ δ K'`, `expGrowthBS`, and
`diminishingLR` (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_expGrowthBS_diminishingLR {η₀ δ b₀ γ : ℝ} {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ)
    (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K') (diminishingLR η_max) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ≤
        (1 / (2 * (2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  ⟨warmupSchedule_sub_one _ _ hTw1, rsgd_warmup_expGrowthBS_diminishingLR hsm hest hstar x₀ hb₀ hγ
    hK hTw (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max
    (hwarm_expGrowthLR hη₀.le hδ K' T_w) hb⟩

/-- Concrete Case (iii) specialization with `polyGrowthLR s η₀ q K'`, `polyGrowthBS`, and
`constLR` (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_polyGrowthBS_constLR {s η₀ q a b₀ c : ℝ} {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K') (constLR η_max) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ≤
        (1 / ((2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  ⟨warmupSchedule_sub_one _ _ hTw1, rsgd_warmup_polyGrowthBS_constLR hsm hest hstar x₀ ha hb₀ hc
    hK hTw (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max
    (hwarm_polyGrowthLR hs hη₀.le hq K' T_w) hb⟩

/-- Concrete Case (iii) specialization with `polyGrowthLR s η₀ q K'`, `polyGrowthBS`, and
`diminishingLR` (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_polyGrowthBS_diminishingLR {s η₀ q a b₀ c : ℝ} {K' K T_w T : ℕ}
    {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K') (diminishingLR η_max) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ≤
        (1 / (2 * (2 - L_r * η_max) * η_max)) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  ⟨warmupSchedule_sub_one _ _ hTw1, rsgd_warmup_polyGrowthBS_diminishingLR hsm hest hstar x₀ ha
    hb₀ hc hK hTw (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max
    (hwarm_polyGrowthLR hs hη₀.le hq K' T_w) hb⟩

/-- Concrete Case (iii) specialization with `expGrowthLR η₀ δ K'`, `expGrowthBS`, and
`cosineAnnealingDecayFrom` (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_expGrowthBS_cosineAnnealingDecayFrom {η_min η₀ δ b₀ γ : ℝ}
    {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ)
    (hη : η_min ≤ expGrowthLR η₀ δ K' (T_w - 1))
    (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K')
      (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ≤
        (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  ⟨warmupSchedule_sub_one _ _ hTw1,
    rsgd_warmup_expGrowthBS_cosineAnnealingDecayFrom hsm hest hstar x₀ hb₀ hγ hK hTw hmin hη
      (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max
      (hwarm_expGrowthLR hη₀.le hδ K' T_w) hb⟩

/-- Concrete Case (iii) specialization with `expGrowthLR η₀ δ K'`, `expGrowthBS`, and
`polyDecayFrom` (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_expGrowthBS_polyDecayFrom {η_min p η₀ δ b₀ γ : ℝ}
    {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K)
    (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ)
    (hη : η_min ≤ expGrowthLR η₀ δ K' (T_w - 1))
    (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r) (hp : 0 ≤ p)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K') (polyDecayFrom η_min η_max p T_w T) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp b T_w T ≤
        ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  ⟨warmupSchedule_sub_one _ _ hTw1,
    rsgd_warmup_expGrowthBS_polyDecayFrom hsm hest hstar x₀ hb₀ hγ hK hTw hmin hη
      (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max hp
      (hwarm_expGrowthLR hη₀.le hδ K' T_w) hb⟩

/-- Concrete Case (iii) specialization with `polyGrowthLR s η₀ q K'`, `polyGrowthBS`, and
`cosineAnnealingDecayFrom` (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_polyGrowthBS_cosineAnnealingDecayFrom {η_min s η₀ q a b₀ c : ℝ}
    {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hmin : 0 ≤ η_min)
    (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη : η_min ≤ polyGrowthLR s η₀ q K' (T_w - 1))
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K')
      (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ≤
        (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  ⟨warmupSchedule_sub_one _ _ hTw1,
    rsgd_warmup_polyGrowthBS_cosineAnnealingDecayFrom hsm hest hstar x₀ ha hb₀ hc hK hTw hmin hη
      (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max (hwarm_polyGrowthLR hs hη₀.le hq K' T_w)
      hb⟩

/-- Concrete Case (iii) specialization with `polyGrowthLR s η₀ q K'`, `polyGrowthBS`, and
`polyDecayFrom` (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_polyGrowthBS_polyDecayFrom {η_min p s η₀ q a b₀ c : ℝ}
    {K' K T_w T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c)
    (hK : 0 < K) (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hmin : 0 ≤ η_min)
    (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη : η_min ≤ polyGrowthLR s η₀ q K' (T_w - 1))
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r) (hp : 0 ≤ p)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K') (polyDecayFrom η_min η_max p T_w T) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly b T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly b T_w T ≤
        ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (2 * (f x₀ - f_star) +
            (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
          (1 / ((T - T_w : ℕ) : ℝ)) :=
  ⟨warmupSchedule_sub_one _ _ hTw1,
    rsgd_warmup_polyGrowthBS_polyDecayFrom hsm hest hstar x₀ ha hb₀ hc hK hTw hmin hη
      (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max hp
      (hwarm_polyGrowthLR hs hη₀.le hq K' T_w) hb⟩

end CaseIIIWarmupIncreasingBS

/-! ### 3. Case (iv): Constant Batch Size; Warm-Up Decaying Learning Rate (Theorems 6 & 9) -/

section CaseIVWarmupConstantBS

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ} {P : PMF (Fin N)} {R : (x : M) → TangentSpace I x → M}
  {f : M → ℝ} {f_comp : Fin N → M → ℝ} {L_r σ f_star : ℝ}

private lemma warmup_constBS_master {η_max S_low S_Ico_sq : ℝ} {b T_w T : ℕ}
    {η_warm η_decay : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hTw : T_w < T) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max)
    (hlow_pos : 0 < S_low) (hlow : S_low ≤ ∑ t ∈ Finset.Ico T_w T, η_decay t)
    (hIco_nn : 0 ≤ S_Ico_sq) (hIco_sq : (∑ t ∈ Finset.Ico T_w T, (η_decay t) ^ 2) ≤ S_Ico_sq) :
    let η := warmupSchedule η_warm η_decay T_w
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (2 * (f x₀ - f_star) / (2 - L_r * η_max)) * (1 / S_low) +
          (L_r * σ ^ 2 / (2 - L_r * η_max)) *
            (((η_max ^ 2 * (T_w : ℝ) + S_Ico_sq) * (b : ℝ)⁻¹) / S_low) ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (2 * (rsgdExpect I P R f_comp x₀ η (constBS b) T_w f - f_star) / (2 - L_r * η_max)) *
            (1 / S_low) +
          (L_r * σ ^ 2 / (2 - L_r * η_max)) * ((S_Ico_sq * (b : ℝ)⁻¹) / S_low) := by
  let η := warmupSchedule η_warm η_decay T_w
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hη_bounds : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max := warmupSchedule_bounds hwarm hdecay
  have hlow' : S_low ≤ ∑ t ∈ Finset.Ico T_w T, η t := by
    dsimp only [η]; rwa [sum_Ico_warmupSchedule]
  have hIco_wt : (∑ t ∈ Finset.Ico T_w T, (η t) ^ 2 * ((constBS b t : ℕ) : ℝ)⁻¹) ≤
      S_Ico_sq * (b : ℝ)⁻¹ := by
    dsimp only [η]; rw [sum_Ico_warmupSchedule_sq_mul]
    simp only [constBS_apply, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hIco_sq (inv_nonneg.mpr hb_pos.le)
  refine ⟨minExpectedGradNormSq_le_minExpectedGradNormSqFrom P R f f_comp x₀ η (constBS b) hTw,
    ?_, ?_⟩
  · have hwarm_wt : (∑ t ∈ Finset.range T_w, (η t) ^ 2 * ((constBS b t : ℕ) : ℝ)⁻¹) ≤
        η_max ^ 2 * (T_w : ℝ) * (b : ℝ)⁻¹ := by
      refine (sum_sq_mul_le_of_le (s := Finset.range T_w)
        (fun t ht ↦ hη_bounds t ((Finset.mem_range.mp ht).trans hTw))
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
      simp only [constBS_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have hrange_wt : (∑ t ∈ Finset.range T, (η t) ^ 2 * ((constBS b t : ℕ) : ℝ)⁻¹) ≤
        (η_max ^ 2 * (T_w : ℝ) + S_Ico_sq) * (b : ℝ)⁻¹ := by
      rw [← Finset.sum_range_add_sum_Ico _ hTw.le]; linarith
    exact (rsgd_underlying_analysis_from_full hsm hest hstar x₀ η (constBS b) hTw hη_max hη_bounds
      (hlow_pos.trans_le hlow') (fun _ _ ↦ by simpa only [constBS_apply] using hb)).trans
      (underlying_rhs_le_of_bounds hsm.pos (hstar x₀) hη_max hlow_pos hlow' hrange_wt
        (by positivity))
  · have hf_Tw : f_star ≤ rsgdExpect I P R f_comp x₀ η (constBS b) T_w f :=
      le_rsgdExpect_of_forall_le I P R f_comp x₀ η (constBS b) T_w hstar
    exact (rsgd_underlying_analysis_from_window hsm hest hstar x₀ η (constBS b) hTw hη_max
      (fun t ht ↦ hη_bounds t (Finset.mem_Ico.mp ht).2) (hlow_pos.trans_le hlow')
      (fun _ _ ↦ by simpa only [constBS_apply] using hb)).trans
      (underlying_rhs_le_of_bounds hsm.pos hf_Tw hη_max hlow_pos hlow' hIco_wt (by positivity))

private lemma warmup_constBS_linear_master {η_max S_coeff : ℝ} (c_pref c_var : ℝ) {b T_w T : ℕ}
    {η_warm η_decay : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hTw : T_w < T) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max)
    (hdecay : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η_decay t ∧ η_decay t ≤ η_max)
    (hS_pos : 0 < S_coeff)
    (hlow_decay : S_coeff * ((T - T_w : ℕ) : ℝ) ≤ ∑ t ∈ Finset.Ico T_w T, η_decay t)
    (hsq_decay : (∑ t ∈ Finset.Ico T_w T, (η_decay t) ^ 2) ≤ η_max ^ 2 * ((T - T_w : ℕ) : ℝ))
    (hpref : 1 / ((2 - L_r * η_max) * S_coeff) = c_pref)
    (hvar : L_r * η_max ^ 2 / ((2 - L_r * η_max) * S_coeff) = c_var) :
    let η := warmupSchedule η_warm η_decay T_w
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        c_pref * (2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) *
          (1 / ((T - T_w : ℕ) : ℝ)) + c_var * (σ ^ 2 / (b : ℝ)) ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        c_pref * (2 * (rsgdExpect I P R f_comp x₀ η (constBS b) T_w f - f_star)) *
          (1 / ((T - T_w : ℕ) : ℝ)) + c_var * (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdiff_pos : (0 : ℝ) < ((T - T_w : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTw)
  have hm := warmup_constBS_master hsm hest hstar x₀ hb hTw hη_max hwarm hdecay
    (mul_pos hS_pos hdiff_pos) hlow_decay (by positivity) hsq_decay
  rw [← hpref, ← hvar]
  refine ⟨hm.1, hm.2.1.trans_eq ?_, hm.2.2.trans_eq ?_⟩
  · field_simp [hdenom.ne', hS_pos.ne', hdiff_pos.ne', hb_pos.ne']; ring
  · field_simp [hdenom.ne', hS_pos.ne', hdiff_pos.ne', hb_pos.ne']

/-! #### 3.1 Constant Batch Size with General Warm-Up Schedule -/

/-- **RSGD Warm-Up Convergence (Constant BS + Warm-Up + Constant Decay)** (full-horizon &
window). -/
theorem rsgd_warmup_constBS_constLR {η_max : ℝ} {b T_w T : ℕ} {η_warm : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max) :
    let η := warmupSchedule η_warm (constLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        ((2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) /
          ((2 - L_r * η_max) * η_max)) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * η_max / (2 - L_r * η_max)) * (σ ^ 2 / (b : ℝ)) ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (2 * (rsgdExpect I P R f_comp x₀ η (constBS b) T_w f - f_star) /
          ((2 - L_r * η_max) * η_max)) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * η_max / (2 - L_r * η_max)) * (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hm := warmup_constBS_linear_master
    (1 / ((2 - L_r * η_max) * η_max)) (L_r * η_max / (2 - L_r * η_max))
    hsm hest hstar x₀ hb hTw hη_max hwarm (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos
    (sum_Ico_constLR η_max T_w T).symm.le (sum_Ico_constLR_sq η_max T_w T).le rfl
    (by field_simp [hdenom.ne', hη_pos.ne'])
  exact ⟨hm.1, hm.2.1.trans_eq (by ring), hm.2.2.trans_eq (by ring)⟩

/-- **RSGD Warm-Up Convergence (Constant BS + Warm-Up + Diminishing Decay)** (full-horizon &
window). -/
theorem rsgd_warmup_constBS_diminishingLR {η_max : ℝ} {b T_w T : ℕ} {η_warm : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max) :
    let η := warmupSchedule η_warm (diminishingLR η_max) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (((2 * (f x₀ - f_star) + L_r * η_max ^ 2 * ((T_w : ℝ) + 1) * σ ^ 2 / (b : ℝ)) /
            (2 * (2 - L_r * η_max) * η_max)) +
          (L_r * η_max / (2 * (2 - L_r * η_max))) * (σ ^ 2 / (b : ℝ)) *
            Real.log ((T : ℝ) / (T_w : ℝ))) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        ((rsgdExpect I P R f_comp x₀ η (constBS b) T_w f - f_star) /
          ((2 - L_r * η_max) * η_max)) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) +
        (L_r * η_max / (2 * (2 - L_r * η_max))) * (σ ^ 2 / (b : ℝ)) *
          ((1 + Real.log ((T : ℝ) / (T_w : ℝ))) /
            (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) / (T_w : ℝ)) :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hTw.le))
  have hrad_pos : 0 < Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith [Nat.cast_lt (α := ℝ).mpr hTw]))
  have hm := warmup_constBS_master hsm hest hstar x₀ hb hTw hη_max hwarm
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) (by positivity)
    (le_sum_Ico_diminishingLR hη_pos.le hTw.le) (by positivity)
    (sum_Ico_diminishingLR_sq_le η_max hTw1 hTw.le)
  refine ⟨hm.1, hm.2.1.trans_eq ?_, hm.2.2.trans_eq ?_⟩
  · field_simp [hdenom.ne', hη_pos.ne', hrad_pos.ne', hb_pos.ne']; ring
  · field_simp [hdenom.ne', hη_pos.ne', hrad_pos.ne', hb_pos.ne']

/-- **RSGD Warm-Up Convergence (Constant BS + Warm-Up + Cosine Decay)** (full-horizon & window). -/
theorem rsgd_warmup_constBS_cosineAnnealingDecayFrom {η_min η_max : ℝ} {b T_w T : ℕ}
    {η_warm : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max) :
    let η := warmupSchedule η_warm (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        ((4 * (f x₀ - f_star) + 2 * L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) /
          ((2 - L_r * η_max) * (η_max + η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))) * (σ ^ 2 / (b : ℝ)) ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (4 * (rsgdExpect I P R f_comp x₀ η (constBS b) T_w f - f_star) /
          ((2 - L_r * η_max) * (η_max + η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))) * (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hsum_pos : 0 < η_max + η_min := by linarith
  have hm := warmup_constBS_linear_master
    (2 / ((2 - L_r * η_max) * (η_max + η_min)))
    (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min)))
    hsm hest hstar x₀ hb hTw hη_max hwarm
    (fun t _ ↦ cosineAnnealingDecayFrom_bounds hmin hη T_w T t) (by positivity)
    (le_sum_Ico_cosineAnnealingDecayFrom hη T_w T)
    (sum_Ico_cosineAnnealingDecayFrom_sq_le hmin hη T_w T)
    (by field_simp [hdenom.ne', hsum_pos.ne']) (by field_simp [hdenom.ne', hsum_pos.ne'])
  exact ⟨hm.1, hm.2.1.trans_eq (by ring), hm.2.2.trans_eq (by ring)⟩

/-- **RSGD Warm-Up Convergence (Constant BS + Warm-Up + Polynomial Decay)** (full-horizon &
window). -/
theorem rsgd_warmup_constBS_polyDecayFrom {η_min η_max p : ℝ} {b T_w T : ℕ} {η_warm : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hTw : T_w < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) (hp : 0 ≤ p)
    (hwarm : ∀ t < T_w, 0 ≤ η_warm t ∧ η_warm t ≤ η_max) :
    let η := warmupSchedule η_warm (polyDecayFrom η_min η_max p T_w T) T_w
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (((p + 1) * (2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ))) /
          ((2 - L_r * η_max) * (η_max + p * η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (σ ^ 2 / (b : ℝ)) ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η (constBS b) T_w T ≤
        (2 * (rsgdExpect I P R f_comp x₀ η (constBS b) T_w f - f_star) * (p + 1) /
          ((2 - L_r * η_max) * (η_max + p * η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  have hm := warmup_constBS_linear_master
    ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min)))
    (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min)))
    hsm hest hstar x₀ hb hTw hη_max hwarm
    (fun _ ht ↦ polyDecayFrom_bounds hmin hη hp T_w (Finset.mem_Ico.mp ht).2.le) (by positivity)
    (le_sum_Ico_polyDecayFrom hη hp T_w T) (sum_Ico_polyDecayFrom_sq_le hmin hη hp T_w T)
    (by field_simp [hdenom.ne', hp1.ne', hηp_pos.ne'])
    (by field_simp [hdenom.ne', hp1.ne', hηp_pos.ne'])
  exact ⟨hm.1, hm.2.1.trans_eq (by ring), hm.2.2.trans_eq (by ring)⟩

/-! #### 3.2 Concrete `expGrowthLR` and `polyGrowthLR` Instantiations for Constant BS -/

/-- Concrete Case (iv) specialization for `constBS b` with `expGrowthLR η₀ δ K'` warm-up and
`constLR` decay (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_constBS_constLR {η₀ δ : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hη₀ : 0 < η₀) (hδ : 1 ≤ δ) (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K') (constLR η_max) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ≤
        ((2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) /
          ((2 - L_r * η_max) * η_max)) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * η_max / (2 - L_r * η_max)) * (σ ^ 2 / (b : ℝ)) :=
  have h := rsgd_warmup_constBS_constLR hsm hest hstar x₀ hb hTw
    (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max
    (hwarm_expGrowthLR hη₀.le hδ K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `expGrowthLR η₀ δ K'` warm-up and
`diminishingLR` decay (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_constBS_diminishingLR {η₀ δ : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hη₀ : 0 < η₀) (hδ : 1 ≤ δ) (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K') (diminishingLR η_max) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ≤
        (((2 * (f x₀ - f_star) + L_r * η_max ^ 2 * ((T_w : ℝ) + 1) * σ ^ 2 / (b : ℝ)) /
            (2 * (2 - L_r * η_max) * η_max)) +
          (L_r * η_max / (2 * (2 - L_r * η_max))) * (σ ^ 2 / (b : ℝ)) *
            Real.log ((T : ℝ) / (T_w : ℝ))) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  have h := rsgd_warmup_constBS_diminishingLR hsm hest hstar x₀ hb hTw1 hTw
    (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max
    (hwarm_expGrowthLR hη₀.le hδ K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `polyGrowthLR s η₀ q K'` warm-up and
`constLR` decay (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_constBS_constLR {s η₀ q : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K') (constLR η_max) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ≤
        ((2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) /
          ((2 - L_r * η_max) * η_max)) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * η_max / (2 - L_r * η_max)) * (σ ^ 2 / (b : ℝ)) :=
  have h := rsgd_warmup_constBS_constLR hsm hest hstar x₀ hb hTw
    (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max (hwarm_polyGrowthLR hs hη₀.le hq K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `polyGrowthLR s η₀ q K'` warm-up and
`diminishingLR` decay (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_constBS_diminishingLR {s η₀ q : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K') (diminishingLR η_max) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ≤
        (((2 * (f x₀ - f_star) + L_r * η_max ^ 2 * ((T_w : ℝ) + 1) * σ ^ 2 / (b : ℝ)) /
            (2 * (2 - L_r * η_max) * η_max)) +
          (L_r * η_max / (2 * (2 - L_r * η_max))) * (σ ^ 2 / (b : ℝ)) *
            Real.log ((T : ℝ) / (T_w : ℝ))) *
          (1 / (Real.sqrt ((T : ℝ) + 1) - Real.sqrt ((T_w : ℝ) + 1))) :=
  have h := rsgd_warmup_constBS_diminishingLR hsm hest hstar x₀ hb hTw1 hTw
    (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max (hwarm_polyGrowthLR hs hη₀.le hq K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `expGrowthLR η₀ δ K'` warm-up and
`cosineAnnealingDecayFrom` decay (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_constBS_cosineAnnealingDecayFrom {η_min η₀ δ : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hmin : 0 ≤ η_min) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ)
    (hη : η_min ≤ expGrowthLR η₀ δ K' (T_w - 1))
    (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K')
      (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ≤
        ((4 * (f x₀ - f_star) + 2 * L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) /
          ((2 - L_r * η_max) * (η_max + η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))) * (σ ^ 2 / (b : ℝ)) :=
  have h := rsgd_warmup_constBS_cosineAnnealingDecayFrom hsm hest hstar x₀ hb hTw hmin hη
    (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max
    (hwarm_expGrowthLR hη₀.le hδ K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `expGrowthLR η₀ δ K'` warm-up and
`polyDecayFrom` decay (`η_max = expGrowthLR η₀ δ K' (T_w - 1)`). -/
theorem rsgd_expGrowthLR_constBS_polyDecayFrom {η_min p η₀ δ : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hmin : 0 ≤ η_min) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ)
    (hη : η_min ≤ expGrowthLR η₀ δ K' (T_w - 1))
    (hη_max : expGrowthLR η₀ δ K' (T_w - 1) < 2 / L_r) (hp : 0 ≤ p) :
    let η_max := expGrowthLR η₀ δ K' (T_w - 1)
    let η_exp := warmupSchedule (expGrowthLR η₀ δ K') (polyDecayFrom η_min η_max p T_w T) T_w
    η_exp (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_exp (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_exp (constBS b) T_w T ≤
        (((p + 1) * (2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ))) /
          ((2 - L_r * η_max) * (η_max + p * η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (σ ^ 2 / (b : ℝ)) :=
  have h := rsgd_warmup_constBS_polyDecayFrom hsm hest hstar x₀ hb hTw hmin hη
    (expGrowthLR_pos hη₀ (zero_lt_one.trans_le hδ) K' (T_w - 1)) hη_max hp
    (hwarm_expGrowthLR hη₀.le hδ K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `polyGrowthLR s η₀ q K'` warm-up and
`cosineAnnealingDecayFrom` decay (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_constBS_cosineAnnealingDecayFrom {η_min s η₀ q : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hmin : 0 ≤ η_min) (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη : η_min ≤ polyGrowthLR s η₀ q K' (T_w - 1))
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K')
      (cosineAnnealingDecayFrom η_min η_max T_w T) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ≤
        ((4 * (f x₀ - f_star) + 2 * L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ)) /
          ((2 - L_r * η_max) * (η_max + η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))) * (σ ^ 2 / (b : ℝ)) :=
  have h := rsgd_warmup_constBS_cosineAnnealingDecayFrom hsm hest hstar x₀ hb hTw hmin hη
    (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max (hwarm_polyGrowthLR hs hη₀.le hq K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

/-- Concrete Case (iv) specialization for `constBS b` with `polyGrowthLR s η₀ q K'` warm-up and
`polyDecayFrom` decay (`η_max = polyGrowthLR s η₀ q K' (T_w - 1)`). -/
theorem rsgd_polyGrowthLR_constBS_polyDecayFrom {η_min p s η₀ q : ℝ} {b K' T_w T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r) (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (hb : 0 < b) (hTw1 : 1 ≤ T_w) (hTw : T_w < T)
    (hmin : 0 ≤ η_min) (hs : 0 ≤ s) (hη₀ : 0 < η₀) (hq : 0 ≤ q)
    (hη : η_min ≤ polyGrowthLR s η₀ q K' (T_w - 1))
    (hη_max : polyGrowthLR s η₀ q K' (T_w - 1) < 2 / L_r) (hp : 0 ≤ p) :
    let η_max := polyGrowthLR s η₀ q K' (T_w - 1)
    let η_poly := warmupSchedule (polyGrowthLR s η₀ q K') (polyDecayFrom η_min η_max p T_w T) T_w
    η_poly (T_w - 1) = η_max ∧ minExpectedGradNormSq I P R f f_comp x₀ η_poly (constBS b) T ≤
        minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ∧
      minExpectedGradNormSqFrom I P R f f_comp x₀ η_poly (constBS b) T_w T ≤
        (((p + 1) * (2 * (f x₀ - f_star) + L_r * η_max ^ 2 * (T_w : ℝ) * σ ^ 2 / (b : ℝ))) /
          ((2 - L_r * η_max) * (η_max + p * η_min))) * (1 / ((T - T_w : ℕ) : ℝ)) +
        (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (σ ^ 2 / (b : ℝ)) :=
  have h := rsgd_warmup_constBS_polyDecayFrom hsm hest hstar x₀ hb hTw hmin hη
    (polyGrowthLR_pos hs hη₀ q K' (T_w - 1)) hη_max hp (hwarm_polyGrowthLR hs hη₀.le hq K' T_w)
  ⟨warmupSchedule_sub_one _ _ hTw1, h.1, h.2.1⟩

end CaseIVWarmupConstantBS

end Papers.arxiv_2501_18164
