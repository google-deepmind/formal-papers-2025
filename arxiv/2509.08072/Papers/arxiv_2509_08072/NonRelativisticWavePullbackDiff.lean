module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.NonRelativisticWaveOp

/-!
# Pullback Distribution Difference Estimates (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) $L^1_{x, p}$ and weighted $L^\infty_{x, p}$ stability
estimates comparing the relativistic and non-relativistic wave-operator pullback distributions
$g_c(t, x, p) - g_\infty(t, x, p)$ in terms of `nrWaveOpDiff`.

## Main declarations

- `wavePullbackDiffL1Const`, `wavePullbackDiffL1Const_pos`: explicit constant $C(\alpha)$ for the
  $L^1(\mathbb{R}^6)$ difference bound.
- `integral_abs_wavePullbackDist_sub_le`: $L^1(\mathbb{R}^6)$ pullback difference estimate
  (Lemma 5.3 Step 2 and Proposition 5.1 `(5.1)`).
- `weighted_abs_wavePullbackDist_sub_le`: weighted $L^\infty_{x, p}$ pullback difference estimate.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 5 (`(5.1)`, `(5.7)`, `(5.8)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Pullback Distribution Difference Estimates (`g_c - g_∞`) -/

section WavePullbackDiff

private lemma jb_le_one_add_norm_sub (q p : E3) :
    TauCeti.PDE.japaneseBracket q ≤ (1 + ‖q - p‖) * TauCeti.PDE.japaneseBracket p := by
  rw [TauCeti.PDE.japaneseBracket_apply,
    Real.sqrt_le_left (mul_nonneg (by positivity) (TauCeti.PDE.japaneseBracket_nonneg p)),
    mul_pow, TauCeti.PDE.japaneseBracket_sq]
  have hsq : ‖q‖ ^ 2 ≤ (‖p‖ + ‖q - p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [add_sub_cancel] using norm_add_le p (q - p)) 2
  nlinarith [norm_nonneg p, norm_nonneg (q - p), sq_nonneg (‖p‖ - 1), sq_nonneg ‖q - p‖,
    sq_nonneg (‖q - p‖ * ‖p‖)]

/-- Explicit $L^1_{x, p}$ comparison constant governing `‖g_c(t) - g_∞(t)‖_{L^1}` in terms of
`nrWaveOpDiff c E_c E_inf t` and `‖⟨p⟩^3 D f₀‖_{L^1}`. -/
@[expose, nolint defsWithUnderscore] def wavePullbackDiffL1Const (α : ℝ) : ℝ :=
  2 * (720 * 64) * (1 + α * (4 / (α - 1) + 1 / α)) ^ 6

lemma wavePullbackDiffL1Const_def : wavePullbackDiffL1Const = fun α ↦
    2 * (720 * 64) * (1 + α * (4 / (α - 1) + 1 / α)) ^ 6 := rfl

@[simp, grind =] lemma wavePullbackDiffL1Const_apply (α : ℝ) :
    wavePullbackDiffL1Const α = 2 * (720 * 64) * (1 + α * (4 / (α - 1) + 1 / α)) ^ 6 := rfl

/-- Strict positivity `0 < wavePullbackDiffL1Const α` for `1 < α`. -/
lemma wavePullbackDiffL1Const_pos {α : ℝ} (hα : 1 < α) : 0 < wavePullbackDiffL1Const α := by
  rw [wavePullbackDiffL1Const_apply]
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  positivity

private def finiteWaveOpMeasurableEquiv {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (t : ℝ) : (E3 × E3) ≃ᵐ (E3 × E3) where
  toFun := finiteWaveOp c E t
  invFun := finiteWaveOpInv c E t
  left_inv := finiteWaveOpInv_finiteWaveOp hE c t
  right_inv := finiteWaveOp_finiteWaveOpInv hE c t
  measurable_toFun := (contDiff_finiteWaveOp hE c t).continuous.measurable
  measurable_invFun := (contDiff_finiteWaveOpInv hE c t).continuous.measurable

/-- $L^1(\mathbb{R}^6)$ difference estimate for the wave-operator pullback distributions:
`‖g_c(t) - g_∞(t)‖_{L^1} ≤ C(α) * nrWaveOpDiff c E_c E_inf t * ∫ ⟨p⟩^3 ‖D f₀‖`. -/
theorem integral_abs_wavePullbackDist_sub_le {c : WithTop ℝ} {α η₀ : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {f₀ : E3 → E3 → ℝ} (hf₀_cd : ContDiff ℝ 1 (Function.uncurry f₀))
    (hf₀_grad : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : E3 × E3 ↦
      |wavePullbackDist c E_c f₀ t z.1 z.2 - wavePullbackDist ⊤ E_inf f₀ t z.1 z.2|) volume ∧
      ∫ z : E3 × E3,
        |wavePullbackDist c E_c f₀ t z.1 z.2 - wavePullbackDist ⊤ E_inf f₀ t z.1 z.2| ≤
          wavePullbackDiffL1Const α * nrWaveOpDiff c E_c E_inf t *
            ∫ q : E3 × E3,
              TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη₀_nn : 0 ≤ η₀ := hEc.nonneg
  have hEc_cb := hEc.isCompactBoundedForceField
  have hEinf_cb := hEinf.isCompactBoundedForceField
  set R : ℝ := α * (4 / (α - 1) + 1 / α)
  have hR_nn : 0 ≤ R := by positivity
  have hsub_c : ∀ w : E3 × E3, ‖finiteWaveOp c E_c t w - w‖ ≤ R := fun w ↦
    (norm_finiteWaveOp_sub_le hα hEc c ht w).trans
      (mul_le_mul_of_nonneg_right hη₀ (by positivity))
  have hsub_inf : ∀ w : E3 × E3, ‖finiteWaveOp ⊤ E_inf t w - w‖ ≤ R := fun w ↦
    (norm_finiteWaveOp_sub_le hα hEinf ⊤ ht w).trans
      (mul_le_mul_of_nonneg_right hη₀ (by positivity))
  have hsub_inv_inf : ∀ w : E3 × E3, ‖finiteWaveOpInv ⊤ E_inf t w - w‖ ≤ R := fun w ↦
    (norm_finiteWaveOpInv_sub_le hα hEinf ⊤ ht w).trans
      (mul_le_mul_of_nonneg_right hη₀ (by positivity))
  have hfd_inv_inf : ∀ w : E3 × E3, ‖fderiv ℝ (finiteWaveOpInv ⊤ E_inf t) w‖ ≤ 2 := fun w ↦
    (norm_fderiv_finiteWaveOpInv_le le_top hα hη₀ hsmall hEinf ht w).trans (by linarith)
  obtain ⟨hg_cd, hg_int, hg_bound⟩ := integral_jb_cube_fderiv_comp_le
    (contDiff_finiteWaveOpInv hEinf_cb ⊤ t) (measurePreserving_finiteWaveOpInv hEinf_cb ⊤ t)
    hR_nn hsub_inv_inf hfd_inv_inf hf₀_cd hf₀_grad
  let g : E3 × E3 → ℝ := fun z ↦ Function.uncurry f₀ (finiteWaveOpInv ⊤ E_inf t z)
  have hfd_c : ∀ z : E3 × E3,
      ‖fderiv ℝ (finiteWaveOp c E_c t) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2 :=
    fun z ↦ (norm_fderiv_finiteWaveOp_sub_id_le hc hα hη₀ hEc ht z).trans hsmall
  have hfd_inf : ∀ z : E3 × E3,
      ‖fderiv ℝ (finiteWaveOp ⊤ E_inf t) z - ContinuousLinearMap.id ℝ (E3 × E3)‖ ≤ 1 / 2 :=
    fun z ↦ (norm_fderiv_finiteWaveOp_sub_id_le le_top hα hη₀ hEinf ht z).trans hsmall
  have hW_diff : ∀ z : E3 × E3, ‖finiteWaveOp ⊤ E_inf t z - finiteWaveOp c E_c t z‖ ≤
      nrWaveOpDiff c E_c E_inf t * TauCeti.PDE.japaneseBracket z.2 ^ 3 := fun z ↦ by
    rw [norm_sub_rev]
    exact (norm_finiteWaveOp_sub_top_le_nrWaveOpDiff hα hEc hEinf ht z).trans_eq (mul_comm _ _)
  obtain ⟨hdiff_int, hdiff_le⟩ := integral_abs_comp_sub_comp_le
    (contDiff_finiteWaveOp hEinf_cb ⊤ t) (contDiff_finiteWaveOp hEc_cb c t)
    hR_nn (nrWaveOpDiff_nonneg c E_c E_inf t) hsub_inf hsub_c hfd_inf hfd_c hW_diff hg_cd hg_int
  let H : E3 × E3 → ℝ := fun z ↦
    |wavePullbackDist c E_c f₀ t z.1 z.2 - wavePullbackDist ⊤ E_inf f₀ t z.1 z.2|
  have hcomp_eq : (fun w : E3 × E3 ↦ H (finiteWaveOp c E_c t w)) =
      fun w : E3 × E3 ↦ |g (finiteWaveOp ⊤ E_inf t w) - g (finiteWaveOp c E_c t w)| := by
    ext w
    dsimp only [H, g]
    rw [wavePullbackDist_apply, wavePullbackDist_apply,
      finiteWaveOpInv_finiteWaveOp hEc_cb c t w, Function.uncurry_apply_pair,
      finiteWaveOpInv_finiteWaveOp hEinf_cb ⊤ t w, Function.uncurry_apply_pair, abs_sub_comm]
  have hmp := measurePreserving_finiteWaveOp hEc_cb c t
  have hemb := (finiteWaveOpMeasurableEquiv hEc_cb c t).measurableEmbedding
  have hH_int : Integrable H volume := by
    rw [← hmp.integrable_comp_emb hemb]
    change Integrable (fun w : E3 × E3 ↦ H (finiteWaveOp c E_c t w)) volume
    rw [hcomp_eq]
    exact hdiff_int
  refine ⟨hH_int, ?_⟩
  have hH_eq : ∫ z : E3 × E3, H z =
      ∫ w : E3 × E3, |g (finiteWaveOp ⊤ E_inf t w) - g (finiteWaveOp c E_c t w)| := by
    rw [← hcomp_eq]
    exact (hmp.integral_comp' (f := finiteWaveOpMeasurableEquiv hEc_cb c t) H).symm
  have hfac_nn : 0 ≤ 720 * 64 * (1 + R) ^ 3 * nrWaveOpDiff c E_c E_inf t :=
    mul_nonneg (by positivity) (nrWaveOpDiff_nonneg c E_c E_inf t)
  calc ∫ z : E3 × E3, H z
      = ∫ w : E3 × E3, |g (finiteWaveOp ⊤ E_inf t w) - g (finiteWaveOp c E_c t w)| := hH_eq
    _ ≤ 720 * 64 * (1 + R) ^ 3 * nrWaveOpDiff c E_c E_inf t *
          ∫ w : E3 × E3, TauCeti.PDE.japaneseBracket w.2 ^ 3 * ‖fderiv ℝ g w‖ := hdiff_le
    _ ≤ 720 * 64 * (1 + R) ^ 3 * nrWaveOpDiff c E_c E_inf t *
          (2 * (1 + R) ^ 3 * ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) :=
        mul_le_mul_of_nonneg_left hg_bound hfac_nn
    _ = wavePullbackDiffL1Const α * nrWaveOpDiff c E_c E_inf t *
          ∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ := by
        rw [wavePullbackDiffL1Const_apply]; change _ = 2 * (720 * 64) * (1 + R) ^ 6 * _ * _; ring

/-- Weighted $L^\infty_{x, p}$ difference estimate for `g_c(t) - g_∞(t)`:
$\langle y \rangle^s \langle p \rangle^5 |g_c(t, y, p) - g_\infty(t, y, p)| \le
2 (1 + R_\alpha)^{s + 12} \eta\,\mathrm{nrWaveOpDiff}$. -/
lemma weighted_abs_wavePullbackDist_sub_le {c : WithTop ℝ} {α η₀ s η : ℝ}
    (hα : 1 < α) (hs : 0 ≤ s) (hη₀ : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E_c E_inf : ℝ → E3 → E3} (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 ≤ t) (y p : E3) :
    TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
        |wavePullbackDist c E_c f₀ t y p - wavePullbackDist ⊤ E_inf f₀ t y p| ≤
      2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η * nrWaveOpDiff c E_c E_inf t := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hEc_cb := hEc.isCompactBoundedForceField
  have hEinf_cb := hEinf.isCompactBoundedForceField
  set R : ℝ := α * (4 / (α - 1) + 1 / α)
  have hR_nn : 0 ≤ R := by positivity
  set z : E3 × E3 := (y, p)
  set a : E3 × E3 := finiteWaveOpInv c E_c t z
  set b : E3 × E3 := finiteWaveOpInv ⊤ E_inf t z
  have ha_mem : a ∈ Metric.closedBall z R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_finiteWaveOpInv_sub_le hα hEc c ht z).trans
      (mul_le_mul_of_nonneg_right hη₀ (by positivity))
  have hb_mem : b ∈ Metric.closedBall z R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_finiteWaveOpInv_sub_le hα hEinf ⊤ ht z).trans
      (mul_le_mul_of_nonneg_right hη₀ (by positivity))
  have hgrad_b : ∀ ξ ∈ Metric.closedBall z R,
      ‖fderiv ℝ (Function.uncurry f₀) ξ‖ ≤
        (1 + R) ^ (s + 9) * η * TauCeti.PDE.japaneseBracket y ^ (-s) *
          TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hξ
    have h1 := (norm_comp_waveOp_le_japaneseBracket_neg hR_nn hs (by norm_num : (0 : ℝ) ≤ 9)
      (B := η) hξ (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (by
        have hx := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg ξ.1) s
        have hp := TauCeti.PDE.japaneseBracket_nonneg ξ.2
        rw [show (9 : ℝ) = (9 : ℕ) from rfl, Real.rpow_natCast]
        linarith [hf₀.2.2 ξ.1 ξ.2,
          mul_nonneg (mul_nonneg hx (pow_nonneg hp 8)) (abs_nonneg (f₀ ξ.1 ξ.2))])).2
    simpa [z, max_eq_left hη_nn] using h1
  have hmv := (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le
    (fun ξ _ ↦ hf₀.contDiff.differentiable one_ne_zero ξ) hgrad_b ha_mem hb_mem
  have ha_cov : a = finiteWaveOpInv ⊤ E_inf t (finiteWaveOp ⊤ E_inf t a) :=
    (finiteWaveOpInv_finiteWaveOp hEinf_cb ⊤ t a).symm
  have hza : z = finiteWaveOp c E_c t a := (finiteWaveOp_finiteWaveOpInv hEc_cb c t z).symm
  have hab : ‖a - b‖ ≤ 2 * (1 + R) ^ 3 * TauCeti.PDE.japaneseBracket p ^ 3 *
      nrWaveOpDiff c E_c E_inf t := by
    have hfd_inv : ∀ ξ : E3 × E3, ‖fderiv ℝ (finiteWaveOpInv ⊤ E_inf t) ξ‖ ≤ 2 := fun ξ ↦
      (norm_fderiv_finiteWaveOpInv_le le_top hα hη₀ hsmall hEinf ht ξ).trans (by linarith)
    have hinv_lip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun ξ _ ↦ (contDiff_finiteWaveOpInv hEinf_cb ⊤ t).differentiable one_ne_zero ξ)
      (fun ξ _ ↦ hfd_inv ξ) (mem_univ (finiteWaveOp ⊤ E_inf t a))
      (mem_univ (finiteWaveOp c E_c t a))
    have hdiff_ab : a - b = finiteWaveOpInv ⊤ E_inf t (finiteWaveOp ⊤ E_inf t a) -
        finiteWaveOpInv ⊤ E_inf t (finiteWaveOp c E_c t a) := by
      rw [← ha_cov, ← hza]
    have hW_diff := norm_finiteWaveOp_sub_top_le_nrWaveOpDiff (c := c) hα hEc hEinf ht a
    have hjb_a : TauCeti.PDE.japaneseBracket a.2 ≤ (1 + R) * TauCeti.PDE.japaneseBracket p := by
      have ha_sub : ‖a.2 - p‖ ≤ R := by
        rw [← Prod.snd_sub a z]; exact (norm_snd_le (a - z)).trans ha_mem
      exact (jb_le_one_add_norm_sub a.2 p).trans
        (mul_le_mul_of_nonneg_right (by linarith) (TauCeti.PDE.japaneseBracket_nonneg p))
    have hpow_a : TauCeti.PDE.japaneseBracket a.2 ^ 3 ≤
        (1 + R) ^ 3 * TauCeti.PDE.japaneseBracket p ^ 3 :=
      (pow_le_pow_left₀ (TauCeti.PDE.japaneseBracket_nonneg _) hjb_a 3).trans_eq (mul_pow _ _ _)
    calc ‖a - b‖
        = ‖finiteWaveOpInv ⊤ E_inf t (finiteWaveOp c E_c t a) -
            finiteWaveOpInv ⊤ E_inf t (finiteWaveOp ⊤ E_inf t a)‖ := by
          rw [hdiff_ab, norm_sub_rev]
      _ ≤ 2 * ‖finiteWaveOp c E_c t a - finiteWaveOp ⊤ E_inf t a‖ := hinv_lip
      _ ≤ 2 * (TauCeti.PDE.japaneseBracket a.2 ^ 3 * nrWaveOpDiff c E_c E_inf t) :=
          mul_le_mul_of_nonneg_left hW_diff zero_le_two
      _ ≤ 2 * (((1 + R) ^ 3 * TauCeti.PDE.japaneseBracket p ^ 3) * nrWaveOpDiff c E_c E_inf t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_a
            (nrWaveOpDiff_nonneg c E_c E_inf t)) zero_le_two
      _ = 2 * (1 + R) ^ 3 * TauCeti.PDE.japaneseBracket p ^ 3 * nrWaveOpDiff c E_c E_inf t := by
          ring
  have hy_pos := TauCeti.PDE.japaneseBracket_pos y
  have hp_pos := TauCeti.PDE.japaneseBracket_pos p
  have h1R : 0 < 1 + R := by linarith
  have hcoeff_nn : 0 ≤ (1 + R) ^ (s + 9) * η *
      TauCeti.PDE.japaneseBracket y ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) :=
    by positivity
  have hsub_val : |wavePullbackDist c E_c f₀ t y p - wavePullbackDist ⊤ E_inf f₀ t y p| =
      ‖Function.uncurry f₀ b - Function.uncurry f₀ a‖ := by
    rw [Real.norm_eq_abs, wavePullbackDist_apply, wavePullbackDist_apply, abs_sub_comm]; rfl
  have hp_pow : TauCeti.PDE.japaneseBracket p ^ 5 *
      (TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 3) ≤ 1 := by
    have h53 : TauCeti.PDE.japaneseBracket p ^ 5 * (TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) *
        TauCeti.PDE.japaneseBracket p ^ 3) = TauCeti.PDE.japaneseBracket p ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_natCast _ 3, mul_left_comm,
        ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; ring_nf
    rw [h53]
    exact Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket p) (by norm_num)
  have hy_cancel :
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket y ^ (-s) = 1 := by
    rw [← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero]
  have hR_add : (1 + R) ^ (s + 9) * (1 + R) ^ 3 = (1 + R) ^ (s + 12) := by
    rw [← Real.rpow_natCast (1 + R) 3, ← Real.rpow_add h1R]; ring_nf
  have hba : ‖b - a‖ ≤ 2 * (1 + R) ^ 3 * TauCeti.PDE.japaneseBracket p ^ 3 *
      nrWaveOpDiff c E_c E_inf t := by rw [norm_sub_rev]; exact hab
  calc TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
        |wavePullbackDist c E_c f₀ t y p - wavePullbackDist ⊤ E_inf f₀ t y p|
      = TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
          ‖Function.uncurry f₀ b - Function.uncurry f₀ a‖ := by rw [hsub_val]
    _ ≤ TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
          ((1 + R) ^ (s + 9) * η * TauCeti.PDE.japaneseBracket y ^ (-s) *
            TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) *
            (2 * (1 + R) ^ 3 * TauCeti.PDE.japaneseBracket p ^ 3 * nrWaveOpDiff c E_c E_inf t)) :=
        mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left hba hcoeff_nn))
          (mul_nonneg (Real.rpow_nonneg hy_pos.le s) (pow_nonneg hp_pos.le 5))
    _ = 2 * ((1 + R) ^ (s + 9) * (1 + R) ^ 3) * η * nrWaveOpDiff c E_c E_inf t *
          (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket y ^ (-s)) *
          (TauCeti.PDE.japaneseBracket p ^ 5 *
            (TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 3)) := by
        ring
    _ ≤ 2 * (1 + R) ^ (s + 12) * η * nrWaveOpDiff c E_c E_inf t * 1 * 1 := by
        rw [hR_add, hy_cancel, mul_one]
        have : 0 ≤ 2 * (1 + R) ^ (s + 12) * η * nrWaveOpDiff c E_c E_inf t :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hη_nn)
            (nrWaveOpDiff_nonneg _ _ _ _)
        gcongr
    _ = 2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η * nrWaveOpDiff c E_c E_inf t := by
        ring

end WavePullbackDiff

end Papers.arxiv_2509_08072
