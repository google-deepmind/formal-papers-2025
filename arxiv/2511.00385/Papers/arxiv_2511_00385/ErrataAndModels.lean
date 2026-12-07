module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Nan Zhu, "Accelerated primal dual fixed
   point algorithm", arXiv:2511.00385, https://arxiv.org/abs/2511.00385. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00385.Convergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Formalization Notes Counterexamples, Non-Vacuity Witness, and Section 4 Models

1. **Counterexamples to the literal statement of Lemma 6.2 (Eq. (6.3)):**
   `lemma2_literal_primal_counterexample` and `lemma2_literal_dual_counterexample` show that
   replacing `θ_k^2 / (2 γ_k)` and `γ_k / 2` by `θ_k / (2 γ_k)` and `θ_k / 2` (as printed in
   Eq. (6.3), `main.tex:760-769`) produces false inequalities even when all standing
   and local assumptions of the paper hold (`B ≠ 0`, `0 < L_f`, `f` convex `L_f`-smooth, `g`
   convex `K`-Lipschitz, `0 < λ ≤ 1 / ρ_max(B Bᵀ)`, `0 < γ_k ≤ 1 / L_f`, `0 < θ_k ≤ 1`).
2. **Non-degenerate `Fin 2` intended-domain witness:**
   `intendedDomain_fin2_witness` instantiates `theorem1_apdfp_convergence` and
   `corollary1_apdfp_rate` on a genuine 2D composite problem with non-identity diagonal matrix
   `B = diagonal ![1, 2]`, `f(x) = ‖x‖^2 / 2`, and `g(y) = ‖y‖`.
3. **Section 4 models:**
   Formulations and convexity/Lipschitzness of the graph-guided logistic regression model
   (Eq. (4.1), `main.tex:493-495`) and the 2D CT isotropic TV-`L_2` reconstruction model
   (Eq. (4.2), `main.tex:560-613`).
-/

public section

noncomputable section

open Matrix Set TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_00385

/-! ### 1. Counterexamples to Literal Lemma 6.2 (Eq. (6.3)) -/

section Lemma2Counterexamples

/-- Right-hand side of the literal one-step primal–dual inequality with quadratic coefficients
`θ_k / (2 γ_k)` and `θ_k / 2` in place of `θ_k^2 / (2 γ_k)` and `γ_k / 2`. -/
@[expose] def literalLemma2RHS {d r : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (lam θk γk L_f : ℝ)
    (s s' : APDFPState d r) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)) : ℝ :=
  let M := metricMat B lam
  θk * ⟪x - s'.x, Bᵀ.toEuclideanLin s'.y⟫_ℝ -
    θk * ⟪y - s'.y, B.toEuclideanLin s'.x⟫_ℝ +
    (θk / (2 * γk)) * (‖s.x - x‖ ^ 2 - ‖s'.x - x‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) +
    (θk ^ 2 * L_f / 2) * ‖s'.x - s.x‖ ^ 2 +
    (θk / 2) * (matNormSq M (s.y - y) - matNormSq M (s'.y - y) - matNormSq M (s'.y - s.y))

/-- Defining formula for `literalLemma2RHS`. -/
theorem literalLemma2RHS_def {d r : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (lam θk γk L_f : ℝ)
    (s s' : APDFPState d r) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)) :
    literalLemma2RHS B lam θk γk L_f s s' x y =
      let M := metricMat B lam
      θk * ⟪x - s'.x, Bᵀ.toEuclideanLin s'.y⟫_ℝ -
        θk * ⟪y - s'.y, B.toEuclideanLin s'.x⟫_ℝ +
        (θk / (2 * γk)) * (‖s.x - x‖ ^ 2 - ‖s'.x - x‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) +
        (θk ^ 2 * L_f / 2) * ‖s'.x - s.x‖ ^ 2 +
        (θk / 2) *
          (matNormSq M (s.y - y) - matNormSq M (s'.y - y) - matNormSq M (s'.y - s.y)) := rfl

private lemma fenchelConjugate_zero_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) :
    fenchelConjugate (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal)) y =
      by classical exact if y = 0 then (0 : EReal) else ⊤ := by
  classical
  by_cases hy : y = 0
  · subst hy
    simp only [↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine fenchelConjugate_le (innerₗ H) fun u ↦ ?_
      simp
    · simpa using sub_le_fenchelConjugate (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal)) 0 0
  · simp only [hy, ↓reduceIte]
    exact fenchelConjugate_coe_eq_top_of_lt_norm (K := 0) (LipschitzWith.const' 0)
      (by simpa using norm_pos_iff.mpr hy)

private lemma proximalMap_conj_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (w : H) :
    proximalMap (fenchelConjugate (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal))) τ w = 0 := by
  classical
  have hg_prop : IsProper (fun _ : H ↦ ((0 : ℝ) : EReal)) := isProper_coe _
  have hg_epi : Convex ℝ {p : H × ℝ | ((0 : ℝ) : EReal) ≤ p.2} := by
    simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using
      (convexOn_const (0 : ℝ) convex_univ).convex_epigraph
  have hg_lsc : LowerSemicontinuous (fun _ : H ↦ ((0 : ℝ) : EReal)) :=
    continuous_const.lowerSemicontinuous
  have hc_prop := isProper_fenchelConjugate_innerₗ hg_prop hg_epi hg_lsc
  have hc_epi := convex_epigraph_fenchelConjugate (innerₗ _) (fun _ : H ↦ ((0 : ℝ) : EReal))
  have hc_lsc := lowerSemicontinuous_fenchelConjugate_innerₗ (fun _ : H ↦ ((0 : ℝ) : EReal))
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hc_prop hc_epi hc_lsc hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hc_prop hc_epi hτ,
    mem_subdifferential_iff]
  have h0 : fenchelConjugate (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal)) 0 = 0 := by
    rw [fenchelConjugate_zero_apply]; simp
  refine ⟨by rw [h0]; exact EReal.zero_ne_bot, by rw [h0]; exact EReal.zero_ne_top, fun x' ↦ ?_⟩
  by_cases hx' : x' = 0
  · subst hx'
    simp
  · have htop : fenchelConjugate (innerₗ H) (fun _ : H ↦ ((0 : ℝ) : EReal)) x' = (⊤ : EReal) := by
      rw [fenchelConjugate_zero_apply]
      simp [hx']
    rw [htop]
    exact le_top

private lemma fenchelConjugate_norm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) :
    fenchelConjugate (innerₗ H) (fun u : H ↦ (‖u‖ : EReal)) y =
      if ‖y‖ ≤ 1 then (0 : EReal) else ⊤ := by
  by_cases hy : ‖y‖ ≤ 1
  · simp only [hy, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine fenchelConjugate_le (innerₗ H) fun u ↦ ?_
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos]
      have hcs := abs_real_inner_le_norm u y
      have hle : ⟪u, y⟫_ℝ ≤ ‖u‖ * ‖y‖ := (le_abs_self _).trans hcs
      nlinarith [norm_nonneg u]
    · have h0 := sub_le_fenchelConjugate (innerₗ H) (fun u : H ↦ (‖u‖ : EReal)) 0 y
      simpa using h0
  · simp only [hy, ↓reduceIte]
    have hlip : LipschitzWith 1 (fun u : H ↦ ‖u‖) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le u v
    exact fenchelConjugate_coe_eq_top_of_lt_norm hlip (lt_of_not_ge hy)

private lemma proximalMap_conj_norm_double {d : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (c : ℝ) (hc : 1 ≤ c) :
    proximalMap (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun u ↦ (‖u‖ : EReal)))
      τ (c • e) = e := by
  have hg_lip : LipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le u v
  obtain ⟨hg_prop, hg_epi, hg_lsc⟩ :=
    convex_coe_properties convexOn_univ_norm hg_lip.continuous
  have hc_prop := isProper_fenchelConjugate_innerₗ hg_prop hg_epi hg_lsc
  have hc_epi := convex_epigraph_fenchelConjugate (innerₗ _)
    (fun u : EuclideanSpace ℝ (Fin d) ↦ (‖u‖ : EReal))
  have hc_lsc := lowerSemicontinuous_fenchelConjugate_innerₗ
    (fun u : EuclideanSpace ℝ (Fin d) ↦ (‖u‖ : EReal))
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hc_prop hc_epi hc_lsc hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hc_prop hc_epi hτ,
    mem_subdifferential_iff]
  have he_val : fenchelConjugate (innerₗ _) (fun u ↦ (‖u‖ : EReal)) e = 0 := by
    rw [fenchelConjugate_norm_apply]
    simp [he]
  refine ⟨by rw [he_val]; exact EReal.zero_ne_bot, by rw [he_val]; exact EReal.zero_ne_top,
    fun x' ↦ ?_⟩
  rw [he_val, zero_add, innerₗ_apply_apply]
  by_cases hx' : ‖x'‖ ≤ 1
  · rw [fenchelConjugate_norm_apply]
    simp only [hx', ↓reduceIte, EReal.coe_nonpos]
    have hstep : (τ : ℝ)⁻¹ • (c • e - e) = ((τ : ℝ)⁻¹ * (c - 1)) • e := by
      rw [smul_sub, smul_smul, mul_sub, mul_one, ← sub_smul]
    have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
    have hcs : ⟪x', e⟫_ℝ ≤ 1 := by
      calc ⟪x', e⟫_ℝ ≤ |⟪x', e⟫_ℝ| := le_abs_self _
        _ ≤ ‖x'‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hx' he.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [hstep, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow]
    have hcoeff_nn : 0 ≤ (τ : ℝ)⁻¹ * (c - 1) :=
      mul_nonneg (inv_nonneg.mpr hτ_pos.le) (sub_nonneg.mpr hc)
    nlinarith
  · rw [fenchelConjugate_norm_apply]
    simp [hx']

private lemma convexOn_half_norm_sq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) - ‖a • x + b • y‖ ^ 2 / 2 =
      (a * b / 2) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    have ha2 : a = a * (a + b) := by rw [hab, mul_one]
    have hb2 : b = b * (a + b) := by rw [hab, mul_one]
    nlinarith
  have hnn : 0 ≤ (a * b / 2) * ‖x - y‖ ^ 2 := by positivity
  linarith

/-- First primal counterexample to the literal inequality in the source preprint:
Replacing `θ_k^2 / (2 γ_k)` with `θ_k / (2 γ_k)` can violate the estimate even when `d = r = 1`,
`B = 1`, `λ = 1`, `f(x) = ‖x‖^2 / 2`, `g = 0`, `θ₁ = 1, γ₁ = 1/2, θ₂ = 1/2, γ₂ = 1`, and
`z = (0, 0)` satisfy every standing and local assumption (`-1/2 < -1/4`). -/
theorem lemma2_literal_primal_counterexample :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
    let grad_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let θ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 1 / 2
    let γ : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 1
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let y₁ : EuclideanSpace ℝ (Fin 1) := 0
    let s := apdfpIter grad_f g B 1 θ γ x₁ y₁ 2
    let s' := apdfpIter grad_f g B 1 θ γ x₁ y₁ 3
    ConvexOn ℝ univ f ∧ HasLipschitzGrad 1 f grad_f ∧
      ConvexOn ℝ univ g ∧ LipschitzWith 0 g ∧
      B ≠ 0 ∧ (1 : ℝ) * rhoMax (isHermitian_mul_transpose B) ≤ 1 ∧
      (0 : ℝ) < θ 2 ∧ θ 2 ≤ 1 ∧ (0 : ℝ) < γ 2 ∧ γ 2 ≤ 1 ∧
      s.yAg ∈ conjDom g ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ conjDom g ∧
      literalLemma2RHS B 1 (θ 2) (γ 2) 1 s s' 0 0 <
        (f s'.xAg - (1 - θ 2) * f s.xAg - θ 2 * f 0) +
          (conjReal g s'.yAg - (1 - θ 2) * conjReal g s.yAg - θ 2 * conjReal g 0) := by
  dsimp only
  set B : Matrix (Fin 1) (Fin 1) ℝ := 1
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
  set grad_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  set θ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 1 / 2
  set γ : ℕ → ℝ := fun k ↦ if k = 1 then 1 / 2 else 1
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set x₁ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  have hx₁_eq : x₁ = EuclideanSpace.single 0 2 := by
    ext i; fin_cases i; simp [x₁, e₀]
  rw [← hx₁_eq]
  set s := apdfpIter grad_f g B 1 θ γ x₁ 0 2
  set s' := apdfpIter grad_f g B 1 θ γ x₁ 0 3
  have hf_lip : HasLipschitzGrad 1 f grad_f := by
    simpa [f, grad_f, div_eq_inv_mul] using
      hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))
  have hf_conv : ConvexOn ℝ univ f := convexOn_half_norm_sq'
  have hg_conv : ConvexOn ℝ univ g := convexOn_const 0 convex_univ
  have hg_lip : LipschitzWith 0 g := LipschitzWith.const' 0
  have hB_ne : B ≠ 0 := one_ne_zero
  have hlam_le : (1 : ℝ) * rhoMax (isHermitian_mul_transpose B) ≤ 1 := by
    have hBBt : B * Bᵀ = diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [B]
    have hle := eigenvalues₀_zero_diagonal_le (d := fun _ : Fin 1 ↦ (1 : ℝ)) (C := 1) fun _ ↦ le_rfl
    have hrho : rhoMax (isHermitian_mul_transpose B) ≤ 1 := by
      rw [rhoMax_eq_eigenvalues₀]
      simpa [hBBt] using hle
    linarith
  have h0_dom : (0 : EuclideanSpace ℝ (Fin 1)) ∈ conjDom g := by
    rw [mem_conjDom_iff]
    change fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ ((0 : ℝ) : EReal)) 0 ≠ ⊤
    rw [fenchelConjugate_zero_apply]
    simp
  have hs_eval : s = ⟨e₀, 0, e₀, 0⟩ := by
    have hs2 : s = apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨x₁, 0, x₁, 0⟩ := by
      rw [show s = apdfpIter grad_f g B 1 θ γ x₁ 0 2 from rfl,
        apdfpIter_succ_of_one_le _ _ _ _ _ _ _ _ le_rfl, apdfpIter_one]
    have hy2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨x₁, 0, x₁, 0⟩).y = 0 := by
      rw [apdfpStep_y]
      exact proximalMap_conj_zero (Real.toNNReal_pos.mpr (by simp [θ, γ])) _
    have hxmd1 : apdfpXMd (θ 1) (⟨x₁, 0, x₁, 0⟩ : APDFPState 1 1) = (2 : ℝ) • e₀ := by
      rw [apdfpXMd_def]
      simp only [θ, ↓reduceIte, sub_self, zero_smul, one_smul, zero_add]
      rfl
    have hx2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨x₁, 0, x₁, 0⟩).x = e₀ := by
      rw [apdfpStep_x, hy2, hxmd1]
      simp only [θ, γ, ↓reduceIte, grad_f, id_eq, map_zero, smul_zero, sub_zero]
      change (2 : ℝ) • e₀ - (1 / 2 / 1) • (2 : ℝ) • e₀ = e₀
      norm_num
      module
    have hxAg2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨x₁, 0, x₁, 0⟩).xAg = e₀ := by
      rw [apdfpStep_xAg, hx2]
      simp [θ]
    have hyAg2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨x₁, 0, x₁, 0⟩).yAg = 0 := by
      rw [apdfpStep_yAg, hy2]
      simp [θ]
    rw [hs2]
    ext1 <;> simp only [hx2, hy2, hxAg2, hyAg2]
  have hs'_eval : s' = ⟨(-1 : ℝ) • e₀, 0, 0, 0⟩ := by
    have hs3 : s' = apdfpStep grad_f g B 1 (θ 2) (γ 2) s := by
      rw [show s' = apdfpIter grad_f g B 1 θ γ x₁ 0 3 from rfl,
        apdfpIter_succ_of_one_le _ _ _ _ _ _ _ _ (by omega)]
    have hy3 : (apdfpStep grad_f g B 1 (θ 2) (γ 2) s).y = 0 := by
      rw [apdfpStep_y]
      exact proximalMap_conj_zero (Real.toNNReal_pos.mpr (by simp [θ, γ])) _
    have hxmd : apdfpXMd (θ 2) s = e₀ := by
      rw [apdfpXMd_def, hs_eval]
      simp only [θ]
      norm_num
      module
    have hx3 : (apdfpStep grad_f g B 1 (θ 2) (γ 2) s).x = (-1 : ℝ) • e₀ := by
      rw [apdfpStep_x, hy3, hxmd, hs_eval]
      simp only [θ, γ, grad_f, id_eq, map_zero, smul_zero, sub_zero]
      norm_num
      module
    have hxAg3 : (apdfpStep grad_f g B 1 (θ 2) (γ 2) s).xAg = 0 := by
      rw [apdfpStep_xAg, hx3, hs_eval]
      simp only [θ]
      norm_num
    have hyAg3 : (apdfpStep grad_f g B 1 (θ 2) (γ 2) s).yAg = 0 := by
      rw [apdfpStep_yAg, hy3, hs_eval]
      simp
    rw [hs3]
    ext1 <;> simp only [hx3, hy3, hxAg3, hyAg3]
  have hsy_dom : s.yAg ∈ conjDom g := by rw [hs_eval]; exact h0_dom
  refine ⟨hf_conv, hf_lip, hg_conv, hg_lip, hB_ne, hlam_le,
    by norm_num [θ], by norm_num [θ], by norm_num [γ], by norm_num [γ], hsy_dom, h0_dom, ?_⟩
  have hM0 : metricMat B 1 = 0 := by
    rw [metricMat_def]
    ext i j; fin_cases i; fin_cases j; simp [B]
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by rw [he₀_norm, one_pow]
  have hconj_0 : conjReal g 0 = 0 := by
    rw [conjReal_def]
    change (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ ((0 : ℝ) : EReal)) 0).toReal = 0
    rw [fenchelConjugate_zero_apply]
    simp
  have hnorm3 : ‖(-1 : ℝ) • e₀ - e₀‖ ^ 2 = 4 := by
    rw [show (-1 : ℝ) • e₀ - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by norm_num), mul_pow, hnorm_e₀]
    norm_num
  have hm0 : ∀ y : EuclideanSpace ℝ (Fin 1), matNormSq (metricMat B 1) y = 0 := fun y ↦ by
    rw [matNormSq_def, hM0, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hnorm_neg1 : ‖(-1 : ℝ) • e₀‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, hnorm_e₀]
  simp only [literalLemma2RHS, hs_eval, hs'_eval, hm0, hconj_0, mul_zero, sub_zero, add_zero,
    zero_sub, hnorm_e₀, hnorm3]
  rw [hnorm_neg1]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  norm_num

/-- Second dual counterexample to the literal inequality in the source preprint:
Replacing `γ_k / 2` with `θ_k / 2` on the dual metric term can violate the estimate even when
`θ₁ = 1`, `d = r = 1`, `B = (1/2) • 1 ≠ 0`, `λ = 1 ≤ 4`, `f = 0`, `g(y) = ‖y‖`, `γ₁ = 1/4`,
`x₁ = e₀`, `y₁ = 0`, and `z = (0, 0)` satisfy every standing and local assumption
(`-39/128 < 0`). -/
theorem lemma2_literal_dual_counterexample :
    let B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let grad_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖
    let θ : ℕ → ℝ := fun _ ↦ 1
    let γ : ℕ → ℝ := fun _ ↦ 1 / 4
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y₁ : EuclideanSpace ℝ (Fin 1) := 0
    let s := apdfpIter grad_f g B 1 θ γ x₁ y₁ 1
    let s' := apdfpIter grad_f g B 1 θ γ x₁ y₁ 2
    ConvexOn ℝ univ f ∧ HasLipschitzGrad 1 f grad_f ∧
      ConvexOn ℝ univ g ∧ LipschitzWith 1 g ∧
      B ≠ 0 ∧ (1 : ℝ) * rhoMax (isHermitian_mul_transpose B) ≤ 1 ∧
      (0 : ℝ) < θ 1 ∧ θ 1 ≤ 1 ∧ (0 : ℝ) < γ 1 ∧ γ 1 ≤ 1 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ conjDom g ∧
      literalLemma2RHS B 1 (θ 1) (γ 1) 1 s s' 0 0 <
        (f s'.xAg - (1 - θ 1) * f s.xAg - θ 1 * f 0) +
          (conjReal g s'.yAg - (1 - θ 1) * conjReal g s.yAg - θ 1 * conjReal g 0) := by
  dsimp only
  set B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  set grad_f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ‖u‖
  set θ : ℕ → ℝ := fun _ ↦ 1
  set γ : ℕ → ℝ := fun _ ↦ 1 / 4
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set s := apdfpIter grad_f g B 1 θ γ e₀ 0 1
  set s' := apdfpIter grad_f g B 1 θ γ e₀ 0 2
  have hf_conv : ConvexOn ℝ univ f := convexOn_const 0 convex_univ
  have hf_lip : HasLipschitzGrad 1 f grad_f := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [grad_f]⟩
    simpa [grad_f] using (hasFDerivAt_const (0 : ℝ) x)
  have hg_lip : LipschitzWith 1 g :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [g, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le u v
  have hB_ne : B ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [B] at this
  have hlam_le : (1 : ℝ) * rhoMax (isHermitian_mul_transpose B) ≤ 1 := by
    have hBBt : B * Bᵀ = diagonal (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [B]; norm_num
    have hle := eigenvalues₀_zero_diagonal_le (d := fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (C := 1 / 4)
      fun _ ↦ le_rfl
    have hrho : rhoMax (isHermitian_mul_transpose B) ≤ 1 / 4 := by
      rw [rhoMax_eq_eigenvalues₀]
      simpa [hBBt] using hle
    linarith
  have h0_dom : (0 : EuclideanSpace ℝ (Fin 1)) ∈ conjDom g := by
    rw [mem_conjDom_iff]
    simp [g, fenchelConjugate_norm_apply]
  have hs_eval : s = ⟨e₀, 0, e₀, 0⟩ := apdfpIter_one _ _ _ _ _ _ _ _
  have hBe₀ : B.toEuclideanLin e₀ = (1 / 2 : ℝ) • e₀ := by
    ext i; fin_cases i; simp [B, e₀, toEuclideanLin]
  have hBte₀ : Bᵀ.toEuclideanLin e₀ = (1 / 2 : ℝ) • e₀ := by
    ext i; fin_cases i; simp [B, e₀, toEuclideanLin]
  have hs'_eval : s' = ⟨(7 / 8 : ℝ) • e₀, e₀, (7 / 8 : ℝ) • e₀, e₀⟩ := by
    have hs2 : s' = apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨e₀, 0, e₀, 0⟩ := by
      rw [show s' = apdfpIter grad_f g B 1 θ γ e₀ 0 2 from rfl,
        apdfpIter_succ_of_one_le _ _ _ _ _ _ _ _ le_rfl, apdfpIter_one]
    have hy2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨e₀, 0, e₀, 0⟩).y = e₀ := by
      rw [apdfpStep_y, apdfpXBar_def]
      simp only [grad_f, θ, γ, smul_zero, map_zero, sub_zero, add_zero, hBe₀, smul_smul]
      rw [show (1 * 1 / (1 / 4) * (1 / 2) : ℝ) = 2 by norm_num]
      exact proximalMap_conj_norm_double (Real.toNNReal_pos.mpr (by norm_num)) e₀ he₀_norm 2
        (by norm_num)
    have hx2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨e₀, 0, e₀, 0⟩).x = (7 / 8 : ℝ) • e₀ := by
      rw [apdfpStep_x, hy2]
      simp only [θ, γ, grad_f, smul_zero, sub_zero, hBte₀, smul_smul]
      change e₀ - ((1 / 4 : ℝ) / 1 * (1 / 2)) • e₀ = (7 / 8 : ℝ) • e₀
      norm_num
      module
    have hxAg2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨e₀, 0, e₀, 0⟩).xAg = (7 / 8 : ℝ) • e₀ := by
      rw [apdfpStep_xAg, hx2]
      simp [θ]
    have hyAg2 : (apdfpStep grad_f g B 1 (θ 1) (γ 1) ⟨e₀, 0, e₀, 0⟩).yAg = e₀ := by
      rw [apdfpStep_yAg, hy2]
      simp [θ]
    rw [hs2]
    ext1 <;> simp only [hx2, hy2, hxAg2, hyAg2]
  refine ⟨hf_conv, hf_lip, convexOn_univ_norm, hg_lip, hB_ne, hlam_le,
    by norm_num [θ], by norm_num [θ], by norm_num [γ], by norm_num [γ], h0_dom, ?_⟩
  have hM_e₀ : (metricMat B 1).toEuclideanLin e₀ = (3 / 4 : ℝ) • e₀ := by
    rw [metricMat_def]
    ext i; fin_cases i
    simp only [B, toEuclideanLin, toLpLin_apply, e₀, inv_one, one_smul,
      PiLp.smul_apply, smul_eq_mul]
    simp [mulVec, dotProduct]
    norm_num
  have hnorm_e₀_M : matNormSq (metricMat B 1) e₀ = 3 / 4 := by
    rw [matNormSq_def, hM_e₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hconj_e₀ : conjReal g e₀ = 0 := by
    rw [conjReal_def]
    simp [g, fenchelConjugate_norm_apply, he₀_norm]
  have hconj_0 : conjReal g 0 = 0 := by
    rw [conjReal_def]
    simp [g, fenchelConjugate_norm_apply]
  have hcross' :
      1 * ⟪0 - (7 / 8 : ℝ) • e₀, Bᵀ.toEuclideanLin e₀⟫_ℝ -
        1 * ⟪0 - e₀, B.toEuclideanLin ((7 / 8 : ℝ) • e₀)⟫_ℝ = 0 := by
    rw [zero_sub, zero_sub, inner_neg_left, inner_neg_left,
      ← inner_toEuclideanLin_eq_inner_transpose B ((7 / 8 : ℝ) • e₀) e₀, real_inner_comm e₀]
    ring
  have hm1 : matNormSq (metricMat B 1) (0 - (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
    rw [matNormSq_def, sub_self, map_zero, inner_zero_right]
  have hm2 : matNormSq (metricMat B 1) (e₀ - 0) = 3 / 4 := by
    rw [sub_zero, hnorm_e₀_M]
  have hn1 : ‖e₀ - 0‖ ^ 2 = 1 := by rw [sub_zero, he₀_norm, one_pow]
  have hn2 : ‖(7 / 8 : ℝ) • e₀ - 0‖ ^ 2 = 49 / 64 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he₀_norm]
    norm_num
  have hn3 : ‖(7 / 8 : ℝ) • e₀ - e₀‖ ^ 2 = 1 / 64 := by
    rw [show (7 / 8 : ℝ) • e₀ - e₀ = (-1 / 8 : ℝ) • e₀ by module, norm_smul, Real.norm_eq_abs,
      mul_pow, he₀_norm]
    norm_num
  simp only [literalLemma2RHS, hs_eval, hs'_eval, hconj_e₀, hconj_0]
  rw [hcross', hm1, hm2, hn1, hn2, hn3]
  change (0 + 1 / (2 * (1 / 4 : ℝ)) * (1 - 49 / 64 - 1 / 64) +
    1 ^ 2 * 1 / 2 * (1 / 64) + (1 / 2) * (0 - 3 / 4 - 3 / 4) : ℝ) <
      (0 - (1 - 1) * 0 - 1 * 0) + (0 - (1 - 1) * 0 - 1 * 0)
  norm_num

end Lemma2Counterexamples

/-! ### 2. Concrete Non-Degenerate Intended-Domain Witness (`Fin 2`) -/

section NonVacuityWitness

/-- Active intended-domain witness on `Fin 2`: instantiates the accelerated convergence
guarantees with `B = diagonal ![1, 2]` (non-identity, non-scalar, nonzero), `lam = 1 / 4`,
`f(x) = ‖x‖^2 / 2` (`L_f = 1`), `g(y) = ‖y‖` (`1`-Lipschitz convex), `c = 1 / 2`, and
`B₁ = B₂ = closedBall 0 1` containing the saddle point `(0, 0)`. -/
theorem intendedDomain_fin2_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 2]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let θ : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 1)
    let γ : ℕ → ℝ := fun k ↦ 1 / (1 + (1 / 2 : ℝ) * (k : ℝ))
    B ≠ 1 ∧ B ≠ 0 ∧
      ∃ Ω₁ ≥ 0, ∃ Ω₂ ≥ 0, ∀ k ≥ 1,
        let s' := apdfpIter grad_f g B (1 / 4) θ γ (EuclideanSpace.single 0 1) 0 (k + 1)
        partialPrimalDualGap f g B B₁ B₂ s'.xAg s'.yAg ≤
          (2 * 1 / ((k : ℝ) + 1) ^ 2) * Ω₁ +
          (2 * (1 / 2) * (k : ℝ) / ((k : ℝ) + 1) ^ 2) * Ω₁ +
          (1 / (2 * (1 + (1 / 2 : ℝ) * (k : ℝ)))) *
            (rhoMax (isHermitian_one_sub_smul_mul_transpose B (1 / 4)) / (1 / 4)) * Ω₂ := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 2]
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  set grad_f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB_ne1 : B ≠ 1 := by
    intro h
    have := congrFun (congrFun h 1) 1
    simp [B] at this
  have hB_ne0 : B ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [B] at this
  have hf_conv : ConvexOn ℝ univ f := convexOn_half_norm_sq'
  have hf_lip : HasLipschitzGrad 1 f grad_f := by
    simpa [f, grad_f, div_eq_inv_mul] using
      hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))
  have hg_lip : LipschitzWith 1 g :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [g, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le u v
  have hlam_le : (1 / 4 : ℝ) * rhoMax (isHermitian_mul_transpose B) ≤ 1 := by
    have hBBt : B * Bᵀ = diagonal ![(1 : ℝ), 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]; norm_num
    have hle := eigenvalues₀_zero_diagonal_le (d := ![(1 : ℝ), 4]) (C := 4) fun i ↦ by
      fin_cases i <;> norm_num
    have hrho : rhoMax (isHermitian_mul_transpose B) ≤ 4 := by
      rw [rhoMax_eq_eigenvalues₀]
      simpa [hBBt] using hle
    linarith
  have hB₁_ne : B₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB₂_ne : B₂.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB₁_bdd : Bornology.IsBounded B₁ := Metric.isBounded_closedBall
  have hB₂_bdd : Bornology.IsBounded B₂ := Metric.isBounded_closedBall
  have hB₂_dom : B₂ ⊆ conjDom g := fun y hy ↦ by
    have hy_le : ‖y‖ ≤ 1 := by simpa [B₂, dist_zero_right] using hy
    rw [mem_conjDom_iff]
    simp [g, fenchelConjugate_norm_apply, hy_le]
  have hsad : ∃ xHat ∈ B₁, ∃ yHat ∈ B₂, IsSaddlePoint f g B xHat yHat := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, 0,
      Metric.mem_closedBall_self zero_le_one, isSaddlePoint_iff.mpr ⟨?_, fun x y hy ↦ ?_⟩⟩
    · exact hB₂_dom (Metric.mem_closedBall_self zero_le_one)
    · have hy_norm : ‖y‖ ≤ 1 := norm_le_of_fenchelConjugate_coe_ne_top hg_lip hy
      have hcy : conjReal g y = 0 := by
        rw [conjReal_def]
        simp [g, fenchelConjugate_norm_apply, hy_norm]
      have hc0 : conjReal g 0 = 0 := by
        rw [conjReal_def]
        simp [g, fenchelConjugate_norm_apply]
      refine ⟨?_, ?_⟩
      · simp [f, hcy, hc0]
      · simp only [f, map_zero, hc0, sub_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, inner_zero_right, add_zero]
        positivity
  have hcol := corollary1_apdfp_rate B hf_conv hf_lip convexOn_univ_norm hg_lip
    (c := 1 / 2) (by norm_num) (by norm_num) (lam := 1 / 4) (by norm_num) hlam_le
    (EuclideanSpace.single 0 1) 0 hB₁_ne hB₁_bdd hB₂_ne hB₂_bdd hB₂_dom hsad
  exact ⟨hB_ne1, hB_ne0, hcol.2⟩

end NonVacuityWitness

/-! ### 3. Section 4 Optimization Models (Eqs. (4.1) and (4.2)) -/

section NumericalModels

/-- Logistic loss `x ↦ N⁻¹ ∑ i, log(1 + exp(-b_i ⟪s_i, x⟫)) + (μ₁ / 2) ‖x‖^2` for
graph-guided logistic regression. -/
@[expose] def gglrSmooth {N d : ℕ} (s : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (μ₁ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪s i, x⟫_ℝ)) + (μ₁ / 2) * ‖x‖ ^ 2

/-- Defining formula for `gglrSmooth`. -/
theorem gglrSmooth_def {N d : ℕ} (s : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (μ₁ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gglrSmooth s b μ₁ x =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪s i, x⟫_ℝ)) +
        (μ₁ / 2) * ‖x‖ ^ 2 := rfl

/-- Graph-guided `ℓ₁`-regularizer `y ↦ μ₂ ∑ j, |y_j|`. -/
@[expose] def gglrNonsmooth {r : ℕ} (μ₂ : ℝ) (y : EuclideanSpace ℝ (Fin r)) : ℝ :=
  μ₂ * ∑ j : Fin r, |y j|

/-- Defining formula for `gglrNonsmooth`. -/
theorem gglrNonsmooth_def {r : ℕ} (μ₂ : ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    gglrNonsmooth μ₂ y = μ₂ * ∑ j : Fin r, |y j| := rfl

/-- Full graph-guided logistic regression objective. -/
@[expose] def gglrObj {N d r : ℕ} (s : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (μ₁ μ₂ : ℝ) (B : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gglrSmooth s b μ₁ x + gglrNonsmooth μ₂ (B.toEuclideanLin x)

/-- Defining formula for `gglrObj`. -/
theorem gglrObj_def {N d r : ℕ} (s : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (μ₁ μ₂ : ℝ) (B : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gglrObj s b μ₁ μ₂ B x = gglrSmooth s b μ₁ x + gglrNonsmooth μ₂ (B.toEuclideanLin x) := rfl

/-- `gglrNonsmooth μ₂` is convex for `0 ≤ μ₂`. -/
theorem convexOn_gglrNonsmooth {r : ℕ} {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂) :
    ConvexOn ℝ univ (gglrNonsmooth (r := r) μ₂) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [gglrNonsmooth, smul_eq_mul]
  have hsum : ∑ j : Fin r, |(a • x + b • y) j| ≤
      a * ∑ j : Fin r, |x j| + b * ∑ j : Fin r, |y j| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc μ₂ * ∑ j : Fin r, |(a • x + b • y) j|
      ≤ μ₂ * (a * ∑ j : Fin r, |x j| + b * ∑ j : Fin r, |y j|) :=
        mul_le_mul_of_nonneg_left hsum hμ₂
    _ = a * (μ₂ * ∑ j : Fin r, |x j|) + b * (μ₂ * ∑ j : Fin r, |y j|) := by ring

/-- `gglrNonsmooth μ₂` is globally `(μ₂ * √r)`-Lipschitz on `EuclideanSpace ℝ (Fin r)` for `0 ≤ μ₂`.
-/
theorem lipschitzWith_gglrNonsmooth {r : ℕ} {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂) :
    LipschitzWith (Real.toNNReal (μ₂ * Real.sqrt r)) (gglrNonsmooth (r := r) μ₂) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  simp only [gglrNonsmooth, ← mul_sub]
  rw [abs_mul, abs_of_nonneg hμ₂]
  have hdiff : abs ((∑ j : Fin r, |x j|) - ∑ j : Fin r, |y j|) ≤ ∑ j : Fin r, |x j - y j| := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ abs_abs_sub_abs_le _ _)
  have hcs : ∑ j : Fin r, |x j - y j| ≤ Real.sqrt r * ‖x - y‖ := by
    have hsq : (∑ j : Fin r, (1 : ℝ) * |x j - y j|) ^ 2 ≤
        (∑ _ : Fin r, (1 : ℝ) ^ 2) * (∑ j : Fin r, |x j - y j| ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ |x j - y j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    have hnorm : ∑ j : Fin r, (x j - y j) ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    rw [hnorm] at hsq
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq (norm_nonneg _)] at hrt
  calc μ₂ * abs ((∑ j : Fin r, |x j|) - ∑ j : Fin r, |y j|)
      ≤ μ₂ * ∑ j : Fin r, |x j - y j| := mul_le_mul_of_nonneg_left hdiff hμ₂
    _ ≤ μ₂ * (Real.sqrt r * ‖x - y‖) := mul_le_mul_of_nonneg_left hcs hμ₂
    _ = μ₂ * Real.sqrt r * ‖x - y‖ := by ring

/-- Discrete 2D image gradient `∇x` on an `m × n` grid with Neumann boundary conditions. -/
@[expose] def discreteGrad2D (m n : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    EuclideanSpace ℝ ((Fin m × Fin n) × Fin 2) :=
  WithLp.toLp 2 fun p ↦
    let i := p.1.1
    let j := p.1.2
    if p.2 = 0 then
      if h : (i : ℕ) + 1 < m then x (⟨i + 1, h⟩, j) - x (i, j) else 0
    else
      if h : (j : ℕ) + 1 < n then x (i, ⟨j + 1, h⟩) - x (i, j) else 0

/-- Defining formula for `discreteGrad2D`. -/
theorem discreteGrad2D_def (m n : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    discreteGrad2D m n x =
      WithLp.toLp 2 fun p : (Fin m × Fin n) × Fin 2 ↦
        let i := p.1.1
        let j := p.1.2
        if p.2 = 0 then
          if h : (i : ℕ) + 1 < m then x (⟨i + 1, h⟩, j) - x (i, j) else 0
        else
          if h : (j : ℕ) + 1 < n then x (i, ⟨j + 1, h⟩) - x (i, j) else 0 := rfl

/-- Isotropic total variation regularizer `μ * ‖p‖_{1,2}`. -/
@[expose] def isotropicTV (m n : ℕ) (μ : ℝ)
    (p : EuclideanSpace ℝ ((Fin m × Fin n) × Fin 2)) : ℝ :=
  μ * ∑ ij : Fin m × Fin n, Real.sqrt (p (ij, 0) ^ 2 + p (ij, 1) ^ 2)

/-- Defining formula for `isotropicTV`. -/
theorem isotropicTV_def (m n : ℕ) (μ : ℝ) (p : EuclideanSpace ℝ ((Fin m × Fin n) × Fin 2)) :
    isotropicTV m n μ p =
      μ * ∑ ij : Fin m × Fin n, Real.sqrt (p (ij, 0) ^ 2 + p (ij, 1) ^ 2) := rfl

/-- Smooth least-squares data-fidelity term `x ↦ (1/2) ‖A x - y‖^2`. -/
@[expose] def tvL2Smooth {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin x - y‖ ^ 2

/-- Defining formula for `tvL2Smooth`. -/
theorem tvL2Smooth_def {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) :
    tvL2Smooth A y x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - y‖ ^ 2 := rfl

/-- Full 2D CT TV-`L_2` objective. -/
@[expose] def tvL2Obj {k m n : ℕ} (A : Matrix (Fin k) (Fin (m * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin (m * n))) : ℝ :=
  tvL2Smooth A y x +
    isotropicTV m n μ (discreteGrad2D m n
      (WithLp.toLp 2 fun ij : Fin m × Fin n ↦ x (finProdFinEquiv ij)))

/-- Defining formula for `tvL2Obj`. -/
theorem tvL2Obj_def {k m n : ℕ} (A : Matrix (Fin k) (Fin (m * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin (m * n))) :
    tvL2Obj A y μ x =
      tvL2Smooth A y x +
        isotropicTV m n μ (discreteGrad2D m n
          (WithLp.toLp 2 fun ij : Fin m × Fin n ↦ x (finProdFinEquiv ij))) := rfl

/-- `isotropicTV m n μ` is convex for `0 ≤ μ`. -/
theorem convexOn_isotropicTV {m n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ univ (isotropicTV m n μ) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
  simp only [isotropicTV, smul_eq_mul]
  calc μ * ∑ ij : Fin m × Fin n, Real.sqrt ((a • p + b • q) (ij, 0) ^ 2 +
          (a • p + b • q) (ij, 1) ^ 2)
      ≤ μ * ∑ ij : Fin m × Fin n, (a * Real.sqrt (p (ij, 0) ^ 2 + p (ij, 1) ^ 2) +
          b * Real.sqrt (q (ij, 0) ^ 2 + q (ij, 1) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ ↦ ?_) hμ
        let vp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p (ij, 0), p (ij, 1)]
        let vq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q (ij, 0), q (ij, 1)]
        have hnorm_eq : ∀ u : EuclideanSpace ℝ ((Fin m × Fin n) × Fin 2),
            Real.sqrt (u (ij, 0) ^ 2 + u (ij, 1) ^ 2) =
              ‖(WithLp.toLp 2 ![u (ij, 0), u (ij, 1)] : EuclideanSpace ℝ (Fin 2))‖ := fun u ↦ by
          rw [EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have hcomb : (WithLp.toLp 2 ![((a • p + b • q) (ij, 0)), ((a • p + b • q) (ij, 1))] :
            EuclideanSpace ℝ (Fin 2)) = a • vp + b • vq := by
          ext t; fin_cases t <;> simp [vp, vq]
        rw [hnorm_eq (a • p + b • q), hnorm_eq p, hnorm_eq q, hcomb]
        calc ‖a • vp + b • vq‖ ≤ ‖a • vp‖ + ‖b • vq‖ := norm_add_le _ _
          _ = a * ‖vp‖ + b * ‖vq‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * (μ * ∑ ij : Fin m × Fin n, Real.sqrt (p (ij, 0) ^ 2 + p (ij, 1) ^ 2)) +
        b * (μ * ∑ ij : Fin m × Fin n, Real.sqrt (q (ij, 0) ^ 2 + q (ij, 1) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- `tvL2Smooth A y` has `‖A‖^2`-Lipschitz gradient `x ↦ Aᵀ (A x - y)`. -/
theorem hasLipschitzGrad_tvL2Smooth {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    let grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin x - y)
    HasLipschitzGrad (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) (tvL2Smooth A y) grad := by
  intro grad
  set L : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  refine ⟨sq_nonneg _, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hhalf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2 / 2)
        (innerSL ℝ (A.toEuclideanLin x - y)) (A.toEuclideanLin x - y) :=
      (hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin k))).hasFDerivAt
        (A.toEuclideanLin x - y)
    have haff : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin u - y)
        A.toEuclideanLin.toContinuousLinearMap x := by
      simpa using (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt).sub_const y
    have hcomp : HasFDerivAt ((fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2 / 2) ∘
          fun u : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin u - y)
        ((innerSL ℝ (A.toEuclideanLin x - y)).comp A.toEuclideanLin.toContinuousLinearMap) x :=
      hhalf.comp x haff
    have hfun : ((fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2 / 2) ∘
          fun u : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin u - y) =
        tvL2Smooth A y := by
      ext u; simp [tvL2Smooth, div_eq_inv_mul]
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      innerSL_apply_apply]
    rw [real_inner_comm, inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
  · have hsub : grad x₁ - grad x₂ = Aᵀ.toEuclideanLin (A.toEuclideanLin (x₁ - x₂)) := by
      change Aᵀ.toEuclideanLin (A.toEuclideanLin x₁ - y) -
          Aᵀ.toEuclideanLin (A.toEuclideanLin x₂ - y) =
        Aᵀ.toEuclideanLin (A.toEuclideanLin (x₁ - x₂))
      rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]
    rw [hsub]
    have hAt : ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ =
        ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
      have hadj : Aᵀ.toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.adjoint A.toEuclideanLin.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro u
        apply ext_inner_right ℝ
        intro w
        rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_toContinuousLinearMap', real_inner_comm w,
          ← inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
      rw [hadj, ContinuousLinearMap.adjoint.norm_map]
    calc ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (x₁ - x₂))‖
        ≤ ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin (x₁ - x₂)‖ :=
          Aᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm _
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin (x₁ - x₂)‖ := by rw [hAt]
      _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
            (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (A.toEuclideanLin.toContinuousLinearMap.le_opNorm _)
            (norm_nonneg _)
      _ = L * ‖x₁ - x₂‖ := by simp only [L]; ring

end NumericalModels

end Papers.arxiv_2511_00385

end
