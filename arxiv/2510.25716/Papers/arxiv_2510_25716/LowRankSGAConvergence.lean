module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v1), https://arxiv.org/abs/2510.25716v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.LowRankSGA
public import Papers.arxiv_2510_25716.QuadraticGames

/-!
# Local Linear Convergence of the LRSGA Method

This module formalizes the local linear convergence theorems for the Low-Rank Symplectic Gradient
Adjustment (LRSGA) method from Vater, Foglia, Colao, and Borzì,
*A Low-Rank Symplectic Gradient Adjustment Method for Computing Nash Equilibria*
(`arXiv:2510.25716v1`, Section 5):

* Local linear convergence of LRSGA under spectral contractivity of the frozen-skew comparison map
  (`theorem:sga-approx-conv-specnrmbound`, `lrsga_local_linear_convergence_specNorm`).
* Local linear convergence of LRSGA for `C³` games at an interior stable Nash equilibrium whose
  symmetric Hessian part `S(w_*)` is positive definite (`cor:sga_approx_convergence`,
  `lrsga_local_linear_convergence_of_contDiff3`).

## Source correspondence

* `theorem:sga-approx-conv-specnrmbound` (`main.tex:2467-2591`):
  `lrsga_local_linear_convergence_specNorm`.
* `cor:sga_approx_convergence` (`main.tex:2606-2671`):
  `lrsga_local_linear_convergence_of_contDiff3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Matrix

private lemma toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = (A.mulVec v.ofLp) i :=
  rfl

private lemma mul_toEuclideanLin_apply {m n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private lemma add_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.add_mulVec A B v.ofLp) i

private lemma sub_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.sub_mulVec A B v.ofLp) i

private lemma smul_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.smul_mulVec c A v.ofLp) i

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toEuclideanLin v = v := by
  ext i
  exact congrFun (Matrix.one_mulVec v.ofLp) i

section LRSGAConvergence

/-- **Theorem (`theorem:sga-approx-conv-specnrmbound`)**: let `Ω ⊆ ℝ^{m+n}`,
`w_* ∈ interior Ω` be an SNE point in the interior of `X × Y`, `η, τ > 0`, `F` be `L_F`-Lipschitz
on `Ω`, `D ∂_x f` and `D ∂_y g` be Lipschitz on `Ω` with constants `L_{D ∂_x f}` and
`L_{D ∂_y g}`, and suppose the frozen-skew map `T^*_{η,τ}` satisfies `σ = ‖D T^*_{η,τ}(w_*)‖₂ < 1`.
Then there exist `δ₀, R > 0` with `Metric.closedBall w_* R ⊆ Ω` and `q ∈ [0, 1)` such that for
any initialization `w₀ ∈ Metric.ball w_* R`, `‖μ₀ - D ∂_x f(w_*)‖₂ ≤ δ₀`, and
`‖ν₀ - D ∂_y g(w_*)‖₂ ≤ δ₀`, the LRSGA iterates satisfy `‖w_k - w_*‖ ≤ q ^ k * ‖w₀ - w_*‖` and
converge linearly to `w_*`. -/
theorem lrsga_local_linear_convergence_specNorm {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hwStar_XY : (sumEuclideanEquiv m n).symm wStar ∈ interior (X ×ˢ Y))
    (hwStar_int : wStar ∈ interior Ω)
    (hsne : IsStableNashEquilibrium X Y f g ((sumEuclideanEquiv m n).symm wStar))
    (hf_c2 : ContDiffOn ℝ 2 f ((sumEuclideanEquiv m n) ⁻¹' interior Ω))
    (hg_c2 : ContDiffOn ℝ 2 g ((sumEuclideanEquiv m n) ⁻¹' interior Ω))
    {η τ LF LDf LDg : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hLF : IsLipschitzOnHilbert Ω LF
      (fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))))
    (hLDf_nn : 0 ≤ LDf)
    (hLDf : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
      (jacPartialGradX f x - jacPartialGradX f y).spectralNorm ≤ LDf * ‖x - y‖)
    (hLDg_nn : 0 ≤ LDg)
    (hLDg : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
      (jacPartialGradY g x - jacPartialGradY g y).spectralNorm ≤ LDg * ‖x - y‖)
    (hσ : ‖fderiv ℝ (frozenSkewStepOp
      (fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z)))
      (LinearMap.toContinuousLinearMap
        (gameHessianSkew f g ((sumEuclideanEquiv m n).symm wStar)).toEuclideanLin)
      η τ) wStar‖ < 1) :
    ∃ (δ₀ R q : ℝ), 0 < δ₀ ∧ 0 < R ∧ 0 ≤ q ∧ q < 1 ∧
      Metric.closedBall wStar R ⊆ Ω ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
        (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
        (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ),
        w₀ ∈ Metric.ball wStar R →
        (μ₀ - jacPartialGradX f wStar).spectralNorm ≤ δ₀ →
        (ν₀ - jacPartialGradY g wStar).spectralNorm ≤ δ₀ →
        (∀ k : ℕ, ‖(lrsgaIterate f g η τ w₀ μ₀ ν₀ k).1 - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖) ∧
        Tendsto (fun k ↦ (lrsgaIterate f g η τ w₀ μ₀ ν₀ k).1) atTop (𝓝 wStar) := by
  have hLF_nn : 0 ≤ LF := hLF.1
  let F_euc : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))
  let AStar_mat := gameHessianSkew f g ((sumEuclideanEquiv m n).symm wStar)
  let AStar_op : EuclideanSpace ℝ (Fin m ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    LinearMap.toContinuousLinearMap AStar_mat.toEuclideanLin
  have hopen_pre : IsOpen ((sumEuclideanEquiv m n) ⁻¹' interior Ω) :=
    isOpen_interior.preimage (sumEuclideanCLE m n).continuous
  have hw_pre : (sumEuclideanEquiv m n).symm wStar ∈
      (sumEuclideanEquiv m n) ⁻¹' interior Ω := by
    simpa using hwStar_int
  have hFwStar : F_euc wStar = 0 := by
    dsimp [F_euc]
    rw [← map_zero (sumEuclideanEquiv m n)]
    congr 1
    have hf_diff : DifferentiableAt ℝ (fun x ↦ f (x, ((sumEuclideanEquiv m n).symm wStar).2))
        ((sumEuclideanEquiv m n).symm wStar).1 := by
      have hf1 : DifferentiableAt ℝ f ((sumEuclideanEquiv m n).symm wStar) :=
        (hf_c2.differentiableOn (by decide) _ hw_pre).differentiableAt
          (hopen_pre.mem_nhds hw_pre)
      exact hf1.comp (((sumEuclideanEquiv m n).symm wStar).1)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hg_diff : DifferentiableAt ℝ (fun y ↦ g (((sumEuclideanEquiv m n).symm wStar).1, y))
        ((sumEuclideanEquiv m n).symm wStar).2 := by
      have hg1 : DifferentiableAt ℝ g ((sumEuclideanEquiv m n).symm wStar) :=
        (hg_c2.differentiableOn (by decide) _ hw_pre).differentiableAt
          (hopen_pre.mem_nhds hw_pre)
      exact hg1.comp (((sumEuclideanEquiv m n).symm wStar).2)
        ((differentiableAt_const _).prodMk differentiableAt_id)
    exact gameGradient_eq_zero_of_isTwoPlayerNashEquilibriumOn hsne.1 hwStar_XY hf_diff hg_diff
  have hf_at : ContDiffAt ℝ 2 f ((sumEuclideanEquiv m n).symm wStar) :=
    hf_c2.contDiffAt (hopen_pre.mem_nhds hw_pre)
  have hg_at : ContDiffAt ℝ 2 g ((sumEuclideanEquiv m n).symm wStar) :=
    hg_c2.contDiffAt (hopen_pre.mem_nhds hw_pre)
  have hdx_c1_pre : ContDiffOn ℝ 1 (partialGradX f) ((sumEuclideanEquiv m n) ⁻¹' interior Ω) :=
    contDiffOn_partialGradX hopen_pre hf_c2
  have hdy_c1_pre : ContDiffOn ℝ 1 (partialGradY g) ((sumEuclideanEquiv m n) ⁻¹' interior Ω) :=
    contDiffOn_partialGradY hopen_pre hg_c2
  have hdx_c1 : ContDiffOn ℝ 1
      (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) (interior Ω) := by
    have heq : (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) =
        (partialGradX f) ∘ (sumEuclideanCLE m n).symm := by
      ext z
      simp [sumEuclideanCLE_symm_apply]
    rw [heq]
    exact hdx_c1_pre.comp (sumEuclideanCLE m n).symm.contDiff.contDiffOn
      fun z hz ↦ by simpa [sumEuclideanCLE_symm_apply] using hz
  have hdy_c1 : ContDiffOn ℝ 1
      (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) (interior Ω) := by
    have heq : (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) =
        (partialGradY g) ∘ (sumEuclideanCLE m n).symm := by
      ext z
      simp [sumEuclideanCLE_symm_apply]
    rw [heq]
    exact hdy_c1_pre.comp (sumEuclideanCLE m n).symm.contDiff.contDiffOn
      fun z hz ↦ by simpa [sumEuclideanCLE_symm_apply] using hz
  have hF_c1 : ContDiffOn ℝ 1 F_euc (interior Ω) :=
    contDiffOn_gameGradientEuc isOpen_interior hf_c2 hg_c2
  obtain ⟨Rstar, qstar, hRstar_pos, hσqstar, hqstar_lt1, hcb_int, _, hfroz_contr⟩ :=
    frozenSkew_local_contraction isOpen_interior hwStar_int hFwStar hF_c1 AStar_op η τ hσ
  set q : ℝ := (qstar + 1) / 2
  have hqstar_lt_q : qstar < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hq_pos : 0 < q := lt_of_le_of_lt (le_trans (norm_nonneg _) hσqstar.le) hqstar_lt_q
  set δ : ℝ := (q - qstar) / (η * τ * (LF + 1))
  have hδ_pos : 0 < δ := by
    have : 0 < q - qstar := sub_pos.mpr hqstar_lt_q
    positivity
  set Lmax : ℝ := max LDf LDg
  have hLmax_nn : 0 ≤ Lmax := le_max_of_le_left hLDf_nn
  set δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  set R : ℝ := min Rstar ((1 - q) * δ₀ / (2 * (Lmax + 1)))
  have hR_pos : 0 < R := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt1
    positivity
  have hR_le_Rstar : R ≤ Rstar := min_le_left _ _
  have hcb_Rstar : Metric.closedBall wStar R ⊆ Metric.closedBall wStar Rstar :=
    Metric.closedBall_subset_closedBall hR_le_Rstar
  have hcb_Ω : Metric.closedBall wStar R ⊆ Ω :=
    hcb_Rstar.trans (hcb_int.trans interior_subset)
  have hball_int : Metric.ball wStar R ⊆ interior Ω :=
    Metric.ball_subset_closedBall.trans (hcb_Rstar.trans hcb_int)
  have hball_Ω : Metric.ball wStar R ⊆ Ω :=
    Metric.ball_subset_closedBall.trans hcb_Ω
  have hδ_budget : δ₀ + 2 * R / (1 - q) * Lmax ≤ δ := by
    have h1 : R ≤ (1 - q) * δ₀ / (2 * (Lmax + 1)) := min_le_right _ _
    have hq1_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    have h2 : 2 * R / (1 - q) * Lmax ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq1_pos]
      have hmul : R * (2 * (Lmax + 1)) ≤ (1 - q) * δ₀ :=
        (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    have hδ₀_sum : δ₀ + δ₀ = δ := by dsimp [δ₀]; ring
    linarith
  have hstep_budget : η * τ * LF * δ ≤ q - qstar := by
    dsimp [δ]
    have hden : 0 < η * τ * (LF + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [sub_pos.mpr hqstar_lt_q]
  have hfroz_fix : frozenSkewStepOp F_euc AStar_op η τ wStar = wStar := by
    simp [frozenSkewStepOp_apply, frozenSkewOp_apply, hFwStar]
  refine ⟨δ₀, R, q, hδ₀_pos, hR_pos, hq_pos.le, hq_lt1, hcb_Ω, fun w₀ μ₀ ν₀ hw₀ hμ₀ hν₀ ↦ ?_⟩
  have hw₀_norm_le : ‖w₀ - wStar‖ ≤ R := by
    simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw₀).le
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hgeom_sum_le : ∀ k : ℕ, ∑ l ∈ Finset.range k, q ^ l ≤ 1 / (1 - q) := fun k ↦
    (sum_le_hasSum (Finset.range k) (fun _ _ ↦ pow_nonneg hq_pos.le _)
      (hasSum_geometric_of_lt_one hq_pos.le hq_lt1)).trans_eq (one_div (1 - q)).symm
  have hbudget_X : ∀ k : ℕ,
      δ₀ + 2 * LDf * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l ≤ δ := by
    intro k
    have hsum := hgeom_sum_le k
    have h1 : 2 * LDf * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l ≤
        2 * R / (1 - q) * Lmax := by
      have hLDf_le : LDf ≤ Lmax := le_max_left _ _
      calc 2 * LDf * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l
          ≤ 2 * Lmax * R * (1 / (1 - q)) := by gcongr
        _ = 2 * R / (1 - q) * Lmax := by ring
    linarith
  have hbudget_Y : ∀ k : ℕ,
      δ₀ + 2 * LDg * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l ≤ δ := by
    intro k
    have hsum := hgeom_sum_le k
    have h1 : 2 * LDg * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l ≤
        2 * R / (1 - q) * Lmax := by
      have hLDg_le : LDg ≤ Lmax := le_max_right _ _
      calc 2 * LDg * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l
          ≤ 2 * Lmax * R * (1 / (1 - q)) := by gcongr
        _ = 2 * R / (1 - q) * Lmax := by ring
    linarith
  have hind : ∀ k : ℕ,
      ‖(lrsgaIterate f g η τ w₀ μ₀ ν₀ k).1 - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖ ∧
      (lrsgaIterate f g η τ w₀ μ₀ ν₀ k).1 ∈ Metric.ball wStar R ∧
      ((lrsgaIterate f g η τ w₀ μ₀ ν₀ k).2.1 - jacPartialGradX f wStar).spectralNorm ≤
        δ₀ + 2 * LDf * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l ∧
      ((lrsgaIterate f g η τ w₀ μ₀ ν₀ k).2.2 - jacPartialGradY g wStar).spectralNorm ≤
        δ₀ + 2 * LDg * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l := by
    intro k
    induction k with
    | zero =>
      simp only [lrsgaIterate_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero]
      exact ⟨le_rfl, hw₀, hμ₀, hν₀⟩
    | succ k ih =>
      rcases ih with ⟨hwk_rate, hwk_ball, hμk_bd, hνk_bd⟩
      set st := lrsgaIterate f g η τ w₀ μ₀ ν₀ k
      set w_k := st.1
      set μ_k := st.2.1
      set ν_k := st.2.2
      set w_next := lrsgaStep f g η τ w_k μ_k ν_k
      have hμk_δ : (μ_k - jacPartialGradX f wStar).spectralNorm ≤ δ :=
        hμk_bd.trans (hbudget_X k)
      have hνk_δ : (ν_k - jacPartialGradY g wStar).spectralNorm ≤ δ :=
        hνk_bd.trans (hbudget_Y k)
      have hα_δ : (lrsgaAlpha μ_k ν_k - AStar_mat).spectralNorm ≤ δ :=
        lrsgaAlpha_sub_gameHessianSkew_spectralNorm_le hf_at hg_at hμk_δ hνk_δ
      have hdiff_step : w_next - frozenSkewStepOp F_euc AStar_op η τ w_k =
          (η * τ) • ((lrsgaAlpha μ_k ν_k - AStar_mat).toEuclideanLin (F_euc w_k)) := by
        dsimp only [w_next, F_euc, AStar_op]
        rw [lrsgaStep_apply, frozenSkewStepOp_apply, frozenSkewOp_apply,
          sub_toEuclideanLin_apply (1 : Matrix _ _ ℝ) (τ • lrsgaAlpha μ_k ν_k),
          one_toEuclideanLin_apply, smul_toEuclideanLin_apply,
          sub_toEuclideanLin_apply (lrsgaAlpha μ_k ν_k) AStar_mat]
        simp only [LinearMap.coe_toContinuousLinearMap']
        module
      have hFw_k_bd : ‖F_euc w_k‖ ≤ LF * ‖w_k - wStar‖ := by
        have h1 : ‖F_euc w_k - F_euc wStar‖ ≤ LF * ‖w_k - wStar‖ :=
          hLF.2 (hball_Ω hwk_ball) (interior_subset hwStar_int)
        rwa [hFwStar, sub_zero] at h1
      have hpert_bd : ‖w_next - frozenSkewStepOp F_euc AStar_op η τ w_k‖ ≤
          (η * τ * LF * δ) * ‖w_k - wStar‖ := by
        rw [hdiff_step, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hη hτ)]
        have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm
          (lrsgaAlpha μ_k ν_k - AStar_mat) (F_euc w_k)
        calc (η * τ) * ‖(lrsgaAlpha μ_k ν_k - AStar_mat).toEuclideanLin (F_euc w_k)‖
            ≤ (η * τ) * ((lrsgaAlpha μ_k ν_k - AStar_mat).spectralNorm * ‖F_euc w_k‖) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
          _ ≤ (η * τ) * (δ * (LF * ‖w_k - wStar‖)) := by gcongr
          _ = (η * τ * LF * δ) * ‖w_k - wStar‖ := by ring
      have hfroz_bd : ‖frozenSkewStepOp F_euc AStar_op η τ w_k - wStar‖ ≤
          qstar * ‖w_k - wStar‖ := by
        have h1 := hfroz_contr (hcb_Rstar (Metric.ball_subset_closedBall hwk_ball))
          (Metric.mem_closedBall_self hRstar_pos.le)
        rwa [hfroz_fix] at h1
      have hwn_q_wk : ‖w_next - wStar‖ ≤ q * ‖w_k - wStar‖ := by
        calc ‖w_next - wStar‖
            ≤ ‖w_next - frozenSkewStepOp F_euc AStar_op η τ w_k‖ +
                ‖frozenSkewStepOp F_euc AStar_op η τ w_k - wStar‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (η * τ * LF * δ) * ‖w_k - wStar‖ + qstar * ‖w_k - wStar‖ :=
              add_le_add hpert_bd hfroz_bd
          _ = (η * τ * LF * δ + qstar) * ‖w_k - wStar‖ := by ring
          _ ≤ q * ‖w_k - wStar‖ := by
              gcongr
              linarith
      have hwn_rate : ‖w_next - wStar‖ ≤ q ^ (k + 1) * ‖w₀ - wStar‖ := by
        calc ‖w_next - wStar‖
            ≤ q * ‖w_k - wStar‖ := hwn_q_wk
          _ ≤ q * (q ^ k * ‖w₀ - wStar‖) := by gcongr
          _ = q ^ (k + 1) * ‖w₀ - wStar‖ := by ring
      have hwn_ball : w_next ∈ Metric.ball wStar R := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hqpow : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
        have hw₀_lt : ‖w₀ - wStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw₀
        calc ‖w_next - wStar‖
            ≤ q ^ (k + 1) * ‖w₀ - wStar‖ := hwn_rate
          _ ≤ 1 * ‖w₀ - wStar‖ := mul_le_mul_of_nonneg_right hqpow (norm_nonneg _)
          _ = ‖w₀ - wStar‖ := one_mul _
          _ < R := hw₀_lt
      have hmax_le : max ‖w_next - wStar‖ ‖w_k - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖ := by
        refine max_le ?_ hwk_rate
        calc ‖w_next - wStar‖
            ≤ q * ‖w_k - wStar‖ := hwn_q_wk
          _ ≤ 1 * ‖w_k - wStar‖ := mul_le_mul_of_nonneg_right hq_lt1.le (norm_nonneg _)
          _ = ‖w_k - wStar‖ := one_mul _
          _ ≤ q ^ k * ‖w₀ - wStar‖ := hwk_rate
      have hμ_next_bd := broydenUpdate_jacPartialGradX_spectralNorm_sub_le isOpen_interior hball_int
        (convex_ball wStar R) hdx_c1 hLDf_nn (fun x hx y hy ↦ hLDf (hball_Ω hx) (hball_Ω hy))
        hwk_ball hwn_ball (Metric.mem_ball_self hR_pos) μ_k
      have hν_next_bd := broydenUpdate_jacPartialGradY_spectralNorm_sub_le isOpen_interior hball_int
        (convex_ball wStar R) hdy_c1 hLDg_nn (fun x hx y hy ↦ hLDg (hball_Ω hx) (hball_Ω hy))
        hwk_ball hwn_ball (Metric.mem_ball_self hR_pos) ν_k
      have hμ_next_final :
          ((lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).2.1 - jacPartialGradX f wStar).spectralNorm ≤
            δ₀ + 2 * LDf * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range (k + 1), q ^ l := by
        have hstep_μ : (lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).2.1 =
            (broydenUpdate (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm
                ((finSumEucIso m n).symm z)))
              (μ_k.reindex (Equiv.refl _) finSumFinEquiv)
              (finSumEucIso m n w_k) (finSumEucIso m n w_next)).reindex
              (Equiv.refl _) finSumFinEquiv.symm :=
          lrsgaIterate_succ_snd_fst f g η τ w₀ μ₀ ν₀ k
        rw [hstep_μ, Finset.sum_range_succ]
        calc _ ≤ (μ_k - jacPartialGradX f wStar).spectralNorm +
                2 * LDf * max ‖w_next - wStar‖ ‖w_k - wStar‖ := hμ_next_bd
          _ ≤ (δ₀ + 2 * LDf * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l) +
                2 * LDf * (q ^ k * ‖w₀ - wStar‖) := by gcongr
          _ = δ₀ + 2 * LDf * ‖w₀ - wStar‖ * (∑ l ∈ Finset.range k, q ^ l + q ^ k) := by ring
      have hν_next_final :
          ((lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).2.2 - jacPartialGradY g wStar).spectralNorm ≤
            δ₀ + 2 * LDg * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range (k + 1), q ^ l := by
        have hstep_ν : (lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).2.2 =
            (broydenUpdate (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm
                ((finSumEucIso m n).symm z)))
              (ν_k.reindex (Equiv.refl _) finSumFinEquiv)
              (finSumEucIso m n w_k) (finSumEucIso m n w_next)).reindex
              (Equiv.refl _) finSumFinEquiv.symm :=
          lrsgaIterate_succ_snd_snd f g η τ w₀ μ₀ ν₀ k
        rw [hstep_ν, Finset.sum_range_succ]
        calc _ ≤ (ν_k - jacPartialGradY g wStar).spectralNorm +
                2 * LDg * max ‖w_next - wStar‖ ‖w_k - wStar‖ := hν_next_bd
          _ ≤ (δ₀ + 2 * LDg * ‖w₀ - wStar‖ * ∑ l ∈ Finset.range k, q ^ l) +
                2 * LDg * (q ^ k * ‖w₀ - wStar‖) := by gcongr
          _ = δ₀ + 2 * LDg * ‖w₀ - wStar‖ * (∑ l ∈ Finset.range k, q ^ l + q ^ k) := by ring
      exact ⟨hwn_rate, hwn_ball, hμ_next_final, hν_next_final⟩
  refine ⟨fun k ↦ (hind k).1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hind k).1) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).mul_const ‖w₀ - wStar‖

private lemma exists_lipschitz_on_closedBall_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U)
    {wStar : E} {r : ℝ} (hcb : Metric.closedBall wStar r ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ⦃x⦄, x ∈ Metric.closedBall wStar r → ∀ ⦃y⦄, y ∈ Metric.closedBall wStar r →
        ‖G x - G y‖ ≤ L * ‖x - y‖ := by
  have hdG_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ G z‖) (Metric.closedBall wStar r) :=
    ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).mono hcb).norm
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall wStar r).image_of_continuousOn hdG_cont).bddAbove
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Metric.closedBall wStar r, DifferentiableAt ℝ G z := fun z hz ↦
    (hG.differentiableOn one_ne_zero z (hcb hz)).differentiableAt (hU.mem_nhds (hcb hz))
  have hbd : ∀ z ∈ Metric.closedBall wStar r, ‖fderiv ℝ G z‖ ≤ max M₀ 0 := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  simpa only [dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_closedBall wStar r) hy hx

private lemma exists_spectralNorm_lipschitz_jacPartialGradX {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 3 f ((sumEuclideanEquiv m n) ⁻¹' U))
    {wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)} {r : ℝ} (hcb : Metric.closedBall wStar r ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ⦃x⦄, x ∈ Metric.closedBall wStar r → ∀ ⦃y⦄, y ∈ Metric.closedBall wStar r →
        (jacPartialGradX f x - jacPartialGradX f y).spectralNorm ≤ L * ‖x - y‖ := by
  have hopen_pre : IsOpen ((sumEuclideanEquiv m n) ⁻¹' U) :=
    hU.preimage (sumEuclideanCLE m n).continuous
  have hdx_c2 : ContDiffOn ℝ 2 (partialGradX f) ((sumEuclideanEquiv m n) ⁻¹' U) :=
    contDiffOn_partialGradX hopen_pre hf
  let Ψx : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)
  have hdx_euc : ContDiffOn ℝ 2 Ψx U := by
    have heq : Ψx = (partialGradX f) ∘ (sumEuclideanCLE m n).symm := by
      ext z
      simp [Ψx, sumEuclideanCLE_symm_apply]
    rw [heq]
    exact hdx_c2.comp (sumEuclideanCLE m n).symm.contDiff.contDiffOn
      fun z hz ↦ by simpa [sumEuclideanCLE_symm_apply] using hz
  obtain ⟨L, hL_nn, hL⟩ := exists_lipschitz_on_closedBall_of_contDiffOn hU
    (hdx_euc.fderiv_of_isOpen hU le_rfl) hcb
  refine ⟨L, hL_nn, fun x hx y hy ↦ ?_⟩
  rw [Matrix.spectralNorm_le_iff (mul_nonneg hL_nn (norm_nonneg _))]
  intro v
  have hlin : (jacPartialGradX f x - jacPartialGradX f y).toEuclideanLin v =
      (fderiv ℝ Ψx x - fderiv ℝ Ψx y) v := by
    rw [sub_toEuclideanLin_apply, sub_apply]
    have hx_eq : (jacPartialGradX f x).toEuclideanLin v = fderiv ℝ Ψx x v :=
      jacobianMatrix_toEuclideanLin (Φ := Ψx) (w := x) v
    have hy_eq : (jacPartialGradX f y).toEuclideanLin v = fderiv ℝ Ψx y v :=
      jacobianMatrix_toEuclideanLin (Φ := Ψx) (w := y) v
    rw [hx_eq, hy_eq]
  rw [hlin]
  calc ‖(fderiv ℝ Ψx x - fderiv ℝ Ψx y) v‖
      ≤ ‖fderiv ℝ Ψx x - fderiv ℝ Ψx y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ (L * ‖x - y‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hL hx hy) (norm_nonneg v)

private lemma exists_spectralNorm_lipschitz_jacPartialGradY {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 3 g ((sumEuclideanEquiv m n) ⁻¹' U))
    {wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)} {r : ℝ} (hcb : Metric.closedBall wStar r ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ⦃x⦄, x ∈ Metric.closedBall wStar r → ∀ ⦃y⦄, y ∈ Metric.closedBall wStar r →
        (jacPartialGradY g x - jacPartialGradY g y).spectralNorm ≤ L * ‖x - y‖ := by
  have hopen_pre : IsOpen ((sumEuclideanEquiv m n) ⁻¹' U) :=
    hU.preimage (sumEuclideanCLE m n).continuous
  have hdy_c2 : ContDiffOn ℝ 2 (partialGradY g) ((sumEuclideanEquiv m n) ⁻¹' U) :=
    contDiffOn_partialGradY hopen_pre hg
  let Ψy : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)
  have hdy_euc : ContDiffOn ℝ 2 Ψy U := by
    have heq : Ψy = (partialGradY g) ∘ (sumEuclideanCLE m n).symm := by
      ext z
      simp [Ψy, sumEuclideanCLE_symm_apply]
    rw [heq]
    exact hdy_c2.comp (sumEuclideanCLE m n).symm.contDiff.contDiffOn
      fun z hz ↦ by simpa [sumEuclideanCLE_symm_apply] using hz
  obtain ⟨L, hL_nn, hL⟩ := exists_lipschitz_on_closedBall_of_contDiffOn hU
    (hdy_euc.fderiv_of_isOpen hU le_rfl) hcb
  refine ⟨L, hL_nn, fun x hx y hy ↦ ?_⟩
  rw [Matrix.spectralNorm_le_iff (mul_nonneg hL_nn (norm_nonneg _))]
  intro v
  have hlin : (jacPartialGradY g x - jacPartialGradY g y).toEuclideanLin v =
      (fderiv ℝ Ψy x - fderiv ℝ Ψy y) v := by
    rw [sub_toEuclideanLin_apply, sub_apply]
    have hx_eq : (jacPartialGradY g x).toEuclideanLin v = fderiv ℝ Ψy x v :=
      jacobianMatrix_toEuclideanLin (Φ := Ψy) (w := x) v
    have hy_eq : (jacPartialGradY g y).toEuclideanLin v = fderiv ℝ Ψy y v :=
      jacobianMatrix_toEuclideanLin (Φ := Ψy) (w := y) v
    rw [hx_eq, hy_eq]
  rw [hlin]
  calc ‖(fderiv ℝ Ψy x - fderiv ℝ Ψy y) v‖
      ≤ ‖fderiv ℝ Ψy x - fderiv ℝ Ψy y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ (L * ‖x - y‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hL hx hy) (norm_nonneg v)

private lemma fderiv_gameGradientEuc_eq {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hf : DifferentiableAt ℝ (partialGradX f) ((sumEuclideanEquiv m n).symm wStar))
    (hg : DifferentiableAt ℝ (partialGradY g) ((sumEuclideanEquiv m n).symm wStar))
    (v : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    fderiv ℝ
      (fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z)))
      wStar v =
      (gameHessian f g ((sumEuclideanEquiv m n).symm wStar)).toEuclideanLin v := by
  let zStar := (sumEuclideanEquiv m n).symm wStar
  have hdG : DifferentiableAt ℝ (gameGradient f g) zStar := hf.prodMk hg
  have hcomp :
      (fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))) =
      (sumEuclideanCLE m n) ∘ ((gameGradient f g) ∘ (sumEuclideanCLE m n).symm) := by
    ext z
    simp [sumEuclideanCLE_symm_apply]
  have hd_inner : DifferentiableAt ℝ ((gameGradient f g) ∘ (sumEuclideanCLE m n).symm) wStar := by
    have hdG' : DifferentiableAt ℝ (gameGradient f g) ((sumEuclideanCLE m n).symm wStar) := by
      simpa [zStar, sumEuclideanCLE_symm_apply] using hdG
    exact hdG'.comp wStar (sumEuclideanCLE m n).symm.differentiableAt
  rw [hcomp, fderiv_comp wStar (sumEuclideanCLE m n).differentiableAt hd_inner,
    fderiv_comp wStar (by simpa [zStar, sumEuclideanCLE_symm_apply] using hdG)
      (sumEuclideanCLE m n).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv, ContinuousLinearEquiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sumEuclideanCLE_apply, sumEuclideanCLE_symm_apply]
  let u := (sumEuclideanEquiv m n).symm v
  let b : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun j₁ ↦ (EuclideanSpace.single j₁ (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))
      (fun j₂ ↦ ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j₂ (1 : ℝ)))
  have hu_sum : u = ∑ j : Fin m ⊕ Fin n, v.ofLp j • b j := by
    refine Prod.ext ?_ ?_
    · rw [Fintype.sum_sum_type, Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp only [b, Sum.elim_inl, Sum.elim_inr, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero]
      ext i
      have hsum := map_sum (WithLp.linearEquiv 2 ℝ (Fin m → ℝ))
        (fun j : Fin m ↦ v.ofLp (Sum.inl j) • EuclideanSpace.single j (1 : ℝ)) Finset.univ
      change v.ofLp (Sum.inl i) =
        (∑ x : Fin m, v.ofLp (Sum.inl x) • EuclideanSpace.single x (1 : ℝ)).ofLp i
      rw [show (∑ x : Fin m, v.ofLp (Sum.inl x) • EuclideanSpace.single x (1 : ℝ)).ofLp =
          ∑ x : Fin m, (v.ofLp (Sum.inl x) • EuclideanSpace.single x (1 : ℝ)).ofLp from hsum]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    · rw [Fintype.sum_sum_type, Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [b, Sum.elim_inl, Sum.elim_inr, Prod.smul_snd, smul_zero,
        Finset.sum_const_zero, zero_add]
      ext j
      have hsum := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun x : Fin n ↦ v.ofLp (Sum.inr x) • EuclideanSpace.single x (1 : ℝ)) Finset.univ
      change v.ofLp (Sum.inr j) =
        (∑ x : Fin n, v.ofLp (Sum.inr x) • EuclideanSpace.single x (1 : ℝ)).ofLp j
      rw [show (∑ x : Fin n, v.ofLp (Sum.inr x) • EuclideanSpace.single x (1 : ℝ)).ofLp =
          ∑ x : Fin n, (v.ofLp (Sum.inr x) • EuclideanSpace.single x (1 : ℝ)).ofLp from hsum]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  change sumEuclideanEquiv m n (fderiv ℝ (gameGradient f g) zStar u) =
    (gameHessian f g zStar).toEuclideanLin v
  rw [hu_sum, map_sum, map_sum]
  ext k
  have hsum_euc := map_sum (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Fin n → ℝ))
    (fun j : Fin m ⊕ Fin n ↦
      v.ofLp j • sumEuclideanEquiv m n (fderiv ℝ (gameGradient f g) zStar (b j)))
    Finset.univ
  simp only [map_smul]
  rw [show (∑ x : Fin m ⊕ Fin n, v.ofLp x • sumEuclideanEquiv m n
      ((fderiv ℝ (gameGradient f g) zStar) (b x))).ofLp =
      ∑ x : Fin m ⊕ Fin n, (v.ofLp x • sumEuclideanEquiv m n
        ((fderiv ℝ (gameGradient f g) zStar) (b x))).ofLp from hsum_euc]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_apply, Matrix.mulVec, dotProduct, gameHessian_apply, b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases k with
  | inl i =>
    simp only [sumEuclideanEquiv_apply_inl, Sum.elim_inl]
    ring
  | inr i =>
    simp only [sumEuclideanEquiv_apply_inr, Sum.elim_inr]
    ring

/-- **Corollary (`cor:sga_approx_convergence`)**: let `Ω ⊆ ℝ^{m+n}`, `w_* ∈ interior Ω`
be an SNE point in `interior (X × Y)` whose symmetric Hessian part `S(w_*)` is positive definite,
and `f, g` be `C³` on `interior Ω`. Then there exist `η, τ, δ₀, R > 0` with
`Metric.closedBall w_* R ⊆ Ω` and `q ∈ [0, 1)` such that for any `w₀ ∈ Metric.ball w_* R`,
`‖μ₀ - D ∂_x f(w₀)‖₂ ≤ δ₀`, and `‖ν₀ - D ∂_y g(w₀)‖₂ ≤ δ₀`, the LRSGA iterates satisfy
`‖w_k - w_*‖ ≤ q ^ k * ‖w₀ - w_*‖` and converge linearly to `w_*`. -/
theorem lrsga_local_linear_convergence_of_contDiff3 {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hwStar_XY : (sumEuclideanEquiv m n).symm wStar ∈ interior (X ×ˢ Y))
    (hwStar_int : wStar ∈ interior Ω)
    (hf_c3 : ContDiffOn ℝ 3 f ((sumEuclideanEquiv m n) ⁻¹' interior Ω))
    (hg_c3 : ContDiffOn ℝ 3 g ((sumEuclideanEquiv m n) ⁻¹' interior Ω))
    (hsne : IsStableNashEquilibrium X Y f g ((sumEuclideanEquiv m n).symm wStar))
    (hS_pd : (gameHessianSymm f g ((sumEuclideanEquiv m n).symm wStar)).PosDef) :
    ∃ (η τ δ₀ R q : ℝ), 0 < η ∧ 0 < τ ∧ 0 < δ₀ ∧ 0 < R ∧ 0 ≤ q ∧ q < 1 ∧
      Metric.closedBall wStar R ⊆ Ω ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
        (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
        (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ),
        w₀ ∈ Metric.ball wStar R →
        (μ₀ - jacPartialGradX f w₀).spectralNorm ≤ δ₀ →
        (ν₀ - jacPartialGradY g w₀).spectralNorm ≤ δ₀ →
        (∀ k : ℕ, ‖(lrsgaIterate f g η τ w₀ μ₀ ν₀ k).1 - wStar‖ ≤ q ^ k * ‖w₀ - wStar‖) ∧
        Tendsto (fun k ↦ (lrsgaIterate f g η τ w₀ μ₀ ν₀ k).1) atTop (𝓝 wStar) := by
  obtain ⟨r_open, hr_open, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior wStar hwStar_int
  set r₀ : ℝ := r_open / 2
  have hr₀ : 0 < r₀ := by positivity
  have hcb₀_int : Metric.closedBall wStar r₀ ⊆ interior Ω :=
    (Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hball_int
  by_cases hmn : 1 ≤ m + n
  · let F_euc : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
      fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))
    have hopen_pre : IsOpen ((sumEuclideanEquiv m n) ⁻¹' interior Ω) :=
      isOpen_interior.preimage (sumEuclideanCLE m n).continuous
    have hf_c2 : ContDiffOn ℝ 2 f ((sumEuclideanEquiv m n) ⁻¹' interior Ω) :=
      hf_c3.of_le (by decide)
    have hg_c2 : ContDiffOn ℝ 2 g ((sumEuclideanEquiv m n) ⁻¹' interior Ω) :=
      hg_c3.of_le (by decide)
    have hF_c1 : ContDiffOn ℝ 1 F_euc (interior Ω) :=
      contDiffOn_gameGradientEuc isOpen_interior hf_c2 hg_c2
    obtain ⟨LF, hLF_nn, hLF_cb⟩ :=
      exists_lipschitz_on_closedBall_of_contDiffOn isOpen_interior hF_c1 hcb₀_int
    obtain ⟨Lx, hLx_nn, hLx_cb⟩ :=
      exists_spectralNorm_lipschitz_jacPartialGradX isOpen_interior hf_c3 hcb₀_int
    obtain ⟨Ly, hLy_nn, hLy_cb⟩ :=
      exists_spectralNorm_lipschitz_jacPartialGradY isOpen_interior hg_c3 hcb₀_int
    let zStar := (sumEuclideanEquiv m n).symm wStar
    let HStar := gameHessian f g zStar
    let SStar := gameHessianSymm f g zStar
    let AStar_mat := gameHessianSkew f g zStar
    let AStar_op : EuclideanSpace ℝ (Fin m ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
      LinearMap.toContinuousLinearMap AStar_mat.toEuclideanLin
    let e := finSumFinEquiv (m := m) (n := n)
    let eIso := finSumEucIso m n
    let H_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := HStar.reindex e e
    let S_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := (1 / 2 : ℝ) • (H_fin + H_finᵀ)
    let A_fin : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := (1 / 2 : ℝ) • (H_fin - H_finᵀ)
    have hS_fin_herm : S_fin.IsHermitian := by
      ext i j
      simp [S_fin, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.transpose_apply]
      ring
    have hS_fin_pd : S_fin.PosDef := by
      have hS_eq : S_fin = SStar.submatrix e.symm e.symm := by
        ext i j
        simp only [S_fin, SStar, gameHessianSymm_apply, H_fin, Matrix.smul_apply,
          Matrix.add_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        ring
      rw [hS_eq]
      exact hS_pd.submatrix e.symm.injective
    let _instNe : Nonempty (Fin (m + n)) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩⟩
    have hlam_pos : 0 < hS_fin_herm.minEigenvalue :=
      hS_fin_herm.posDef_iff_minEigenvalue_pos.mp hS_fin_pd
    have hS_fin_sn_pos : 0 < S_fin.spectralNorm :=
      lt_of_le_of_ne (Matrix.spectralNorm_nonneg S_fin) fun h0 ↦ by
        have hS0 : S_fin = 0 := (Matrix.spectralNorm_eq_zero_iff S_fin).mp h0.symm
        let u : EuclideanSpace ℝ (Fin (m + n)) :=
          EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩ 1
        have hu_ne : u ≠ 0 := by
          intro h
          have h0u := congrFun (congrArg WithLp.ofLp h)
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hmn⟩
          simp [u, EuclideanSpace.single] at h0u
        have hlb := hS_fin_herm.minEigenvalue_mul_norm_sq_le_re_inner u
        rw [RCLike.re_to_real, real_inner_comm] at hlb
        have hzero : S_fin.toEuclideanLin u = 0 := by rw [hS0, map_zero, LinearMap.zero_apply]
        rw [hzero, inner_zero_left] at hlb
        linarith [mul_pos hlam_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))]
    set τ : ℝ := (2 * hS_fin_herm.minEigenvalue / S_fin.spectralNorm ^ 2) / 2
    have hτ : 0 < τ := by positivity
    have hτ_lt : τ < 2 * hS_fin_herm.minEigenvalue / S_fin.spectralNorm ^ 2 := by
      have : 0 < 2 * hS_fin_herm.minEigenvalue / S_fin.spectralNorm ^ 2 := by positivity
      dsimp [τ]; linarith
    have hstrong_fin := quadraticGame_skewPrecond_stronglyMonotone hmn
      (Or.inl ⟨hS_fin_herm, hlam_pos, hτ, hτ_lt⟩)
    let BStar : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
      fun z ↦ ((1 - τ • AStar_mat) * HStar).toEuclideanLin z
    have hA_fin_reindex : A_fin = AStar_mat.reindex e e := by
      ext i j
      simp only [A_fin, AStar_mat, H_fin, gameHessianSkew_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply]
      ring
    have hstrong_B : IsStronglyMonotoneOnHilbert Set.univ
        ((τ / 2) * (H_fin.singularValue (m + n - 1)) ^ 2) BStar := by
      refine ⟨hstrong_fin.1, fun z _ v _ ↦ ?_⟩
      have hfin_apply : ((1 - τ • A_fin) * H_fin).toEuclideanLin (eIso (z - v)) =
          eIso (BStar (z - v)) := by
        dsimp only [BStar]
        rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
        have h1 : H_fin.toEuclideanLin (eIso (z - v)) = eIso (HStar.toEuclideanLin (z - v)) := by
          rw [toEuclideanLin_reindex_self, eIso.symm_apply_apply]
        have hA_fin_lin : ∀ w : EuclideanSpace ℝ (Fin m ⊕ Fin n),
            A_fin.toEuclideanLin (eIso w) = eIso (AStar_mat.toEuclideanLin w) := fun w ↦ by
          rw [hA_fin_reindex, toEuclideanLin_reindex_self, eIso.symm_apply_apply]
        have h2 : ∀ w : EuclideanSpace ℝ (Fin m ⊕ Fin n),
            (1 - τ • A_fin).toEuclideanLin (eIso w) =
              eIso ((1 - τ • AStar_mat).toEuclideanLin w) := by
          intro w
          rw [sub_toEuclideanLin_apply (1 : Matrix _ _ ℝ) (τ • A_fin),
            one_toEuclideanLin_apply, smul_toEuclideanLin_apply τ A_fin,
            sub_toEuclideanLin_apply (1 : Matrix _ _ ℝ) (τ • AStar_mat),
            one_toEuclideanLin_apply, smul_toEuclideanLin_apply τ AStar_mat,
            hA_fin_lin, map_sub, map_smul]
        rw [h1, h2]
      have hsub := hstrong_fin.2 (eIso (z - v)) (Set.mem_univ _)
        (0 : EuclideanSpace ℝ (Fin (m + n))) (Set.mem_univ _)
      simp only [map_zero, sub_zero, eIso.norm_map] at hsub
      have hA_fin_def : A_fin = (1 / 2 : ℝ) • (H_fin - H_finᵀ) := rfl
      rw [← hA_fin_def, hfin_apply, eIso.inner_map_map] at hsub
      have hlin_sub : BStar z - BStar v = BStar (z - v) := by
        dsimp [BStar]
        rw [← map_sub]
      rwa [hlin_sub]
    set h_mon : ℝ := (τ / 2) * (H_fin.singularValue (m + n - 1)) ^ 2
    have hh_pos : 0 < h_mon := hstrong_fin.1
    set L_B : ℝ := ((1 - τ • AStar_mat) * HStar).spectralNorm + 1
    have hLB_pos : 0 < L_B := by
      dsimp [L_B]
      linarith [Matrix.spectralNorm_nonneg ((1 - τ • AStar_mat) * HStar)]
    have hLB : IsLipschitzOnHilbert Set.univ L_B BStar := by
      refine ⟨hLB_pos.le, fun z _ v _ ↦ ?_⟩
      have hlin_sub : BStar z - BStar v = BStar (z - v) := by
        dsimp [BStar]
        rw [← map_sub]
      rw [hlin_sub]
      calc ‖BStar (z - v)‖
          ≤ ((1 - τ • AStar_mat) * HStar).spectralNorm * ‖z - v‖ :=
            Matrix.norm_toEuclideanLin_le_spectralNorm _ _
        _ ≤ L_B * ‖z - v‖ := by gcongr; linarith
    set η : ℝ := h_mon / L_B ^ 2
    have hη : 0 < η := by positivity
    have hη_lt : η < 2 * h_mon / L_B ^ 2 := by
      have hpos : 0 < h_mon / L_B ^ 2 := div_pos hh_pos (sq_pos_of_pos hLB_pos)
      calc η = h_mon / L_B ^ 2 := rfl
        _ < 2 * (h_mon / L_B ^ 2) := lt_mul_of_one_lt_left hpos one_lt_two
        _ = 2 * h_mon / L_B ^ 2 := (mul_div_assoc 2 h_mon (L_B ^ 2)).symm
    obtain ⟨q₀, -, hq₀_lt1, hcontr_B⟩ :=
      stronglyMonotone_forwardStep_contraction hLB hstrong_B hη hη_lt
    have hw_pre : zStar ∈ (sumEuclideanEquiv m n) ⁻¹' interior Ω := by
      simpa [zStar] using hwStar_int
    have hf_diff_dx : DifferentiableAt ℝ (partialGradX f) zStar :=
      ((contDiffOn_partialGradX hopen_pre hf_c2).differentiableOn one_ne_zero _
        hw_pre).differentiableAt (hopen_pre.mem_nhds hw_pre)
    have hg_diff_dy : DifferentiableAt ℝ (partialGradY g) zStar :=
      ((contDiffOn_partialGradY hopen_pre hg_c2).differentiableOn one_ne_zero _
        hw_pre).differentiableAt (hopen_pre.mem_nhds hw_pre)
    have hσ : ‖fderiv ℝ (frozenSkewStepOp F_euc AStar_op η τ) wStar‖ < 1 := by
      have hF_diff : DifferentiableAt ℝ F_euc wStar :=
        (hF_c1.differentiableOn one_ne_zero _ hwStar_int).differentiableAt
          (isOpen_interior.mem_nhds hwStar_int)
      have hfderiv_eq : ∀ v : EuclideanSpace ℝ (Fin m ⊕ Fin n),
          fderiv ℝ (frozenSkewStepOp F_euc AStar_op η τ) wStar v = forwardStepOp BStar η v := by
        intro v
        have hF_deriv : fderiv ℝ F_euc wStar v = HStar.toEuclideanLin v :=
          fderiv_gameGradientEuc_eq hf_diff_dx hg_diff_dy v
        rw [(hasFDerivAt_frozenSkewStepOp hF_diff AStar_op η τ).fderiv]
        simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq,
          smul_apply, ContinuousLinearMap.comp_apply,
          forwardStepOp_apply, BStar, AStar_op, LinearMap.coe_toContinuousLinearMap']
        rw [hF_deriv, sub_mul, one_mul, smul_mul_assoc,
          sub_toEuclideanLin_apply, smul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
      have hop_le : ‖fderiv ℝ (frozenSkewStepOp F_euc AStar_op η τ) wStar‖ ≤ (q₀ : ℝ) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg q₀) fun v ↦ ?_
        rw [hfderiv_eq v]
        have h0 : forwardStepOp BStar η 0 = 0 := by simp [forwardStepOp_apply, BStar]
        have hc := hcontr_B (Set.mem_univ v) (Set.mem_univ 0)
        rwa [h0, sub_zero, sub_zero] at hc
      exact lt_of_le_of_lt hop_le hq₀_lt1
    have hwStar_int_cb₀ : wStar ∈ interior (Metric.closedBall wStar r₀) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr₀)
    have hpre_sub : (sumEuclideanEquiv m n) ⁻¹' interior (Metric.closedBall wStar r₀) ⊆
        (sumEuclideanEquiv m n) ⁻¹' interior Ω :=
      Set.preimage_mono ((interior_mono hcb₀_int).trans_eq interior_interior)
    obtain ⟨δ₁, R₁, q, hδ₁_pos, hR₁_pos, hq0, hq1, hcb_R₁, hconv_spec⟩ :=
      lrsga_local_linear_convergence_specNorm hwStar_XY hwStar_int_cb₀
        hsne (hf_c2.mono hpre_sub) (hg_c2.mono hpre_sub) hη hτ ⟨hLF_nn, hLF_cb⟩
        hLx_nn hLx_cb hLy_nn hLy_cb hσ
    set δ₀ : ℝ := δ₁ / 2
    have hδ₀_pos : 0 < δ₀ := by positivity
    set R : ℝ := min R₁ (δ₀ / (max Lx Ly + 1))
    have hR_pos : 0 < R := by positivity
    have hR_le_R₁ : R ≤ R₁ := min_le_left _ _
    have hcb_R : Metric.closedBall wStar R ⊆ Ω :=
      (Metric.closedBall_subset_closedBall hR_le_R₁).trans
        (hcb_R₁.trans (hcb₀_int.trans interior_subset))
    refine ⟨η, τ, δ₀, R, q, hη, hτ, hδ₀_pos, hR_pos, hq0, hq1, hcb_R, fun w₀ μ₀ ν₀ hw₀ hμ₀ hν₀ ↦ ?_⟩
    have hw₀_R₁ : w₀ ∈ Metric.ball wStar R₁ := Metric.ball_subset_ball hR_le_R₁ hw₀
    have hw₀_cb₀ : w₀ ∈ Metric.closedBall wStar r₀ :=
      hcb_R₁ (Metric.ball_subset_closedBall hw₀_R₁)
    have hwStar_cb₀ : wStar ∈ Metric.closedBall wStar r₀ := Metric.mem_closedBall_self hr₀.le
    have hw₀_norm_le : ‖w₀ - wStar‖ ≤ R := by
      simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw₀).le
    have hR_lip : R * (max Lx Ly + 1) ≤ δ₀ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hμ₀_star : (μ₀ - jacPartialGradX f wStar).spectralNorm ≤ δ₁ := by
      have hsplit : μ₀ - jacPartialGradX f wStar =
          (μ₀ - jacPartialGradX f w₀) + (jacPartialGradX f w₀ - jacPartialGradX f wStar) := by
        abel
      rw [hsplit]
      have hLx_le : Lx ≤ max Lx Ly + 1 :=
        (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      calc ((μ₀ - jacPartialGradX f w₀) +
              (jacPartialGradX f w₀ - jacPartialGradX f wStar)).spectralNorm
          ≤ (μ₀ - jacPartialGradX f w₀).spectralNorm +
              (jacPartialGradX f w₀ - jacPartialGradX f wStar).spectralNorm :=
            Matrix.spectralNorm_add_le _ _
        _ ≤ δ₀ + Lx * ‖w₀ - wStar‖ := add_le_add hμ₀ (hLx_cb hw₀_cb₀ hwStar_cb₀)
        _ ≤ δ₀ + (max Lx Ly + 1) * R := by gcongr
        _ ≤ δ₀ + δ₀ := by linarith
        _ = δ₁ := by dsimp [δ₀]; ring
    have hν₀_star : (ν₀ - jacPartialGradY g wStar).spectralNorm ≤ δ₁ := by
      have hsplit : ν₀ - jacPartialGradY g wStar =
          (ν₀ - jacPartialGradY g w₀) + (jacPartialGradY g w₀ - jacPartialGradY g wStar) := by
        abel
      rw [hsplit]
      have hLy_le : Ly ≤ max Lx Ly + 1 :=
        (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      calc ((ν₀ - jacPartialGradY g w₀) +
              (jacPartialGradY g w₀ - jacPartialGradY g wStar)).spectralNorm
          ≤ (ν₀ - jacPartialGradY g w₀).spectralNorm +
              (jacPartialGradY g w₀ - jacPartialGradY g wStar).spectralNorm :=
            Matrix.spectralNorm_add_le _ _
        _ ≤ δ₀ + Ly * ‖w₀ - wStar‖ := add_le_add hν₀ (hLy_cb hw₀_cb₀ hwStar_cb₀)
        _ ≤ δ₀ + (max Lx Ly + 1) * R := by gcongr
        _ ≤ δ₀ + δ₀ := by linarith
        _ = δ₁ := by dsimp [δ₀]; ring
    exact hconv_spec w₀ μ₀ ν₀ hw₀_R₁ hμ₀_star hν₀_star
  · have hmn0 : m + n = 0 := Nat.eq_zero_of_not_pos hmn
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hmn0 ▸ Nat.le_add_right m n)
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hmn0 ▸ Nat.le_add_left n m)
    subst hm0; subst hn0
    refine ⟨1, 1, 1, r₀, 0, zero_lt_one, zero_lt_one, zero_lt_one, hr₀, le_rfl, zero_lt_one,
      hcb₀_int.trans interior_subset, fun w₀ μ₀ ν₀ _ _ _ ↦ ?_⟩
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0 ⊕ Fin 0)) := inferInstance
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [Subsingleton.elim (lrsgaIterate f g 1 1 w₀ μ₀ ν₀ k).1 wStar, sub_self, norm_zero]
      positivity
    · have heq : (fun k ↦ (lrsgaIterate f g 1 1 w₀ μ₀ ν₀ k).1) = fun _ ↦ wStar :=
        funext fun k ↦ Subsingleton.elim _ _
      rw [heq]
      exact tendsto_const_nhds

end LRSGAConvergence

end Papers.arxiv_2510_25716
