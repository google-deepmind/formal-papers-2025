module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.LandingFlowBase

import Papers.arxiv_2509_23357.ScoreProjection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact

/-!
# Discretized Landing Flow, Denoising Riemannian Gradient Descent, and Convergence Analysis

Formalizes Appendix G Lemma 23 (`lem:estimatesFlow`), Appendix G.1 Theorem 24 (`tubularStepBound`
and forward invariance of $\mathcal{T}(\tau)$ under discretized landing iterations), and Section 5
Theorem 5 (`thm:riemannianGradientDescent`, Denoising Riemannian Gradient Descent convergence) of
`arXiv:2509.23357v2` under standard Lean axioms inside `namespace Papers.arxiv_2509_23357`.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Closed Tubular Neighborhoods, Repaired Smoothness Constant, and Descent Lemma -/

section SetupAndHelpers

/-- Closed tubular neighborhood $\{x \mid \mathrm{dist}_{\mathcal{M}}(x) \le \tau\}$ of radius
$\tau$ around $\mathcal{M} \subseteq \mathbb{R}^d$, realized via `Metric.cthickening τ M`. -/
@[expose] def closedTubularNhbd {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening τ M

/-- Definitional unfolding of `closedTubularNhbd`. -/
theorem closedTubularNhbd_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    closedTubularNhbd M τ = Metric.cthickening τ M := rfl

/-- For nonempty $\mathcal{M}$ and $0 \le \tau$, membership in `closedTubularNhbd M τ` is
equivalent to $\mathrm{dist}_{\mathcal{M}}(x) \le \tau$. -/
@[simp]
theorem mem_closedTubularNhbd_iff_infDist_le {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : M.Nonempty) {τ : ℝ} (hτ : 0 ≤ τ) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedTubularNhbd M τ ↔ Metric.infDist x M ≤ τ := by
  rw [closedTubularNhbd_def, Metric.mem_cthickening_iff,
    ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hM) hτ]; rfl

/-- Every open tubular neighborhood $\mathcal{T}(\tau)$ is contained in
`closedTubularNhbd M τ`. -/
theorem tubularNhbd_subset_closedTubularNhbd {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) : tubularNhbd M τ ⊆ closedTubularNhbd M τ :=
  Metric.thickening_subset_cthickening τ M

/-- Monotonicity of `closedTubularNhbd` in the radius. -/
theorem closedTubularNhbd_mono {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {τ₁ τ₂ : ℝ}
    (h : τ₁ ≤ τ₂) : closedTubularNhbd M τ₁ ⊆ closedTubularNhbd M τ₂ :=
  Metric.cthickening_mono h M

/-- If $0 < \tau_2$ and $\tau_1 < \tau_2$, then `closedTubularNhbd M τ₁ ⊆ tubularNhbd M τ₂`. -/
theorem closedTubularNhbd_subset_tubularNhbd_of_lt {d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin d))) {τ₁ τ₂ : ℝ} (hτ₂ : 0 < τ₂) (h : τ₁ < τ₂) :
    closedTubularNhbd M τ₁ ⊆ tubularNhbd M τ₂ :=
  Metric.cthickening_subset_thickening' hτ₂ h M

/-- For nonempty closed $\mathcal{M}$ and $\tau > 0$, `closure (tubularNhbd M τ)` equals
`closedTubularNhbd M τ`. -/
theorem closure_tubularNhbd_eq_closedTubularNhbd {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {τ : ℝ} (hτ : 0 < τ) :
    closure (tubularNhbd M τ) = closedTubularNhbd M τ := by
  rw [closure_tubularNhbd_eq hM_ne hM_closed hτ]
  ext x; exact (mem_closedTubularNhbd_iff_infDist_le hM_ne hτ.le).symm

/-- Repaired composite smoothness constant
$L_0^{\mathrm{rep}} = 8C\left(2\left(\frac{3}{\tau_{\mathcal{M}}} + \tau M\right) +
\frac{1}{\tau_{\mathcal{M}}}\right) + 4L$ for $\nabla(f \circ \pi)$ on $\mathcal{T}(\tau)$. -/
@[expose] def drgdSmoothnessConstRepaired {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (C L τ M_bound : ℝ) : ℝ :=
  8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) + 4 * L

/-- Definitional unfolding of `drgdSmoothnessConstRepaired`. -/
theorem drgdSmoothnessConstRepaired_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (C L τ M_bound : ℝ) :
    drgdSmoothnessConstRepaired M C L τ M_bound =
      8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) + 4 * L := rfl

/-- For $0 \le L$, the original smoothness constant is bounded by
`drgdSmoothnessConstRepaired M C L τ M_bound`. -/
theorem drgdSmoothnessConst_le_repaired {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (C : ℝ) {L : ℝ} (hL : 0 ≤ L) (τ M_bound : ℝ) :
    drgdSmoothnessConst M C L τ M_bound ≤ drgdSmoothnessConstRepaired M C L τ M_bound := by
  rw [drgdSmoothnessConst_def, drgdSmoothnessConstRepaired_def]; linarith

/-- Any point $z$ on `segment ℝ x y` satisfies $\mathrm{dist}(z, x) \le \|y - x\|$. -/
private lemma dist_left_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} (hz : z ∈ segment ℝ x y) : dist z x ≤ ‖y - x‖ := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hvec : a • x + b • y - x = b • (y - x) := by
    calc a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
      _ = b • (y - x) := by module
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Reach-half inverse bound $(1 - \tau \cdot \mathrm{invReach}(\mathcal{M}))^{-1} \le 2$ when
$0 \le \tau$ and $2\tau < \tau_{\mathcal{M}}$. -/
private lemma inv_one_sub_mul_invReach_le_two {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} (hτ0 : 0 ≤ τ) (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M) :
    (1 - τ * invReach M)⁻¹ ≤ 2 := by
  have := mul_invReach_lt_one (by positivity) h2τ_lt
  exact (inv_anti₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - τ * invReach M)).trans_eq
    (by norm_num)

/-- Quadratic upper bound (descent lemma) along a segment inside an open set on which
$\nabla g$ satisfies a Lipschitz estimate relative to $x$. -/
private theorem quadratic_descent_bound_of_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg_diff : DifferentiableOn ℝ g U) (L : ℝ)
    {x y : E} (hseg : segment ℝ x y ⊆ U)
    (hg_lip : ∀ z ∈ segment ℝ x y, ‖∇ g z - ∇ g x‖ ≤ L * ‖z - x‖) :
    g y ≤ g x + ⟪∇ g x, y - x⟫ + (1 / 2 : ℝ) * L * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  let φ' : ℝ → ℝ := fun t ↦ ⟪∇ g (x + t • (y - x)), y - x⟫
  let B : ℝ → ℝ := fun t ↦ g x + t * ⟪∇ g x, y - x⟫ + (1 / 2 : ℝ) * t ^ 2 * (L * ‖y - x‖ ^ 2)
  let B' : ℝ → ℝ := fun t ↦ ⟪∇ g x, y - x⟫ + t * (L * ‖y - x‖ ^ 2)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ⟨ht0, ht1⟩ ↦
    ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, by module⟩
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hg_at : HasGradientAt g (∇ g (x + t • (y - x))) (x + t • (y - x)) :=
      ((hg_diff _ (hseg (hpt t ht))).differentiableAt
        (hU.mem_nhds (hseg (hpt t ht)))).hasGradientAt
    have hc : HasDerivAt (g ∘ fun s : ℝ ↦ x + s • (y - x)) (φ' t) t :=
      (hasGradientAt_iff_hasFDerivAt.mp hg_at).comp_hasDerivAt t (hline t)
    exact hc
  have hBd : ∀ t, HasDerivAt B (B' t) t := fun t ↦
    (((hasDerivAt_id t).mul_const ⟪∇ g x, y - x⟫).const_add (g x) |>.add
      (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (L * ‖y - x‖ ^ 2))).congr_deriv
      (by simp only [B']; ring)
  have hle : ∀ t ∈ Ico (0 : ℝ) 1, φ' t ≤ B' t := fun t ⟨ht0, ht1⟩ ↦ by
    have hl := hg_lip (x + t • (y - x)) (hpt t ⟨ht0, ht1.le⟩)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hl
    have hcs : ⟪∇ g (x + t • (y - x)) - ∇ g x, y - x⟫ ≤ t * (L * ‖y - x‖ ^ 2) :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq (by ring))
    simp only [φ', B', inner_sub_left] at hcs ⊢; linarith
  have hres := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [φ, B] : φ 0 ≤ B 0) (B := B) (B' := B')
    (fun t _ ↦ (hBd t).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hBd t).hasDerivWithinAt) hle (right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = g y := by simp [φ]
  have hB1 : B 1 = g x + ⟪∇ g x, y - x⟫ + (1 / 2 : ℝ) * L * ‖y - x‖ ^ 2 := by
    simp only [B, one_mul, one_pow, mul_one]; ring
  linarith

end SetupAndHelpers

/-! ### 2. Appendix G Lemma 23 (`lem:estimatesFlow`) -/

section AppendixFLemma20

/-- Appendix G Lemma 23 (`lem:estimatesFlow`), part 1: uniform operator-norm bound
$\|s'(x)\| \le \epsilon + (1 - \tau / \tau_{\mathcal{M}})^{-1}$ for $x \in \mathcal{T}(\tau)$
under `ProjUniformApprox M τ ε s`. -/
theorem norm_fderiv_le_of_projUniformApprox {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε : ℝ} (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε s) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ tubularNhbd M τ) :
    ‖fderiv ℝ s x‖ ≤ ε + (1 - τ * invReach M)⁻¹ := by
  have hM_τ : InManifoldClass k r τ M_bound M :=
    ⟨hM.1, hM.2.1, hM.2.2.1, hτ0, hτ_lt, hM.2.2.2.2.2⟩
  have hP_le : ‖projJacobian M x‖ ≤ (1 - τ * invReach M)⁻¹ := by
    rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM_τ hr
      (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hx)]
    exact norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM_τ hr hτ_lt hx
  calc ‖fderiv ℝ s x‖
      = ‖(fderiv ℝ s x - projJacobian M x) + projJacobian M x‖ := by rw [sub_add_cancel]
    _ ≤ ‖fderiv ℝ s x - projJacobian M x‖ + ‖projJacobian M x‖ := norm_add_le _ _
    _ ≤ ε + (1 - τ * invReach M)⁻¹ := add_le_add (hs x hx).2 hP_le

/-- Appendix G Lemma 23 (`lem:estimatesFlow`), supremum form for $\|s'(x)\|$ on
$\mathcal{T}(\tau)$. -/
theorem bddAbove_norm_fderiv_of_projUniformApprox {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε : ℝ} (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hε : 0 ≤ ε) {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε s) :
    BddAbove ((fun x ↦ ‖fderiv ℝ s x‖) '' tubularNhbd M τ) ∧
      sSup ((fun x ↦ ‖fderiv ℝ s x‖) '' tubularNhbd M τ) ≤ ε + (1 - τ * invReach M)⁻¹ := by
  have hrhs0 : 0 ≤ ε + (1 - τ * invReach M)⁻¹ :=
    add_nonneg hε (inv_nonneg.mpr (sub_pos.mpr (mul_invReach_lt_one hτ0 hτ_lt)).le)
  have hpt : ∀ y ∈ (fun x ↦ ‖fderiv ℝ s x‖) '' tubularNhbd M τ,
      y ≤ ε + (1 - τ * invReach M)⁻¹ := by
    rintro _ ⟨x, hx, rfl⟩; exact norm_fderiv_le_of_projUniformApprox hM hr hτ0 hτ_lt hs hx
  exact ⟨⟨_, hpt⟩, Real.sSup_le hpt hrhs0⟩

/-- Appendix G Lemma 23 (`lem:estimatesFlow`), part 2: bound on the discretized landing field
$\|G_s^\eta(x)\| \le C \|s'(x)\| + \eta \|s(x) - x\| \le
C(\epsilon + (1 - \tau / \tau_{\mathcal{M}})^{-1}) + 2\eta\tau$ on $\mathcal{T}(\tau)$. -/
theorem norm_landingNegField_le_of_projUniformApprox {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε η C : ℝ} (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hετ : ε ≤ τ) (hη : 0 ≤ η) (hC0 : 0 ≤ C)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ProjUniformApprox M τ ε s)
    (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    ‖landingNegField s f η x‖ ≤ C * ‖fderiv ℝ s x‖ + η * ‖s x - x‖ ∧
      C * ‖fderiv ℝ s x‖ + η * ‖s x - x‖ ≤ C * (ε + (1 - τ * invReach M)⁻¹) + 2 * η * τ := by
  have hstep1 : ‖landingNegField s f η x‖ ≤ C * ‖fderiv ℝ s x‖ + η * ‖s x - x‖ := by
    rw [landingNegField_def]
    refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left (hs_C x hx) (norm_nonneg _)).trans_eq (mul_comm _ _))) ?_)
    rw [norm_smul, Real.norm_of_nonneg hη, norm_sub_rev]
  exact ⟨hstep1, (add_le_add
    (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_projUniformApprox hM hr hτ0 hτ_lt hs hx) hC0)
    (mul_le_mul_of_nonneg_left ((hs.norm_sub_le_two_mul hM.1 hM.2.1.isClosed hετ).2 x hx) hη)
    ).trans_eq (by ring)⟩

/-- Appendix G Lemma 23 (`lem:estimatesFlow`), bounded-above and supremum form for
$\|G_s^\eta(x)\|$ on $\mathcal{T}(\tau)$. -/
theorem bddAbove_norm_landingNegField_of_projUniformApprox {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε η C : ℝ} (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hε0 : 0 ≤ ε) (hετ : ε ≤ τ) (hη : 0 ≤ η) (hC0 : 0 ≤ C)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ProjUniformApprox M τ ε s)
    (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C) :
    BddAbove ((fun x ↦ ‖landingNegField s f η x‖) '' tubularNhbd M τ) ∧
      sSup ((fun x ↦ ‖landingNegField s f η x‖) '' tubularNhbd M τ) ≤
        C * (ε + (1 - τ * invReach M)⁻¹) + 2 * η * τ := by
  have hrhs0 : 0 ≤ C * (ε + (1 - τ * invReach M)⁻¹) + 2 * η * τ := by
    have := inv_nonneg.mpr (sub_pos.mpr (mul_invReach_lt_one hτ0 hτ_lt)).le; positivity
  have hpt : ∀ y ∈ (fun x ↦ ‖landingNegField s f η x‖) '' tubularNhbd M τ,
      y ≤ C * (ε + (1 - τ * invReach M)⁻¹) + 2 * η * τ := by
    rintro _ ⟨x, hx, rfl⟩
    have h := norm_landingNegField_le_of_projUniformApprox hM hr hτ0 hτ_lt hετ hη hC0 f hs hs_C hx
    exact h.1.trans h.2
  exact ⟨⟨_, hpt⟩, Real.sSup_le hpt hrhs0⟩

end AppendixFLemma20

/-! ### 3. Appendix G.1 Theorem 24 (`discretizedLanding_mem_tubularNhbd`) -/

section AppendixFTheorem21

/-- Nonnegativity of `tubularStepBound C ε τ η` under the hypotheses of Theorem 24. -/
theorem tubularStepBound_nonneg {C ε τ η : ℝ} (hτ_pos : 0 < τ) (hη_pos : 0 < η)
    (hC0 : 0 ≤ C) (hε0 : 0 ≤ ε) (hε_le : ε ≤ η * τ / (2 * (C + η))) :
    0 ≤ tubularStepBound C ε τ η := by
  rw [tubularStepBound_def]
  refine mul_nonneg hτ_pos.le (le_min (by positivity) (div_nonneg ?_ (by positivity)))
  have hCη : 0 < C + η := by linarith
  have hmul : (C + η) * ε ≤ (1 / 2 : ℝ) * η * τ :=
    (mul_le_mul_of_nonneg_left hε_le hCη.le).trans_eq (by field_simp [hCη.ne'])
  linarith

/-- One-step forward invariance of $\mathcal{T}(\tau)$ under `discretizedLandingStep` for step
sizes $\gamma_k \in [0, \gamma_{\mathrm{tubular}}(\epsilon, \tau, \eta)]$. -/
private theorem discretizedLandingStep_mem_tubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε η C : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hη_pos : 0 < η) (hC0 : 0 ≤ C) (hε0 : 0 ≤ ε)
    (hε_le : ε ≤ η * τ / (2 * (C + η)))
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ProjUniformApprox M τ ε s)
    (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C)
    {γ_k : ℝ} (hγ0 : 0 ≤ γ_k) (hγ_le : γ_k ≤ tubularStepBound C ε τ η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    discretizedLandingStep s f η γ_k x ∈ tubularNhbd M τ := by
  have hCη : 0 < C + η := by linarith
  have hετ : ε ≤ τ := hε_le.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have h3τ2_lt : ENNReal.ofReal (3 / 2 * τ) < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hinv1 := inv_one_sub_mul_invReach_le_two hτ_pos.le h2τ_lt
  have hinv2 : (1 - (3 / 2 * τ) * invReach M)⁻¹ ≤ 4 := by
    have := mul_invReach_lt_one (by positivity) h2τ_lt
    exact (inv_anti₀ (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ 1 - (3 / 2 * τ) * invReach M)
      ).trans_eq (by norm_num)
  let v := landingNegField s f η x
  let x' := discretizedLandingStep s f η γ_k x
  have hv_le1 : ‖v‖ ≤ C * (ε + 2) + 2 * η * τ := by
    obtain ⟨h1, h2⟩ := norm_landingNegField_le_of_projUniformApprox hM hr hτ_pos.le hτ_lt hετ
      hη_pos.le hC0 f hs hs_C hx
    exact (h1.trans h2).trans (by gcongr)
  have hstep_le : ‖x' - x‖ ≤ τ / 2 := by
    have hB1_pos : 0 < C * (ε + 2) + 2 * η * τ := by positivity
    have hγ1 := hγ_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hτ_pos.le)
    rw [show x' - x = (-γ_k) • v by simp [x', discretizedLandingStep_def]; module,
      neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hγ0]
    exact (mul_le_mul hγ1 hv_le1 (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hB1_pos.ne'])
  rw [mem_tubularNhbd_iff_infDist_lt hM.1]
  by_cases hcase : Metric.infDist x M < τ / 2
  · have := dist_eq_norm x' x ▸ Metric.infDist_le_infDist_add_dist (x := x') (y := x) (s := M)
    linarith
  · rw [not_lt] at hcase
    have hseg : segment ℝ x x' ⊆ tubularNhbd M (3 / 2 * τ) := fun z hz ↦ by
      rw [mem_tubularNhbd_iff_infDist_lt hM.1]
      have h1 : Metric.infDist z M ≤ Metric.infDist x M + ‖x' - x‖ :=
        (Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := M)).trans
          (add_le_add le_rfl (dist_left_le_of_mem_segment hz))
      have h2 : Metric.infDist x M < τ := (mem_tubularNhbd_iff_infDist_lt hM.1).mp hx
      linarith
    have hgrad_lip : ∀ z ∈ segment ℝ x x', ‖∇ (sqDist M) z - ∇ (sqDist M) x‖ ≤ 8 * ‖z - x‖ :=
      fun z hz ↦ by
        have hsub : segment ℝ x z ⊆ tubularNhbd M (3 / 2 * τ) := fun w hw ↦
          hseg ((convex_segment x x').segment_subset (left_mem_segment ℝ x x') hz hw)
        have hM_32 : InManifoldClass k r (3 / 2 * τ) M_bound M :=
          ⟨hM.1, hM.2.1, hM.2.2.1, by positivity, h3τ2_lt, hM.2.2.2.2.2⟩
        refine (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun w hw ↦ (hasFDerivAt_gradient_sqDist hM hr
            (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 h3τ2_lt.le
              (hsub hw))).differentiableAt)
          (fun w hw ↦ ?_) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
        have hw_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 h3τ2_lt.le
          (hsub hw)
        rw [(hasFDerivAt_gradient_sqDist hM hr hw_tube).fderiv]
        have hPw : ‖projJacobian M w‖ ≤ 4 := by
          rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM_32 hr hw_tube]
          exact (norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM_32 hr h3τ2_lt
            (hsub hw)).trans hinv2
        linarith [norm_sub_le (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
          (projJacobian M w), ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin d))]
    have htaylor := quadratic_descent_bound_of_segment (isOpen_tubularNhbd M (3 / 2 * τ))
      (fun w hw ↦ (hasFDerivAt_sqDist_of_mem_tubularNhbd hM.1 hM.2.1.isClosed h3τ2_lt.le
        hw).differentiableAt.differentiableWithinAt) 8 hseg hgrad_lip
    have hinner_eq : ⟪∇ (sqDist M) x, x' - x⟫ = γ_k * ⟪∇ (sqDist M) x, landingField s f η x⟫ := by
      rw [show x' - x = (-γ_k) • v by simp [x', discretizedLandingStep_def]; module,
        landingField_eq_neg_landingNegField, real_inner_smul_right, inner_neg_right]; ring
    have hlie := lieDerivative_sqDist_le hM hr hτ_lt.le hη_pos.le f hs hs_C hx
    set r_dist := Metric.infDist x M
    have hsqrt_eq : Real.sqrt (2 * sqDist M x) = r_dist := by
      rw [sqDist_def, show 2 * ((1 / 2 : ℝ) * r_dist ^ 2) = r_dist ^ 2 by ring,
        Real.sqrt_sq Metric.infDist_nonneg]
    have hlie_quad : ⟪∇ (sqDist M) x, landingField s f η x⟫ ≤
        -τ * ((1 / 4 : ℝ) * η * τ - (1 / 2 : ℝ) * (C + η) * ε) := by
      have h1 : -2 * η * sqDist M x + ε * (C + η) * Real.sqrt (2 * sqDist M x) =
          -η * r_dist ^ 2 + ε * (C + η) * r_dist := by rw [hsqrt_eq, sqDist_def]; ring
      have hmul_ε : ε * (C + η) ≤ (1 / 2 : ℝ) * η * τ :=
        (mul_le_mul_of_nonneg_right hε_le hCη.le).trans_eq (by field_simp [hCη.ne'])
      have hprod_nn : 0 ≤ (r_dist - τ / 2) * (η * (r_dist + τ / 2) - ε * (C + η)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    set B₂ : ℝ := C * (ε + 4) + 3 * η * τ
    have hv_le2 : ‖v‖ ≤ B₂ := hv_le1.trans (by
      dsimp [B₂]
      linarith [mul_nonneg hC0 (by norm_num : (0 : ℝ) ≤ 2), mul_nonneg hη_pos.le hτ_pos.le])
    have hv_sq_le : ‖v‖ ^ 2 ≤ B₂ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv_le2
    have hquad_term : (1 / 2 : ℝ) * 8 * ‖x' - x‖ ^ 2 ≤ γ_k * (γ_k * (4 * B₂ ^ 2)) := by
      rw [show x' - x = (-γ_k) • v by simp [x', discretizedLandingStep_def]; module,
        neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hγ0, mul_pow]; nlinarith
    have hγ2 : γ_k * (4 * B₂ ^ 2) ≤ τ * ((1 / 4 : ℝ) * η * τ - (1 / 2 : ℝ) * (C + η) * ε) := by
      have hB₂_pos : 0 < B₂ := by positivity
      have h := hγ_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hτ_pos.le)
      rwa [mul_div_assoc', le_div_iff₀ (by positivity)] at h
    have hstep_sq : sqDist M x' ≤ sqDist M x := by
      have h1 := mul_le_mul_of_nonneg_left hlie_quad hγ0
      have h2 : γ_k * (-τ * ((1 / 4 : ℝ) * η * τ - (1 / 2 : ℝ) * (C + η) * ε)) +
          γ_k * (γ_k * (4 * B₂ ^ 2)) ≤ 0 := by
        rw [← mul_add]; exact mul_nonpos_of_nonneg_of_nonpos hγ0 (by linarith)
      linarith
    rw [sqDist_def, sqDist_def] at hstep_sq
    have hx_lt : Metric.infDist x M < τ := (mem_tubularNhbd_iff_infDist_lt hM.1).mp hx
    have hx_sq : Metric.infDist x M ^ 2 < τ ^ 2 :=
      sq_lt_sq' (by linarith [Metric.infDist_nonneg (x := x) (s := M)]) hx_lt
    have hsq_lt : Metric.infDist x' M ^ 2 < τ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hτ_pos.le hsq_lt

/-- Appendix G.1 Theorem 24: forward invariance of $\mathcal{T}(\tau)$ under the discretized
landing flow $x_{k+1} = x_k - \gamma_k G_s^\eta(x_k)$ for $\tau \in (0, \tau_{\mathcal{M}}/2)$,
$\epsilon \in (0, \frac{\eta\tau}{2(C+\eta)}]$, and
$\gamma_k \in [0, \gamma_{\mathrm{tubular}}(\epsilon, \tau, \eta)]$. -/
theorem discretizedLanding_mem_tubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε η C : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hη_pos : 0 < η) (hC0 : 0 ≤ C) (hε_pos : 0 < ε)
    (hε_le : ε ≤ η * τ / (2 * (C + η)))
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ProjUniformApprox M τ ε s)
    (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Icc 0 (tubularStepBound C ε τ η))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M τ) :
    ∀ k : ℕ, discretizedLandingIterates s f η γ x₀ k ∈ tubularNhbd M τ := by
  intro n; induction n with
  | zero => exact hx₀
  | succ m ih =>
      rw [discretizedLandingIterates_succ]
      exact discretizedLandingStep_mem_tubularNhbd hM hr hτ_pos h2τ_lt hη_pos hC0 hε_pos.le
        hε_le f hs hs_C (hγ m).1 (hγ m).2 ih

/-- Specialization of Appendix G.1 Theorem 24 to gradient descent
$y_{k+1} = y_k - \gamma_k \nabla F_\sigma^\eta(y_k)$ on the smoothed regularized objective
$F_\sigma^\eta(x) = f(\pi_\sigma(x)) + \eta \mathrm{d}_\sigma(x)$. -/
theorem discretizedLanding_tweedie_mem_tubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {τ ε η C : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hη_pos : 0 < η) (hC0 : 0 ≤ C) (hε_pos : 0 < ε)
    (hε_le : ε ≤ η * τ / (2 * (C + η)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : DifferentiableOn ℝ f (tubularNhbd M (τ + ε)))
    (hs : ProjUniformApprox M τ ε (tweedieScore μ σ))
    (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (tweedieScore μ σ y)‖ ≤ C)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Icc 0 (tubularStepBound C ε τ η))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M τ) :
    (∀ k : ℕ, discretizedLandingIterates (tweedieScore μ σ) f η γ x₀ k ∈ tubularNhbd M τ) ∧
      ∀ y : ℕ → EuclideanSpace ℝ (Fin d), y 0 = x₀ →
        (∀ m : ℕ, y (m + 1) = y m - γ m • ∇ (regularizedObjective μ σ f η) (y m)) →
        ∀ m : ℕ, y m = discretizedLandingIterates (tweedieScore μ σ) f η γ x₀ m ∧
          y m ∈ tubularNhbd M τ := by
  have hmem := discretizedLanding_mem_tubularNhbd hM hr hτ_pos h2τ_lt hη_pos hC0 hε_pos hε_le f
    hs hs_C hγ hx₀
  refine ⟨hmem, fun y hy0 hy_step m ↦ ?_⟩
  induction m with
  | zero => exact ⟨hy0, hy0 ▸ hx₀⟩
  | succ j ih =>
      set xj := discretizedLandingIterates (tweedieScore μ σ) f η γ x₀ j
      have hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M :=
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt).le
      have hpi_mem := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_le (hmem j)
      have hts_mem : tweedieScore μ σ xj ∈ tubularNhbd M (τ + ε) := by
        rw [mem_tubularNhbd_iff_infDist_lt hM.1]
        have := dist_eq_norm (tweedieScore μ σ xj) (Metric.nearestPointProj M xj) ▸
          Metric.infDist_le_dist_of_mem hpi_mem
        linarith [(hs xj (hmem j)).1]
      have hf_at := (hf_diff _ hts_mem).differentiableAt
        ((isOpen_tubularNhbd M (τ + ε)).mem_nhds hts_mem)
      have heq : y (j + 1) =
          discretizedLandingIterates (tweedieScore μ σ) f η γ x₀ (j + 1) := by
        rw [hy_step j, ih.1, (gradient_regularizedObjective hσ η hf_at).1,
          discretizedLandingIterates_succ, discretizedLandingStep_def]
      exact ⟨heq, heq ▸ hmem (j + 1)⟩

end AppendixFTheorem21

/-! ### 4. Section 5 Theorem 5 (`drgd_convergence_of_projUniformApprox`) -/

section Section5Theorem5

/-- Differentiability of `Metric.nearestPointProj M` on `tubularNhbd M τ`. -/
private lemma differentiableAt_nearestPointProj_of_mem_tubularNhbd {d k r : ℕ}
    {τ₀ M_bound : ℝ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ) :
    DifferentiableAt ℝ (Metric.nearestPointProj M) x :=
  (contDiffAt_nearestPointProj hM hr
    (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_le hx)).differentiableAt
    (ENat.one_le_iff_ne_zero_withTop.mp (by exact_mod_cast (show 1 ≤ r - 1 by omega)))

/-- Operator norm bound `‖projJacobian M w‖ ≤ (1 - τ * invReach M)⁻¹` on `tubularNhbd M τ`. -/
private lemma norm_projJacobian_le_of_mem_tubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ tubularNhbd M τ) :
    ‖projJacobian M w‖ ≤ (1 - τ * invReach M)⁻¹ := by
  have hM_τ : InManifoldClass k r τ M_bound M :=
    ⟨hM.1, hM.2.1, hM.2.2.1, hτ0, hτ_lt, hM.2.2.2.2.2⟩
  rw [norm_projJacobian_eq_norm_sqDistHessian_inv hM_τ hr
    (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hw)]
  exact norm_sqDistHessianEquiv_symm_le_of_mem_tubularNhbd hM_τ hr hτ_lt hw

/-- Gradient of the projected objective $f \circ \pi$ on $\mathcal{T}(\tau)$:
$\nabla(f \circ \pi)(x) = P_0(x)\nabla f(\pi(x))$. -/
theorem hasGradientAt_comp_nearestPointProj {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ : ℝ} (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ tubularNhbd M τ)
    (hf : DifferentiableAt ℝ f (Metric.nearestPointProj M x)) :
    HasGradientAt (fun z ↦ f (Metric.nearestPointProj M z))
      (projJacobian M x (∇ f (Metric.nearestPointProj M x))) x ∧
    ∇ (fun z ↦ f (Metric.nearestPointProj M z)) x =
      projJacobian M x (∇ f (Metric.nearestPointProj M x)) := by
  have hx_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_le hx
  have hπ_diff := differentiableAt_nearestPointProj_of_mem_tubularNhbd hM hr hτ_le hx
  have hgrad : HasGradientAt (fun z ↦ f (Metric.nearestPointProj M z))
      (projJacobian M x (∇ f (Metric.nearestPointProj M x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hf.hasGradientAt.hasFDerivAt.comp x hπ_diff.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      projJacobian_def]
    exact (projJacobian_isSymmetric hM hr hx_tube _ _).symm
  exact ⟨hgrad, hgrad.gradient⟩

/-- Segment-Lipschitz bound for $\nabla(f \circ \pi)$ inside $\mathcal{T}(\tau)$ ($\tau <
\tau_{\mathcal{M}}/2$) with the repaired smoothness constant
`drgdSmoothnessConstRepaired M C L τ M_bound`. -/
theorem norm_grad_comp_nearestPointProj_sub_le {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {τ C L : ℝ} (hτ0 : 0 ≤ τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hC0 : 0 ≤ C) (hL0 : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ p ∈ M, ‖∇ f p‖ ≤ C)
    (hL : ∀ p ∈ M, ∀ q ∈ M, ‖∇ f p - ∇ f q‖ ≤ L * ‖p - q‖)
    {x y : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ x y ⊆ tubularNhbd M τ) :
    ‖∇ (fun z ↦ f (Metric.nearestPointProj M z)) y -
        ∇ (fun z ↦ f (Metric.nearestPointProj M z)) x‖ ≤
      drgdSmoothnessConstRepaired M C L τ M_bound * ‖y - x‖ := by
  have hx_tub := hseg (left_mem_segment ℝ x y)
  have hy_tub := hseg (right_mem_segment ℝ x y)
  have hτ_pos : 0 < τ :=
    Metric.infDist_nonneg.trans_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx_tub)
  have hM_sub := self_subset_tubularNhbd M hτ_pos
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hM_τ : InManifoldClass k r τ M_bound M :=
    ⟨hM.1, hM.2.1, hM.2.2.1, hτ0, hτ_lt, hM.2.2.2.2.2⟩
  have hr2 : 2 ≤ r := by omega
  let A : ℝ := (1 - τ * invReach M)⁻¹
  have hA0 : 0 ≤ A := inv_nonneg.mpr (sub_pos.mpr (mul_invReach_lt_one hτ0 hτ_lt)).le
  have hA2 : A ≤ 2 := inv_one_sub_mul_invReach_le_two hτ0 h2τ_lt
  have hP_bd : ∀ w ∈ tubularNhbd M τ, ‖projJacobian M w‖ ≤ A :=
    fun w hw ↦ norm_projJacobian_le_of_mem_tubularNhbd hM hr2 hτ0 hτ_lt hw
  have hπ_lip : ‖Metric.nearestPointProj M y - Metric.nearestPointProj M x‖ ≤ A * ‖y - x‖ :=
    (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w hw ↦ differentiableAt_nearestPointProj_of_mem_tubularNhbd hM hr2 hτ_lt.le (hseg hw))
      (fun w hw ↦ by rw [← projJacobian_def]; exact hP_bd w (hseg hw))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hP_lip := norm_projJacobian_sub_le_of_segment hM_τ hr hseg
  have hpxM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hx_tub
  have hpyM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hy_tub
  have hfx := (hf_diff _ (hM_sub hpxM)).differentiableAt
    ((isOpen_tubularNhbd M τ).mem_nhds (hM_sub hpxM))
  have hfy := (hf_diff _ (hM_sub hpyM)).differentiableAt
    ((isOpen_tubularNhbd M τ).mem_nhds (hM_sub hpyM))
  rw [(hasGradientAt_comp_nearestPointProj hM hr2 hτ_lt.le hx_tub hfx).2,
    (hasGradientAt_comp_nearestPointProj hM hr2 hτ_lt.le hy_tub hfy).2]
  have hsplit : projJacobian M y (∇ f (Metric.nearestPointProj M y)) -
      projJacobian M x (∇ f (Metric.nearestPointProj M x)) =
      (projJacobian M y - projJacobian M x) (∇ f (Metric.nearestPointProj M y)) +
        projJacobian M x (∇ f (Metric.nearestPointProj M y) -
          ∇ f (Metric.nearestPointProj M x)) := by simp only [sub_apply, map_sub]; module
  have hA_sq : A ^ 2 ≤ 4 := by nlinarith
  have hM_nn := hM.2.2.2.2.2.1.le; have hir_nn := invReach_nonneg M
  have hpoly : A ^ 2 * ((3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M) ≤
      8 * (2 * (3 * invReach M + τ * M_bound) + invReach M) := by
    have h1 : (3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M ≤
        (3 * invReach M + τ * M_bound) * 4 + 2 * invReach M := by gcongr
    exact (mul_le_mul hA_sq h1 (by positivity) (by positivity)).trans_eq (by ring)
  have hterm1 : ‖(projJacobian M y - projJacobian M x) (∇ f (Metric.nearestPointProj M y))‖ ≤
      8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) * ‖y - x‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hP_lip (hC _ hpyM) (norm_nonneg _) (by positivity))).trans
      (by calc (A ^ 2 * ((3 * invReach M + τ * M_bound) * A ^ 2 + 2 * invReach M) * ‖y - x‖) * C
            ≤ (8 * (2 * (3 * invReach M + τ * M_bound) + invReach M) * ‖y - x‖) * C := by gcongr
          _ = 8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) * ‖y - x‖ := by ring)
  have hterm2 : ‖projJacobian M x (∇ f (Metric.nearestPointProj M y) -
      ∇ f (Metric.nearestPointProj M x))‖ ≤ 4 * L * ‖y - x‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hP_bd x hx_tub)
      ((hL _ hpyM _ hpxM).trans (mul_le_mul_of_nonneg_left hπ_lip hL0)) (norm_nonneg _) hA0)
      ).trans (by calc A * (L * (A * ‖y - x‖)) = A ^ 2 * L * ‖y - x‖ := by ring
        _ ≤ 4 * L * ‖y - x‖ := by gcongr)
  rw [hsplit, drgdSmoothnessConstRepaired_def]
  exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- Compactness of `closedTubularNhbd M r_rad` for nonempty compact `M` and `0 ≤ r_rad`. -/
private lemma isCompact_closedTubularNhbd {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M) {r_rad : ℝ} (hr_nn : 0 ≤ r_rad) :
    IsCompact (closedTubularNhbd M r_rad) := by
  obtain ⟨R, hMR⟩ := hM_comp.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_rad + R)).of_isClosed_subset
    (by rw [closedTubularNhbd_def]; exact Metric.isClosed_cthickening) fun y hy ↦ ?_
  obtain ⟨p, hpM, hyp⟩ := hM_comp.isClosed.exists_infDist_eq_dist hM_ne y
  exact mem_closedBall.mpr ((dist_triangle y p 0).trans
    (by linarith [hyp, (mem_closedTubularNhbd_iff_infDist_le hM_ne hr_nn).mp hy,
      mem_closedBall.mp (hMR hpM)]))

/-- Cesàro-average cluster-point lemma: if `x : ℕ → E` maps `{k | 1 ≤ k}` into a compact set `K`,
`g : E → ℝ` is continuous at every point of `K` with `0 ≤ g (x k)` for `k ≥ 1`, and
`N⁻¹ ∑_{k=1}^N g(x_k) ≤ A₀ / N + B₀` for all `N ≥ 1`, then some `xStar ∈ K` is a `MapClusterPt`
of `x` at `atTop` with `g xStar ≤ B₀`. -/
private theorem exists_mapClusterPt_le_of_avg_le {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK_comp : IsCompact K) {x : ℕ → E} (hx_mem : ∀ k ≥ 1, x k ∈ K)
    {g : E → ℝ} (hg_cont : ∀ z ∈ K, ContinuousAt g z) (hg_nn : ∀ k ≥ 1, 0 ≤ g (x k))
    (A₀ B₀ : ℝ)
    (havg : ∀ N : ℕ, 1 ≤ N →
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, g (x k) ≤ A₀ / (N : ℝ) + B₀) :
    ∃ xStar ∈ K, MapClusterPt xStar atTop x ∧ g xStar ≤ B₀ := by
  have hfreq : ∀ (M₀ : ℕ) (δ : ℝ), 0 < δ → ∃ k ≥ M₀, 1 ≤ k ∧ g (x k) < B₀ + δ := by
    intro M₀ δ hδ; by_contra! hbad
    set m : ℕ := max M₀ 1
    have hm1 : 1 ≤ m := le_max_right M₀ 1
    have hmM : M₀ ≤ m := le_max_left M₀ 1
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((A₀ + ((m : ℝ) - 1) * (B₀ + δ)) / δ)
    set N : ℕ := max m (N₀ + 1)
    have hmN : m ≤ N := le_max_left m (N₀ + 1)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (b := N) hm1)
      fun k hk _ ↦ hg_nn k (Finset.mem_Icc.mp hk).1
    have hlow : ((N + 1 - m : ℕ) : ℝ) * (B₀ + δ) ≤ ∑ k ∈ Finset.Icc m N, g (x k) :=
      (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] :
        ((N + 1 - m : ℕ) : ℝ) * (B₀ + δ) = ∑ _k ∈ Finset.Icc m N, (B₀ + δ)).trans_le
        (Finset.sum_le_sum fun k hk ↦
          hbad k (hmM.trans (Finset.mem_Icc.mp hk).1) (hm1.trans (Finset.mem_Icc.mp hk).1))
    have hcast : ((N + 1 - m : ℕ) : ℝ) = (N : ℝ) - ((m : ℝ) - 1) := by
      rw [Nat.cast_sub (Nat.le_succ_of_le hmN), Nat.cast_succ]; ring
    have h2 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hlow.trans hsub)
      (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))).trans (havg N (hm1.trans hmN))) hN_pos.le
    rw [hcast, show (1 / (N : ℝ)) * (((N : ℝ) - ((m : ℝ) - 1)) * (B₀ + δ)) * (N : ℝ) =
        ((N : ℝ) - ((m : ℝ) - 1)) * (B₀ + δ) by field_simp [hN_pos.ne'],
      show (A₀ / (N : ℝ) + B₀) * (N : ℝ) = A₀ + B₀ * (N : ℝ) by field_simp [hN_pos.ne']] at h2
    have hmul_δ : A₀ + ((m : ℝ) - 1) * (B₀ + δ) < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp
      (hN₀.trans_le (by exact_mod_cast le_trans (Nat.le_succ N₀) (le_max_right m (N₀ + 1))))
    linarith
  let P : ℕ → ℕ → Prop := fun n k ↦ 1 ≤ k ∧ g (x k) < B₀ + 1 / ((n : ℝ) + 1)
  have hP : ∀ (n M₀ : ℕ), ∃ k ≥ M₀, P n k := fun n M₀ ↦
    hfreq M₀ (1 / ((n : ℝ) + 1)) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hP 0 1))
    (fun n prev ↦ Classical.choose (hP (n + 1) (prev + 1)))
  have hφ_ge1 : ∀ n : ℕ, 1 ≤ φ n := by
    intro n; induction n with
    | zero => exact (Classical.choose_spec (hP 0 1)).2.1
    | succ m _ => exact (Classical.choose_spec (hP (m + 1) (φ m + 1))).2.1
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hP (n + 1) (φ n + 1))).1
  have hφ_bound : ∀ n : ℕ, g (x (φ n)) < B₀ + 1 / ((n : ℝ) + 1) := by
    intro n; induction n with
    | zero => exact (Classical.choose_spec (hP 0 1)).2.2
    | succ m _ => exact (Classical.choose_spec (hP (m + 1) (φ m + 1))).2.2
  obtain ⟨xStar, hxStar_K, hxStar_cl⟩ := hK_comp.exists_mapClusterPt (f := atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ hx_mem (φ n) (hφ_ge1 n)))
  have hxStar_x : MapClusterPt xStar atTop x :=
    ClusterPt.mono (f := Filter.map (x ∘ φ) atTop) hxStar_cl
      (Filter.map_mono hφ_strict.tendsto_atTop)
  refine ⟨xStar, hxStar_K, hxStar_x, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hev : ∀ᶠ n in atTop, (fun k ↦ g (x (φ k))) n ∈ Set.Iic (B₀ + δ) :=
    (eventually_ge_atTop N).mono fun n hn ↦ by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : 1 / ((N : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        nlinarith
      exact ((hφ_bound n).trans (by linarith)).le
  exact isClosed_Iic.mem_of_mapClusterPt ((hg_cont xStar hxStar_K).mapClusterPt hxStar_cl) hev

/-- One-step invariance of `closedTubularNhbd M (τ / 2)` and `closedTubularNhbd M ε'` under
`drgdStep`. -/
private theorem drgdStep_mem_closedTubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ C ε' γ_k γ_max : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ τ / 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε' s)
    (hγ_pos : 0 < γ_k) (hγ_max : γ_k ≤ γ_max) (hγ_τ : γ_max * (C * (4 + τ)) < τ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedTubularNhbd M (τ / 2)) :
    let y := x - γ_k • (fderiv ℝ s x) (∇ f x)
    let x' := drgdStep s f γ_k x
    y ∈ tubularNhbd M τ ∧ ‖y - x‖ < τ / 2 ∧
      x' ∈ closedTubularNhbd M ε' ∧ x' ∈ closedTubularNhbd M (τ / 2) ∧
      x' ∈ tubularNhbd M τ := by
  intro y x'
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hx_tub := closedTubularNhbd_subset_tubularNhbd_of_lt M hτ_pos (by linarith) hx
  have hinv1 := inv_one_sub_mul_invReach_le_two hτ_pos.le h2τ_lt
  have hfd_le : ‖fderiv ℝ s x‖ ≤ ε' + 2 :=
    (norm_fderiv_le_of_projUniformApprox hM hr hτ_pos.le hτ_lt hs hx_tub).trans (by linarith)
  have hfd_le2 : ‖fderiv ℝ s x‖ ≤ 2 + τ / 2 := hfd_le.trans (by linarith)
  have hdir_le : ‖(fderiv ℝ s x) (∇ f x)‖ ≤ (1 / 2 : ℝ) * (C * (4 + τ)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hfd_le2 (hC x hx_tub) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hyx_lt : ‖y - x‖ < τ / 2 := by
    rw [show y - x = (-γ_k) • (fderiv ℝ s x) (∇ f x) by dsimp [y]; module,
      neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
    calc γ_k * ‖(fderiv ℝ s x) (∇ f x)‖
        ≤ γ_max * ((1 / 2 : ℝ) * (C * (4 + τ))) :=
          mul_le_mul hγ_max hdir_le (norm_nonneg _) (hγ_pos.le.trans hγ_max)
      _ = (1 / 2 : ℝ) * (γ_max * (C * (4 + τ))) := by ring
      _ < τ / 2 := by linarith
  have hy_tub : y ∈ tubularNhbd M τ := by
    rw [mem_tubularNhbd_iff_infDist_lt hM.1]
    have := dist_eq_norm y x ▸ Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := M)
    linarith [(mem_closedTubularNhbd_iff_infDist_le hM.1 (by positivity)).mp hx]
  have hpi_y := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hy_tub
  have hx'_eps : x' ∈ closedTubularNhbd M ε' := (mem_closedTubularNhbd_iff_infDist_le hM.1 hε'0).mpr
    ((Metric.infDist_le_dist_of_mem hpi_y).trans ((dist_eq_norm _ _).trans_le (hs y hy_tub).1))
  have hx'_half := closedTubularNhbd_mono M hε'_le hx'_eps
  exact ⟨hy_tub, hyx_lt, hx'_eps, hx'_half,
    closedTubularNhbd_subset_tubularNhbd_of_lt M hτ_pos (by linarith) hx'_half⟩

/-- Per-step descent bound for DRGD iterates in `closedTubularNhbd M ε'`. -/
private theorem drgd_step_descent_le {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {τ C L ε' γ_k γ_min γ_max : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ τ / 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε' s)
    (hγ_min : γ_min ≤ γ_k) (hγ_max : γ_k ≤ γ_max) (hγ_min_pos : 0 < γ_min)
    (hγ_L₀ : γ_max * drgdSmoothnessConstRepaired M C L τ M_bound < 2)
    (hγ_τ : γ_max * (C * (4 + τ)) < τ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedTubularNhbd M ε') :
    let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
    let p := Metric.nearestPointProj M x
    f (drgdStep s f γ_k x) - f x ≤
      -(γ_min * (1 - (L₀ / 2) * γ_max)) * ‖projJacobian M x (∇ f p)‖ ^ 2 +
        (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε' := by
  intro L₀ p
  have hr2 : 2 ≤ r := by omega
  have hγ_pos : 0 < γ_k := hγ_min_pos.trans_le hγ_min
  have hM_sub := self_subset_tubularNhbd M hτ_pos
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hinv1 := inv_one_sub_mul_invReach_le_two hτ_pos.le h2τ_lt
  have hP_bd : ∀ w ∈ tubularNhbd M τ, ‖projJacobian M w‖ ≤ 2 :=
    fun w hw ↦ (norm_projJacobian_le_of_mem_tubularNhbd hM hr2 hτ_pos.le hτ_lt hw).trans hinv1
  have hx_half := closedTubularNhbd_mono M hε'_le hx
  have hx_tub := closedTubularNhbd_subset_tubularNhbd_of_lt M hτ_pos (by linarith) hx_half
  have hpM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hx_tub
  have hp_tub := hM_sub hpM
  have hxp_le : ‖x - p‖ ≤ ε' := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet
      (tubularNhbd_subset_unpSet hM.1 hM.2.1.isClosed hτ_lt.le hx_tub)]
    exact (mem_closedTubularNhbd_iff_infDist_le hM.1 hε'0).mp hx
  obtain ⟨hy_tub, hyx_lt, -, -, -⟩ := drgdStep_mem_closedTubularNhbd hM hr2 hτ_pos h2τ_lt
    hε'0 hε'_le hC hs hγ_pos hγ_max hγ_τ hx_half
  let y := x - γ_k • (fderiv ℝ s x) (∇ f x)
  let z := x - γ_k • projJacobian M x (∇ f p)
  let q := Metric.nearestPointProj M y
  have hzp_norm : ‖projJacobian M x (∇ f p)‖ ≤ 2 * C :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hP_bd x hx_tub) (hC p hp_tub) (norm_nonneg _) (by positivity))
  have h2C_le : 2 * C ≤ (1 / 2 : ℝ) * (C * (4 + τ)) := by nlinarith
  have hzx_lt : ‖z - x‖ < τ / 2 := by
    rw [show z - x = (-γ_k) • projJacobian M x (∇ f p) by dsimp [z]; module,
      neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
    calc γ_k * ‖projJacobian M x (∇ f p)‖
        ≤ γ_max * ((1 / 2 : ℝ) * (C * (4 + τ))) :=
          mul_le_mul hγ_max (hzp_norm.trans h2C_le) (norm_nonneg _) (hγ_pos.le.trans hγ_max)
      _ = (1 / 2 : ℝ) * (γ_max * (C * (4 + τ))) := by ring
      _ < τ / 2 := by linarith
  have hseg_xz : segment ℝ x z ⊆ tubularNhbd M τ := fun w hw ↦ by
    rw [mem_tubularNhbd_iff_infDist_lt hM.1]
    have h1 : Metric.infDist w M ≤ Metric.infDist x M + ‖z - x‖ :=
      (Metric.infDist_le_infDist_add_dist (x := w) (y := x) (s := M)).trans
        (add_le_add le_rfl (dist_left_le_of_mem_segment hw))
    have h2 : Metric.infDist x M ≤ τ / 2 :=
      (mem_closedTubularNhbd_iff_infDist_le hM.1 (by positivity)).mp hx_half
    linarith
  have hy_ball : y ∈ Metric.ball p τ := by
    rw [Metric.mem_ball, dist_eq_norm, show y - p = (y - x) + (x - p) by rw [sub_add_sub_cancel]]
    linarith [norm_add_le (y - x) (x - p)]
  have hz_ball : z ∈ Metric.ball p τ := by
    rw [Metric.mem_ball, dist_eq_norm, show z - p = (z - x) + (x - p) by rw [sub_add_sub_cancel]]
    linarith [norm_add_le (z - x) (x - p)]
  have hx_ball : x ∈ Metric.ball p τ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hball_sub : Metric.ball p τ ⊆ tubularNhbd M τ := fun w hw ↦
    (tubularNhbd_eq_biUnion_ball M τ).symm ▸ mem_iUnion₂.mpr ⟨p, hpM, hw⟩
  have hseg_zy := ((convex_ball p τ).segment_subset hz_ball hy_ball).trans hball_sub
  have hseg_xp := ((convex_ball p τ).segment_subset hx_ball (Metric.mem_ball_self hτ_pos)).trans
    hball_sub
  have hqM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hy_tub
  have hsy_ball : s y ∈ Metric.ball q τ := by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hs y hy_tub).1.trans_lt (by linarith)
  have hseg_qsy : segment ℝ q (s y) ⊆ tubularNhbd M τ := fun w hw ↦
    (tubularNhbd_eq_biUnion_ball M τ).symm ▸ mem_iUnion₂.mpr
      ⟨q, hqM, (convex_ball q τ).segment_subset (Metric.mem_ball_self hτ_pos) hsy_ball hw⟩
  have hfπ_diff : DifferentiableOn ℝ (fun w ↦ f (Metric.nearestPointProj M w))
      (tubularNhbd M τ) := fun w hw ↦ by
    have hwM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hw
    exact ((hf_diff _ (hM_sub hwM)).differentiableAt
      ((isOpen_tubularNhbd M τ).mem_nhds (hM_sub hwM))).comp w
      (differentiableAt_nearestPointProj_of_mem_tubularNhbd hM hr2 hτ_lt.le hw)
      |>.differentiableWithinAt
  have hpiece1 : f (Metric.nearestPointProj M z) - f p ≤
      -(γ_min * (1 - (L₀ / 2) * γ_max)) * ‖projJacobian M x (∇ f p)‖ ^ 2 := by
    have hdesc := quadratic_descent_bound_of_segment (isOpen_tubularNhbd M τ) hfπ_diff L₀ hseg_xz
      fun a ha ↦ norm_grad_comp_nearestPointProj_sub_le hM hr hτ_pos.le h2τ_lt hC0 hL0 hf_diff
        (fun u hu ↦ hC u (hM_sub hu)) (fun u hu v hv ↦ hL u (hM_sub hu) v (hM_sub hv))
        (fun w hw ↦ hseg_xz ((convex_segment x z).segment_subset (left_mem_segment ℝ x z) ha hw))
    have hgrad_x := (hasGradientAt_comp_nearestPointProj hM hr2 hτ_lt.le hx_tub
      ((hf_diff _ hp_tub).differentiableAt ((isOpen_tubularNhbd M τ).mem_nhds hp_tub))).2
    have hinner : ⟪∇ (fun w ↦ f (Metric.nearestPointProj M w)) x, z - x⟫ =
        -γ_k * ‖projJacobian M x (∇ f p)‖ ^ 2 := by
      rw [hgrad_x, show z - x = (-γ_k) • projJacobian M x (∇ f p) by dsimp [z]; module,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_zx : ‖z - x‖ ^ 2 = γ_k ^ 2 * ‖projJacobian M x (∇ f p)‖ ^ 2 := by
      rw [show z - x = (-γ_k) • projJacobian M x (∇ f p) by dsimp [z]; module,
        neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    have hL₀_nn : 0 ≤ L₀ := by
      have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M; dsimp [L₀]
      rw [drgdSmoothnessConstRepaired_def]; positivity
    have hcoeff : γ_min * (1 - (L₀ / 2) * γ_max) ≤ γ_k * (1 - (L₀ / 2) * γ_k) := by
      have h1 : 0 ≤ (γ_k - γ_min) * (1 - (L₀ / 2) * γ_max) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ γ_k * (L₀ / 2) * (γ_max - γ_k) := by positivity
      linarith
    have hmul_sq := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖projJacobian M x (∇ f p)‖)
    dsimp only [p] at hinner hnorm_zx hmul_sq ⊢; nlinarith
  have hf_lip_seg : ∀ a b, segment ℝ a b ⊆ tubularNhbd M τ → |f b - f a| ≤ C * ‖b - a‖ :=
    fun a b hseg_ab ↦ by
      rw [← Real.norm_eq_abs]
      refine (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w hw ↦ (hf_diff _ (hseg_ab hw)).differentiableAt
          ((isOpen_tubularNhbd M τ).mem_nhds (hseg_ab hw)))
        (fun w hw ↦ ?_) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hC w (hseg_ab hw)
  have hpiece2 : f p - f x ≤ C * ε' := by
    have h1 := (le_abs_self (f p - f x)).trans (hf_lip_seg x p hseg_xp)
    rw [norm_sub_rev] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hxp_le hC0)
  have hpiece3 : f (s y) - f q ≤ C * ε' :=
    ((le_abs_self (f (s y) - f q)).trans (hf_lip_seg q (s y) hseg_qsy)).trans
      (mul_le_mul_of_nonneg_left (hs y hy_tub).1 hC0)
  have hpiece4 : f q - f (Metric.nearestPointProj M z) ≤ 2 * C * γ_max * (C + 2 * L) * ε' := by
    have hfπ_lip : |f q - f (Metric.nearestPointProj M z)| ≤ (2 * C) * ‖y - z‖ := by
      change |f (Metric.nearestPointProj M y) - f (Metric.nearestPointProj M z)| ≤ _
      rw [← Real.norm_eq_abs]
      refine (convex_segment z y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w hw ↦ (hfπ_diff w (hseg_zy hw)).differentiableAt
          ((isOpen_tubularNhbd M τ).mem_nhds (hseg_zy hw)))
        (fun w hw ↦ ?_) (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
      have hw_tub := hseg_zy hw
      have hwM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hw_tub
      have hfw := (hf_diff _ (hM_sub hwM)).differentiableAt
        ((isOpen_tubularNhbd M τ).mem_nhds (hM_sub hwM))
      have hπw := differentiableAt_nearestPointProj_of_mem_tubularNhbd hM hr2 hτ_lt.le hw_tub
      change ‖fderiv ℝ (f ∘ Metric.nearestPointProj M) w‖ ≤ 2 * C
      rw [(hfw.hasFDerivAt.comp w hπw.hasFDerivAt).fderiv, ← projJacobian_def]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]
      exact (mul_le_mul (hC _ (hM_sub hwM)) (hP_bd w hw_tub) (norm_nonneg _) hC0).trans_eq (by ring)
    have hyz_le : ‖y - z‖ ≤ γ_max * (C + 2 * L) * ε' := by
      have hdiff_eq : y - z = γ_k • ((projJacobian M x - fderiv ℝ s x) (∇ f x) +
          projJacobian M x (∇ f p - ∇ f x)) := by
        dsimp [y, z]; simp only [sub_apply, map_sub]; module
      have hA : ‖(projJacobian M x - fderiv ℝ s x) (∇ f x)‖ ≤ C * ε' := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; rw [norm_sub_rev]
        exact (mul_le_mul (hs x hx_tub).2 (hC x hx_tub) (norm_nonneg _) hε'0).trans_eq (by ring)
      have hB : ‖projJacobian M x (∇ f p - ∇ f x)‖ ≤ 2 * L * ε' := by
        calc ‖projJacobian M x (∇ f p - ∇ f x)‖
            ≤ ‖projJacobian M x‖ * ‖∇ f p - ∇ f x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * (L * ‖p - x‖) :=
              mul_le_mul (hP_bd x hx_tub) (hL p hp_tub x hx_tub) (norm_nonneg _) (by norm_num)
          _ ≤ 2 * (L * ε') := by rw [norm_sub_rev]; gcongr
          _ = 2 * L * ε' := by ring
      rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hγ_pos.le]
      have hsum_ab := (norm_add_le _ _).trans (add_le_add hA hB)
      nlinarith [show 0 ≤ (C + 2 * L) * ε' by positivity]
    exact ((le_abs_self _).trans hfπ_lip).trans
      ((mul_le_mul_of_nonneg_left hyz_le (by positivity)).trans_eq (by ring))
  change f (s y) - f x ≤ _; linarith

/-- Pointwise Riemannian gradient squared-norm bound on `closedTubularNhbd M ε'`. -/
private theorem norm_riemannianGrad_sq_le_of_mem_closedTubularNhbd {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε' : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ τ / 2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closedTubularNhbd M ε') :
    let p := Metric.nearestPointProj M z
    ‖riemannianGrad M f p‖ ^ 2 ≤ (25 / 16 : ℝ) * ‖projJacobian M z (∇ f p)‖ ^ 2 := by
  intro p
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hz_tub := closedTubularNhbd_subset_tubularNhbd_of_lt M hτ_pos (by linarith)
    (closedTubularNhbd_mono M hε'_le hz)
  have hz_tube := ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hz_tub
  have hpM := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hz_tub
  have hzp_le : ‖z - p‖ ≤ ε' := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet
      (tubularNhbd_subset_unpSet hM.1 hM.2.1.isClosed hτ_lt.le hz_tub)]
    exact (mem_closedTubularNhbd_iff_infDist_le hM.1 hε'0).mp hz
  set T := tangentSubspace M p
  set w : T := T.orthogonalProjectionOnto (∇ f p)
  set v : T := (sqDistHessianEquiv hM hr hz_tube).symm w
  have hw_eq : riemannianGrad M f p = (w : EuclideanSpace ℝ (Fin d)) := by
    rw [riemannianGrad_def, tangentProj_def, ← Submodule.coe_orthogonalProjectionOnto_apply]
  have hv_eq : projJacobian M z (∇ f p) = (v : EuclideanSpace ℝ (Fin d)) := by
    rw [projJacobian_eq_sqDistHessian_inv hM hr hz_tube]; rfl
  have hw_hess : w = sqDistHessian M z v := by
    rw [← sqDistHessianEquiv_apply hM hr hz_tube v,
      (sqDistHessianEquiv hM hr hz_tube).apply_symm_apply]
  have hw_norm : ‖w‖ ≤ (5 / 4 : ℝ) * ‖v‖ := by
    have hweing := norm_weingartenMap_le hM hr hpM (p - z)
    rw [norm_sub_rev] at hweing
    have h2τ_inv := mul_invReach_lt_one (by positivity) h2τ_lt
    have hir_nn := invReach_nonneg M
    have hε_inv : ε' * invReach M ≤ 1 / 4 := by
      have h1 : ε' * invReach M ≤ (τ / 2) * invReach M :=
        mul_le_mul_of_nonneg_right hε'_le hir_nn
      linarith
    have hhess_le : ‖sqDistHessian M z v‖ ≤ (1 + ‖z - p‖ * invReach M) * ‖v‖ := by
      rw [sqDistHessian_apply]
      calc ‖v + weingartenMap M p (p - z) v‖
          ≤ ‖v‖ + ‖weingartenMap M p (p - z) v‖ := norm_add_le _ _
        _ ≤ ‖v‖ + ‖weingartenMap M p (p - z)‖ * ‖v‖ :=
            add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ ‖v‖ + (‖z - p‖ * invReach M) * ‖v‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hweing (norm_nonneg _))
        _ = (1 + ‖z - p‖ * invReach M) * ‖v‖ := by ring
    calc ‖w‖ = ‖sqDistHessian M z v‖ := by rw [hw_hess]
      _ ≤ (1 + ‖z - p‖ * invReach M) * ‖v‖ := hhess_le
      _ ≤ (1 + ε' * invReach M) * ‖v‖ := by gcongr
      _ ≤ (5 / 4 : ℝ) * ‖v‖ := by gcongr; linarith
  have hnorm_le : ‖riemannianGrad M f p‖ ≤ (5 / 4 : ℝ) * ‖projJacobian M z (∇ f p)‖ := by
    rw [hw_eq, hv_eq]; exact hw_norm
  have hsq := sq_le_sq' (by linarith [norm_nonneg (riemannianGrad M f p)]) hnorm_le
  linarith [hsq]

/-- Initial-point Riemannian gradient squared-norm bound at $p_0 = \pi(x_0)$ for
$x_0 \in \mathcal{T}(\tau/2)$. -/
private theorem norm_riemannianGrad_sq_init_le {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M)
    {τ C L D γ_min γ_max : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hD : ∀ y ∈ tubularNhbd M τ, |f y| ≤ D)
    (hγ_min_pos : 0 < γ_min) (hγ_le : γ_min ≤ γ_max)
    (hγ_L₀ : γ_max * drgdSmoothnessConstRepaired M C L τ M_bound < 2)
    (hγ_τ : γ_max * (C * (4 + τ)) < τ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M (τ / 2)) :
    let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
    ‖riemannianGrad M f (Metric.nearestPointProj M x₀)‖ ^ 2 ≤
      (7 / 8 : ℝ) * D / (γ_min * (1 - (L₀ / 2) * γ_max)) := by
  intro L₀
  set p₀ := Metric.nearestPointProj M x₀
  have hτ2_le : ENNReal.ofReal (τ / 2) ≤ Metric.federerReachEdist M :=
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt).le
  have hp₀M : p₀ ∈ M := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ2_le hx₀
  have hp₀_tub : p₀ ∈ tubularNhbd M τ := self_subset_tubularNhbd M hτ_pos hp₀M
  have hball_sub : Metric.ball p₀ τ ⊆ tubularNhbd M τ := fun w hw ↦
    (mem_tubularNhbd_iff_infDist_lt hM.1).mpr
      ((Metric.infDist_le_dist_of_mem hp₀M).trans_lt (Metric.mem_ball.mp hw))
  set G := ‖∇ f p₀‖
  have hG_le_C : G ≤ C := hC p₀ hp₀_tub
  have hriem_le_G : ‖riemannianGrad M f p₀‖ ≤ G := by
    rw [riemannianGrad_def, tangentProj_def]
    exact (tangentSubspace M p₀).norm_starProjection_apply_le _
  have hriem_sq : ‖riemannianGrad M f p₀‖ ^ 2 ≤ G ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (riemannianGrad M f p₀)]) hriem_le_G
  have hL₀_ge : 4 * L ≤ L₀ := by
    have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M
    dsimp [L₀]; rw [drgdSmoothnessConstRepaired_def]
    linarith [show 0 ≤ 8 * C * (2 * (3 * invReach M + τ * M_bound) + invReach M) by positivity]
  have hL₀_nn : 0 ≤ L₀ := by linarith
  have hden_pos : 0 < γ_min * (1 - (L₀ / 2) * γ_max) := mul_pos hγ_min_pos (by linarith)
  refine hriem_sq.trans ((le_div_iff₀' hden_pos).mpr ?_)
  by_cases hG0 : G = 0
  · rw [hG0, sq, mul_zero, mul_zero]; positivity
  have hG_pos : 0 < G := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG0)
  set u := G⁻¹ • ∇ f p₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le), inv_mul_cancel₀ hG_pos.ne']
  have hu_inner : ⟪∇ f p₀, u⟫ = G := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    change G⁻¹ * G ^ 2 = G; field_simp [hG_pos.ne']
  have hquad_t : ∀ t : ℝ, 0 < t → t < τ → t * G - (L / 2) * t ^ 2 ≤ D := by
    intro t ht0 htτ
    set x_m := p₀ - t • u
    set x_p := p₀ + t • u
    have hx_m_ball : x_m ∈ Metric.ball p₀ τ := by
      rw [Metric.mem_ball, dist_eq_norm, show x_m - p₀ = -(t • u) by dsimp [x_m]; module,
        norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, hu_norm]; linarith
    have hx_p_ball : x_p ∈ Metric.ball p₀ τ := by
      rw [Metric.mem_ball, dist_eq_norm, show x_p - p₀ = t • u by dsimp [x_p]; module,
        norm_smul, Real.norm_of_nonneg ht0.le, hu_norm]; linarith
    have hseg_m : segment ℝ p₀ x_m ⊆ tubularNhbd M τ := fun w hw ↦ hball_sub
      ((convex_ball p₀ τ).segment_subset (Metric.mem_ball_self hτ_pos) hx_m_ball hw)
    have hseg_p : segment ℝ p₀ x_p ⊆ tubularNhbd M τ := fun w hw ↦ hball_sub
      ((convex_ball p₀ τ).segment_subset (Metric.mem_ball_self hτ_pos) hx_p_ball hw)
    have hdesc_m := quadratic_descent_bound_of_segment (isOpen_tubularNhbd M τ) hf_diff L hseg_m
      fun z hz ↦ hL z (hseg_m hz) p₀ hp₀_tub
    have h_inner_m : ⟪∇ f p₀, x_m - p₀⟫ = -t * G := by
      rw [show x_m - p₀ = (-t) • u by dsimp [x_m]; module, real_inner_smul_right, hu_inner]
    have h_norm_m : ‖x_m - p₀‖ ^ 2 = t ^ 2 := by
      rw [show x_m - p₀ = -(t • u) by dsimp [x_m]; module, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0.le, hu_norm]; ring
    have hneg_diff : DifferentiableOn ℝ (fun w ↦ -f w) (tubularNhbd M τ) := hf_diff.neg
    have hgrad_neg : ∀ z ∈ tubularNhbd M τ, ∇ (fun w ↦ -f w) z = -∇ f z := fun z hz ↦
      ((hasGradientAt_iff_hasFDerivAt (f' := -∇ f z)).mpr
        (((hf_diff z hz).differentiableAt
          ((isOpen_tubularNhbd M τ).mem_nhds hz)).hasGradientAt.hasFDerivAt.neg.congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp))).gradient
    have hdesc_p := quadratic_descent_bound_of_segment (isOpen_tubularNhbd M τ) hneg_diff L
      hseg_p fun z hz ↦ by
        rw [hgrad_neg z (hseg_p hz), hgrad_neg p₀ hp₀_tub,
          show -∇ f z - -∇ f p₀ = -(∇ f z - ∇ f p₀) by abel, norm_neg]
        exact hL z (hseg_p hz) p₀ hp₀_tub
    have h_inner_p : ⟪∇ (fun w ↦ -f w) p₀, x_p - p₀⟫ = -t * G := by
      rw [hgrad_neg p₀ hp₀_tub, show x_p - p₀ = t • u by dsimp [x_p]; module,
        inner_neg_left, real_inner_smul_right, hu_inner]; ring
    have h_norm_p : ‖x_p - p₀‖ ^ 2 = t ^ 2 := by
      rw [show x_p - p₀ = t • u by dsimp [x_p]; module, norm_smul,
        Real.norm_of_nonneg ht0.le, hu_norm]; ring
    rw [h_inner_m, h_norm_m] at hdesc_m
    rw [h_inner_p, h_norm_p] at hdesc_p
    have hDm := (neg_le_abs (f x_m)).trans (hD x_m (hball_sub hx_m_ball))
    have hDp := (le_abs_self (f x_p)).trans (hD x_p (hball_sub hx_p_ball))
    linarith
  by_cases hcase : 0 < L ∧ G < L * τ
  · rcases hcase with ⟨hL_pos, hG_lt⟩
    have ht := hquad_t (G / L) (div_pos hG_pos hL_pos) ((div_lt_iff₀ hL_pos).mpr (by linarith))
    have hG_sq : G ^ 2 ≤ 2 * L * D := by
      have h1 : G ^ 2 / (2 * L) ≤ D := by
        linarith [ht, show (G / L) * G - (L / 2) * (G / L) ^ 2 = G ^ 2 / (2 * L) by
          field_simp [hL_pos.ne']; ring]
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * L)).mp h1]
    have hG_sq_L₀ : G ^ 2 ≤ (L₀ / 2) * D :=
      hG_sq.trans (mul_le_mul_of_nonneg_right (by linarith) hD0)
    have hquad_max : (L₀ / 2) * γ_max * (1 - (L₀ / 2) * γ_max) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (1 / 2 - (L₀ / 2) * γ_max)]
    have hden_L₀ : γ_min * (1 - (L₀ / 2) * γ_max) * (L₀ / 2) ≤ 1 / 4 := by
      calc γ_min * (1 - (L₀ / 2) * γ_max) * (L₀ / 2)
          ≤ γ_max * (1 - (L₀ / 2) * γ_max) * (L₀ / 2) := by
              gcongr; exact (by linarith : 0 ≤ 1 - (L₀ / 2) * γ_max)
        _ = (L₀ / 2) * γ_max * (1 - (L₀ / 2) * γ_max) := by ring
        _ ≤ 1 / 4 := hquad_max
    calc γ_min * (1 - (L₀ / 2) * γ_max) * G ^ 2
        ≤ γ_min * (1 - (L₀ / 2) * γ_max) * ((L₀ / 2) * D) :=
            mul_le_mul_of_nonneg_left hG_sq_L₀ hden_pos.le
      _ = (γ_min * (1 - (L₀ / 2) * γ_max) * (L₀ / 2)) * D := by ring
      _ ≤ (1 / 4 : ℝ) * D := mul_le_mul_of_nonneg_right hden_L₀ hD0
      _ ≤ (7 / 8 : ℝ) * D := by linarith
  · rw [not_and_or, not_lt, not_lt] at hcase
    have ht := hquad_t ((3 / 4 : ℝ) * τ) (by positivity) (by linarith)
    have hlin_D : (15 / 32 : ℝ) * τ * G ≤ D := by
      rcases hcase with hL_le0 | hLτ_le
      · have hL_eq0 : L = 0 := le_antisymm hL_le0 hL0
        rw [hL_eq0] at ht
        linarith [mul_nonneg hτ_pos.le hG_pos.le]
      · have hquad_le : (L / 2) * ((3 / 4 : ℝ) * τ) ^ 2 ≤ (9 / 32 : ℝ) * τ * G := by
          calc (L / 2) * ((3 / 4 : ℝ) * τ) ^ 2
              = (9 / 32 : ℝ) * τ * (L * τ) := by ring
            _ ≤ (9 / 32 : ℝ) * τ * G := mul_le_mul_of_nonneg_left hLτ_le (by positivity)
        linarith
    have hden_le_γmax : γ_min * (1 - (L₀ / 2) * γ_max) ≤ γ_max := by
      have h1 : 1 - (L₀ / 2) * γ_max ≤ 1 := by
        have := mul_nonneg (by linarith : 0 ≤ L₀ / 2) (hγ_min_pos.le.trans hγ_le)
        linarith
      calc γ_min * (1 - (L₀ / 2) * γ_max)
          ≤ γ_max * 1 := mul_le_mul hγ_le h1 (by linarith) (hγ_min_pos.le.trans hγ_le)
        _ = γ_max := mul_one _
    have hdenC_lt : γ_min * (1 - (L₀ / 2) * γ_max) * C * (4 + τ) < τ := by
      calc γ_min * (1 - (L₀ / 2) * γ_max) * C * (4 + τ)
          ≤ γ_max * (C * (4 + τ)) := by
              rw [mul_assoc (γ_min * (1 - (L₀ / 2) * γ_max)) C (4 + τ)]
              exact mul_le_mul_of_nonneg_right hden_le_γmax (by positivity)
        _ < τ := hγ_τ
    have hdenC_le : γ_min * (1 - (L₀ / 2) * γ_max) * C ≤ τ / 4 := by
      have h4 : 4 * (γ_min * (1 - (L₀ / 2) * γ_max) * C) ≤
          γ_min * (1 - (L₀ / 2) * γ_max) * C * (4 + τ) := by
        nlinarith [mul_nonneg hden_pos.le hC0]
      linarith
    calc γ_min * (1 - (L₀ / 2) * γ_max) * G ^ 2
        = (γ_min * (1 - (L₀ / 2) * γ_max) * G) * G := by ring
      _ ≤ (γ_min * (1 - (L₀ / 2) * γ_max) * C) * G := by gcongr
      _ ≤ (τ / 4) * G := mul_le_mul_of_nonneg_right hdenC_le hG_pos.le
      _ = (8 / 15 : ℝ) * ((15 / 32 : ℝ) * τ * G) := by ring
      _ ≤ (8 / 15 : ℝ) * D := mul_le_mul_of_nonneg_left hlin_D (by norm_num)
      _ ≤ (7 / 8 : ℝ) * D := by linarith

/-- Averaged Riemannian gradient bound over $k = 0, \dots, N$ and accumulation-point stationarity
bound in `closedTubularNhbd M ε'` for Section 5 Theorem 5. -/
@[expose] def drgdStationarityBounds {d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (C L D ε' γ_min γ_max L₀ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ N : ℕ, 1 ≤ N →
    (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 0 N,
      ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 ≤
      (4 * D / (N : ℝ) + 8 * C ^ 2 * (ε' * invReach M) ^ 2 +
        2 * (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε') /
        (γ_min * (1 - (L₀ / 2) * γ_max))) ∧
  (∃ xStar ∈ closedTubularNhbd M ε', MapClusterPt xStar atTop x ∧
    ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ^ 2 ≤
      (8 * C ^ 2 * (ε' * invReach M) ^ 2 +
        2 * (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε') /
        (γ_min * (1 - (L₀ / 2) * γ_max)))

/-- Definitional unfolding of `drgdStationarityBounds`. -/
theorem drgdStationarityBounds_def {d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (C L D ε' γ_min γ_max L₀ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    drgdStationarityBounds M f C L D ε' γ_min γ_max L₀ x =
      ((∀ N : ℕ, 1 ≤ N →
        (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 0 N,
          ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 ≤
          (4 * D / (N : ℝ) + 8 * C ^ 2 * (ε' * invReach M) ^ 2 +
            2 * (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε') /
            (γ_min * (1 - (L₀ / 2) * γ_max))) ∧
      (∃ xStar ∈ closedTubularNhbd M ε', MapClusterPt xStar atTop x ∧
        ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ^ 2 ≤
          (8 * C ^ 2 * (ε' * invReach M) ^ 2 +
            2 * (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε') /
            (γ_min * (1 - (L₀ / 2) * γ_max)))) := rfl

/-- Section 5 Theorem 5 (`thm:riemannianGradientDescent`, repaired): tubular invariance,
averaged Riemannian gradient bound over $k = 0, \dots, N$, and accumulation-point stationarity
in `closedTubularNhbd M ε'` for Denoising Riemannian Gradient Descent
$x_{k+1} = s(x_k - \gamma_k s'(x_k)\nabla f(x_k))$. -/
theorem drgd_convergence_of_projUniformApprox {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {τ C L D ε' γ_min γ_max : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ τ / 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hD : ∀ y ∈ tubularNhbd M τ, |f y| ≤ D)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε' s)
    (hγ_min_pos : 0 < γ_min) (hγ_le : γ_min ≤ γ_max)
    (hγ_L₀ : γ_max * drgdSmoothnessConstRepaired M C L τ M_bound < 2)
    (hγ_τ : γ_max * (C * (4 + τ)) < τ)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Icc γ_min γ_max)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M (τ / 2)) :
    let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
    let x := drgdIterates s f γ x₀
    (∀ k ≥ 1, x k ∈ closedTubularNhbd M ε' ∧ x k ∈ closedTubularNhbd M (τ / 2) ∧
      x k ∈ tubularNhbd M τ ∧ (ε' < τ / 2 → x k ∈ tubularNhbd M (τ / 2))) ∧
    drgdStationarityBounds M f C L D ε' γ_min γ_max L₀ x := by
  intro L₀ x
  have hr2 : 2 ≤ r := by omega
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hx_half_all : ∀ k : ℕ, x k ∈ closedTubularNhbd M (τ / 2) := by
    intro n; induction n with
    | zero => exact tubularNhbd_subset_closedTubularNhbd M (τ / 2) hx₀
    | succ m ih =>
        exact (drgdStep_mem_closedTubularNhbd hM hr2 hτ_pos h2τ_lt hε'_pos.le hε'_le hC hs
          (hγ_min_pos.trans_le (hγ m).1) (hγ m).2 hγ_τ ih).2.2.2.1
  have hx_ge1 : ∀ k ≥ 1, x k ∈ closedTubularNhbd M ε' ∧ x k ∈ closedTubularNhbd M (τ / 2) ∧
      x k ∈ tubularNhbd M τ ∧ (ε' < τ / 2 → x k ∈ tubularNhbd M (τ / 2)) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨-, -, h1, h2, h3⟩ := drgdStep_mem_closedTubularNhbd hM hr2 hτ_pos h2τ_lt
      hε'_pos.le hε'_le hC hs (hγ_min_pos.trans_le (hγ m).1) (hγ m).2 hγ_τ (hx_half_all m)
    exact ⟨h1, h2, h3, fun hlt ↦
      closedTubularNhbd_subset_tubularNhbd_of_lt M (half_pos hτ_pos) hlt h1⟩
  let g_a : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ‖projJacobian M z (∇ f (Metric.nearestPointProj M z))‖ ^ 2
  have hden_pos : 0 < γ_min * (1 - (L₀ / 2) * γ_max) := mul_pos hγ_min_pos (by linarith)
  let E_err : ℝ := (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε'
  have hE_err_nn : 0 ≤ E_err := by
    have := hγ_min_pos.le.trans hγ_le; dsimp [E_err]; positivity
  have havg_ga : ∀ N : ℕ, 1 ≤ N → (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, g_a (x k) ≤
      (2 * D / (γ_min * (1 - (L₀ / 2) * γ_max))) / (N : ℝ) +
        E_err / (γ_min * (1 - (L₀ / 2) * γ_max)) := by
    intro N hN
    have hstep_sum : γ_min * (1 - (L₀ / 2) * γ_max) * ∑ k ∈ Finset.Icc 1 N, g_a (x k) ≤
        ∑ k ∈ Finset.Icc 1 N, (f (x k) - f (x (k + 1))) + (N : ℝ) * E_err := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Icc 1 N, γ_min * (1 - (L₀ / 2) * γ_max) * g_a (x k)
          ≤ ∑ k ∈ Finset.Icc 1 N, ((f (x k) - f (x (k + 1))) + E_err) :=
              Finset.sum_le_sum fun k hk ↦ by
                have hdesc := drgd_step_descent_le hM hr hτ_pos h2τ_lt hC0 hL0 hε'_pos.le hε'_le
                  hf_diff hC hL hs (hγ k).1 (hγ k).2 hγ_min_pos hγ_L₀ hγ_τ
                  (hx_ge1 k (Finset.mem_Icc.mp hk).1).1
                change f (x (k + 1)) - f (x k) ≤
                  -(γ_min * (1 - (L₀ / 2) * γ_max)) * g_a (x k) + E_err at hdesc
                linarith
        _ = ∑ k ∈ Finset.Icc 1 N, (f (x k) - f (x (k + 1))) + (N : ℝ) * E_err := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
                show N + 1 - 1 = N by omega, nsmul_eq_mul]
    have hteles : ∀ M_n : ℕ, 1 ≤ M_n →
        ∑ k ∈ Finset.Icc 1 M_n, (f (x k) - f (x (k + 1))) = f (x 1) - f (x (M_n + 1)) := by
      intro M_n hMn; induction M_n, hMn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; ring
    have hf1_le : f (x 1) - f (x (N + 1)) ≤ 2 * D := by
      have h1 := (le_abs_self (f (x 1))).trans (hD (x 1) (hx_ge1 1 le_rfl).2.2.1)
      have h2 := (neg_le_abs (f (x (N + 1)))).trans
        (hD (x (N + 1)) (hx_ge1 (N + 1) (by omega)).2.2.1)
      linarith
    have hsum_bd : γ_min * (1 - (L₀ / 2) * γ_max) * ∑ k ∈ Finset.Icc 1 N, g_a (x k) ≤
        2 * D + (N : ℝ) * E_err := by linarith [hteles N hN]
    have hN_pos : (0 : ℝ) < N := by positivity
    have hdivN : γ_min * (1 - (L₀ / 2) * γ_max) *
        ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, g_a (x k)) ≤ 2 * D / (N : ℝ) + E_err := by
      calc γ_min * (1 - (L₀ / 2) * γ_max) *
            ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, g_a (x k))
          = (1 / (N : ℝ)) *
              (γ_min * (1 - (L₀ / 2) * γ_max) * ∑ k ∈ Finset.Icc 1 N, g_a (x k)) := by ring
        _ ≤ (1 / (N : ℝ)) * (2 * D + (N : ℝ) * E_err) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = 2 * D / (N : ℝ) + E_err := by field_simp [hN_pos.ne']
    exact ((le_div_iff₀' hden_pos).mpr hdivN).trans_eq (by ring)
  refine ⟨hx_ge1, fun N hN ↦ ?_, ?_⟩
  · have hN_pos : (0 : ℝ) < N := by positivity
    have hinit : ‖riemannianGrad M f (Metric.nearestPointProj M (x 0))‖ ^ 2 ≤
        (7 / 8 : ℝ) * D / (γ_min * (1 - (L₀ / 2) * γ_max)) := by
      simpa [x, drgdIterates_zero] using norm_riemannianGrad_sq_init_le hM hτ_pos h2τ_lt hC0 hL0
        hD0 hf_diff hC hL hD hγ_min_pos hγ_le hγ_L₀ hγ_τ hx₀
    have hsum_ge1 : ∑ k ∈ Finset.Icc 1 N,
        ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 ≤
        (25 / 16 : ℝ) * ∑ k ∈ Finset.Icc 1 N, g_a (x k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ norm_riemannianGrad_sq_le_of_mem_closedTubularNhbd
        hM hr2 hτ_pos h2τ_lt hε'_pos.le hε'_le f (hx_ge1 k (Finset.mem_Icc.mp hk).1).1
    have hsum_ga : ∑ k ∈ Finset.Icc 1 N, g_a (x k) ≤
        (2 * D + (N : ℝ) * E_err) / (γ_min * (1 - (L₀ / 2) * γ_max)) := by
      have h1 := mul_le_mul_of_nonneg_left (havg_ga N hN) hN_pos.le
      have h_eq1 : (N : ℝ) * ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, g_a (x k)) =
          ∑ k ∈ Finset.Icc 1 N, g_a (x k) := by field_simp [hN_pos.ne']
      have h_eq2 : (N : ℝ) * ((2 * D / (γ_min * (1 - (L₀ / 2) * γ_max))) / (N : ℝ) +
          E_err / (γ_min * (1 - (L₀ / 2) * γ_max))) =
          (2 * D + (N : ℝ) * E_err) / (γ_min * (1 - (L₀ / 2) * γ_max)) := by
        field_simp [hN_pos.ne', hden_pos.ne']
      linarith
    have hsplit : ∑ k ∈ Finset.Icc 0 N,
        ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 =
        ‖riemannianGrad M f (Metric.nearestPointProj M (x 0))‖ ^ 2 +
          ∑ k ∈ Finset.Icc 1 N, ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 := by
      rw [show Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) by ext m; simp [Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
    have hsum_0N : ∑ k ∈ Finset.Icc 0 N,
        ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 ≤
        (4 * D + (N : ℝ) * (8 * C ^ 2 * (ε' * invReach M) ^ 2 + 2 * E_err)) /
          (γ_min * (1 - (L₀ / 2) * γ_max)) := by
      calc ∑ k ∈ Finset.Icc 0 N, ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2
          = ‖riemannianGrad M f (Metric.nearestPointProj M (x 0))‖ ^ 2 +
              ∑ k ∈ Finset.Icc 1 N, ‖riemannianGrad M f (Metric.nearestPointProj M (x k))‖ ^ 2 :=
              hsplit
        _ ≤ (7 / 8 : ℝ) * D / (γ_min * (1 - (L₀ / 2) * γ_max)) +
              (25 / 16 : ℝ) * ((2 * D + (N : ℝ) * E_err) /
                (γ_min * (1 - (L₀ / 2) * γ_max))) := by
              gcongr
              exact hsum_ge1.trans (mul_le_mul_of_nonneg_left hsum_ga (by norm_num))
        _ = (4 * D + (25 / 16 : ℝ) * ((N : ℝ) * E_err)) /
              (γ_min * (1 - (L₀ / 2) * γ_max)) := by ring
        _ ≤ (4 * D + (N : ℝ) * (8 * C ^ 2 * (ε' * invReach M) ^ 2 + 2 * E_err)) /
              (γ_min * (1 - (L₀ / 2) * γ_max)) := by
              refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hden_pos.le
              have hNE : 0 ≤ (N : ℝ) * E_err := mul_nonneg hN_pos.le hE_err_nn
              have hinv_sq : 0 ≤ (N : ℝ) * (8 * C ^ 2 * (ε' * invReach M) ^ 2) := by positivity
              calc (25 / 16 : ℝ) * ((N : ℝ) * E_err)
                  ≤ 2 * ((N : ℝ) * E_err) := by linarith
                _ ≤ (N : ℝ) * (8 * C ^ 2 * (ε' * invReach M) ^ 2 + 2 * E_err) := by
                    rw [mul_add]; linarith
    have hdiv := mul_le_mul_of_nonneg_left hsum_0N (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    refine hdiv.trans_eq ?_
    dsimp [E_err]; field_simp [hN_pos.ne', hden_pos.ne']; ring
  · have hga_cont_U : ContinuousOn g_a (tubularNhbd M τ) := by
      have hcd : ∀ z ∈ tubularNhbd M τ, ContDiffAt ℝ ↑(r - 1) (Metric.nearestPointProj M) z :=
        fun _ hz ↦ contDiffAt_nearestPointProj hM hr2
          (ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd hM.1 hτ_lt.le hz)
      have hP_cont : ContinuousOn (projJacobian M) (tubularNhbd M τ) := fun z hz ↦
        ((hcd z hz).of_le (show (1 : ℕ∞ω) ≤ ↑(r - 1) by
          exact_mod_cast (show 1 ≤ r - 1 by omega))).continuousAt_fderiv
          one_ne_zero |>.continuousWithinAt
      have hgrad_cont : ContinuousOn (∇ f) (tubularNhbd M τ) :=
        (LipschitzOnWith.of_dist_le_mul (K := (max L 0).toNNReal) fun u hu v hv ↦ by
          rw [Real.coe_toNNReal _ (le_max_right L 0), dist_eq_norm, dist_eq_norm]
          exact (hL u hu v hv).trans
            (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))).continuousOn
      exact (hP_cont.clm_apply (hgrad_cont.comp
        (fun z hz ↦ (hcd z hz).continuousAt.continuousWithinAt)
        fun z hz ↦ self_subset_tubularNhbd M hτ_pos
          (nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hz))).norm.pow 2
    have hga_cont_K : ∀ z ∈ closedTubularNhbd M ε', ContinuousAt g_a z := fun z hz ↦
      hga_cont_U.continuousAt ((isOpen_tubularNhbd M τ).mem_nhds
        (closedTubularNhbd_subset_tubularNhbd_of_lt M hτ_pos (by linarith)
          (closedTubularNhbd_mono M hε'_le hz)))
    obtain ⟨xStar, hxStar_K, hxStar_cl, hxStar_le⟩ := exists_mapClusterPt_le_of_avg_le
      (isCompact_closedTubularNhbd hM.1 hM.2.1 hε'_pos.le)
      (fun k hk ↦ (hx_ge1 k hk).1) hga_cont_K (fun k _ ↦ sq_nonneg _)
      (2 * D / (γ_min * (1 - (L₀ / 2) * γ_max)))
      (E_err / (γ_min * (1 - (L₀ / 2) * γ_max))) havg_ga
    have hriem_star := norm_riemannianGrad_sq_le_of_mem_closedTubularNhbd hM hr2 hτ_pos h2τ_lt
      hε'_pos.le hε'_le f hxStar_K
    refine ⟨xStar, hxStar_K, hxStar_cl, ?_⟩
    calc ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ^ 2
        ≤ (25 / 16 : ℝ) * g_a xStar := hriem_star
      _ ≤ 2 * g_a xStar := by gcongr; norm_num
      _ ≤ 2 * (E_err / (γ_min * (1 - (L₀ / 2) * γ_max))) := by gcongr
      _ = (2 * E_err) / (γ_min * (1 - (L₀ / 2) * γ_max)) := by ring
      _ ≤ (8 * C ^ 2 * (ε' * invReach M) ^ 2 +
            2 * (2 * C + 2 * C * γ_max * (C + 2 * L)) * ε') /
            (γ_min * (1 - (L₀ / 2) * γ_max)) := by
            gcongr; dsimp [E_err]; linarith [show 0 ≤
              8 * C ^ 2 * (ε' * invReach M) ^ 2 by positivity]

/-- Division-form variant of `drgd_convergence_of_projUniformApprox` when $0 < C$, $0 < L_0$, and
$\gamma_{\max} < \min\{\frac{2}{L_0}, \frac{\tau}{C(4 + \tau)}\}$. -/
theorem drgd_convergence_of_projUniformApprox_of_lt_min {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {τ C L D ε' γ_min γ_max : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hC_pos : 0 < C) (hL_pos : 0 < L) (hD0 : 0 ≤ D)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ τ / 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hD : ∀ y ∈ tubularNhbd M τ, |f y| ≤ D)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε' s)
    (hγ_min_pos : 0 < γ_min) (hγ_le : γ_min ≤ γ_max)
    (hγ_lt : γ_max < min (2 / drgdSmoothnessConstRepaired M C L τ M_bound) (τ / (C * (4 + τ))))
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Icc γ_min γ_max)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M (τ / 2)) :
    let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
    let x := drgdIterates s f γ x₀
    (∀ k ≥ 1, x k ∈ closedTubularNhbd M ε' ∧ x k ∈ closedTubularNhbd M (τ / 2) ∧
      x k ∈ tubularNhbd M τ ∧ (ε' < τ / 2 → x k ∈ tubularNhbd M (τ / 2))) ∧
    drgdStationarityBounds M f C L D ε' γ_min γ_max L₀ x := by
  have hL₀_pos : 0 < drgdSmoothnessConstRepaired M C L τ M_bound := by
    have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M
    rw [drgdSmoothnessConstRepaired_def]; positivity
  exact drgd_convergence_of_projUniformApprox hM hr hτ_pos h2τ_lt hC_pos.le hL_pos.le hD0
    hε'_pos hε'_le hf_diff hC hL hD hs hγ_min_pos hγ_le
    ((lt_div_iff₀ hL₀_pos).mp (hγ_lt.trans_le (min_le_left _ _)))
    ((lt_div_iff₀ (by positivity)).mp (hγ_lt.trans_le (min_le_right _ _))) hγ hx₀

/-- Strict tubular approximation variant of `drgd_convergence_of_projUniformApprox`: under
`ProjUniformApproxStrict M τ ε' s`, the iterates satisfy
$\{x_k\}_{k=1}^\infty \subseteq \mathcal{T}(\epsilon') \subseteq \mathcal{T}(\tau/2)$. -/
theorem drgd_convergence_of_projUniformApproxStrict {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {τ C L D ε' γ_min γ_max : ℝ} (hτ_pos : 0 < τ)
    (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M)
    (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ τ / 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hD : ∀ y ∈ tubularNhbd M τ, |f y| ≤ D)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApproxStrict M τ ε' s)
    (hγ_min_pos : 0 < γ_min) (hγ_le : γ_min ≤ γ_max)
    (hγ_L₀ : γ_max * drgdSmoothnessConstRepaired M C L τ M_bound < 2)
    (hγ_τ : γ_max * (C * (4 + τ)) < τ)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Icc γ_min γ_max)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M (τ / 2)) :
    let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
    let x := drgdIterates s f γ x₀
    (∀ k ≥ 1, x k ∈ tubularNhbd M ε' ∧ x k ∈ tubularNhbd M (τ / 2)) ∧
    drgdStationarityBounds M f C L D ε' γ_min γ_max L₀ x := by
  obtain ⟨-, hstat⟩ := drgd_convergence_of_projUniformApprox hM hr hτ_pos h2τ_lt hC0 hL0 hD0
    hε'_pos hε'_le hf_diff hC hL hD hs.projUniformApprox hγ_min_pos hγ_le hγ_L₀ hγ_τ hγ hx₀
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  have hall : ∀ k : ℕ, drgdIterates s f γ x₀ k ∈ tubularNhbd M (τ / 2) ∧
      (1 ≤ k → drgdIterates s f γ x₀ k ∈ tubularNhbd M ε') := by
    intro k; induction k with
    | zero => exact ⟨hx₀, fun h0 ↦ absurd h0 (by omega)⟩
    | succ m ih =>
        have hy_tub := (drgdStep_mem_closedTubularNhbd hM (by omega) hτ_pos h2τ_lt
          hε'_pos.le hε'_le hC hs.projUniformApprox (hγ_min_pos.trans_le (hγ m).1) (hγ m).2 hγ_τ
          (tubularNhbd_subset_closedTubularNhbd M (τ / 2) ih.1)).1
        have hpi := nearestPointProj_mem_of_mem_tubularNhbd hM.1 hM.2.1.isClosed hτ_lt.le hy_tub
        have hmem_eps : drgdIterates s f γ x₀ (m + 1) ∈ tubularNhbd M ε' := by
          rw [drgdIterates_succ, drgdStep_def, mem_tubularNhbd_iff_infDist_lt hM.1]
          exact (Metric.infDist_le_dist_of_mem hpi).trans_lt
            (by rw [dist_eq_norm]; exact (hs _ hy_tub).1)
        exact ⟨tubularNhbd_mono M hε'_le hmem_eps, fun _ ↦ hmem_eps⟩
  exact ⟨fun k hk ↦ ⟨(hall k).2 hk, (hall k).1⟩, hstat⟩

/-- Section 5 Theorem 5 (`thm:riemannianGradientDescent`, direct `ScoreUniformApprox` form):
for $\tau \in (0, \tau_{\mathcal{M}}/2)$ and a compact $C^3$ submanifold $\mathcal{M}$ with
strictly positive $C^3$ manifold density $\rho$, there exist $K > 0$ and $\bar{\sigma} > 0$
such that for any $\sigma \in (0, \bar{\sigma})$, $\epsilon > 0$ with
$\epsilon' := \epsilon + K\sigma\lvert\log\sigma\rvert^3 \le \tau / 2$, and any score estimate
$s$ satisfying `ScoreUniformApprox μ σ M τ ε s`, Denoising Riemannian Gradient Descent achieves the
tubular invariance, averaged Riemannian gradient, and accumulation-point stationarity bounds of
Theorem 5 with repaired smoothness constant `drgdSmoothnessConstRepaired`. -/
theorem drgd_convergence_of_scoreUniformApprox {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0,
      ∀ {C L D ε σ γ_min γ_max : ℝ}
        (_hC0 : 0 ≤ C) (_hL0 : 0 ≤ L) (_hD0 : 0 ≤ D)
        (_hε_pos : 0 < ε) (_hσ : σ ∈ Set.Ioo 0 σBar)
        (_hε'_le : ε + K * (σ * |Real.log σ| ^ 3) ≤ τ / 2)
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (_hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
        (_hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
        (_hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
        (_hD : ∀ y ∈ tubularNhbd M τ, |f y| ≤ D)
        {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        (_hs : ScoreUniformApprox μ σ M τ ε s)
        (_hγ_min_pos : 0 < γ_min) (_hγ_le : γ_min ≤ γ_max)
        (_hγ_L₀ : γ_max * drgdSmoothnessConstRepaired M C L τ M_bound < 2)
        (_hγ_τ : γ_max * (C * (4 + τ)) < τ)
        {γ : ℕ → ℝ} (_hγ : ∀ k, γ k ∈ Set.Icc γ_min γ_max)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_hx₀ : x₀ ∈ tubularNhbd M (τ / 2)),
        let ε' := ε + K * (σ * |Real.log σ| ^ 3)
        let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
        let x := drgdIterates s f γ x₀
        (∀ k ≥ 1, x k ∈ closedTubularNhbd M ε' ∧ x k ∈ closedTubularNhbd M (τ / 2) ∧
          x k ∈ tubularNhbd M τ ∧ (ε' < τ / 2 → x k ∈ tubularNhbd M (τ / 2))) ∧
        drgdStationarityBounds M f C L D ε' γ_min γ_max L₀ x := by
  have hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2τ_lt
  obtain ⟨K, hK, σBar, hσBar, hthm1⟩ := uniformScoreProjectionJacobian_tweedie hM.1 hM.2.1
    (Manifold.isEmbeddedSubmanifold_mono_regularity (by exact_mod_cast hr) hM.2.2.1)
    hμ hρ_pos hτ_pos hτ_lt
  refine ⟨K, hK, σBar, hσBar, ?_⟩
  intro C L D ε σ γ_min γ_max hC0 hL0 hD0 hε_pos hσ hε'_le f hf_diff hC hL hD s hs
    hγ_min_pos hγ_le hγ_L₀ hγ_τ γ hγ x₀ hx₀
  have hε'_pos : 0 < ε + K * (σ * |Real.log σ| ^ 3) := by
    have hσ0 : 0 ≤ K * (σ * |Real.log σ| ^ 3) :=
      mul_nonneg hK.le (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
    linarith
  exact drgd_convergence_of_projUniformApprox hM hr hτ_pos h2τ_lt hC0 hL0 hD0 hε'_pos hε'_le
    hf_diff hC hL hD (projUniformApprox_of_scoreUniformApprox hσ.1 hs (hthm1 σ hσ))
    hγ_min_pos hγ_le hγ_L₀ hγ_τ hγ hx₀

/-- Division-form variant of `drgd_convergence_of_scoreUniformApprox` when $0 < C$, $0 < L$, and
$\gamma_{\max} < \min\{\frac{2}{L_0^{\mathrm{rep}}}, \frac{\tau}{C(4 + \tau)}\}$. -/
theorem drgd_convergence_of_scoreUniformApprox_of_lt_min {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (h2τ_lt : ENNReal.ofReal (2 * τ) < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0,
      ∀ {C L D ε σ γ_min γ_max : ℝ}
        (_hC_pos : 0 < C) (_hL_pos : 0 < L) (_hD0 : 0 ≤ D)
        (_hε_pos : 0 < ε) (_hσ : σ ∈ Set.Ioo 0 σBar)
        (_hε'_le : ε + K * (σ * |Real.log σ| ^ 3) ≤ τ / 2)
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (_hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
        (_hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
        (_hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
        (_hD : ∀ y ∈ tubularNhbd M τ, |f y| ≤ D)
        {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        (_hs : ScoreUniformApprox μ σ M τ ε s)
        (_hγ_min_pos : 0 < γ_min) (_hγ_le : γ_min ≤ γ_max)
        (_hγ_lt : γ_max < min (2 / drgdSmoothnessConstRepaired M C L τ M_bound) (τ / (C * (4 + τ))))
        {γ : ℕ → ℝ} (_hγ : ∀ k, γ k ∈ Set.Icc γ_min γ_max)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_hx₀ : x₀ ∈ tubularNhbd M (τ / 2)),
        let ε' := ε + K * (σ * |Real.log σ| ^ 3)
        let L₀ := drgdSmoothnessConstRepaired M C L τ M_bound
        let x := drgdIterates s f γ x₀
        (∀ k ≥ 1, x k ∈ closedTubularNhbd M ε' ∧ x k ∈ closedTubularNhbd M (τ / 2) ∧
          x k ∈ tubularNhbd M τ ∧ (ε' < τ / 2 → x k ∈ tubularNhbd M (τ / 2))) ∧
        drgdStationarityBounds M f C L D ε' γ_min γ_max L₀ x := by
  obtain ⟨K, hK, σBar, hσBar, hthm⟩ :=
    drgd_convergence_of_scoreUniformApprox hM hr hμ hρ_pos hτ_pos h2τ_lt
  refine ⟨K, hK, σBar, hσBar, ?_⟩
  intro C L D ε σ γ_min γ_max hC_pos hL_pos hD0 hε_pos hσ hε'_le f hf_diff hC hL hD s hs
    hγ_min_pos hγ_le hγ_lt γ hγ x₀ hx₀
  have hL₀_pos : 0 < drgdSmoothnessConstRepaired M C L τ M_bound := by
    have := hM.2.2.2.2.2.1.le; have := invReach_nonneg M
    rw [drgdSmoothnessConstRepaired_def]; positivity
  exact hthm hC_pos.le hL_pos.le hD0 hε_pos hσ hε'_le hf_diff hC hL hD hs hγ_min_pos hγ_le
    ((lt_div_iff₀ hL₀_pos).mp (hγ_lt.trans_le (min_le_left _ _)))
    ((lt_div_iff₀ (by positivity)).mp (hγ_lt.trans_le (min_le_right _ _))) hγ hx₀

end Section5Theorem5

end

end Papers.arxiv_2509_23357
