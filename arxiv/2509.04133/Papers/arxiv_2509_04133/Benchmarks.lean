module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Grigoriy
   Evseev, Egor Petrov, Aleksandr Beznosikov, "Shuffling Heuristic in Variational Inequalities:
   Establishing New Convergence Guarantees", arXiv:2509.04133, https://arxiv.org/abs/2509.04133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2509_04133.TikhonovComplexity

/-!
# Saddle-Point Benchmark Formulations and Joint Intended-Domain Witness

Concrete variational inequality and saddle-point formulations of the experimental problems from
`arXiv:2509.04133` together with an explicit 2D non-degenerate finite-sum composite variational
inequality witness inhabiting all standing assumptions and stepsize regimes in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2509_04133.denoisingPrimalDualObj`, `Papers.arxiv_2509_04133.denoisingDivOp`,
  `Papers.arxiv_2509_04133.denoisingDivObj`,
  `Papers.arxiv_2509_04133.denoisingDivObj_eq_denoisingPrimalDualObj`,
  `Papers.arxiv_2509_04133.denoisingSaddleOp`,
  `Papers.arxiv_2509_04133.denoisingSaddleOp_monotone`,
  `Papers.arxiv_2509_04133.denoisingSaddleOp_lipschitz`,
  `Papers.arxiv_2509_04133.isCompositeVISol_denoising_iff_isCompositeSaddlePoint`,
  `Papers.arxiv_2509_04133.pixelwiseDualBall`: Chambolle–Pock image denoising saddle-point
  problem, Hilbert-adjoint equivalence with the divergence formulation, and dual ball regularity.
* `Papers.arxiv_2509_04133.AdvPerturbSpace`, `Papers.arxiv_2509_04133.advPerturbSet`,
  `Papers.arxiv_2509_04133.advSampleObj`, `Papers.arxiv_2509_04133.advObj`,
  `Papers.arxiv_2509_04133.advObj_eq_mean_advSampleObj`,
  `Papers.arxiv_2509_04133.advComponentOp`,
  `Papers.arxiv_2509_04133.finiteSumOp_advComponentOp_eq_saddleOp`,
  `Papers.arxiv_2509_04133.isCompositeVISol_adv_iff_isCompositeSaddlePoint`,
  `Papers.arxiv_2509_04133.isCompositeVISol_adv_univ_iff_isCompositeSaddlePoint`,
  `Papers.arxiv_2509_04133.adv_vi_not_saddlePoint_of_curvature_violation`: empirical
  adversarial ridge regression finite-sum saddle-point equivalence under curvature domination and
  sharpness counterexample when `‖wStar‖ ^ 2 > N * β`.
* `Papers.arxiv_2509_04133.exists_nontrivial_joint_vi_shuffling_witness`: explicit 2D `n = 3`
  rotated/shifted finite-sum composite variational inequality witness on the closed unit disk.

## Source correspondence

Read against `brainlab.tex` (`arXiv:2509.04133`):

* Section 4.1, Eq. (5) (`brainlab.tex:334–350`): `denoisingPrimalDualObj`,
  `denoisingDivOp`, `denoisingDivObj`, `denoisingDivObj_eq_denoisingPrimalDualObj`,
  `denoisingSaddleOp`, `denoisingSaddleOp_monotone`, `denoisingSaddleOp_lipschitz`,
  `isCompositeVISol_denoising_iff_isCompositeSaddlePoint`, `pixelwiseDualBall`,
  `pixelwiseDualBall_nonempty_closed_convex`.
* Section 4.2, Eq. (6) (`brainlab.tex:415–422`): `AdvPerturbSpace`, `advPerturbSet`,
  `advPerturbSet_nonempty_closed_convex`, `advSampleObj`, `advObj`,
  `advObj_eq_mean_advSampleObj`, `advGradW`, `advGradR`, `advComponentOp`,
  `finiteSumOp_advComponentOp_eq_saddleOp`, `convexOn_advObj_left`, `concaveOn_advObj_right`,
  `isCompositeVISol_adv_iff_isCompositeSaddlePoint`,
  `isCompositeVISol_adv_univ_iff_isCompositeSaddlePoint`,
  `adv_vi_not_saddlePoint_of_curvature_violation`.
* Joint intended-domain non-vacuity check: `exists_nontrivial_joint_vi_shuffling_witness`.

## Formalization Notes

* In Section 4.2, Eq. (6) (`brainlab.tex:419–421`), the dual Hessian of
  $r \mapsto \mathrm{advObj}(w, r)$ is $\frac{1}{N} (I_N \otimes w w^\top) - \beta I_{Nd}$, which is
  negative semidefinite (making $r \mapsto \mathrm{advObj}(w, r)$ concave) if and only if
  $\|w\|^2 \le N \beta$. Accordingly, `isCompositeVISol_adv_iff_isCompositeSaddlePoint` (and its
  unconstrained $W = \mathbb{R}^d$ specialization
  `isCompositeVISol_adv_univ_iff_isCompositeSaddlePoint`) assumes `‖wStar‖ ^ 2 ≤ N * β` at the
  solution `wStar`. When `‖wStar‖ ^ 2 > N * β`, a composite VI solution on $W = \mathbb{R}^d$ need
  not be a composite saddle point (`adv_vi_not_saddlePoint_of_curvature_violation`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04133

/-! ### Saddle-point benchmark models: image denoising and adversarial ridge regression -/

section BenchmarkModels

private lemma hasGradientAt_of_quad_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {grad x : E} {C : ℝ} (hC : 0 ≤ C)
    (hrem : ∀ h : E, |f (x + h) - f x - ⟪grad, h⟫_ℝ| ≤ C * ‖h‖ ^ 2) :
    HasGradientAt f grad x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E)
    (div_pos hε (add_pos_of_nonneg_of_pos hC zero_lt_one))] with h hh
  have hh_lt : ‖h‖ < ε / (C + 1) := by simpa using hh
  have hdual : (InnerProductSpace.toDual ℝ E grad) h = ⟪grad, h⟫_ℝ := rfl
  rw [Real.norm_eq_abs, hdual]
  have h1 : C * ‖h‖ ≤ (C + 1) * (ε / (C + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)).trans
      (mul_le_mul_of_nonneg_left hh_lt.le (by linarith))
  calc |f (x + h) - f x - ⟪grad, h⟫_ℝ|
      ≤ C * ‖h‖ ^ 2 := hrem h
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ (C + 1) * (ε / (C + 1)) * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    _ = ε * ‖h‖ := by field_simp [(by linarith : C + 1 ≠ 0)]

private lemma convexOn_univ_of_sub_inner_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (grad : E → E)
    (hsub : ∀ x h : E, 0 ≤ f (x + h) - f x - ⟪grad x, h⟫_ℝ) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hx := hsub z (x - z); have hy := hsub z (y - z)
  rw [add_sub_cancel] at hx hy
  have hcomb : a * ⟪grad z, x - z⟫_ℝ + b * ⟪grad z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hz_zero : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z)
          = (a • x + b • y) - (a + b) • z := by module
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by module
    rw [hz_zero, inner_zero_right]
  have hax := mul_nonneg ha hx; have hby := mul_nonneg hb hy
  have hzero_le : 0 ≤ a * (f x - f z - ⟪grad z, x - z⟫_ℝ) +
      b * (f y - f z - ⟪grad z, y - z⟫_ℝ) := add_nonneg hax hby
  have hid : a * (f x - f z - ⟪grad z, x - z⟫_ℝ) + b * (f y - f z - ⟪grad z, y - z⟫_ℝ) =
      (a * f x + b * f y) - (a + b) * f z - (a * ⟪grad z, x - z⟫_ℝ + b * ⟪grad z, y - z⟫_ℝ) := by
    ring
  rw [hid, hcomb, hab, one_mul, sub_zero] at hzero_le
  simp only [smul_eq_mul]; linarith [hzero_le]

section ImageDenoising

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal-dual Chambolle–Pock denoising objective
$\langle K u, p \rangle_{\mathcal{Y}} + \frac{\lambda}{2}\|u - g_0\|^2$. -/
@[expose] def denoisingPrimalDualObj (K : X →L[ℝ] Y) (lam : ℝ) (g₀ u : X) (p : Y) : ℝ :=
  ⟪K u, p⟫_ℝ + (lam / 2) * ‖u - g₀‖ ^ 2

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Defining formula for `denoisingPrimalDualObj`. -/
theorem denoisingPrimalDualObj_def (K : X →L[ℝ] Y) (lam : ℝ) (g₀ u : X) (p : Y) :
    denoisingPrimalDualObj K lam g₀ u p = ⟪K u, p⟫_ℝ + (lam / 2) * ‖u - g₀‖ ^ 2 := rfl

/-- Discrete divergence operator $\mathrm{div} = -K^\dagger$. -/
def denoisingDivOp (K : X →L[ℝ] Y) : Y →L[ℝ] X := -K.adjoint

/-- Divergence-form Chambolle–Pock denoising objective
$-\langle u, \mathrm{div}\, p \rangle_{\mathcal{X}} + \frac{\lambda}{2}\|u - g_0\|^2$. -/
@[expose] def denoisingDivObj (K : X →L[ℝ] Y) (lam : ℝ) (g₀ u : X) (p : Y) : ℝ :=
  -⟪u, denoisingDivOp K p⟫_ℝ + (lam / 2) * ‖u - g₀‖ ^ 2

/-- Defining formula for `denoisingDivObj`. -/
theorem denoisingDivObj_def (K : X →L[ℝ] Y) (lam : ℝ) (g₀ u : X) (p : Y) :
    denoisingDivObj K lam g₀ u p = -⟪u, denoisingDivOp K p⟫_ℝ + (lam / 2) * ‖u - g₀‖ ^ 2 := rfl

/-- Exact Hilbert-adjoint duality between the divergence-form and gradient-form denoising
objectives. -/
theorem denoisingDivObj_eq_denoisingPrimalDualObj (K : X →L[ℝ] Y) (lam : ℝ) (g₀ u : X) (p : Y) :
    denoisingDivObj K lam g₀ u p = denoisingPrimalDualObj K lam g₀ u p := by
  rw [denoisingDivObj, denoisingPrimalDualObj, denoisingDivOp, FunLike.coe_neg,
    Pi.neg_apply, inner_neg_right, neg_neg, ContinuousLinearMap.adjoint_inner_right]

/-- Saddle-point operator `(u, p) ↦ (K^\dagger p + λ (u - g₀), -K u)` for image denoising on
`WithLp 2 (X × Y)`. -/
def denoisingSaddleOp (K : X →L[ℝ] Y) (lam : ℝ) (g₀ : X) :
    WithLp 2 (X × Y) → WithLp 2 (X × Y) :=
  saddleOp (fun u p ↦ K.adjoint p + lam • (u - g₀)) (fun u _ ↦ K u)

/-- Monotonicity of `denoisingSaddleOp K lam g₀` on `WithLp 2 (X × Y)` when `0 ≤ lam`. -/
theorem denoisingSaddleOp_monotone (K : X →L[ℝ] Y) {lam : ℝ} (hlam : 0 ≤ lam) (g₀ : X)
    (z₁ z₂ : WithLp 2 (X × Y)) :
    0 ≤ ⟪denoisingSaddleOp K lam g₀ z₁ - denoisingSaddleOp K lam g₀ z₂, z₁ - z₂⟫_ℝ := by
  simp only [denoisingSaddleOp, saddleOp_def, WithLp.prod_inner_apply, WithLp.ofLp_sub,
    Prod.fst_sub, Prod.snd_sub]
  have hu : (K.adjoint z₁.ofLp.2 + lam • (z₁.ofLp.1 - g₀)) -
      (K.adjoint z₂.ofLp.2 + lam • (z₂.ofLp.1 - g₀)) =
      K.adjoint (z₁.ofLp.2 - z₂.ofLp.2) + lam • (z₁.ofLp.1 - z₂.ofLp.1) := by
    rw [map_sub K.adjoint]; module
  have hp : -K z₁.ofLp.1 - -K z₂.ofLp.1 = -K (z₁.ofLp.1 - z₂.ofLp.1) := by
    rw [map_sub K]; abel
  rw [hu, hp, inner_add_left, real_inner_smul_left, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (z₁.ofLp.2 - z₂.ofLp.2),
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖z₁.ofLp.1 - z₂.ofLp.1‖]

/-- `(‖K‖ + lam)`-Lipschitz continuity of `denoisingSaddleOp K lam g₀` for `0 ≤ lam`. -/
theorem denoisingSaddleOp_lipschitz (K : X →L[ℝ] Y) {lam : ℝ} (hlam : 0 ≤ lam) (g₀ : X)
    (z₁ z₂ : WithLp 2 (X × Y)) :
    ‖denoisingSaddleOp K lam g₀ z₁ - denoisingSaddleOp K lam g₀ z₂‖ ≤
      (‖K‖ + lam) * ‖z₁ - z₂‖ := by
  set du : X := z₁.ofLp.1 - z₂.ofLp.1
  set dp : Y := z₁.ofLp.2 - z₂.ofLp.2
  have hnorm_z : ‖z₁ - z₂‖ ^ 2 = ‖du‖ ^ 2 + ‖dp‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hnorm_op : ‖denoisingSaddleOp K lam g₀ z₁ - denoisingSaddleOp K lam g₀ z₂‖ ^ 2 =
      ‖K.adjoint dp + lam • du‖ ^ 2 + ‖K du‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [denoisingSaddleOp, saddleOp_def]
    have hu : (K.adjoint z₁.ofLp.2 + lam • (z₁.ofLp.1 - g₀)) -
        (K.adjoint z₂.ofLp.2 + lam • (z₂.ofLp.1 - g₀)) = K.adjoint dp + lam • du := by
      simp only [du, dp]; rw [map_sub K.adjoint]; module
    have hp : -K z₁.ofLp.1 - -K z₂.ofLp.1 = -K du := by
      simp only [du]; rw [map_sub K]; abel
    change ‖(K.adjoint z₁.ofLp.2 + lam • (z₁.ofLp.1 - g₀)) -
        (K.adjoint z₂.ofLp.2 + lam • (z₂.ofLp.1 - g₀))‖ ^ 2 +
        ‖-K z₁.ofLp.1 - -K z₂.ofLp.1‖ ^ 2 = _
    rw [hu, hp, norm_neg]
  have hadj_le : ‖K.adjoint dp + lam • du‖ ≤ ‖K‖ * ‖dp‖ + lam * ‖du‖ := by
    calc ‖K.adjoint dp + lam • du‖
        ≤ ‖K.adjoint dp‖ + ‖lam • du‖ := norm_add_le _ _
      _ ≤ ‖K.adjoint‖ * ‖dp‖ + lam * ‖du‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam]
          exact add_le_add (K.adjoint.le_opNorm dp) le_rfl
      _ = ‖K‖ * ‖dp‖ + lam * ‖du‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
  have hsq₁ : ‖K.adjoint dp + lam • du‖ ^ 2 ≤ (‖K‖ * ‖dp‖ + lam * ‖du‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hadj_le 2
  have hsq₂ : ‖K du‖ ^ 2 ≤ (‖K‖ * ‖du‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm du) 2
  have hK_nn : 0 ≤ ‖K‖ := norm_nonneg K
  have hsq_tot : ‖denoisingSaddleOp K lam g₀ z₁ - denoisingSaddleOp K lam g₀ z₂‖ ^ 2 ≤
      ((‖K‖ + lam) * ‖z₁ - z₂‖) ^ 2 := by
    rw [hnorm_op, mul_pow, hnorm_z]
    have hquad : 0 ≤ 2 * ‖K‖ * lam * ((‖du‖ - ‖dp‖ / 2) ^ 2 + (3 / 4) * ‖dp‖ ^ 2) +
        lam ^ 2 * ‖dp‖ ^ 2 := by positivity
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq_tot (by positivity)).2

/-- Equivalence between composite variational inequality solutions of `(denoisingSaddleOp, δ_P)`
and composite saddle points of the Chambolle–Pock divergence-form denoising problem for any convex
dual constraint set `P : Set Y`. -/
theorem isCompositeVISol_denoising_iff_isCompositeSaddlePoint (K : X →L[ℝ] Y) {lam : ℝ}
    (hlam : 0 ≤ lam) (g₀ : X) {P : Set Y} (hP_conv : Convex ℝ P) (uStar : X) {pStar : Y}
    (hpStar : pStar ∈ P) :
    IsCompositeVISol (denoisingSaddleOp K lam g₀)
        (saddleReg 0 (VariationalAnalysis.charIndicator P)) (WithLp.toLp 2 (uStar, pStar)) ↔
      IsCompositeSaddlePoint (denoisingDivObj K lam g₀) 0 (VariationalAnalysis.charIndicator P)
        uStar pStar := by
  have hrem_u : ∀ (p : Y) (u h : X),
      denoisingDivObj K lam g₀ (u + h) p - denoisingDivObj K lam g₀ u p -
        ⟪K.adjoint p + lam • (u - g₀), h⟫_ℝ = (lam / 2) * ‖h‖ ^ 2 := fun p u h ↦ by
    rw [denoisingDivObj_eq_denoisingPrimalDualObj, denoisingDivObj_eq_denoisingPrimalDualObj,
      denoisingPrimalDualObj, denoisingPrimalDualObj, map_add, inner_add_left, inner_add_left,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm p (K h)]
    have hnsq : ‖(u + h) - g₀‖ ^ 2 = ‖u - g₀‖ ^ 2 + 2 * ⟪u - g₀, h⟫_ℝ + ‖h‖ ^ 2 := by
      have heq : (u + h) - g₀ = (u - g₀) + h := by abel
      rw [heq, norm_add_sq_real]
    rw [hnsq]; ring
  have hrem_p : ∀ (u : X) (p h : Y),
      denoisingDivObj K lam g₀ u (p + h) - denoisingDivObj K lam g₀ u p - ⟪K u, h⟫_ℝ = 0 :=
    fun u p h ↦ by
      rw [denoisingDivObj_eq_denoisingPrimalDualObj, denoisingDivObj_eq_denoisingPrimalDualObj,
        denoisingPrimalDualObj, denoisingPrimalDualObj, inner_add_right]
      ring
  have hgrad_u : ∀ u p, HasGradientAt (fun u' ↦ denoisingDivObj K lam g₀ u' p)
      (K.adjoint p + lam • (u - g₀)) u := fun u p ↦
    hasGradientAt_of_quad_bound (div_nonneg hlam zero_le_two) fun h ↦ by
      rw [hrem_u p u h, abs_of_nonneg (by positivity)]
  have hgrad_p : ∀ u p, HasGradientAt (fun p' ↦ denoisingDivObj K lam g₀ u p') (K u) p :=
    fun u p ↦ hasGradientAt_of_quad_bound le_rfl fun h ↦ by rw [hrem_p u p h]; simp
  have hconv_u : ∀ p, ConvexOn ℝ Set.univ (fun u ↦ denoisingDivObj K lam g₀ u p) := fun p ↦
    convexOn_univ_of_sub_inner_nonneg (fun u ↦ K.adjoint p + lam • (u - g₀)) fun u h ↦ by
      rw [hrem_u p u h]; positivity
  have hconc_p : ∀ u, ConcaveOn ℝ Set.univ (fun p ↦ denoisingDivObj K lam g₀ u p) := fun u ↦ by
    rw [← neg_convexOn_iff]
    exact convexOn_univ_of_sub_inner_nonneg (fun _ ↦ -K u) fun p h ↦ by
      have hr := hrem_p u p h; simp only [Pi.neg_apply, inner_neg_left]; linarith
  have hg₁_conv : Convex ℝ {q : X × ℝ | (0 : X → EReal) q.1 ≤ q.2} := by
    intro a ha b hb c d hc hd _
    simp only [Pi.zero_apply, Set.mem_ofPred_eq, EReal.coe_nonneg] at ha hb ⊢
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
  exact isCompositeVISol_saddleOp_iff_isCompositeSaddlePoint hgrad_u hgrad_p hconv_u hconc_p
    (fun _ ↦ EReal.coe_ne_bot 0) (VariationalAnalysis.charIndicator_ne_bot P) hg₁_conv
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hP_conv) (EReal.coe_ne_top 0)
    (by simp [hpStar])

/-- Pixelwise dual unit-ball constraint set $P = \{p \in \mathcal{Y} \mid \forall x,\, \|p(x)\|_2
\le 1\}$ over a pixel grid `ι`. -/
def pixelwiseDualBall (ι : Type*) :
    Set (PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2))) :=
  {p | ∀ x : ι, ‖p x‖ ≤ 1}

/-- The pixelwise dual unit ball is nonempty, closed, and convex. -/
theorem pixelwiseDualBall_nonempty_closed_convex (ι : Type*) :
    (pixelwiseDualBall ι).Nonempty ∧ IsClosed (pixelwiseDualBall ι) ∧
      Convex ℝ (pixelwiseDualBall ι) := by
  refine ⟨⟨0, fun _ ↦ by simp⟩, ?_, ?_⟩
  · have heq : pixelwiseDualBall ι = ⋂ x : ι, (fun p : PiLp 2 (fun _ : ι ↦
        EuclideanSpace ℝ (Fin 2)) ↦ ‖p x‖) ⁻¹' Set.Iic 1 := by ext p; simp [pixelwiseDualBall]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_Iic.preimage (PiLp.continuous_apply 2 _ x).norm
  · intro p hp q hq a b ha hb hab x
    calc ‖(a • p + b • q) x‖
        = ‖a • p x + b • q x‖ := rfl
      _ ≤ ‖a • p x‖ + ‖b • q x‖ := norm_add_le _ _
      _ = a * ‖p x‖ + b * ‖q x‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hp x) ha)
          (mul_le_mul_of_nonneg_left (hq x) hb)
      _ = 1 := by linarith

end ImageDenoising

section AdversarialTraining

/-- Hilbert space of `N`-sample adversarial perturbations in $\mathbb{R}^d$. -/
abbrev AdvPerturbSpace (N d : ℕ) : Type := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Samplewise perturbation ball constraint $\{r \mid \forall i,\, \|r_i\| \le D\}$. -/
def advPerturbSet (N d : ℕ) (D : ℝ) : Set (AdvPerturbSpace N d) :=
  {r | ∀ i : Fin N, ‖r i‖ ≤ D}

/-- For `0 ≤ D`, `advPerturbSet N d D` is nonempty, closed, and convex. -/
theorem advPerturbSet_nonempty_closed_convex (N d : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    (advPerturbSet N d D).Nonempty ∧ IsClosed (advPerturbSet N d D) ∧
      Convex ℝ (advPerturbSet N d D) := by
  refine ⟨⟨0, fun _ ↦ by simp [hD]⟩, ?_, ?_⟩
  · have heq : advPerturbSet N d D =
        ⋂ i : Fin N, (fun r : AdvPerturbSpace N d ↦ ‖r i‖) ⁻¹' Set.Iic D := by
      ext r; simp [advPerturbSet]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (PiLp.continuous_apply 2 _ i).norm
  · intro p hp q hq a b ha hb hab i
    calc ‖(a • p + b • q) i‖
        = ‖a • p i + b • q i‖ := rfl
      _ ≤ ‖a • p i‖ + ‖b • q i‖ := norm_add_le _ _
      _ = a * ‖p i‖ + b * ‖q i‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
      _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left (hp i) ha)
          (mul_le_mul_of_nonneg_left (hq i) hb)
      _ = D := by rw [← add_mul, hab, one_mul]

/-- `i`-th sample objective for adversarial ridge regression. -/
def advSampleObj {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (lam β : ℝ)
    (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) (r : AdvPerturbSpace N d) : ℝ :=
  (1 / 2) * (⟪w, x i + r i⟫_ℝ - y i) ^ 2 + (lam / 2) * ‖w‖ ^ 2 - (β / 2) * ‖r‖ ^ 2

/-- Full empirical adversarial ridge regression saddle objective. -/
def advObj {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (lam β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (r : AdvPerturbSpace N d) : ℝ :=
  (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) +
    (lam / 2) * ‖w‖ ^ 2 - (β / 2) * ‖r‖ ^ 2

/-- For `0 < N`, `advObj` equals the empirical average `(N : ℝ)⁻¹ * ∑ i, advSampleObj ... i`. -/
theorem advObj_eq_mean_advSampleObj {N d : ℕ} (hn : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (lam β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (r : AdvPerturbSpace N d) :
    advObj x y lam β w r = (N : ℝ)⁻¹ * ∑ i : Fin N, advSampleObj x y lam β i w r := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [advObj, advSampleObj, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hN_ne]

/-- Primal `w`-gradient of `advObj`. -/
def advGradW {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (r : AdvPerturbSpace N d) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) • (x i + r i)) + lam • w

/-- Dual `r`-gradient of `advObj` on `AdvPerturbSpace N d`. -/
def advGradR {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (r : AdvPerturbSpace N d) : AdvPerturbSpace N d :=
  WithLp.toLp 2 fun i ↦ ((N : ℝ)⁻¹ * (⟪w, x i + r i⟫_ℝ - y i)) • w - β • r i

/-- `i`-th component saddle operator of adversarial ridge regression. -/
def advComponentOp {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (lam β : ℝ)
    (i : Fin N) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × AdvPerturbSpace N d) →
      WithLp 2 (EuclideanSpace ℝ (Fin d) × AdvPerturbSpace N d) :=
  saddleOp (fun w r ↦ (⟪w, x i + r i⟫_ℝ - y i) • (x i + r i) + lam • w)
    (fun w r ↦ WithLp.toLp 2 fun j ↦ (if j = i then (⟪w, x i + r i⟫_ℝ - y i) • w else 0) - β • r j)

/-- For `0 < N`, `finiteSumOp (advComponentOp x y lam β)` equals
`saddleOp (advGradW x y lam) (advGradR x y β)`. -/
theorem finiteSumOp_advComponentOp_eq_saddleOp {N d : ℕ} (hn : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (lam β : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × AdvPerturbSpace N d)) :
    finiteSumOp (advComponentOp x y lam β) z =
      saddleOp (advGradW x y lam) (advGradR x y β) z := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × AdvPerturbSpace N d)).injective
  simp only [finiteSumOp_def, advComponentOp, saddleOp_def, advGradW, advGradR,
    WithLp.equiv_apply, WithLp.ofLp_smul, WithLp.ofLp_sum]
  ext : 1
  · simp only [Prod.smul_fst, Prod.fst_sum, smul_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel_left₀ hN_ne]
  · ext j k
    simp only [Prod.smul_snd, Prod.snd_sum, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    have hite : (∑ x_1 : Fin N, if j = x_1 then
        (⟪z.ofLp.1, x x_1 + z.ofLp.2.ofLp x_1⟫_ℝ - y x_1) * z.ofLp.1.ofLp k else 0) =
        (⟪z.ofLp.1, x j + z.ofLp.2.ofLp j⟫_ℝ - y j) * z.ofLp.1.ofLp k := by
      have hite' : ∀ x_1 : Fin N,
          (if j = x_1 then
            (⟪z.ofLp.1, x x_1 + z.ofLp.2.ofLp x_1⟫_ℝ - y x_1) * z.ofLp.1.ofLp k else 0) =
          if x_1 = j then
            (⟪z.ofLp.1, x x_1 + z.ofLp.2.ofLp x_1⟫_ℝ - y x_1) * z.ofLp.1.ofLp k else 0 :=
        fun x_1 ↦ by simp only [eq_comm]
      simp_rw [hite']
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_ite : (∑ x_1 : Fin N, ((if j = x_1 then
        (⟪z.ofLp.1, x x_1 + z.ofLp.2.ofLp x_1⟫_ℝ - y x_1) • z.ofLp.1 else 0).ofLp k)) =
        ∑ x_1 : Fin N, if j = x_1 then
          (⟪z.ofLp.1, x x_1 + z.ofLp.2.ofLp x_1⟫_ℝ - y x_1) * z.ofLp.1.ofLp k else 0 := by
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      split_ifs <;> simp [smul_eq_mul]
    rw [hsum_ite, hite]
    field_simp [hN_ne]

private lemma advObj_sub_w {N d : ℕ} (hn : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (lam β : ℝ) (w h : EuclideanSpace ℝ (Fin d)) (r : AdvPerturbSpace N d) :
    advObj x y lam β (w + h) r - advObj x y lam β w r - ⟪advGradW x y lam w r, h⟫_ℝ =
      (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2) + (lam / 2) * ‖h‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hgrad : ⟪advGradW x y lam w r, h⟫_ℝ =
      (N : ℝ)⁻¹ * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) * ⟪x i + r i, h⟫_ℝ) +
        lam * ⟪w, h⟫_ℝ := by
    simp only [advGradW, inner_add_left, real_inner_smul_left, sum_inner]
  have hsum : (∑ i : Fin N, (⟪w + h, x i + r i⟫_ℝ - y i) ^ 2) -
      (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) =
      2 * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) * ⟪x i + r i, h⟫_ℝ) +
        ∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_left, real_inner_comm (x i + r i) h]; ring
  have hnsq : ‖w + h‖ ^ 2 - ‖w‖ ^ 2 = 2 * ⟪w, h⟫_ℝ + ‖h‖ ^ 2 := by linarith [norm_add_sq_real w h]
  have hlin : (2 * (N : ℝ))⁻¹ * ((∑ i : Fin N, (⟪w + h, x i + r i⟫_ℝ - y i) ^ 2) -
      ∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) =
      (N : ℝ)⁻¹ * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) * ⟪x i + r i, h⟫_ℝ) +
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2 := by
    rw [hsum]; field_simp [hN_ne]
  have hobj : advObj x y lam β (w + h) r - advObj x y lam β w r =
      (2 * (N : ℝ))⁻¹ * ((∑ i : Fin N, (⟪w + h, x i + r i⟫_ℝ - y i) ^ 2) -
        ∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) +
      (lam / 2) * (‖w + h‖ ^ 2 - ‖w‖ ^ 2) := by simp only [advObj]; ring
  rw [hobj, hlin, hnsq, hgrad]; ring

private lemma advObj_sub_r {N d : ℕ} (hn : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (lam β : ℝ) (w : EuclideanSpace ℝ (Fin d)) (r h : AdvPerturbSpace N d) :
    advObj x y lam β w (r + h) - advObj x y lam β w r - ⟪advGradR x y β w r, h⟫_ℝ =
      (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2) - (β / 2) * ‖h‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hinner_r : ⟪advGradR x y β w r, h⟫_ℝ =
      (N : ℝ)⁻¹ * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) * ⟪w, h i⟫_ℝ) -
        β * ∑ i : Fin N, ⟪r i, h i⟫_ℝ := by
    rw [PiLp.inner_apply, advGradR]
    simp only [inner_sub_left, real_inner_smul_left, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : (∑ i : Fin N, (⟪w, x i + (r + h) i⟫_ℝ - y i) ^ 2) -
      (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) =
      2 * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) * ⟪w, h i⟫_ℝ) +
        ∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd : x i + (r + h) i = (x i + r i) + h i := by simp only [PiLp.add_apply]; abel
    rw [hadd, inner_add_right]; ring
  have hnsq : ‖r + h‖ ^ 2 - ‖r‖ ^ 2 = 2 * (∑ i : Fin N, ⟪r i, h i⟫_ℝ) + ‖h‖ ^ 2 := by
    have h := norm_add_sq_real r h; rw [PiLp.inner_apply] at h; linarith
  have hlin : (2 * (N : ℝ))⁻¹ * ((∑ i : Fin N, (⟪w, x i + (r + h) i⟫_ℝ - y i) ^ 2) -
      ∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) =
      (N : ℝ)⁻¹ * (∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) * ⟪w, h i⟫_ℝ) +
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2 := by
    rw [hsum]; field_simp [hN_ne]
  have hobj : advObj x y lam β w (r + h) - advObj x y lam β w r =
      (2 * (N : ℝ))⁻¹ * ((∑ i : Fin N, (⟪w, x i + (r + h) i⟫_ℝ - y i) ^ 2) -
        ∑ i : Fin N, (⟪w, x i + r i⟫_ℝ - y i) ^ 2) -
      (β / 2) * (‖r + h‖ ^ 2 - ‖r‖ ^ 2) := by simp only [advObj]; ring
  rw [hobj, hlin, hnsq, hinner_r]; ring

/-- For `0 < N` and `0 ≤ lam`, `w ↦ advObj x y lam β w r` is convex on `Set.univ`. -/
theorem convexOn_advObj_left {N d : ℕ} (hn : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) (r : AdvPerturbSpace N d) :
    ConvexOn ℝ Set.univ (fun w ↦ advObj x y lam β w r) :=
  convexOn_univ_of_sub_inner_nonneg (fun w ↦ advGradW x y lam w r) fun w h ↦ by
    rw [advObj_sub_w hn]
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (by positivity)

/-- For `0 < N` and `‖w‖ ^ 2 ≤ N * β`, `r ↦ advObj x y lam β w r` is concave on `Set.univ`. -/
theorem concaveOn_advObj_right {N d : ℕ} (hn : 0 < N) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (lam β : ℝ) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ^ 2 ≤ (N : ℝ) * β) :
    ConcaveOn ℝ Set.univ (fun r ↦ advObj x y lam β w r) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hn
  rw [← neg_convexOn_iff]
  refine convexOn_univ_of_sub_inner_nonneg (fun r ↦ -advGradR x y β w r) fun r h ↦ ?_
  have hr := advObj_sub_r hn x y lam β w r h
  simp only [Pi.neg_apply, inner_neg_left]
  have hcs : ∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (x := h), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ⟪w, h i⟫_ℝ ^ 2 ≤ (‖w‖ * ‖h i‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (h i)) 2
      _ = ‖w‖ ^ 2 * ‖h i‖ ^ 2 := by ring
  have hmul : (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2 ≤ (β / 2) * ‖h‖ ^ 2 := by
    have hw_div : (2 * (N : ℝ))⁻¹ * ‖w‖ ^ 2 ≤ β / 2 := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hw_div (sq_nonneg ‖h‖))
  linarith

/-- Equivalence between composite variational inequality solutions of
`finiteSumOp (advComponentOp x y lam β)` and composite saddle points of the adversarial ridge
regression problem on any convex primal set `W`, whenever `‖wStar‖ ^ 2 ≤ N * β`. -/
theorem isCompositeVISol_adv_iff_isCompositeSaddlePoint {N d : ℕ} (hn : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) {lam β D : ℝ} (hlam : 0 ≤ lam)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_conv : Convex ℝ W)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    (hwStar_curv : ‖wStar‖ ^ 2 ≤ (N : ℝ) * β)
    {rStar : AdvPerturbSpace N d} (hrStar : rStar ∈ advPerturbSet N d D) :
    IsCompositeVISol (finiteSumOp (advComponentOp x y lam β))
        (saddleReg (VariationalAnalysis.charIndicator W)
          (VariationalAnalysis.charIndicator (advPerturbSet N d D)))
        (WithLp.toLp 2 (wStar, rStar)) ↔
      IsCompositeSaddlePoint (advObj x y lam β) (VariationalAnalysis.charIndicator W)
        (VariationalAnalysis.charIndicator (advPerturbSet N d D)) wStar rStar := by
  have hD : 0 ≤ D := (norm_nonneg (rStar ⟨0, hn⟩)).trans (hrStar ⟨0, hn⟩)
  have hgrad_w : ∀ w r, HasGradientAt (fun w' ↦ advObj x y lam β w' r)
      (advGradW x y lam w r) w := fun w r ↦ by
    set C : ℝ := (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ‖x i + r i‖ ^ 2) + |lam| / 2
    refine hasGradientAt_of_quad_bound (by positivity : 0 ≤ C) fun h ↦ ?_
    rw [advObj_sub_w hn]
    have hsum_le : ∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2 ≤
        (∑ i : Fin N, ‖x i + r i‖ ^ 2) * ‖h‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc ⟪h, x i + r i⟫_ℝ ^ 2 ≤ (‖h‖ * ‖x i + r i‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h _) 2
        _ = ‖x i + r i‖ ^ 2 * ‖h‖ ^ 2 := by ring
    calc |(2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2) + (lam / 2) * ‖h‖ ^ 2|
        ≤ |(2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2)| + |(lam / 2) * ‖h‖ ^ 2| :=
          abs_add_le _ _
      _ = (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪h, x i + r i⟫_ℝ ^ 2) + (|lam| / 2) * ‖h‖ ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), abs_mul,
            abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖h‖)]
      _ ≤ C * ‖h‖ ^ 2 := by
          simp only [C, add_mul, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left hsum_le (by positivity)) le_rfl
  have hgrad_r : ∀ w r, HasGradientAt (fun r' ↦ advObj x y lam β w r')
      (advGradR x y β w r) r := fun w r ↦ by
    set C : ℝ := (2 * (N : ℝ))⁻¹ * ‖w‖ ^ 2 + |β| / 2
    refine hasGradientAt_of_quad_bound (by positivity : 0 ≤ C) fun h ↦ ?_
    rw [advObj_sub_r hn]
    have hcs : ∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖h‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (x := h), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc ⟪w, h i⟫_ℝ ^ 2 ≤ (‖w‖ * ‖h i‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (h i)) 2
        _ = ‖w‖ ^ 2 * ‖h i‖ ^ 2 := by ring
    calc |(2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2) - (β / 2) * ‖h‖ ^ 2|
        ≤ |(2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2)| + |(β / 2) * ‖h‖ ^ 2| :=
          abs_sub _ _
      _ = (2 * (N : ℝ))⁻¹ * (∑ i : Fin N, ⟪w, h i⟫_ℝ ^ 2) + (|β| / 2) * ‖h‖ ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), abs_mul,
            abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg ‖h‖)]
      _ ≤ C * ‖h‖ ^ 2 := by
          simp only [C, add_mul, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left hcs (by positivity)) le_rfl
  rw [show finiteSumOp (advComponentOp x y lam β) =
      saddleOp (advGradW x y lam) (advGradR x y β) from
      funext (finiteSumOp_advComponentOp_eq_saddleOp hn x y lam β)]
  set g₁ := VariationalAnalysis.charIndicator W
  set g₂ := VariationalAnalysis.charIndicator (advPerturbSet N d D)
  have hg₁_bot := VariationalAnalysis.charIndicator_ne_bot W
  have hg₂_bot := VariationalAnalysis.charIndicator_ne_bot (advPerturbSet N d D)
  have hg₁_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin d) × ℝ | g₁ q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hW_conv
  have hg₂_conv : Convex ℝ {q : AdvPerturbSpace N d × ℝ | g₂ q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2
      (advPerturbSet_nonempty_closed_convex N d hD).2.2
  have hwStar_top : g₁ wStar ≠ ⊤ := by simp [g₁, hwStar]
  have hrStar_top : g₂ rStar ≠ ⊤ := by simp [g₂, hrStar]
  have hx_equiv := isCompositeVISol_grad_iff_forall_le (convexOn_advObj_left hn x y hlam β rStar)
    (fun w ↦ hgrad_w w rStar) hg₁_bot hg₁_conv hwStar_top
  have hy_grad : ∀ r, HasGradientAt (fun r' ↦ -advObj x y lam β wStar r')
      (-advGradR x y β wStar r) r := fun r ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact (hgrad_r wStar r).hasFDerivAt.neg
  have hy_equiv := isCompositeVISol_grad_iff_forall_le
    (concaveOn_advObj_right hn x y lam β hwStar_curv).neg hy_grad hg₂_bot hg₂_conv
    hrStar_top
  set zStar := WithLp.toLp 2 (wStar, rStar)
  have hzStar_top : saddleReg g₁ g₂ zStar ≠ ⊤ :=
    (saddleReg_ne_top_iff hg₁_bot hg₂_bot zStar).2 ⟨hwStar_top, hrStar_top⟩
  have hsplit : IsCompositeVISol (saddleOp (advGradW x y lam) (advGradR x y β))
      (saddleReg g₁ g₂) zStar ↔
      IsCompositeVISol (fun w ↦ advGradW x y lam w rStar) g₁ wStar ∧
        IsCompositeVISol (fun r ↦ -advGradR x y β wStar r) g₂ rStar := by
    simp only [isCompositeVISol_iff, hzStar_top, hwStar_top, hrStar_top, ne_eq,
      not_false_eq_true, true_and]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨⟨hg₁_bot wStar, fun w _ hw ↦ ?_⟩, ⟨hg₂_bot rStar, fun r _ hr ↦ ?_⟩⟩
      · have hwr := h (WithLp.toLp 2 (w, rStar)) (saddleReg_ne_bot hg₁_bot hg₂_bot _)
          ((saddleReg_ne_top_iff hg₁_bot hg₂_bot _).2 ⟨hw, hrStar_top⟩)
        rw [toReal_saddleReg hg₁_bot hg₂_bot hw hrStar_top,
          toReal_saddleReg hg₁_bot hg₂_bot hwStar_top hrStar_top] at hwr
        simp only [zStar, saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
          Prod.snd_sub, sub_self, inner_zero_right, add_zero] at hwr
        linarith
      · have hwr := h (WithLp.toLp 2 (wStar, r)) (saddleReg_ne_bot hg₁_bot hg₂_bot _)
          ((saddleReg_ne_top_iff hg₁_bot hg₂_bot _).2 ⟨hwStar_top, hr⟩)
        rw [toReal_saddleReg hg₁_bot hg₂_bot hwStar_top hr,
          toReal_saddleReg hg₁_bot hg₂_bot hwStar_top hrStar_top] at hwr
        simp only [zStar, saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
          Prod.snd_sub, sub_self, inner_zero_right, zero_add] at hwr
        linarith
    · rintro ⟨⟨_, hw_vi⟩, ⟨_, hr_vi⟩⟩
      refine ⟨saddleReg_ne_bot hg₁_bot hg₂_bot zStar, fun z _ hz_top ↦ ?_⟩
      obtain ⟨hw_t, hr_t⟩ := (saddleReg_ne_top_iff hg₁_bot hg₂_bot z).1 hz_top
      have h₁ := hw_vi z.ofLp.1 (hg₁_bot _) hw_t
      have h₂ := hr_vi z.ofLp.2 (hg₂_bot _) hr_t
      rw [toReal_saddleReg hg₁_bot hg₂_bot hw_t hr_t,
        toReal_saddleReg hg₁_bot hg₂_bot hwStar_top hrStar_top]
      simp only [zStar, saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
        Prod.snd_sub]
      linarith
  rw [hsplit, hx_equiv, hy_equiv, isCompositeSaddlePoint_iff]
  simp only [hwStar_top, hrStar_top, ne_eq, not_false_eq_true, true_and]
  refine ⟨fun ⟨hx_min, hy_min⟩ ↦ ⟨fun r hr ↦ ?_, fun w hw ↦ ?_⟩,
      fun ⟨hy_max, hx_min⟩ ↦ ⟨fun w hw ↦ ?_, fun r hr ↦ ?_⟩⟩
  · have h := hy_min r hr; change -advObj x y lam β wStar rStar + (g₂ rStar).toReal ≤
      -advObj x y lam β wStar r + (g₂ r).toReal at h; linarith
  · have h := hx_min w hw; linarith
  · have h := hx_min w hw; linarith
  · have h := hy_max r hr; change -advObj x y lam β wStar rStar + (g₂ rStar).toReal ≤
      -advObj x y lam β wStar r + (g₂ r).toReal; linarith

/-- Specialization of `isCompositeVISol_adv_iff_isCompositeSaddlePoint` to the unconstrained
primal domain `W = Set.univ` ($\mathbb{R}^d$) whenever `‖wStar‖ ^ 2 ≤ N * β`. -/
theorem isCompositeVISol_adv_univ_iff_isCompositeSaddlePoint {N d : ℕ} (hn : 0 < N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) {lam β D : ℝ} (hlam : 0 ≤ lam)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar_curv : ‖wStar‖ ^ 2 ≤ (N : ℝ) * β)
    {rStar : AdvPerturbSpace N d} (hrStar : rStar ∈ advPerturbSet N d D) :
    IsCompositeVISol (finiteSumOp (advComponentOp x y lam β))
        (saddleReg (VariationalAnalysis.charIndicator Set.univ)
          (VariationalAnalysis.charIndicator (advPerturbSet N d D)))
        (WithLp.toLp 2 (wStar, rStar)) ↔
      IsCompositeSaddlePoint (advObj x y lam β) (VariationalAnalysis.charIndicator Set.univ)
        (VariationalAnalysis.charIndicator (advPerturbSet N d D)) wStar rStar :=
  isCompositeVISol_adv_iff_isCompositeSaddlePoint hn x y hlam convex_univ (Set.mem_univ wStar)
    hwStar_curv hrStar

/-- Counterexample showing necessity of `‖wStar‖ ^ 2 ≤ N * β`: on `W = Set.univ` with `N = 1`,
`d = 1`, `lam = 1`, `β = 1`, `D = 1`, `x₀ = 3`, `y₀ = 5`, `wStar = 2`, `rStar = -1`, we have
`‖wStar‖ ^ 2 = 4 > 1 = N * β`, and `(wStar, rStar)` is a composite VI solution that fails to be
a composite saddle point because `advObj ... 2 (-1) = 2 < 6 = advObj ... 2 1`. -/
theorem adv_vi_not_saddlePoint_of_curvature_violation :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![3]
    let y : Fin 1 → ℝ := fun _ ↦ 5
    let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let rStar : AdvPerturbSpace 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-1]
    (1 : ℝ) * 1 < ‖wStar‖ ^ 2 ∧
      rStar ∈ advPerturbSet 1 1 1 ∧
      IsCompositeVISol (finiteSumOp (advComponentOp x y 1 1))
        (saddleReg (VariationalAnalysis.charIndicator Set.univ)
          (VariationalAnalysis.charIndicator (advPerturbSet 1 1 1)))
        (WithLp.toLp 2 (wStar, rStar)) ∧
      ¬ IsCompositeSaddlePoint (advObj x y 1 1) (VariationalAnalysis.charIndicator Set.univ)
        (VariationalAnalysis.charIndicator (advPerturbSet 1 1 1)) wStar rStar := by
  dsimp only
  set x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![3]
  set y : Fin 1 → ℝ := fun _ ↦ 5
  set wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  set rStar : AdvPerturbSpace 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-1]
  have hw_norm_sq : ‖wStar‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [wStar]; norm_num
  have hrStar_mem : rStar ∈ advPerturbSet 1 1 1 := fun i ↦ by
    have hsq : ‖rStar i‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [rStar]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq.le
  set g₁ := VariationalAnalysis.charIndicator (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
  set g₂ := VariationalAnalysis.charIndicator (advPerturbSet 1 1 1)
  have hg₁_bot : ∀ w, g₁ w ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot _
  have hg₂_bot : ∀ r, g₂ r ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot _
  have hvi : IsCompositeVISol (finiteSumOp (advComponentOp x y 1 1)) (saddleReg g₁ g₂)
      (WithLp.toLp 2 (wStar, rStar)) := by
    rw [show finiteSumOp (advComponentOp x y 1 1) =
        saddleOp (advGradW x y 1) (advGradR x y 1) from
        funext (finiteSumOp_advComponentOp_eq_saddleOp Nat.one_pos x y 1 1)]
    refine ⟨saddleReg_ne_bot hg₁_bot hg₂_bot _, ?_, fun z _ hz_top ↦ ?_⟩
    · exact (saddleReg_ne_top_iff hg₁_bot hg₂_bot _).2 ⟨by simp [g₁], by simp [g₂, hrStar_mem]⟩
    · obtain ⟨_, hr_t⟩ := (saddleReg_ne_top_iff hg₁_bot hg₂_bot z).1 hz_top
      have hz_mem : z.ofLp.2 ∈ advPerturbSet 1 1 1 := by
        by_contra hnot
        exact hr_t (VariationalAnalysis.charIndicator_of_notMem hnot)
      have hcoord : -1 ≤ z.ofLp.2.ofLp 0 0 := by
        have hnorm : ‖z.ofLp.2 0‖ ≤ 1 := hz_mem 0
        have hle : |z.ofLp.2.ofLp 0 0| ≤ 1 := by
          have h1 : ‖z.ofLp.2.ofLp 0 0‖ ≤ ‖z.ofLp.2 0‖ := PiLp.norm_apply_le (z.ofLp.2 0) 0
          simpa [Real.norm_eq_abs] using h1.trans hnorm
        linarith [(abs_le.1 hle).1]
      rw [toReal_saddleReg hg₁_bot hg₂_bot (by simp [g₁]) hr_t,
        toReal_saddleReg hg₁_bot hg₂_bot (by simp [g₁]) (by simp [g₂, hrStar_mem])]
      simp only [g₁, g₂, VariationalAnalysis.charIndicator_of_mem (Set.mem_univ _),
        VariationalAnalysis.charIndicator_of_mem hrStar_mem,
        VariationalAnalysis.charIndicator_of_mem hz_mem, EReal.toReal_zero, add_zero, sub_zero,
        saddleOp_toLp, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
        inner_neg_left]
      have hw_inner : ⟪advGradW x y 1 wStar rStar, z.ofLp.1 - wStar⟫_ℝ = 0 := by
        simp only [advGradW, Fin.sum_univ_one, PiLp.inner_apply, PiLp.add_apply,
          PiLp.sub_apply, Nat.cast_one, inv_one, one_smul, x, y, wStar, rStar]
        norm_num
      have hr_inner : ⟪advGradR x y 1 wStar rStar, z.ofLp.2 - rStar⟫_ℝ =
          -(z.ofLp.2.ofLp 0 0 + 1) := by
        simp only [advGradR, Fin.sum_univ_one, PiLp.inner_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, Nat.cast_one, inv_one, one_mul, RCLike.inner_apply,
          conj_trivial, x, y, wStar, rStar]
        norm_num
      rw [hw_inner, hr_inner, zero_add, neg_neg]
      linarith
  have hnot_sp : ¬ IsCompositeSaddlePoint (advObj x y 1 1) g₁ g₂ wStar rStar := by
    intro hsp
    let r₁ : AdvPerturbSpace 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1]
    have hr₁_mem : r₁ ∈ advPerturbSet 1 1 1 := fun i ↦ by
      have hsq : ‖r₁ i‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [r₁]
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq.le
    have hle := hsp.2.2.1 r₁ (by simp [g₂, hr₁_mem])
    simp only [g₁, g₂, VariationalAnalysis.charIndicator_of_mem (Set.mem_univ _),
      VariationalAnalysis.charIndicator_of_mem hrStar_mem,
      VariationalAnalysis.charIndicator_of_mem hr₁_mem,
      EReal.toReal_zero, add_zero, sub_zero] at hle
    have hval1 : advObj x y 1 1 wStar r₁ = 6 := by
      simp only [advObj, Fin.sum_univ_one, Nat.cast_one, mul_one, PiLp.inner_apply,
        PiLp.add_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.norm_sq_eq,
        PiLp.norm_sq_eq_of_L2, x, y, wStar, r₁]
      norm_num
    have hval0 : advObj x y 1 1 wStar rStar = 2 := by
      simp only [advObj, Fin.sum_univ_one, Nat.cast_one, mul_one, PiLp.inner_apply,
        PiLp.add_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.norm_sq_eq,
        PiLp.norm_sq_eq_of_L2, x, y, wStar, rStar]
      norm_num
    linarith
  exact ⟨by linarith, hrStar_mem, hvi, hnot_sp⟩

end AdversarialTraining

/-! ### Joint intended-domain non-vacuity witness -/

section JointNonVacuityWitness

private def skewRot2D (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-z 1, z 0]

private lemma inner_skewRot2D_sub (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪skewRot2D z₁ - skewRot2D z₂, z₁ - z₂⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, skewRot2D, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  change (z₁ 0 - z₂ 0) * (-z₁ 1 - -z₂ 1) + (z₁ 1 - z₂ 1) * (z₁ 0 - z₂ 0) = 0
  ring

private lemma norm_skewRot2D_sub (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖skewRot2D z₁ - skewRot2D z₂‖ = ‖z₁ - z₂‖ := by
  have hsq : ‖skewRot2D z₁ - skewRot2D z₂‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [skewRot2D, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (-z₁ 1 - -z₂ 1) ^ 2 + (z₁ 0 - z₂ 0) ^ 2 = (z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Concrete 2D non-degenerate finite-sum composite variational inequality witness (`n = 3`) on
`H = EuclideanSpace ℝ (Fin 2)` with three pairwise distinct rotated/shifted operators `F₀, F₁, F₂`,
non-smooth closed-unit-disk indicator regularizer `g = δ_{\overline{B}(0, 1)}`, and boundary
solution `zStar = (1, 0)` where `finiteSumOp F zStar ≠ 0`, simultaneously inhabiting all standing
assumptions and non-degenerate stepsize regimes of both shuffling extragradient and
variance-reduced shuffling extragradient. -/
theorem exists_nontrivial_joint_vi_shuffling_witness :
    ∃ (F : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (zStar z₀ : EuclideanSpace ℝ (Fin 2)) (L μ σStar γ₁ γ₂ : ℝ),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      F 0 ≠ F 1 ∧ F 1 ≠ F 2 ∧ F 0 ≠ F 2 ∧
      (∀ (i : Fin 3) (c : ℝ), F i ≠ fun z ↦ c • z) ∧
      finiteSumOp F zStar ≠ 0 ∧ z₀ ≠ zStar ∧
      0 < L ∧ IsComponentLipschitz F L ∧
      0 < μ ∧ IsComponentStronglyMonotone F μ ∧
      0 < σStar ∧ IsBoundedAtSol F zStar σStar ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} ∧
      LowerSemicontinuous g ∧ IsCompositeVISol (finiteSumOp F) g zStar ∧
      0 < γ₁ ∧ γ₁ ≤ min (1 / (2 * μ * 3)) (1 / (6 * L)) ∧
      0 < γ₂ ∧ γ₂ ≤ (1 - (1 - (3 : ℝ)⁻¹)) * μ / (6 * L ^ 2) ∧
      pmfExpect (rrVRSamplePMF 3 (3 : ℝ)⁻¹ (by positivity) (by norm_num) 1)
          (fun ωs ↦ vrPotential zStar (rrVRRunDet F g γ₂ (1 - (3 : ℝ)⁻¹) 1 ωs (z₀, z₀))) <
        vrPotential zStar (z₀, z₀) ∧
      pmfExpect (soVRSamplePMF 3 (3 : ℝ)⁻¹ (by positivity) (by norm_num) 1)
          (fun ωs ↦ vrPotential zStar (soVRRunDet F g γ₂ (1 - (3 : ℝ)⁻¹) 1 ωs (z₀, z₀))) <
        vrPotential zStar (z₀, z₀) := by
  let F : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ![fun z ↦ (2 : ℝ) • z + skewRot2D z + WithLp.toLp 2 ![-3, 0],
      fun z ↦ (2 : ℝ) • z - skewRot2D z + WithLp.toLp 2 ![-4, 1],
      fun z ↦ (3 : ℝ) • z + skewRot2D z + WithLp.toLp 2 ![-3, -2]]
  let g : EuclideanSpace ℝ (Fin 2) → EReal :=
    VariationalAnalysis.charIndicator (Metric.closedBall 0 1)
  let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨zStar, 0, fun h ↦ by have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num [zStar] at h0⟩
  have hF01 : F 0 ≠ F 1 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp (congr_fun h 0)) 0; norm_num [F, skewRot2D] at h0
  have hF12 : F 1 ≠ F 2 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp (congr_fun h 0)) 0; norm_num [F, skewRot2D] at h0
  have hF02 : F 0 ≠ F 2 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp (congr_fun h 0)) 1; norm_num [F, skewRot2D] at h1
  have hnon_scalar : ∀ (i : Fin 3) (c : ℝ), F i ≠ fun z ↦ c • z := fun i c h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp (congr_fun h 0)) 0
    fin_cases i <;> norm_num [F, skewRot2D] at h0
  have hzStar_norm : ‖zStar‖ = 1 := by
    have hsq : ‖zStar‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [zStar, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hfs_zStar : finiteSumOp F zStar = -zStar := by
    ext j
    simp only [finiteSumOp_def, Fin.sum_univ_three, F, zStar, skewRot2D, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases j <;> simp <;> norm_num
  have hfs_ne : finiteSumOp F zStar ≠ 0 := by
    rw [hfs_zStar, neg_ne_zero]; exact fun h ↦ by norm_num [h] at hzStar_norm
  have hz0_ne : z₀ ≠ zStar := fun h ↦ by rw [← h] at hzStar_norm; simp [z₀] at hzStar_norm
  have hF0_diff : ∀ z₁ z₂, F 0 z₁ - F 0 z₂ = (2 : ℝ) • (z₁ - z₂) + (skewRot2D z₁ - skewRot2D z₂) :=
    fun z₁ z₂ ↦ by simp only [F, Matrix.cons_val_zero]; module
  have hF1_diff : ∀ z₁ z₂, F 1 z₁ - F 1 z₂ = (2 : ℝ) • (z₁ - z₂) - (skewRot2D z₁ - skewRot2D z₂) :=
    fun z₁ z₂ ↦ by
      change ((2 : ℝ) • z₁ - skewRot2D z₁ + WithLp.toLp 2 ![-4, 1]) -
        ((2 : ℝ) • z₂ - skewRot2D z₂ + WithLp.toLp 2 ![-4, 1]) = _
      module
  have hF2_diff : ∀ z₁ z₂, F 2 z₁ - F 2 z₂ = (3 : ℝ) • (z₁ - z₂) + (skewRot2D z₁ - skewRot2D z₂) :=
    fun z₁ z₂ ↦ by
      change ((3 : ℝ) • z₁ + skewRot2D z₁ + WithLp.toLp 2 ![-3, -2]) -
        ((3 : ℝ) • z₂ + skewRot2D z₂ + WithLp.toLp 2 ![-3, -2]) = _
      module
  have hL : IsComponentLipschitz F 4 := fun i z₁ z₂ ↦ by
    fin_cases i
    · change ‖F 0 z₁ - F 0 z₂‖ ≤ _
      rw [hF0_diff]
      calc ‖(2 : ℝ) • (z₁ - z₂) + (skewRot2D z₁ - skewRot2D z₂)‖
          ≤ ‖(2 : ℝ) • (z₁ - z₂)‖ + ‖skewRot2D z₁ - skewRot2D z₂‖ := norm_add_le _ _
        _ = 2 * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_skewRot2D_sub]
        _ ≤ 4 * ‖z₁ - z₂‖ := by linarith [norm_nonneg (z₁ - z₂)]
    · change ‖F 1 z₁ - F 1 z₂‖ ≤ _
      rw [hF1_diff]
      calc ‖(2 : ℝ) • (z₁ - z₂) - (skewRot2D z₁ - skewRot2D z₂)‖
          ≤ ‖(2 : ℝ) • (z₁ - z₂)‖ + ‖skewRot2D z₁ - skewRot2D z₂‖ := norm_sub_le _ _
        _ = 2 * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_skewRot2D_sub]
        _ ≤ 4 * ‖z₁ - z₂‖ := by linarith [norm_nonneg (z₁ - z₂)]
    · change ‖F 2 z₁ - F 2 z₂‖ ≤ _
      rw [hF2_diff]
      calc ‖(3 : ℝ) • (z₁ - z₂) + (skewRot2D z₁ - skewRot2D z₂)‖
          ≤ ‖(3 : ℝ) • (z₁ - z₂)‖ + ‖skewRot2D z₁ - skewRot2D z₂‖ := norm_add_le _ _
        _ = 3 * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_skewRot2D_sub]
        _ = 4 * ‖z₁ - z₂‖ := by ring
  have hμ : IsComponentStronglyMonotone F 2 := fun i z₁ z₂ ↦ by
    fin_cases i
    · change 2 * ‖z₁ - z₂‖ ^ 2 ≤ ⟪F 0 z₁ - F 0 z₂, z₁ - z₂⟫_ℝ
      rw [hF0_diff, inner_add_left, real_inner_smul_left, inner_skewRot2D_sub,
        real_inner_self_eq_norm_sq, add_zero]
    · change 2 * ‖z₁ - z₂‖ ^ 2 ≤ ⟪F 1 z₁ - F 1 z₂, z₁ - z₂⟫_ℝ
      rw [hF1_diff, inner_sub_left, real_inner_smul_left, inner_skewRot2D_sub,
        real_inner_self_eq_norm_sq, sub_zero]
    · change 2 * ‖z₁ - z₂‖ ^ 2 ≤ ⟪F 2 z₁ - F 2 z₂, z₁ - z₂⟫_ℝ
      rw [hF2_diff, inner_add_left, real_inner_smul_left, inner_skewRot2D_sub,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖z₁ - z₂‖]
  have hbnd : IsBoundedAtSol F zStar 2 := by
    refine isBoundedAtSol_of_mean_norm_sq_le ?_
    rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, F, zStar, skewRot2D]
    norm_num
  have hproper : TauCeti.IsProper g := TauCeti.isProper_iff.2
    ⟨VariationalAnalysis.charIndicator_ne_bot _, 0, by simp [g]⟩
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_closedBall 0 1)
  have hlsc : LowerSemicontinuous g :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 Metric.isClosed_closedBall
  have hzStar_mem : zStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, hzStar_norm]
  have hvi : IsCompositeVISol (finiteSumOp F) g zStar := by
    refine ⟨VariationalAnalysis.charIndicator_ne_bot _ _, by simp [g, hzStar_mem],
      fun z _ hz_top ↦ ?_⟩
    have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      by_contra hnot; exact hz_top (by simp [g, hnot])
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_mem
    simp only [g, VariationalAnalysis.charIndicator_of_mem hz_mem,
      VariationalAnalysis.charIndicator_of_mem hzStar_mem, EReal.toReal_zero, sub_zero, add_zero,
      hfs_zStar, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hzStar_norm]
    have hcs := real_inner_le_norm zStar z
    rw [hzStar_norm, one_mul] at hcs; linarith
  let γ₁ : ℝ := 1 / 24; let γ₂ : ℝ := 1 / 144
  have hrr := rrVR_convergence (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < 4) hL
    (by norm_num : (0 : ℝ) < 2) hμ hproper hconv hlsc hvi (by norm_num : 0 < γ₂)
    (by norm_num [γ₂]) 1 (z₀, z₀)
  have hso := soVR_convergence (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < 4) hL
    (by norm_num : (0 : ℝ) < 2) hμ hproper hconv hlsc hvi (by norm_num : 0 < γ₂)
    (by norm_num [γ₂]) 1 (z₀, z₀)
  have hv0_eq : vrPotential zStar (z₀, z₀) = 2 := by
    have h0 : ‖z₀ - zStar‖ ^ 2 = 1 := by simp [z₀, hzStar_norm]
    rw [vrPotential_mk, h0]; norm_num
  have hstrict : (1 - γ₂ * 2 / 4) ^ (1 * 3) * vrPotential zStar (z₀, z₀) <
      vrPotential zStar (z₀, z₀) := by rw [hv0_eq]; norm_num [γ₂]
  exact ⟨F, g, zStar, z₀, 4, 2, 2, γ₁, γ₂, hnontriv, hF01, hF12, hF02, hnon_scalar, hfs_ne,
    hz0_ne, by norm_num, hL, by norm_num, hμ, by norm_num, hbnd, hproper, hconv, hlsc, hvi,
    by norm_num [γ₁], by norm_num [γ₁], by norm_num [γ₂], by norm_num [γ₂],
    hrr.trans_lt hstrict, hso.trans_lt hstrict⟩

end JointNonVacuityWitness

end BenchmarkModels

end Papers.arxiv_2509_04133
