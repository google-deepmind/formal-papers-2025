module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.PersistentMinimizers
public import Papers.arxiv_2501_00404.CubicSubproblem

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Persistence of Global Minimizers in AR1 and AR2 Subproblems

Formalizes the persistence analysis of adaptive regularization subproblems of orders $p = 1$
and $p = 2$ from Cartis, Hauser, Liu, Welzel, and Zhu (`arXiv:2501.00404v3`), proved under
standard Lean axioms:

## Main declarations

- `linearPoly`, `ar1MinimizerCurve`, `ar1_unique_local_min`,
  `ar1_maximal_minimizerCurve_globally_persistent`: for a nondegenerate linear Taylor model
  $t(s) = t_0 + \langle g, s \rangle$ ($g \neq 0$) at order $p = 1$, every $\sigma > 0$ admits
  the unique local and global minimizer $-\sigma^{-1} g$, yielding a unique maximal minimizer
  curve on $(0, \infty)$, which is $0$-persistent and unbounded.
- `ar2_global_min_is_descent`: every global minimizer $s_*$ of the cubic-regularized quadratic
  model satisfies $\langle g, s_* \rangle < 0$ whenever $g \neq 0$.
- `ar2_global_min_persistent_of_pos`: for every $\sigma > 0$, every global minimizer of
  `cubicRegModel t₀ g H σ` is unconditionally a persistent regularized minimizer of
  `quadPoly t₀ g H`.
- `ar2_global_min_persistent_zero_iff`, `ar2_global_min_persistent_zero_of_posDef`,
  `ar2_global_min_zero_singular_counterexample`: at $\sigma = 0$, a global minimizer $s_*$ is
  persistent if and only if $s_* \in (\ker H)^{\perp}$ (equivalently $s_* = -H^+ g$); in
  particular persistence holds unconditionally when $H \succ 0$, whereas for singular positive
  semidefinite $H$ non-minimum-norm global minimizers at $\sigma = 0$ fail to be persistent.
- `ar2_global_min_persistent`, `ar2_global_min_persistent_iff`: unified persistence theorem and
  exact characterization across all $\sigma \ge 0$.
- `ar2_exists_globally_persistent_curve`, `exists_isMinOn_cubicRegModel_of_pos`: every
  quadratic model with $g \neq 0$ and symmetric $H$ admits a $0$-persistent maximal minimizer
  curve attaining global minima of `cubicRegModel t₀ g H σ` on $(0, \infty)$.

## Source correspondence

- `ARp.tex`: lines 643–644 (AR2 global minimizer descent property), Theorem 4.6
  (lines 723–729), lines 742–744 (AR1 unique unbounded globally persistent curve and AR2
  globally persistent curve existence).
- `appendix.tex`: Appendix B.2 (Proof of Theorem 4.6, lines 199–264).

## Formalization notes

- In Theorem 4.6 (`ARp.tex` line 725, `arXiv:2501.00404v3`), the statement quantifies over all
  $\sigma \ge 0$. For $\sigma > 0$ (and for $\sigma = 0$ when $H \succ 0$), every global
  minimizer is unconditionally persistent (`ar2_global_min_persistent_of_pos`,
  `ar2_global_min_persistent_zero_of_posDef`). However, at $\sigma = 0$ when $H \succeq 0$ is
  singular ($\lambda_{\min}(H) = 0$) and $g \in \mathrm{range}(H)$, every stationary point of
  $m_\sigma$ for $\sigma > 0$ is orthogonal to $\ker H$, so by right-continuity at $\sigma = 0$
  only the minimum-norm global minimizer $s_* = -H^+ g \in (\ker H)^\perp$ lies on a persistent
  minimizer curve (`ar2_global_min_persistent_zero_iff`,
  `ar2_global_min_zero_singular_counterexample`). Note also the sign typo in `appendix.tex`
  lines 255 and 260 writing $(\mathbf{H} - \lambda_* \mathbf{I})^\dagger$ instead of
  $(\mathbf{H} + \lambda_* \mathbf{I})^\dagger$ from line 252.
-/

public section

open Filter Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2501_00404

section AR1GloballyPersistent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order affine Taylor model `t(s) = t₀ + ⟪g, s⟫_ℝ` on a real inner product space. -/
def linearPoly (t₀ : ℝ) (g s : E) : ℝ :=
  t₀ + ⟪g, s⟫_ℝ

lemma linearPoly_def (t₀ : ℝ) (g s : E) :
    linearPoly t₀ g s = t₀ + ⟪g, s⟫_ℝ := by
  rw [linearPoly]

@[simp, grind =]
lemma linearPoly_zero (t₀ : ℝ) (g : E) :
    linearPoly t₀ g 0 = t₀ := by
  simp [linearPoly_def]

/-- Exact Fréchet derivative of `linearPoly t₀ g` at any step `s`. -/
theorem hasFDerivAt_linearPoly (t₀ : ℝ) (g s : E) :
    HasFDerivAt (linearPoly t₀ g) (innerSL ℝ g) s := by
  have hinner : HasFDerivAt (fun u : E ↦ ⟪g, u⟫_ℝ) (innerSL ℝ g) s :=
    (innerSL ℝ g).hasFDerivAt
  rw [funext (linearPoly_def t₀ g)]
  exact hinner.const_add t₀

private lemma regModel_linearPoly_sub_eq (t₀ : ℝ) (g : E) {σ : ℝ} (hσ : σ ≠ 0) (s : E) :
    regModel (linearPoly t₀ g) 1 σ s - regModel (linearPoly t₀ g) 1 σ (-σ⁻¹ • g) =
      (σ / 2) * ‖s - (-σ⁻¹ • g)‖ ^ 2 := by
  rw [regModel_def, regModel_def, linearPoly_def, linearPoly_def]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  rw [norm_sub_sq_real, inner_smul_right, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_neg, mul_pow, sq_abs, real_inner_self_eq_norm_sq, real_inner_comm s g]
  field_simp [hσ]
  ring

/-- For every `σ > 0`, `-σ⁻¹ • g` is the unique local and global minimizer of the
quadratically regularized linear model `regModel (linearPoly t₀ g) 1 σ`. -/
theorem ar1_unique_local_min (t₀ : ℝ) (g : E) {σ : ℝ} (hσ : 0 < σ) :
    IsMinOn (regModel (linearPoly t₀ g) 1 σ) Set.univ (-σ⁻¹ • g) ∧
      ∀ s : E,
        (IsLocalMin (regModel (linearPoly t₀ g) 1 σ) s ↔ s = -σ⁻¹ • g) ∧
          (IsMinOn (regModel (linearPoly t₀ g) 1 σ) Set.univ s ↔ s = -σ⁻¹ • g) := by
  have hglobal : IsMinOn (regModel (linearPoly t₀ g) 1 σ) Set.univ (-σ⁻¹ • g) := by
    intro s _
    have hdiff := regModel_linearPoly_sub_eq t₀ g hσ.ne' s
    have hnonneg : 0 ≤ (σ / 2) * ‖s - (-σ⁻¹ • g)‖ ^ 2 := by positivity
    change regModel (linearPoly t₀ g) 1 σ (-σ⁻¹ • g) ≤ regModel (linearPoly t₀ g) 1 σ s
    linarith
  have hstat : ∀ s : E, IsLocalMin (regModel (linearPoly t₀ g) 1 σ) s → s = -σ⁻¹ • g := by
    intro s hloc
    have hf0 := IsLocalMin.fderiv_eq_zero hloc
    have hfd := (hasFDerivAt_regModel (by norm_num : 1 ≤ 1) σ
      (hasFDerivAt_linearPoly t₀ g s)).fderiv
    rw [hf0] at hfd
    have happ := ContinuousLinearMap.ext_iff.mp hfd.symm (g + (σ * ‖s‖ ^ (1 - 1)) • s)
    rw [innerSL_apply_apply, zero_apply] at happ
    have hsum : g + σ • s = 0 := by
      simpa using inner_self_eq_zero.mp happ
    calc s = σ⁻¹ • (σ • s) := by rw [inv_smul_smul₀ hσ.ne']
      _ = σ⁻¹ • (-g) := by rw [eq_neg_of_add_eq_zero_right hsum]
      _ = -σ⁻¹ • g := by rw [smul_neg, neg_smul]
  refine ⟨hglobal, fun s ↦ ⟨⟨hstat s, fun hs ↦ ?_⟩, ⟨fun hmin ↦ ?_, fun hs ↦ hs ▸ hglobal⟩⟩⟩
  · rw [hs]; exact hglobal.isLocalMin Filter.univ_mem
  · exact hstat s (hmin.isLocalMin Filter.univ_mem)

/-- At `σ = 0`, `regModel (linearPoly t₀ g) 1 0` has no local minimizer when `g ≠ 0`. -/
theorem ar1_no_local_min_zero (t₀ : ℝ) {g : E} (hg : g ≠ 0) (s : E) :
    ¬ IsLocalMin (regModel (linearPoly t₀ g) 1 0) s := by
  intro hloc
  have hf0 := IsLocalMin.fderiv_eq_zero hloc
  have hfd := (hasFDerivAt_regModel (by norm_num : 1 ≤ 1) 0
    (hasFDerivAt_linearPoly t₀ g s)).fderiv
  rw [hf0] at hfd
  have happ := ContinuousLinearMap.ext_iff.mp hfd.symm g
  simp only [Nat.sub_self, pow_zero, zero_mul, zero_smul, add_zero, zero_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq] at happ
  exact hg (norm_eq_zero.mp (sq_eq_zero_iff.mp happ))

/-- The canonical AR1 minimizer curve `(0, ∞) → E`, `σ ↦ -σ⁻¹ • g`. -/
noncomputable def ar1MinimizerCurve (t₀ : ℝ) (g : E) :
    MinimizerCurve (linearPoly t₀ g) 1 where
  domain := Set.Ioi 0
  curve := fun σ ↦ -σ⁻¹ • g
  nonempty := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  subset_nonneg := Set.Ioi_subset_Ici_self
  ordConnected := Set.ordConnected_Ioi
  continuousOn := by
    have hinv : ContinuousOn (fun σ : ℝ ↦ -σ⁻¹) (Set.Ioi 0) :=
      (continuousOn_id' (Set.Ioi 0)).inv₀ (fun σ hσ ↦ (Set.mem_Ioi.mp hσ).ne') |>.neg
    exact hinv.smul continuousOn_const
  isLocalMin := fun σ hσ ↦
    ((ar1_unique_local_min t₀ g (Set.mem_Ioi.mp hσ)).1).isLocalMin Filter.univ_mem

lemma ar1MinimizerCurve_def (t₀ : ℝ) (g : E) :
    (ar1MinimizerCurve t₀ g).domain = Set.Ioi 0 ∧
      (ar1MinimizerCurve t₀ g).curve = fun σ ↦ -σ⁻¹ • g := by
  rw [ar1MinimizerCurve]
  exact ⟨rfl, rfl⟩

@[simp, grind =]
lemma ar1MinimizerCurve_domain (t₀ : ℝ) (g : E) :
    (ar1MinimizerCurve t₀ g).domain = Set.Ioi 0 :=
  (ar1MinimizerCurve_def t₀ g).1

@[simp, grind =]
lemma ar1MinimizerCurve_curve (t₀ : ℝ) (g : E) (σ : ℝ) :
    (ar1MinimizerCurve t₀ g).curve σ = -σ⁻¹ • g :=
  congrFun (ar1MinimizerCurve_def t₀ g).2 σ

/-- For `g ≠ 0`, `ar1MinimizerCurve t₀ g` is the unique maximal minimizer curve of
`linearPoly t₀ g` at order `1` on its domain `(0, ∞)`, and it is `0`-persistent and
unbounded. -/
theorem ar1_maximal_minimizerCurve_globally_persistent (t₀ : ℝ) {g : E} (hg : g ≠ 0) :
    (ar1MinimizerCurve t₀ g).IsMaximal ∧
      (ar1MinimizerCurve t₀ g).IsZeroPersistent ∧
      ¬ (ar1MinimizerCurve t₀ g).IsBounded ∧
      ∀ γ : MinimizerCurve (linearPoly t₀ g) 1,
        γ.IsMaximal ↔ γ.domain = Set.Ioi 0 ∧ ∀ σ > 0, γ.curve σ = -σ⁻¹ • g := by
  have hext_all : ∀ γ : MinimizerCurve (linearPoly t₀ g) 1,
      γ.Extends (ar1MinimizerCurve t₀ g) := by
    intro γ
    rw [MinimizerCurve.extends_iff, ar1MinimizerCurve_domain]
    have hdom : γ.domain ⊆ Set.Ioi 0 := by
      intro σ hσ
      rcases eq_or_lt_of_le (γ.subset_nonneg hσ) with rfl | hpos
      · exact False.elim (ar1_no_local_min_zero t₀ hg (γ.curve 0) (γ.isLocalMin 0 hσ))
      · exact hpos
    refine ⟨hdom, fun σ hσ ↦ ?_⟩
    rw [ar1MinimizerCurve_curve]
    exact (((ar1_unique_local_min t₀ g (hdom hσ)).2 (γ.curve σ)).1.mp (γ.isLocalMin σ hσ)).symm
  have hmax₀ : (ar1MinimizerCurve t₀ g).IsMaximal := by
    rw [MinimizerCurve.isMaximal_iff]
    intro γ' hExt
    rw [MinimizerCurve.extends_iff] at hExt
    exact subset_antisymm ((MinimizerCurve.extends_iff _ _).mp (hext_all γ')).1 hExt.1
  have hzero₀ : (ar1MinimizerCurve t₀ g).IsZeroPersistent := by
    rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff,
      ar1MinimizerCurve_domain]
    exact ⟨le_rfl, Subset.rfl⟩
  have hunbdd₀ : ¬ (ar1MinimizerCurve t₀ g).IsBounded := by
    rw [MinimizerCurve.isBounded_iff, ar1MinimizerCurve_domain]
    rintro ⟨M, hM⟩
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let B : ℝ := max M 0 + 1
    have hB_pos : 0 < B := by positivity
    let σ₀ : ℝ := ‖g‖ / B
    have hσ₀_pos : 0 < σ₀ := div_pos hg_pos hB_pos
    have hle : ‖(ar1MinimizerCurve t₀ g).curve σ₀‖ ≤ M :=
      hM ⟨σ₀, hσ₀_pos, rfl⟩
    rw [ar1MinimizerCurve_curve, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hσ₀_pos)] at hle
    have hval : σ₀⁻¹ * ‖g‖ = B := by
      dsimp [σ₀]; field_simp [hg_pos.ne', hB_pos.ne']
    rw [hval] at hle
    linarith [le_max_left M 0]
  refine ⟨hmax₀, hzero₀, hunbdd₀, fun γ ↦ ⟨fun hmax ↦ ?_, fun ⟨hdom, _⟩ ↦ ?_⟩⟩
  · have hext := hext_all γ
    have hdom_eq : γ.domain = Set.Ioi 0 := by
      have h := hmax.eq_domain_of_extends hext
      rwa [ar1MinimizerCurve_domain, eq_comm] at h
    refine ⟨hdom_eq, fun σ hσ ↦ ?_⟩
    have hmem : σ ∈ γ.domain := by rwa [hdom_eq]
    have h := ((MinimizerCurve.extends_iff _ _).mp hext).2 σ hmem
    rwa [ar1MinimizerCurve_curve, eq_comm] at h
  · rw [MinimizerCurve.isMaximal_iff]
    intro γ' hExt
    rw [MinimizerCurve.extends_iff] at hExt
    have hsub : γ'.domain ⊆ γ.domain := by
      rw [hdom, ← ar1MinimizerCurve_domain t₀ g]
      exact ((MinimizerCurve.extends_iff _ _).mp (hext_all γ')).1
    exact subset_antisymm hsub hExt.1

end AR1GloballyPersistent

section AR2GlobalMinPersistence

private lemma neZero_of_vec_ne_zero {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    NeZero n :=
  ⟨by rintro rfl; exact hg (Subsingleton.elim g 0)⟩

private lemma toEuclideanLin_add_smul_id {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin =
      H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) := by
  ext v i; simp [Matrix.toLpLin_apply]

private lemma isSymmetric_toEuclideanLin_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) : H.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH)

private lemma inner_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct_comm]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v.ofLp

private lemma posSemidef_sub_minEig {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) :
    (H + (-minEig hH) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  have hsym : (H + (-minEig hH) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact hH'.add (Matrix.IsHermitian.smul Matrix.isHermitian_one (IsSelfAdjoint.all _))
  refine ⟨hsym, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ (H + (-minEig hH) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x =
      ⟪v, (H.toEuclideanLin + (-minEig hH) • LinearMap.id
        (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v⟫_ℝ := by
    rw [← toEuclideanLin_add_smul_id, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]
  rw [hinner, ← b.sum_inner_mul_inner v ((H.toEuclideanLin + (-minEig hH) • LinearMap.id
    (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v)]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have heig : H.toEuclideanLin (b i) = (hH'.eigenvalues i) • b i := by
    have hmul := hH'.mulVec_eigenvectorBasis i
    dsimp [b]
    ext j
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hmul, Pi.smul_apply, smul_eq_mul,
      PiLp.smul_apply]
  have hbi : ⟪b i, (H.toEuclideanLin + (-minEig hH) • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v⟫_ℝ =
      (hH'.eigenvalues i - minEig hH) * ⟪b i, v⟫_ℝ := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
      inner_smul_right, ← isSymmetric_toEuclideanLin_of_isSymm hH (b i) v, heig,
      inner_smul_left, conj_trivial]
    ring
  rw [hbi]
  have hid : ⟪v, b i⟫_ℝ * ((hH'.eigenvalues i - minEig hH) * ⟪b i, v⟫_ℝ) =
      (hH'.eigenvalues i - minEig hH) * ⟪v, b i⟫_ℝ ^ 2 := by
    rw [real_inner_comm (b i) v]; ring
  rw [hid]
  exact mul_nonneg (sub_nonneg.mpr (minEig_le hH i)) (sq_nonneg _)

/-- Every global minimizer `sStar` of the cubic-regularized quadratic model
`cubicRegModel t₀ g H σ` with `g ≠ 0` and symmetric `H` is a strict descent direction
(`⟪g, sStar⟫_ℝ < 0`). -/
theorem ar2_global_min_is_descent {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ : ℝ}
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar) :
    ⟪g, sStar⟫_ℝ < 0 := by
  obtain ⟨hkkt, hpsd⟩ := kkt_of_isMinOn_cubicRegModel hH hmin
  let M := H + (σ * ‖sStar‖) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let T := M.toEuclideanLin
  have hTs : T sStar = -g := by
    dsimp [T, M]
    rwa [toEuclideanLin_add_smul_id]
  have hTsym : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian
  let y := T sStar
  have hy_ne : y ≠ 0 := by
    dsimp [y]
    rw [hTs]
    exact neg_ne_zero.mpr hg
  have hy_sq : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy_ne) 2
  let c : ℝ := ⟪y, T y⟫_ℝ
  have hc : 0 ≤ c := inner_nonneg_of_posSemidef hpsd y
  have hc1 : 0 < c + 1 := by linarith
  let t : ℝ := ‖y‖ ^ 2 / (c + 1)
  have ht_pos : 0 < t := div_pos hy_sq hc1
  have hquad : 0 ≤ ⟪sStar - t • y, T (sStar - t • y)⟫_ℝ :=
    inner_nonneg_of_posSemidef hpsd (sStar - t • y)
  have hexpand : ⟪sStar - t • y, T (sStar - t • y)⟫_ℝ =
      ⟪sStar, y⟫_ℝ - 2 * t * ‖y‖ ^ 2 + t ^ 2 * c := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial]
    have hsym_sy : ⟪y, T sStar⟫_ℝ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    have hsym_ys : ⟪sStar, T y⟫_ℝ = ‖y‖ ^ 2 := by
      rw [← hTsym sStar y]
      exact real_inner_self_eq_norm_sq y
    rw [hsym_sy, hsym_ys]
    change ⟪sStar, y⟫_ℝ - t * ‖y‖ ^ 2 - (t * ‖y‖ ^ 2 - t * (t * c)) =
      ⟪sStar, y⟫_ℝ - 2 * t * ‖y‖ ^ 2 + t ^ 2 * c
    ring
  have htc : t * (c + 1) = ‖y‖ ^ 2 := div_mul_cancel₀ (‖y‖ ^ 2) hc1.ne'
  have hle : t ^ 2 * c ≤ t * ‖y‖ ^ 2 := by nlinarith [sq_nonneg t]
  have hsy_pos : 0 < ⟪sStar, y⟫_ℝ := by nlinarith [hquad, hexpand, hle, ht_pos, hy_sq]
  rw [show y = -g from hTs, inner_neg_right, real_inner_comm g sStar] at hsy_pos
  linarith

private noncomputable def minimizerCurveOfIci {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn ψ (Set.Ici c))
    (hmin : ∀ σ ≥ c, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ)) :
    MinimizerCurve (quadPoly t₀ g H) 2 where
  domain := Set.Ici c
  curve := ψ
  nonempty := Set.nonempty_Ici
  subset_nonneg := Set.Ici_subset_Ici.mpr hc
  ordConnected := Set.ordConnected_Ici
  continuousOn := hcont
  isLocalMin := fun σ hσ ↦ by
    have hloc := (hmin σ hσ).isLocalMin Filter.univ_mem
    rwa [funext (cubicRegModel_def t₀ g H σ)] at hloc

private lemma isPersistent_minimizerCurveOfIci {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn ψ (Set.Ici c))
    (hmin : ∀ σ ≥ c, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ)) :
    (minimizerCurveOfIci hc hcont hmin).IsPersistent := by
  rw [MinimizerCurve.isPersistent_iff]
  refine ⟨c, ?_⟩
  rw [MinimizerCurve.isCPersistent_iff]
  exact ⟨hc, Set.Ioi_subset_Ici_self⟩

private noncomputable def minimizerCurveOfIoiZero {n : ℕ} {t₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn ψ (Set.Ioi 0))
    (hmin : ∀ σ > 0, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ)) :
    MinimizerCurve (quadPoly t₀ g H) 2 where
  domain := Set.Ioi 0
  curve := ψ
  nonempty := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  subset_nonneg := Set.Ioi_subset_Ici_self
  ordConnected := Set.ordConnected_Ioi
  continuousOn := hcont
  isLocalMin := fun σ hσ ↦ by
    have hloc := (hmin σ (Set.mem_Ioi.mp hσ)).isLocalMin Filter.univ_mem
    rwa [funext (cubicRegModel_def t₀ g H σ)] at hloc

private lemma isZeroPersistent_minimizerCurveOfIoiZero {n : ℕ} {t₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn ψ (Set.Ioi 0))
    (hmin : ∀ σ > 0, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ)) :
    (minimizerCurveOfIoiZero hcont hmin).IsZeroPersistent := by
  rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff]
  exact ⟨le_rfl, Subset.rfl⟩

private lemma continuousOn_stitch_Ioi {E : Type*} [TopologicalSpace E] {c₀ : ℝ} (hc₀ : 0 < c₀)
    {ψ₂ ψ₁ : ℝ → E} (hcont₂ : ContinuousOn ψ₂ (Set.Ioi 0))
    (hcont₁ : ContinuousOn ψ₁ (Set.Ici c₀)) (heq : ψ₂ c₀ = ψ₁ c₀) :
    ContinuousOn (fun σ ↦ if σ ≤ c₀ then ψ₂ σ else ψ₁ σ) (Set.Ioi 0) := by
  let ψ : ℝ → E := fun σ ↦ if σ ≤ c₀ then ψ₂ σ else ψ₁ σ
  intro x hx
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hx)]
  rcases lt_trichotomy x c₀ with hlt | heq | hgt
  · have h₂x : ContinuousAt ψ₂ x := (hcont₂ x hx).continuousAt (isOpen_Ioi.mem_nhds hx)
    refine h₂x.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx hlt) fun z hz ↦ ?_)
    exact (ite_eq_left_iff.mpr fun hnc ↦ False.elim (hnc hz.2.le)).symm
  · subst x
    have hψ_c₀ : ψ c₀ = ψ₂ c₀ := ite_eq_left_iff.mpr fun hnc ↦ False.elim (hnc le_rfl)
    have huniv : (Set.univ : Set ℝ) = Set.Iic c₀ ∪ Set.Ici c₀ := by
      ext y; simp
    rw [ContinuousAt]
    change Tendsto ψ (𝓝 c₀) (𝓝 (ψ c₀))
    rw [hψ_c₀, ← nhdsWithin_univ, huniv, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have h₂c : ContinuousWithinAt ψ₂ (Set.Iic c₀) c₀ :=
        ((hcont₂ c₀ hc₀).continuousAt (isOpen_Ioi.mem_nhds hc₀)).continuousWithinAt
      refine h₂c.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_left_iff.mpr fun hnc ↦ False.elim (hnc hz)).symm
    · rw [heq]
      refine (hcont₁ c₀ Set.self_mem_Ici).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hz) with rfl | hgt
      · simp [ψ, heq]
      · exact (ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le_of_gt hgt hle)).symm
  · have h₁x : ContinuousAt ψ₁ x := (hcont₁ x hgt.le).continuousAt (Ici_mem_nhds hgt)
    refine h₁x.congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun z hz ↦ ?_)
    exact (ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le_of_gt hz hle)).symm

/-- Stitched globally persistent hard-case curve (`ψ₂` on `(0, λ_* / ‖w‖]` and `ψ₁` on
`[λ_* / ‖w‖, ∞)`) when `λ_* = -minEig hH > 0`, `(H + λ_* I) v = 0` (`v ≠ 0`), and
`(H + λ_* I) w = -g` with `w ∈ (ker (H + λ_* I))ᗮ`. -/
private lemma exists_stitched_hardCase_curve {n : ℕ} [NeZero n] (t₀ : ℝ)
    {g v w : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) (hv_ne : v ≠ 0)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {lamStar : ℝ}
    (hlam : lamStar = -minEig hH) (hlam_pos : 0 < lamStar)
    (hv_ker : (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v = 0)
    (hw_eq : (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) w = -g)
    (hw_orth : w ∈ (LinearMap.ker (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))ᗮ) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn ψ (Set.Ioi 0) ∧
      (∀ σ' ∈ Set.Ioc 0 (lamStar / ‖w‖),
        ψ σ' = (Real.sqrt ((lamStar / σ') ^ 2 - ‖w‖ ^ 2) / ‖v‖) • v + w) ∧
      ∀ σ' > 0, IsMinOn (cubicRegModel t₀ g H σ') Set.univ (ψ σ') := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hw_eq; exact hg (neg_eq_zero.mp hw_eq.symm)
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c₀ : ℝ := lamStar / ‖w‖
  have hc₀_pos : 0 < c₀ := div_pos hlam_pos hwn_pos
  obtain ⟨ψ₁, hψ₁_cont, hψ₁_c₀, _, hψ₁_min⟩ :=
    exists_continuousOn_secularCurve_boundary t₀ hg hH hlam hlam_pos.le hw_eq hw_orth
  let α : ℝ → ℝ := fun σ' ↦ Real.sqrt ((lamStar / σ') ^ 2 - ‖w‖ ^ 2) / ‖v‖
  let ψ₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun σ' ↦ α σ' • v + w
  have hα_cont : ContinuousOn α (Set.Ioi 0) := by
    have hdiv : ContinuousOn (fun σ' : ℝ ↦ lamStar / σ') (Set.Ioi 0) :=
      continuousOn_const.div continuousOn_id fun σ' hσ' ↦ (Set.mem_Ioi.mp hσ').ne'
    exact (Real.continuous_sqrt.comp_continuousOn
      ((hdiv.pow 2).sub continuousOn_const)).div_const ‖v‖
  have hψ₂_cont : ContinuousOn ψ₂ (Set.Ioi 0) :=
    (hα_cont.smul continuousOn_const).add continuousOn_const
  have hψ₂_c₀ : ψ₂ c₀ = w := by
    have hdiv : lamStar / c₀ = ‖w‖ := by
      dsimp [c₀]; field_simp [hlam_pos.ne', hwn_pos.ne']
    simp [ψ₂, α, hdiv]
  have hvw_orth : ⟪v, w⟫_ℝ = 0 := hw_orth v (LinearMap.mem_ker.mpr hv_ker)
  have hpsd_lam : (H + lamStar • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [hlam]; exact posSemidef_sub_minEig hH
  let A_lin := H.toEuclideanLin + lamStar • LinearMap.id
    (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
  have hψ₂_min : ∀ σ' ∈ Set.Ioc 0 c₀, IsMinOn (cubicRegModel t₀ g H σ') Set.univ (ψ₂ σ') := by
    intro σ' hσ'
    have hσ'_pos : 0 < σ' := hσ'.1
    have hle_div : ‖w‖ ≤ lamStar / σ' := by
      rw [le_div_iff₀ hσ'_pos]
      have h := (le_div_iff₀ hwn_pos).mp hσ'.2
      linarith
    have hrad_nonneg : 0 ≤ (lamStar / σ') ^ 2 - ‖w‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hwn_pos.le hle_div 2)
    have hnorm_sq : ‖ψ₂ σ'‖ ^ 2 = (lamStar / σ') ^ 2 := by
      dsimp [ψ₂]
      rw [norm_add_sq_real, inner_smul_left, conj_trivial, hvw_orth, mul_zero, mul_zero,
        add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [α]
      rw [div_pow, Real.sq_sqrt hrad_nonneg, div_mul_cancel₀ _ (pow_ne_zero 2 hvn_pos.ne')]
      ring
    have hdiv_pos : 0 < lamStar / σ' := div_pos hlam_pos hσ'_pos
    have hnorm : ‖ψ₂ σ'‖ = lamStar / σ' := by
      nlinarith [norm_nonneg (ψ₂ σ'), hdiv_pos, hnorm_sq]
    have hmul : σ' * ‖ψ₂ σ'‖ = lamStar := by
      rw [hnorm]; exact mul_div_cancel₀ lamStar hσ'_pos.ne'
    have hkkt : (H.toEuclideanLin + (σ' * ‖ψ₂ σ'‖) • LinearMap.id
        (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (ψ₂ σ') = -g := by
      rw [hmul]
      change A_lin (α σ' • v + w) = -g
      rw [map_add, map_smul, hv_ker, smul_zero, zero_add, hw_eq]
    refine isMinOn_cubicRegModel_of_kkt hσ'_pos.le ?_ hkkt
    rwa [hmul]
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun σ' ↦ if σ' ≤ c₀ then ψ₂ σ' else ψ₁ σ'
  refine ⟨ψ, continuousOn_stitch_Ioi hc₀_pos hψ₂_cont hψ₁_cont (hψ₂_c₀.trans hψ₁_c₀.symm),
    fun σ' hσ' ↦ ite_eq_left_iff.mpr fun hnc ↦ False.elim (hnc hσ'.2), fun σ' hσ' ↦ ?_⟩
  by_cases hle : σ' ≤ c₀
  · rw [show ψ σ' = ψ₂ σ' from ite_eq_left_iff.mpr fun hnc ↦ False.elim (hnc hle)]
    exact hψ₂_min σ' ⟨hσ', hle⟩
  · push Not at hle
    rw [show ψ σ' = ψ₁ σ' from ite_eq_right_iff.mpr fun hc ↦ False.elim (not_le_of_gt hle hc)]
    exact hψ₁_min σ' hle.le

/-- For every `σ > 0`, every global minimizer `sStar` of `cubicRegModel t₀ g H σ` (`g ≠ 0`,
symmetric `H`) is unconditionally a persistent regularized minimizer of `quadPoly t₀ g H`. -/
theorem ar2_global_min_persistent_of_pos {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ : ℝ} (hσ : 0 < σ)
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar) :
    IsPersistentRegMinimizer (quadPoly t₀ g H) 2 sStar := by
  have : NeZero n := neZero_of_vec_ne_zero hg
  obtain ⟨hkkt, hpsd⟩ := kkt_of_isMinOn_cubicRegModel hH hmin
  have hs_ne : sStar ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hkkt; exact hg (neg_eq_zero.mp hkkt.symm)
  have hsn_pos : 0 < ‖sStar‖ := norm_pos_iff.mpr hs_ne
  let lamStar : ℝ := σ * ‖sStar‖
  have hlam_pos : 0 < lamStar := mul_pos hσ hsn_pos
  have hlam_ge : -minEig hH ≤ lamStar := minEig_add_lam_nonneg_of_posSemidef hH hpsd
  rw [isPersistentRegMinimizer_iff_exists_persistent_curve]
  rcases lt_or_eq_of_le hlam_ge with hlam_gt | hlam_eq
  · have hs_eq : sStar = secularStep H lamStar g :=
      eq_secularStep_of_apply_eq hH hlam_gt hkkt
    have hσ_eq : secularSigma H lamStar g = σ := by
      rw [secularSigma_def, ← hs_eq]
      exact mul_div_cancel_right₀ σ hsn_pos.ne'
    obtain ⟨ψ, hψ_cont, hψ_at, _, hψ_min⟩ :=
      exists_continuousOn_secularCurve t₀ hg hH hlam_pos.le hlam_gt
    rw [hσ_eq, ← hs_eq] at hψ_at
    rw [hσ_eq] at hψ_cont hψ_min
    exact ⟨minimizerCurveOfIci hσ.le hψ_cont hψ_min,
      isPersistent_minimizerCurveOfIci hσ.le hψ_cont hψ_min,
      σ, Set.self_mem_Ici, hψ_at⟩
  · let A_lin := H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker A_lin
    obtain ⟨v, hv, w, hw, hvw_eq⟩ := V.exists_add_mem_mem_orthogonal sStar
    have hv_ker : A_lin v = 0 := LinearMap.mem_ker.mp hv
    have hw_eq : A_lin w = -g := by
      have h := congrArg A_lin hvw_eq
      rw [map_add, hv_ker, zero_add] at h
      exact h.symm.trans hkkt
    by_cases hv0 : v = 0
    · have hsw : sStar = w := by rw [hvw_eq, hv0, zero_add]
      have hdiv : lamStar / ‖w‖ = σ := by
        rw [← hsw]
        exact mul_div_cancel_right₀ σ hsn_pos.ne'
      obtain ⟨ψ, hψ_cont, hψ_at, _, hψ_min⟩ :=
        exists_continuousOn_secularCurve_boundary t₀ hg hH hlam_eq.symm hlam_pos.le hw_eq hw
      rw [hdiv, ← hsw] at hψ_at
      rw [hdiv] at hψ_cont hψ_min
      exact ⟨minimizerCurveOfIci hσ.le hψ_cont hψ_min,
        isPersistent_minimizerCurveOfIci hσ.le hψ_cont hψ_min,
        σ, Set.self_mem_Ici, hψ_at⟩
    · obtain ⟨ψ, hψ_cont, hψ_ray, hψ_min⟩ :=
        exists_stitched_hardCase_curve t₀ hg hv0 hH hlam_eq.symm hlam_pos hv_ker hw_eq hw
      have hvw_orth : ⟪v, w⟫_ℝ = 0 := hw v hv
      have hnorm_sq : ‖sStar‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [hvw_eq, norm_add_sq_real, hvw_orth, mul_zero, add_zero]
      have hw_le_s : ‖w‖ ≤ ‖sStar‖ := by
        have hle : ‖w‖ ^ 2 ≤ ‖sStar‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖, hnorm_sq]
        nlinarith [norm_nonneg w, hsn_pos]
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hw_eq; exact hg (neg_eq_zero.mp hw_eq.symm)
      have hσ_le : σ ≤ lamStar / ‖w‖ := by
        rw [le_div_iff₀ (norm_pos_iff.mpr hw_ne)]
        exact mul_le_mul_of_nonneg_left hw_le_s hσ.le
      have hψ_at : ψ σ = sStar := by
        rw [hψ_ray σ ⟨hσ, hσ_le⟩]
        have hdiv : lamStar / σ = ‖sStar‖ := mul_div_cancel_left₀ ‖sStar‖ hσ.ne'
        have hsub_sq : (lamStar / σ) ^ 2 - ‖w‖ ^ 2 = ‖v‖ ^ 2 := by rw [hdiv, hnorm_sq]; ring
        rw [hsub_sq, Real.sqrt_sq (norm_nonneg v),
          div_self (norm_ne_zero_iff.mpr hv0), one_smul, ← hvw_eq]
      let γ := minimizerCurveOfIoiZero hψ_cont hψ_min
      exact ⟨γ, (isZeroPersistent_minimizerCurveOfIoiZero hψ_cont hψ_min).isPersistent,
        σ, hσ, hψ_at⟩

/-- Every local minimizer `s` of `cubicRegModel t₀ g H σ` for `σ > 0` satisfies the stationary
condition `g + H s + (σ ‖s‖) s = 0`; when `g ∈ range H` and `H` is symmetric, this forces
`s ∈ (ker H)ᗮ`. -/
private lemma mem_ker_orth_of_isLocalMin_pos {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {s₀ : EuclideanSpace ℝ (Fin n)} (hs₀ : H.toEuclideanLin s₀ = -g)
    {σ : ℝ} (hσ : 0 < σ) {s : EuclideanSpace ℝ (Fin n)}
    (hloc : IsLocalMin (regModel (quadPoly t₀ g H) 2 σ) s) :
    s ∈ (LinearMap.ker H.toEuclideanLin)ᗮ := by
  have hloc' : IsLocalMin (cubicRegModel t₀ g H σ) s := by
    rwa [funext (cubicRegModel_def t₀ g H σ)]
  have hf0 := IsLocalMin.fderiv_eq_zero hloc'
  have hgrad : g + H.toEuclideanLin s + (σ * ‖s‖) • s = 0 := by
    have hg0 := (hasGradientAt_cubicRegModel t₀ g hH σ s).gradient
    rw [gradient, hf0, map_zero] at hg0
    exact hg0.symm
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero, mul_zero, zero_smul, add_zero, add_zero] at hgrad
    exact hg hgrad
  have hcoeff : σ * ‖s‖ ≠ 0 := mul_ne_zero hσ.ne' (norm_ne_zero_iff.mpr hs_ne)
  have hsym := isSymmetric_toEuclideanLin_of_isSymm hH
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hug : ⟪u, g⟫_ℝ = 0 := by
    have hneg : ⟪u, -g⟫_ℝ = 0 := by
      rw [← hs₀, ← hsym u s₀, hu, inner_zero_left]
    simpa using hneg
  have huHs : ⟪u, H.toEuclideanLin s⟫_ℝ = 0 := by
    rw [← hsym u s, hu, inner_zero_left]
  have hu_all : ⟪u, g + H.toEuclideanLin s + (σ * ‖s‖) • s⟫_ℝ = 0 := by
    rw [hgrad, inner_zero_right]
  rw [inner_add_right, inner_add_right, hug, huHs, zero_add, zero_add,
    inner_smul_right] at hu_all
  exact (mul_eq_zero.mp hu_all).resolve_left hcoeff

/-- At `σ = 0`, a global minimizer `sStar` of `cubicRegModel t₀ g H 0` (`g ≠ 0`, symmetric `H`)
is a persistent regularized minimizer of `quadPoly t₀ g H` if and only if
`sStar ∈ (LinearMap.ker H.toEuclideanLin)ᗮ`. -/
theorem ar2_global_min_persistent_zero_iff {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H 0) Set.univ sStar) :
    IsPersistentRegMinimizer (quadPoly t₀ g H) 2 sStar ↔
      sStar ∈ (LinearMap.ker H.toEuclideanLin)ᗮ := by
  have : NeZero n := neZero_of_vec_ne_zero hg
  obtain ⟨hkkt, hpsd⟩ := kkt_of_isMinOn_cubicRegModel hH hmin
  simp only [zero_mul, zero_smul, add_zero] at hkkt hpsd
  constructor
  · intro hpers
    rw [isPersistentRegMinimizer_iff_exists_persistent_curve] at hpers
    obtain ⟨γ, hγ_pers, σ₀, hσ₀_mem, hγ_eq⟩ := hpers
    rcases eq_or_lt_of_le (γ.subset_nonneg hσ₀_mem) with rfl | hσ₀_pos
    · rw [MinimizerCurve.isPersistent_iff] at hγ_pers
      obtain ⟨c, hc⟩ := hγ_pers
      rw [MinimizerCurve.isCPersistent_iff] at hc
      let a : ℝ := c + 1
      have ha_pos : 0 < a := by linarith [hc.1]
      have ha_mem : a ∈ γ.domain := hc.2 (Set.mem_Ioi.mpr (by dsimp [a]; linarith))
      let seq : ℕ → ℝ := fun k ↦ a * (1 / ((k : ℝ) + 1))
      have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by dsimp [seq]; positivity
      have hseq_mem : ∀ k : ℕ, seq k ∈ γ.domain := fun k ↦ by
        refine γ.ordConnected.out hσ₀_mem ha_mem ⟨(hseq_pos k).le, ?_⟩
        dsimp [seq]
        have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        nlinarith
      have hseq_tend : Tendsto seq atTop (𝓝[γ.domain] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hseq_mem⟩
        simpa only [seq, mul_zero] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a
      have hcurve_tend : Tendsto (fun k ↦ γ.curve (seq k)) atTop (𝓝 sStar) := by
        rw [← hγ_eq]
        exact (γ.continuousOn 0 hσ₀_mem).tendsto.comp hseq_tend
      intro u hu
      have horth_k : ∀ k : ℕ, ⟪u, γ.curve (seq k)⟫_ℝ = 0 := fun k ↦
        mem_ker_orth_of_isLocalMin_pos hg hH hkkt (hseq_pos k)
          (γ.isLocalMin (seq k) (hseq_mem k)) u hu
      have htend_inner : Tendsto (fun k ↦ ⟪u, γ.curve (seq k)⟫_ℝ) atTop (𝓝 ⟪u, sStar⟫_ℝ) :=
        ((continuous_const.inner continuous_id).continuousAt.tendsto).comp hcurve_tend
      exact tendsto_nhds_unique htend_inner (by simpa only [horth_k] using tendsto_const_nhds)
    · rw [← hγ_eq]
      exact mem_ker_orth_of_isLocalMin_pos hg hH hkkt hσ₀_pos (γ.isLocalMin σ₀ hσ₀_mem)
  · intro horth
    have hpsd0 : (H + (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by simpa using hpsd
    have hge : -minEig hH ≤ 0 := minEig_add_lam_nonneg_of_posSemidef hH hpsd0
    rw [isPersistentRegMinimizer_iff_exists_persistent_curve]
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hkkt0 : (H.toEuclideanLin + (0 : ℝ) • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g := by simpa using hkkt
      have hs_eq : sStar = secularStep H 0 g := eq_secularStep_of_apply_eq hH hlt hkkt0
      have hσ_eq : secularSigma H 0 g = 0 := by simp [secularSigma_def]
      obtain ⟨ψ, hψ_cont, hψ_at, _, hψ_min⟩ :=
        exists_continuousOn_secularCurve t₀ hg hH le_rfl hlt
      rw [hσ_eq, ← hs_eq] at hψ_at
      rw [hσ_eq] at hψ_cont hψ_min
      exact ⟨minimizerCurveOfIci le_rfl hψ_cont hψ_min,
        isPersistent_minimizerCurveOfIci le_rfl hψ_cont hψ_min,
        0, Set.self_mem_Ici, hψ_at⟩
    · have hkkt0 : (H.toEuclideanLin + (0 : ℝ) • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g := by simpa using hkkt
      have horth0 : sStar ∈ (LinearMap.ker (H.toEuclideanLin + (0 : ℝ) • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))ᗮ := by simpa using horth
      obtain ⟨ψ, hψ_cont, hψ_at, _, hψ_min⟩ :=
        exists_continuousOn_secularCurve_boundary t₀ hg hH heq.symm le_rfl hkkt0 horth0
      simp only [zero_div] at hψ_cont hψ_at hψ_min
      exact ⟨minimizerCurveOfIci le_rfl hψ_cont hψ_min,
        isPersistent_minimizerCurveOfIci le_rfl hψ_cont hψ_min,
        0, Set.self_mem_Ici, hψ_at⟩

/-- Pseudoinverse form of `ar2_global_min_persistent_zero_iff`: at `σ = 0`, a global minimizer
`sStar` is persistent if and only if `sStar = -H.hermitianPseudoInverse.toEuclideanLin g`. -/
theorem ar2_global_min_persistent_zero_iff_eq_pseudoInverse {n : ℕ} {t₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H 0) Set.univ sStar) :
    IsPersistentRegMinimizer (quadPoly t₀ g H) 2 sStar ↔
      sStar = -H.hermitianPseudoInverse.toEuclideanLin g := by
  rw [ar2_global_min_persistent_zero_iff hg hH hmin]
  obtain ⟨hkkt, _⟩ := kkt_of_isMinOn_cubicRegModel hH hmin
  simp only [zero_mul, zero_smul, add_zero] at hkkt
  constructor
  · intro horth
    exact (eq_neg_hermitianPseudoInverse_of_mem_ker_orth hH hkkt horth).1
  · intro heq
    obtain ⟨v, hv, w, hw, hvw_eq⟩ := (LinearMap.ker H.toEuclideanLin).exists_add_mem_mem_orthogonal
      sStar
    have hw_eq : H.toEuclideanLin w = -g := by
      have h := congrArg H.toEuclideanLin hvw_eq
      rw [map_add, LinearMap.mem_ker.mp hv, zero_add] at h
      exact h.symm.trans hkkt
    have hw_pinv := (eq_neg_hermitianPseudoInverse_of_mem_ker_orth hH hw_eq hw).1
    rw [heq, ← hw_pinv]
    exact hw

/-- When `H` is positive definite, every global minimizer at `σ = 0` is unconditionally a
persistent regularized minimizer of `quadPoly t₀ g H`. -/
theorem ar2_global_min_persistent_zero_of_posDef {n : ℕ} {t₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H 0) Set.univ sStar) :
    IsPersistentRegMinimizer (quadPoly t₀ g H) 2 sStar := by
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [ar2_global_min_persistent_zero_iff hg hH_symm hmin]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hu0 : u = 0 := by
    by_contra hne
    have hne' : u.ofLp ≠ 0 := fun h0 ↦ hne (by ext i; simpa using congrFun h0 i)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hne'
    have hdot : star u.ofLp ⬝ᵥ H.mulVec u.ofLp = ⟪u, H.toEuclideanLin u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        dotProduct_comm]
    rw [hdot, hu, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  simp [hu0]

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin 2)` at `σ = 0` with singular positive
semidefinite `H = diag(1, 0)` and `g = (-1, 0)`: `sStar = (1, 1)` is a global minimizer of
`cubicRegModel 0 g H 0`, yet `¬ IsPersistentRegMinimizer (quadPoly 0 g H) 2 sStar`. -/
theorem ar2_global_min_zero_singular_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let sStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    g ≠ 0 ∧ H.IsSymm ∧ H.PosSemidef ∧
      IsMinOn (cubicRegModel 0 g H 0) Set.univ sStar ∧
      ¬ IsPersistentRegMinimizer (quadPoly 0 g H) 2 sStar := by
  intro g H sStar
  have hg : g ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    norm_num [g] at h
  have hH_symm : H.IsSymm := Matrix.isSymm_diagonal ![1, 0]
  have hH_psd : H.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hkkt : (H.toEuclideanLin + (0 * ‖sStar‖) • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))) sStar = -g := by
    ext i
    fin_cases i <;> simp [H, g, sStar, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hpsd_shift : (H + (0 * ‖sStar‖) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    simpa using hH_psd
  have hmin : IsMinOn (cubicRegModel 0 g H 0) Set.univ sStar :=
    isMinOn_cubicRegModel_of_kkt le_rfl hpsd_shift hkkt
  have hnot_pers : ¬ IsPersistentRegMinimizer (quadPoly 0 g H) 2 sStar := by
    rw [ar2_global_min_persistent_zero_iff hg hH_symm hmin]
    intro horth
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_ker : e₁ ∈ LinearMap.ker H.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [H, e₁, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hinner := horth e₁ he₁_ker
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp [dotProduct, e₁, sStar] at hinner
  exact ⟨hg, hH_symm, hH_psd, hmin, hnot_pers⟩

/-- Exact persistence characterization for global minimizers of `cubicRegModel t₀ g H σ` across
all `σ ≥ 0`. -/
theorem ar2_global_min_persistent_iff {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ : ℝ} (hσ : 0 ≤ σ)
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar) :
    IsPersistentRegMinimizer (quadPoly t₀ g H) 2 sStar ↔
      0 < σ ∨ sStar ∈ (LinearMap.ker H.toEuclideanLin)ᗮ := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp only [lt_irrefl, false_or]
    exact ar2_global_min_persistent_zero_iff hg hH hmin
  · exact ⟨fun _ ↦ Or.inl hpos, fun _ ↦ ar2_global_min_persistent_of_pos hg hH hpos hmin⟩

/-- Full persistence theorem for global minimizers of `cubicRegModel t₀ g H σ` (`σ ≥ 0`):
every global minimizer satisfying `0 < σ` or `sStar ∈ (ker H)ᗮ` is a persistent regularized
minimizer of `quadPoly t₀ g H`. -/
theorem ar2_global_min_persistent {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ : ℝ} (hσ : 0 ≤ σ)
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar)
    (hcond : 0 < σ ∨ sStar ∈ (LinearMap.ker H.toEuclideanLin)ᗮ) :
    IsPersistentRegMinimizer (quadPoly t₀ g H) 2 sStar :=
  (ar2_global_min_persistent_iff hg hH hσ hmin).mpr hcond

private lemma exists_secularCurve_Ioi_zero_of_not_orth {n : ℕ} [NeZero n] (t₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lamStar : ℝ} (hlam : lamStar = -minEig hH) (hlam_nonneg : 0 ≤ lamStar)
    {i₁ : Fin n}
    (hi₁_eig : (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i₁ + lamStar = 0)
    (hi₁_g : ⟪(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i₁, g⟫_ℝ ≠ 0) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn ψ (Set.Ioi 0) ∧
      ∀ σ > 0, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ) := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  let c : ℝ := |⟪b i₁, g⟫_ℝ|
  have hc_pos : 0 < c := abs_pos.mpr hi₁_g
  have hsub : Set.Ioi lamStar ⊆ Set.Ioi (-minEig hH) := fun _ hx ↦ hlam ▸ hx
  have hσ_pos : ∀ {lam : ℝ}, lamStar < lam → 0 < secularSigma H lam g := fun {lam} hlt ↦ by
    rw [secularSigma_def]
    exact div_pos (lt_of_le_of_lt hlam_nonneg hlt)
      (norm_pos_iff.mpr (secularStep_ne_zero hH (hsub hlt) hg))
  have hσ_tend : Tendsto (fun lam ↦ secularSigma H lam g) (𝓝[>] lamStar) (𝓝 0) := by
    have hupper : Tendsto (fun lam : ℝ ↦ lam * (lam - lamStar) / c) (𝓝[>] lamStar) (𝓝 0) := by
      have hcont : Continuous fun lam : ℝ ↦ lam * (lam - lamStar) / c := by fun_prop
      have hval : lamStar * (lamStar - lamStar) / c = 0 := by ring
      rw [← hval]
      exact hcont.continuousWithinAt.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam_gt
      exact (hσ_pos (Set.mem_Ioi.mp hlam_gt)).le
    · filter_upwards [self_mem_nhdsWithin] with lam hlam_gt
      have hlt : lamStar < lam := Set.mem_Ioi.mp hlam_gt
      have hdiff_pos : 0 < lam - lamStar := sub_pos.mpr hlt
      have hsq : (c / (lam - lamStar)) ^ 2 ≤ ‖secularStep H lam g‖ ^ 2 := by
        rw [norm_sq_secularStep hH (hsub hlt) g]
        have hterm : (c / (lam - lamStar)) ^ 2 =
            ⟪hH'.eigenvectorBasis i₁, g⟫_ℝ ^ 2 / (hH'.eigenvalues i₁ + lam) ^ 2 := by
          have heig_sub : hH'.eigenvalues i₁ + lam = lam - lamStar := by linarith [hi₁_eig]
          dsimp [c, b]
          rw [div_pow, sq_abs, heig_sub]
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun j : Fin n ↦
            ⟪hH'.eigenvectorBasis j, g⟫_ℝ ^ 2 / (hH'.eigenvalues j + lam) ^ 2)
          (fun j _ ↦ by positivity) (Finset.mem_univ i₁)
      have hnorm_ge : c / (lam - lamStar) ≤ ‖secularStep H lam g‖ := by
        nlinarith [norm_nonneg (secularStep H lam g), div_pos hc_pos hdiff_pos, hsq]
      rw [secularSigma_def]
      calc lam / ‖secularStep H lam g‖
          ≤ lam / (c / (lam - lamStar)) :=
            div_le_div_of_nonneg_left (hlam_nonneg.trans hlt.le) (div_pos hc_pos hdiff_pos)
              hnorm_ge
        _ = lam * (lam - lamStar) / c := by field_simp [hc_pos.ne', hdiff_pos.ne']
  have hmono : StrictMonoOn (fun lam ↦ secularSigma H lam g) (Set.Ioi lamStar) :=
    (strictMonoOn_secularSigma hH hg).mono fun _ hx ↦
      ⟨hlam_nonneg.trans (Set.mem_Ioi.mp hx).le, hsub hx⟩
  have himg_sub : Set.Ioi 0 ⊆ (fun lam ↦ secularSigma H lam g) '' Set.Ioi lamStar :=
    isPreconnected_Ioi.intermediate_value_Ioi (le_principal_iff.mpr self_mem_nhdsWithin)
      (le_principal_iff.mpr (eventually_gt_atTop lamStar))
      ((continuousOn_secularSigma hH hg).mono hsub) hσ_tend (tendsto_secularSigma_atTop hH hg)
  let f : Set.Ioi lamStar → Set.Ioi (0 : ℝ) :=
    fun x ↦ ⟨secularSigma H x.1 g, hσ_pos (Set.mem_Ioi.mp x.2)⟩
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := himg_sub y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : Set.Ioi lamStar ≃o Set.Ioi (0 : ℝ) :=
    { toEquiv := Equiv.ofBijective f
        ⟨fun x y h ↦ Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val h)), hf_surj⟩
      map_rel_iff' := fun {a b} ↦ hmono.le_iff_le a.2 b.2 }
  let lamFn : ℝ → ℝ := fun σ ↦ if h : σ ∈ Set.Ioi (0 : ℝ) then (e.symm ⟨σ, h⟩).1 else lamStar
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun σ ↦ secularStep H (lamFn σ) g
  have hlam_val : ∀ {σ : ℝ} (h : σ ∈ Set.Ioi (0 : ℝ)), lamFn σ = (e.symm ⟨σ, h⟩).1 := fun h ↦ by
    dsimp [lamFn]
    split_ifs
    rfl
  have hlam_cont : ContinuousOn lamFn (Set.Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Set.Ioi (0 : ℝ)).domRestrict lamFn = fun y ↦ (e.symm y).1 := by
      ext y; rw [Set.domRestrict_apply, hlam_val y.2]
    rw [hres]
    exact continuous_subtype_val.comp e.symm.continuous
  have hlam_map : MapsTo lamFn (Set.Ioi 0) (Set.Ioi (-minEig hH)) := fun σ hσ ↦ by
    rw [hlam_val hσ]; exact hsub (e.symm ⟨σ, hσ⟩).2
  refine ⟨ψ, (continuousOn_secularStep hH g).comp hlam_cont hlam_map, fun σ hσ ↦ ?_⟩
  have hlam_gt : lamStar < lamFn σ := by rw [hlam_val hσ]; exact (e.symm ⟨σ, hσ⟩).2
  have hσ_eq : secularSigma H (lamFn σ) g = σ := by
    rw [hlam_val hσ]; exact congrArg Subtype.val (e.apply_symm_apply ⟨σ, hσ⟩)
  nth_rw 1 [← hσ_eq]
  exact isMinOn_cubicRegModel_secularStep t₀ hH (hlam_nonneg.trans hlam_gt.le) (hsub hlam_gt) hg

/-- Every quadratic model `quadPoly t₀ g H` with `g ≠ 0` and symmetric `H` admits a
`0`-persistent maximal minimizer curve attaining global minima of `cubicRegModel t₀ g H σ`
for all `σ > 0`. -/
theorem ar2_exists_globally_persistent_curve {n : ℕ} (t₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    ∃ γ : MinimizerCurve (quadPoly t₀ g H) 2,
      γ.IsMaximal ∧ γ.IsZeroPersistent ∧
        ∀ σ > 0, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (γ.curve σ) := by
  have : NeZero n := neZero_of_vec_ne_zero hg
  suffices hcurve : ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn ψ (Set.Ioi 0) ∧
      ∀ σ > 0, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ) by
    obtain ⟨ψ, hψ_cont, hψ_min⟩ := hcurve
    let γ₀ := minimizerCurveOfIoiZero hψ_cont hψ_min
    obtain ⟨γMax, hExt, hMax⟩ := exists_maximal_minimizerCurve_extending γ₀
    rw [MinimizerCurve.extends_iff] at hExt
    refine ⟨γMax, hMax, ?_, fun σ hσ ↦ ?_⟩
    · rw [MinimizerCurve.isZeroPersistent_iff, MinimizerCurve.isCPersistent_iff]
      exact ⟨le_rfl, hExt.1⟩
    · rw [hExt.2 σ hσ]
      exact hψ_min σ hσ
  by_cases hneg : -minEig hH < 0
  · obtain ⟨ψ, hψ_cont, _, _, hψ_min⟩ :=
      exists_continuousOn_secularCurve t₀ hg hH le_rfl hneg
    have hσ0 : secularSigma H 0 g = 0 := by simp [secularSigma_def]
    rw [hσ0] at hψ_cont hψ_min
    exact ⟨ψ, hψ_cont.mono Set.Ioi_subset_Ici_self, fun σ hσ ↦ hψ_min σ hσ.le⟩
  · push Not at hneg
    let lamStar : ℝ := -minEig hH
    let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
    let b := hH'.eigenvectorBasis
    have heig_apply : ∀ i : Fin n,
        (H.toEuclideanLin + lamStar • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (b i) =
          (hH'.eigenvalues i + lamStar) • b i := by
      intro i
      have hmul := hH'.mulVec_eigenvectorBasis i
      have hHb : H.toEuclideanLin (b i) = (hH'.eigenvalues i) • b i := by
        dsimp [b]
        ext j
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hmul, Pi.smul_apply,
          smul_eq_mul, PiLp.smul_apply]
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hHb, add_smul]
    by_cases hall : ∀ i : Fin n, hH'.eigenvalues i + lamStar = 0 → ⟪b i, g⟫_ℝ = 0
    · let w : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n,
        (if hH'.eigenvalues i + lamStar = 0 then 0
          else -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lamStar)) • b i
      have hw_eq : (H.toEuclideanLin + lamStar • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) w = -g := by
        let A_lin := H.toEuclideanLin + lamStar • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
        change A_lin w = -g
        rw [show A_lin w = ∑ i : Fin n, A_lin ((if hH'.eigenvalues i + lamStar = 0 then 0
          else -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lamStar)) • b i) from
            map_sum A_lin _ Finset.univ]
        conv_rhs => rw [← b.sum_repr' (-g)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, heig_apply i, smul_smul]
        by_cases h0 : hH'.eigenvalues i + lamStar = 0
        · simp [h0, hall i h0]
        · simp [h0]
      have hw_orth : w ∈ (LinearMap.ker (H.toEuclideanLin + lamStar • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))ᗮ := by
        intro u hu
        rw [LinearMap.mem_ker] at hu
        have his : ⟪u, w⟫_ℝ = ∑ i : Fin n,
            ⟪u, (if hH'.eigenvalues i + lamStar = 0 then 0
              else -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lamStar)) • b i⟫_ℝ :=
          inner_sum Finset.univ _ u
        rw [his]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [inner_smul_right]
        by_cases h0 : hH'.eigenvalues i + lamStar = 0
        · simp [h0]
        · have hbu : ⟪b i, u⟫_ℝ = 0 := by
            have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
              ((Matrix.isHermitian_iff_isSymm.mpr hH).add
                (Matrix.IsHermitian.smul Matrix.isHermitian_one (IsSelfAdjoint.all lamStar)))
            have h1 : (hH'.eigenvalues i + lamStar) * ⟪b i, u⟫_ℝ = 0 := by
              calc (hH'.eigenvalues i + lamStar) * ⟪b i, u⟫_ℝ
                  = ⟪(hH'.eigenvalues i + lamStar) • b i, u⟫_ℝ := by
                      rw [inner_smul_left, conj_trivial]
                _ = ⟪(H.toEuclideanLin + lamStar • LinearMap.id
                      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (b i), u⟫_ℝ := by
                      rw [heig_apply i]
                _ = ⟪b i, (H.toEuclideanLin + lamStar • LinearMap.id
                      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) u⟫_ℝ := by
                      simpa only [toEuclideanLin_add_smul_id] using hsym (b i) u
                _ = 0 := by rw [hu, inner_zero_right]
            exact (mul_eq_zero.mp h1).resolve_left h0
          rw [real_inner_comm (b i) u, hbu, mul_zero]
      rcases eq_or_lt_of_le hneg with hlam0 | hlam_pos
      · have hlam_def : lamStar = -minEig hH := rfl
        obtain ⟨ψ, hψ_cont, _, _, hψ_min⟩ :=
          exists_continuousOn_secularCurve_boundary t₀ hg hH hlam_def hneg hw_eq hw_orth
        have hdiv0 : lamStar / ‖w‖ = 0 := by
          dsimp [lamStar]
          rw [← hlam0, zero_div]
        rw [hdiv0] at hψ_cont hψ_min
        exact ⟨ψ, hψ_cont.mono Set.Ioi_subset_Ici_self, fun σ hσ ↦ hψ_min σ hσ.le⟩
      · obtain ⟨i₀, hi₀⟩ := exists_minEig hH
        have hv₀_ne : b i₀ ≠ 0 := b.orthonormal.ne_zero i₀
        have hv₀_ker : (H.toEuclideanLin + lamStar • LinearMap.id
            (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (b i₀) = 0 := by
          rw [heig_apply i₀]
          have h0 : hH'.eigenvalues i₀ + lamStar = 0 := by dsimp [lamStar]; linarith [hi₀]
          rw [h0, zero_smul]
        obtain ⟨ψ, hψ_cont, _, hψ_min⟩ :=
          exists_stitched_hardCase_curve t₀ hg hv₀_ne hH rfl hlam_pos hv₀_ker hw_eq hw_orth
        exact ⟨ψ, hψ_cont, hψ_min⟩
    · push Not at hall
      obtain ⟨i₁, hi₁_eig, hi₁_g⟩ := hall
      exact exists_secularCurve_Ioi_zero_of_not_orth t₀ hg hH rfl hneg hi₁_eig hi₁_g

/-- For every `σ > 0`, `g ≠ 0`, and symmetric `H`, the cubic-regularized quadratic model
`cubicRegModel t₀ g H σ` attains a global minimum on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_isMinOn_cubicRegModel_of_pos {n : ℕ} (t₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ sStar : EuclideanSpace ℝ (Fin n), IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar := by
  obtain ⟨γ, _, _, hmin⟩ := ar2_exists_globally_persistent_curve t₀ hg hH
  exact ⟨γ.curve σ, hmin σ hσ⟩

end AR2GlobalMinPersistence

end Papers.arxiv_2501_00404

end
