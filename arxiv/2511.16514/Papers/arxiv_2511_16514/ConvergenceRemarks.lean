module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import PaperLib.Optimization.VariationalAnalysis.TiltStability
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_16514.Defs
public import Papers.arxiv_2511_16514.QuadraticConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Section 3 Remarks: Non-Degeneracy Comparison and FISTA Extrapolation Rules

Formalization of the Section 3 remarks from Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu,
*Nonsmooth Newton methods with effective subspaces for polyhedral regularization*
(`arXiv:2511.16514`):

1. **Remark 3.4 (comparisons with active-submanifold Newton methods)**: the 2D
   `ℓ₁`-regularized quadratic example where `xBar = (1, 0)` is a tilt-stable minimizer (providing
   a concrete joint non-vacuity witness for Theorem 3.1 and Corollaries 3.3 and 3.9) while
   violating the non-degeneracy condition `-∇f(xBar) ∈ ri ∂g(xBar)` and having effective subspace
   `ℝ²` strictly larger than the active subspace `ℝ × {0}`, together with the general `ℝⁿ`
   inclusion between the active subspace and the effective subspace of the `ℓ₁` norm.
2. **Remark 3.10 (Section 3, Eqs. (46)–(47))**: positivity, monotonicity, and `(0, 1]`-range
   verification for the Liang–Luo–Tao and Chambolle–Dossal FISTA extrapolation sequences.

## Main declarations

- **Non-degeneracy violation example**: `nondegExampleF`, `nondegExampleF_def`,
  `nondegExampleF_apply`, `nondegExampleG`, `nondegExampleG_def`, `nondegExampleG_apply`,
  `nondegExampleXBar`, `nondegExampleXBar_def`, `isPolyhedralConvexFun_nondegExampleG`,
  `gradient_nondegExampleF`, `hessianOp_nondegExampleF`,
  `lipschitzOnWith_hessianOp_nondegExampleF`, `convexOn_and_contDiff_nondegExampleF`,
  `isTiltStableMin_nondegExample`, `not_mem_intrinsicInterior_nondegExample`,
  `effectiveSubspace_nondegExample_eq_top`.
- **Active-subspace vs. effective-subspace comparison for `ℓ₁`**: `activeIndexSet`,
  `activeIndexSet_def`, `mem_activeIndexSet_iff`, `effectiveDualIndexSet`,
  `effectiveDualIndexSet_def`, `mem_effectiveDualIndexSet_iff`, `activeSubspace`,
  `mem_activeSubspace_iff`, `effectiveDualIndexSet_subset_activeIndexSet`,
  `activeSubspace_le_effectiveSubspace_l1`.
- **Extrapolation parameter rules (Remark 3.10)**: `liangLuoTaoT`, `liangLuoTaoT_zero`,
  `liangLuoTaoT_succ`, `liangLuoTaoBeta`, `liangLuoTaoBeta_zero`, `liangLuoTaoBeta_succ`,
  `one_le_liangLuoTaoT`, `liangLuoTaoBeta_mem_Ioc`, `chambolleDossalT`, `chambolleDossalT_def`,
  `chambolleDossalT_apply`, `chambolleDossalBeta`, `chambolleDossalBeta_def`,
  `chambolleDossalBeta_apply`, `chambolleDossalBeta_eq_ratio`, `chambolleDossalBeta_mem_Ioc`.
- **Unconditional joint-hypothesis witnesses**: `witness_nondegExample_joint_hyps`,
  `witness_nondegExample_ista_and_effectiveSubspaceNewtonSeq`,
  `witness_nondegExample_fistaNewtonSeq`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`):

- Remark 3.4 (comparisons with active-submanifold Newton methods):
  `nondegExampleF`, `nondegExampleG`, `nondegExampleXBar`, `isPolyhedralConvexFun_nondegExampleG`,
  `gradient_nondegExampleF`, `hessianOp_nondegExampleF`,
  `lipschitzOnWith_hessianOp_nondegExampleF`, `convexOn_and_contDiff_nondegExampleF`,
  `isTiltStableMin_nondegExample`, `not_mem_intrinsicInterior_nondegExample`,
  `effectiveSubspace_nondegExample_eq_top`, `activeIndexSet`, `effectiveDualIndexSet`,
  `activeSubspace`, `effectiveDualIndexSet_subset_activeIndexSet`,
  `activeSubspace_le_effectiveSubspace_l1`.
- Remark 3.10 (Section 3, Eqs. (46)–(47)):
  `liangLuoTaoT`, `liangLuoTaoBeta`, `one_le_liangLuoTaoT`, `liangLuoTaoBeta_mem_Ioc`,
  `chambolleDossalT`, `chambolleDossalBeta`, `chambolleDossalBeta_eq_ratio`,
  `chambolleDossalBeta_mem_Ioc`.
- Joint-hypothesis witnesses (Theorem 3.1, Corollary 3.3, Algorithm 4, Corollary 3.9):
  `witness_nondegExample_joint_hyps`,
  `witness_nondegExample_ista_and_effectiveSubspaceNewtonSeq`,
  `witness_nondegExample_fistaNewtonSeq`.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Non-Degeneracy Violation Example and Active-Subspace Comparison -/

section NondegeneracyRemark

/-- Smooth quadratic objective `f(x) = (1 / 2) * ‖x - (2, -1)‖²` on `ℝ²` from the Section 3
non-degeneracy remark. -/
noncomputable def nondegExampleF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - WithLp.toLp 2 ![2, (-1 : ℝ)]‖ ^ 2

/-- Definitional unfolding of `nondegExampleF`. -/
theorem nondegExampleF_def :
    nondegExampleF = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ‖x - WithLp.toLp 2 ![2, (-1 : ℝ)]‖ ^ 2 := by
  ext x; rw [nondegExampleF]

/-- Pointwise evaluation of `nondegExampleF`. -/
@[simp]
theorem nondegExampleF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nondegExampleF x = (1 / 2 : ℝ) * ‖x - WithLp.toLp 2 ![2, (-1 : ℝ)]‖ ^ 2 := by
  rw [nondegExampleF]

/-- The 2D `ℓ₁` regularizer `g(x₁, x₂) = |x₁| + |x₂|` from the Section 3 remark. -/
noncomputable def nondegExampleG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((|x 0| + |x 1| : ℝ) : EReal)

/-- Definitional unfolding of `nondegExampleG`. -/
theorem nondegExampleG_def :
    nondegExampleG = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1| : ℝ) : EReal) := by
  ext x; rw [nondegExampleG]

/-- Pointwise evaluation of `nondegExampleG`. -/
@[simp]
theorem nondegExampleG_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nondegExampleG x = ((|x 0| + |x 1| : ℝ) : EReal) := by
  rw [nondegExampleG]

/-- Minimizer `xBar = (1, 0)` of `nondegExampleF + nondegExampleG`. -/
noncomputable def nondegExampleXBar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Definitional unfolding of `nondegExampleXBar`. -/
theorem nondegExampleXBar_def : nondegExampleXBar = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rw [nondegExampleXBar]

private lemma nondegExampleG_eq_sum :
    nondegExampleG = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((∑ i : Fin 2, |x i| : ℝ) : EReal) := by
  ext x
  rw [nondegExampleG_apply, Fin.sum_univ_two]

private lemma mem_subdifferential_l1_iff {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) :
    z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)) y ↔
      ∀ i : Fin n, |z i| ≤ 1 ∧ (y i ≠ 0 → z i = if 0 < y i then 1 else -1) := by
  rw [TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, _, hle⟩ i
    have hcoord : ∀ t : ℝ, |y i| + z i * (t - y i) ≤ |t| := fun t ↦ by
      classical
      let x : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update (WithLp.ofLp y) i t)
      have hx := hle x
      simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      have hdiff_sum : (∑ j : Fin n, |x j|) - (∑ j : Fin n, |y j|) = |t| - |y i| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [x]
        · intro j _ hji; simp [x, Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hinner_eq : ∑ j : Fin n, z j * (x - y) j = z i * (t - y i) := by
        rw [Finset.sum_eq_single i]
        · simp [x]
        · intro j _ hji; simp [x, Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      linarith
    have habs : |z i| ≤ 1 := by
      have h1 := hcoord (y i + 1)
      have h2 := hcoord (y i - 1)
      rw [abs_le]
      have ha1 : |y i + 1| ≤ |y i| + 1 := by
        simpa only [abs_one] using abs_add_le (y i) 1
      have ha2 : |y i - 1| ≤ |y i| + 1 := by
        simpa only [abs_one] using abs_sub (y i) 1
      constructor <;> linarith
    refine ⟨habs, fun hyi ↦ ?_⟩
    have h0 := hcoord 0
    simp only [abs_zero, zero_sub, mul_neg] at h0
    split_ifs with hpos
    · rw [abs_of_pos hpos] at h0
      have hge : 1 ≤ z i := by nlinarith
      linarith [(abs_le.1 habs).2]
    · have hneg : y i < 0 := lt_of_le_of_ne (not_lt.1 hpos) hyi
      rw [abs_of_neg hneg] at h0
      have hle' : z i ≤ -1 := by nlinarith
      linarith [(abs_le.1 habs).1]
  · intro h
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩
    simp only [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hterm : ∀ i : Fin n, |y i| + z i * (x - y) i ≤ |x i| := fun i ↦ by
      obtain ⟨habs, hsign⟩ := h i
      have hzx : z i * x i ≤ |x i| := by
        calc
          z i * x i ≤ |z i * x i| := le_abs_self _
          _ = |z i| * |x i| := abs_mul _ _
          _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = |x i| := one_mul _
      have hzy : z i * y i = |y i| := by
        by_cases hy0 : y i = 0
        · simp [hy0]
        · rw [hsign hy0]
          split_ifs with hpos
          · rw [abs_of_pos hpos, one_mul]
          · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hpos) hy0), neg_one_mul]
      change |y i| + z i * (x i - y i) ≤ |x i|
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib] at hsum
    exact hsum

private lemma isPolyhedralConvexFun_l1 (n : ℕ) :
    VariationalAnalysis.IsPolyhedralConvexFun
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)) := by
  classical
  let signs : Type := Fin n → Bool
  let e : signs ≃ Fin (Fintype.card signs) := Fintype.equivFin signs
  have hm : 0 < Fintype.card signs := Fintype.card_pos_iff.2 ⟨fun _ ↦ true⟩
  let a : Fin (Fintype.card signs) → EuclideanSpace ℝ (Fin n) := fun k ↦
    WithLp.toLp 2 fun i ↦ if e.symm k i then (1 : ℝ) else -1
  have hpoly := VariationalAnalysis.isPolyhedralConvexFun_of_finset_max_affine hm a (fun _ ↦ 0)
    TauCeti.isConvexPolyhedron_univ Set.univ_nonempty
  convert hpoly using 1
  ext x
  simp only [Set.mem_univ, ↓reduceIte, add_zero, EReal.coe_eq_coe_iff]
  apply le_antisymm
  · let s : signs := fun i ↦ decide (0 ≤ x i)
    refine le_trans ?_ (Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun k ↦ ⟪a k, x⟫_ℝ) (Finset.mem_univ (e s))))
    simp only [a, e.symm_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp [s]
    by_cases hxi : 0 ≤ x i
    · simp [hxi, abs_of_nonneg hxi]
    · simp [hxi, abs_of_neg (not_le.1 hxi)]
  · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [a, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases e.symm k i
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]; exact neg_le_abs (x i)
    · simp only [↓reduceIte, mul_one]; exact le_abs_self (x i)

/-- `nondegExampleG` is a polyhedral convex function on `ℝ²`. -/
theorem isPolyhedralConvexFun_nondegExampleG :
    VariationalAnalysis.IsPolyhedralConvexFun nondegExampleG := by
  rw [nondegExampleG_eq_sum]
  exact isPolyhedralConvexFun_l1 2

/-- Gradient of `nondegExampleF`: `∇f(x) = x - (2, -1)`. -/
theorem gradient_nondegExampleF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient nondegExampleF x = x - WithLp.toLp 2 ![2, (-1 : ℝ)] := by
  have hfun : nondegExampleF =
      (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y - WithLp.toLp 2 ![2, (-1 : ℝ)]‖ ^ 2 := by
    ext y
    rw [nondegExampleF_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, starRingEnd_apply,
    star_trivial, smul_smul]
  norm_num

/-- Hessian of `nondegExampleF`: `∇²f(x) = id`. -/
theorem hessianOp_nondegExampleF (x : EuclideanSpace ℝ (Fin 2)) :
    hessianOp nondegExampleF x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [hessianOp_def]
  have hgrad : gradient nondegExampleF = fun y ↦ y - WithLp.toLp 2 ![2, (-1 : ℝ)] :=
    funext gradient_nondegExampleF
  rw [hgrad]
  exact ((hasFDerivAt_id x).sub (hasFDerivAt_const _ x)).fderiv.trans (by simp)

/-- The Hessian operator of `nondegExampleF` is constant (`id`), hence locally Lipschitz (with
modulus `0`) on `Metric.closedBall nondegExampleXBar 1`. -/
theorem lipschitzOnWith_hessianOp_nondegExampleF :
    ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp nondegExampleF)
        (Metric.closedBall nondegExampleXBar r₀) := by
  refine ⟨1, one_pos, 0, fun x _ y _ ↦ ?_⟩
  rw [hessianOp_nondegExampleF, hessianOp_nondegExampleF, edist_self, ENNReal.coe_zero, zero_mul]

/-- `nondegExampleF` is `C²` and globally convex on `ℝ²`. -/
theorem convexOn_and_contDiff_nondegExampleF :
    ConvexOn ℝ Set.univ nondegExampleF ∧ ContDiff ℝ 2 nondegExampleF := by
  constructor
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [nondegExampleF_apply, smul_eq_mul]
    set c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (-1 : ℝ)]
    have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      calc
        a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hcomb]
    have htri : ‖a • (x - c) + b • (y - c)‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • (x - c) + b • (y - c)‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
      have hdiff : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 =
          a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by
        have ha' : a * (1 - a) = a * b := by rw [show 1 - a = b by linarith]
        have hb' : b * (1 - b) = a * b := by rw [show 1 - b = a by linarith]; ring
        nlinarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - c‖ - ‖y - c‖))]
    linarith
  · rw [nondegExampleF_def]
    have hsub : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x - WithLp.toLp 2 ![2, (-1 : ℝ)]) :=
      contDiff_id.sub contDiff_const
    exact contDiff_const.mul (hsub.norm_sq ℝ)

/-- **`xBar = (1, 0)` is a tilt-stable minimizer** of `nondegExampleF + nondegExampleG`, and the
example jointly satisfies every standing hypothesis of Theorem 3.1 and Corollaries 3.3 and 3.9. -/
theorem isTiltStableMin_nondegExample :
    VariationalAnalysis.IsTiltStableMin
      (fun x ↦ (nondegExampleF x : EReal) + nondegExampleG x) nondegExampleXBar := by
  obtain ⟨hconv, hc2⟩ := convexOn_and_contDiff_nondegExampleF
  rw [composite_tiltStable_iff_effectiveSubspace hconv hc2.contDiffAt
    isPolyhedralConvexFun_nondegExampleG]
  constructor
  · rw [nondegExampleG_eq_sum, mem_subdifferential_l1_iff, gradient_nondegExampleF,
      nondegExampleXBar_def]
    intro i
    fin_cases i
    · norm_num
    · norm_num
  · rw [hessianOp_nondegExampleF]
    simp

/-- **Non-degeneracy violation**: at `xBar = (1, 0)`, `-∇f(xBar) = (1, -1)` does NOT lie in the
relative interior (`intrinsicInterior`) of `∂g(1, 0) = {1} × [-1, 1]`. -/
theorem not_mem_intrinsicInterior_nondegExample :
    -gradient nondegExampleF nondegExampleXBar ∉
      intrinsicInterior ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          nondegExampleG nondegExampleXBar) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) nondegExampleG nondegExampleXBar
  set zBar : EuclideanSpace ℝ (Fin 2) := -gradient nondegExampleF nondegExampleXBar
  have hzBar_eq : zBar = WithLp.toLp 2 ![(1 : ℝ), -1] := by
    ext i
    fin_cases i <;> simp [zBar, gradient_nondegExampleF, nondegExampleXBar_def]; norm_num
  have hS_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ S ↔ z 0 = 1 ∧ |z 1| ≤ 1 := fun z ↦ by
    simp only [S, nondegExampleG_eq_sum, mem_subdifferential_l1_iff, nondegExampleXBar_def]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [Fin.isValue, Matrix.cons_val_zero, one_ne_zero, ne_eq, not_false_eq_true,
        forall_const, zero_lt_one, ↓reduceIte] at h0
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      exact ⟨h0.2, h1.1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simp [h0]
      · simp [h1]
  intro hmem
  have hp0 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ S := (hS_eq _).2 (by norm_num)
  have hpm1 : WithLp.toLp 2 ![(1 : ℝ), -1] ∈ S := (hS_eq _).2 (by norm_num)
  have hv_dir : WithLp.toLp 2 ![(0 : ℝ), -1] ∈ (affineSpan ℝ S).direction := by
    have hdiff : WithLp.toLp 2 ![(1 : ℝ), -1] -ᵥ WithLp.toLp 2 ![(1 : ℝ), 0] ∈
        (affineSpan ℝ S).direction := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ S hpm1) (subset_affineSpan ℝ S hp0)
    convert hdiff using 1
    ext i; fin_cases i <;> simp
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hmem hv_dir
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem' : zBar + (δ / 2) • WithLp.toLp 2 ![(0 : ℝ), -1] ∈ S := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have h1 := ((hS_eq _).1 hmem').2
  have hcoord : (zBar + (δ / 2) • WithLp.toLp 2 ![(0 : ℝ), -1]) 1 = -1 - δ / 2 := by
    rw [hzBar_eq]; simp; ring
  rw [hcoord, abs_le] at h1
  linarith

/-- **Effective subspace strictly contains the active subspace** in the 2D remark example:
`effectiveSubspace nondegExampleG (-∇f(xBar)) = ⊤` (all of `ℝ²`), whereas the active subspace at
`xBar = (1, 0)` is `ℝ × {0}`. -/
theorem effectiveSubspace_nondegExample_eq_top :
    effectiveSubspace nondegExampleG (-gradient nondegExampleF nondegExampleXBar) = ⊤ := by
  set zBar : EuclideanSpace ℝ (Fin 2) := -gradient nondegExampleF nondegExampleXBar
  have hzBar_eq : zBar = WithLp.toLp 2 ![(1 : ℝ), -1] := by
    ext i
    fin_cases i <;> simp [zBar, gradient_nondegExampleF, nondegExampleXBar_def]; norm_num
  have hmem_conj : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) nondegExampleG) zBar ↔
      0 ≤ y 0 ∧ y 1 ≤ 0 := fun y ↦ by
    have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ _)
      (f := nondegExampleG) (x := y) (y := zBar)
      (by
        rw [flip_innerₗ]
        exact congrFun isPolyhedralConvexFun_nondegExampleG.fenchelConjugate_fenchelConjugate y)
    rw [flip_innerₗ] at hiff
    rw [hiff, nondegExampleG_eq_sum, mem_subdifferential_l1_iff, hzBar_eq]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [Fin.isValue, Matrix.cons_val_zero, abs_one, le_refl, true_and] at h0
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg, abs_one,
        le_refl, true_and] at h1
      constructor
      · by_contra hlt
        have hne : y 0 ≠ 0 := (not_le.1 hlt).ne
        have hval := h0 hne
        have hnotpos : ¬ (0 < y 0) := not_lt.2 (not_le.1 hlt).le
        rw [ite_eq_right hnotpos] at hval
        norm_num at hval
      · by_contra hlt
        have hpos : 0 < y 1 := not_le.1 hlt
        have hval := h1 hpos.ne'
        rw [ite_eq_left hpos] at hval
        norm_num at hval
    · rintro ⟨hy0, hy1⟩ i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_one, le_refl, true_and]
        intro hne
        have hpos : 0 < y 0 := lt_of_le_of_ne hy0 hne.symm
        exact (ite_eq_left hpos).symm
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, abs_neg, abs_one, le_refl, true_and]
        intro _
        have hnotpos : ¬ (0 < y 1) := not_lt.2 hy1
        exact (ite_eq_right hnotpos).symm
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) nondegExampleG) zBar :=
    (hmem_conj 0).2 ⟨le_rfl, le_rfl⟩
  have he0_mem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) nondegExampleG) zBar :=
    (hmem_conj _).2 (by norm_num)
  have he1_mem : WithLp.toLp 2 ![(0 : ℝ), -1] ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) nondegExampleG) zBar :=
    (hmem_conj _).2 (by norm_num)
  rw [eq_top_iff]
  intro x _
  have he0 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ effectiveSubspace nondegExampleG zBar := by
    simpa only [sub_zero] using sub_mem_effectiveSubspace h0_mem he0_mem
  have he1 : WithLp.toLp 2 ![(0 : ℝ), -1] ∈ effectiveSubspace nondegExampleG zBar := by
    simpa only [sub_zero] using sub_mem_effectiveSubspace h0_mem he1_mem
  have hx_eq : x = x 0 • WithLp.toLp 2 ![(1 : ℝ), 0] +
      (-x 1) • WithLp.toLp 2 ![(0 : ℝ), -1] := by
    ext i; fin_cases i <;> simp
  rw [hx_eq]
  exact (effectiveSubspace nondegExampleG zBar).add_mem
    ((effectiveSubspace nondegExampleG zBar).smul_mem (x 0) he0)
    ((effectiveSubspace nondegExampleG zBar).smul_mem (-x 1) he1)

/-- Active index set `I(y) = {i | y_i = 0}` for the `ℓ₁` norm on `ℝⁿ`. -/
def activeIndexSet {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Set (Fin n) :=
  {i : Fin n | y i = 0}

/-- Definitional unfolding of `activeIndexSet`. -/
theorem activeIndexSet_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    activeIndexSet y = {i : Fin n | y i = 0} := by
  rw [activeIndexSet]

/-- Membership characterization of `activeIndexSet`. -/
@[simp]
theorem mem_activeIndexSet_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeIndexSet y ↔ y i = 0 :=
  Iff.rfl

/-- Effective dual zero-coordinate set `J(z) = {j | |z_j| < 1}` for the `ℓ₁` norm on `ℝⁿ`. -/
def effectiveDualIndexSet {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : Set (Fin n) :=
  {j : Fin n | |z j| < 1}

/-- Definitional unfolding of `effectiveDualIndexSet`. -/
theorem effectiveDualIndexSet_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    effectiveDualIndexSet z = {j : Fin n | |z j| < 1} := by
  rw [effectiveDualIndexSet]

/-- Membership characterization of `effectiveDualIndexSet`. -/
@[simp]
theorem mem_effectiveDualIndexSet_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} {j : Fin n} :
    j ∈ effectiveDualIndexSet z ↔ |z j| < 1 :=
  Iff.rfl

/-- Coordinate subspace `{x ∈ ℝⁿ | ∀ i ∈ I, x_i = 0}` determined by an index set `I`. -/
def activeSubspace {n : ℕ} (I : Set (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I, x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
  smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi]

/-- Membership characterization of `activeSubspace`. -/
@[simp]
theorem mem_activeSubspace_iff {n : ℕ} {I : Set (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ activeSubspace I ↔ ∀ i ∈ I, x i = 0 :=
  Iff.rfl

/-- Whenever `z ∈ ∂‖·‖₁(y)`, every dual-inactive coordinate (`|z_j| < 1`) must have `y_j = 0`:
`J(z) ⊆ I(y)`. -/
theorem effectiveDualIndexSet_subset_activeIndexSet {n : ℕ}
    {y z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)) y) :
    effectiveDualIndexSet z ⊆ activeIndexSet y := by
  intro j hj
  have hcoord := (mem_subdifferential_l1_iff y z).1 hz j
  by_contra hne
  have hval := hcoord.2 hne
  have hlt : |z j| < 1 := hj
  rw [hval] at hlt
  split_ifs at hlt <;> norm_num at hlt

/-- For the `ℓ₁` norm on `ℝⁿ` and any `z ∈ ∂‖·‖₁(y)`, the active subspace `activeSubspace (I(y))`
is contained in `effectiveSubspace ‖·‖₁ z` (which equals `activeSubspace (J(z))`). -/
theorem activeSubspace_le_effectiveSubspace_l1 {n : ℕ}
    {y z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)) y) :
    activeSubspace (activeIndexSet y) ≤
        effectiveSubspace
          (fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)) z ∧
      effectiveSubspace
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)) z =
          activeSubspace (effectiveDualIndexSet z) := by
  classical
  set g : EuclideanSpace ℝ (Fin n) → EReal :=
    fun x ↦ ((∑ i : Fin n, |x i| : ℝ) : EReal)
  have hpoly : VariationalAnalysis.IsPolyhedralConvexFun g := isPolyhedralConvexFun_l1 n
  have hconj_iff : ∀ u : EuclideanSpace ℝ (Fin n),
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g) z ↔
      ∀ i : Fin n, (u i ≠ 0 → z i = if 0 < u i then 1 else -1) := fun u ↦ by
    have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ _)
      (f := g) (x := u) (y := z)
      (by rw [flip_innerₗ]; exact congrFun hpoly.fenchelConjugate_fenchelConjugate u)
    rw [flip_innerₗ] at hiff
    rw [hiff, mem_subdifferential_l1_iff]
    have hz_le : ∀ i : Fin n, |z i| ≤ 1 := fun i ↦ ((mem_subdifferential_l1_iff y z).1 hz i).1
    exact ⟨fun h i ↦ (h i).2, fun h i ↦ ⟨hz_le i, h i⟩⟩
  have h0_conj : (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g) z :=
    (hconj_iff 0).2 fun _ h ↦ (h rfl).elim
  have heff_eq : effectiveSubspace g z = activeSubspace (effectiveDualIndexSet z) := by
    apply le_antisymm
    · rw [effectiveSubspace_eq_span_of_zero_mem h0_conj, Submodule.span_le]
      intro u hu i hi
      by_contra hne
      have hval := (hconj_iff u).1 hu i hne
      have hlt : |z i| < 1 := hi
      rw [hval] at hlt
      split_ifs at hlt <;> norm_num at hlt
    · intro x hx
      have hx_sum : x = ∑ i : Fin n,
          x i • WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) := by
        ext j
        simp [Pi.single_apply]
      rw [hx_sum]
      refine (effectiveSubspace g z).sum_mem fun i _ ↦ ?_
      by_cases hi : |z i| < 1
      · rw [hx i hi, zero_smul]; exact (effectiveSubspace g z).zero_mem
      · have habs1 : |z i| = 1 :=
          le_antisymm ((mem_subdifferential_l1_iff y z).1 hz i).1 (not_lt.1 hi)
        rcases eq_or_eq_neg_of_abs_eq habs1 with hz1 | hzm1
        · have hei : WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ∈
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
                (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g) z := by
            refine (hconj_iff _).2 fun j hj ↦ ?_
            have hji : j = i := by
              by_contra hne; exact hj (by simp [Pi.single_eq_of_ne hne])
            subst hji
            simp [hz1]
          have hmem : WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) ∈
              effectiveSubspace g z := by
            simpa only [sub_zero] using sub_mem_effectiveSubspace h0_conj hei
          exact (effectiveSubspace g z).smul_mem (x i) hmem
        · have hei : WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (-1 : ℝ)) ∈
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
                (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) g) z := by
            refine (hconj_iff _).2 fun j hj ↦ ?_
            have hji : j = i := by
              by_contra hne; exact hj (by simp [Pi.single_eq_of_ne hne])
            subst hji
            simp [hzm1]
          have hmem : WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (-1 : ℝ)) ∈
              effectiveSubspace g z := by
            simpa only [sub_zero] using sub_mem_effectiveSubspace h0_conj hei
          have hneg : WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) =
              -(WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℝ) i (-1 : ℝ))) := by
            ext j; by_cases hji : j = i <;> simp [hji]
          rw [hneg]
          exact (effectiveSubspace g z).smul_mem (x i)
            ((effectiveSubspace g z).neg_mem hmem)
  refine ⟨?_, heff_eq⟩
  rw [heff_eq]
  intro x hx j hj
  exact hx j (effectiveDualIndexSet_subset_activeIndexSet hz hj)

end NondegeneracyRemark

/-! ### 2. Extrapolation Parameter Sequences (Remark 3.10) -/

section Remark37

/-- Liang–Luo–Tao FISTA inertia sequence `t_k` with `t_0 = 1` and
`t_{k+1} = (p + √(q + 4 t_k²)) / 2`. -/
noncomputable def liangLuoTaoT (p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (p + Real.sqrt (q + 4 * (liangLuoTaoT p q k) ^ 2)) / 2

/-- Evaluation of `liangLuoTaoT` at `0`. -/
@[simp]
theorem liangLuoTaoT_zero (p q : ℝ) : liangLuoTaoT p q 0 = 1 := by
  rw [liangLuoTaoT]

/-- Recurrence identity for `liangLuoTaoT`. -/
@[simp]
theorem liangLuoTaoT_succ (p q : ℝ) (k : ℕ) :
    liangLuoTaoT p q (k + 1) = (p + Real.sqrt (q + 4 * (liangLuoTaoT p q k) ^ 2)) / 2 := by
  rw [liangLuoTaoT]

/-- Liang–Luo–Tao FISTA extrapolation sequence `β_k = (t_{k-1} - 1) / t_k` for `k ≥ 1` (and
`β_0 = 0`). -/
noncomputable def liangLuoTaoBeta (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (liangLuoTaoT p q k - 1) / liangLuoTaoT p q (k + 1)

/-- Evaluation of `liangLuoTaoBeta` at `0`. -/
@[simp]
theorem liangLuoTaoBeta_zero (p q : ℝ) : liangLuoTaoBeta p q 0 = 0 := by
  rw [liangLuoTaoBeta]

/-- Evaluation of `liangLuoTaoBeta` at `k + 1`. -/
@[simp]
theorem liangLuoTaoBeta_succ (p q : ℝ) (k : ℕ) :
    liangLuoTaoBeta p q (k + 1) = (liangLuoTaoT p q k - 1) / liangLuoTaoT p q (k + 1) := by
  rw [liangLuoTaoBeta]

/-- For `p ∈ (0, 1)` and `q ∈ [p², (2 - p)²]`, the Liang–Luo–Tao sequence satisfies
`1 ≤ liangLuoTaoT p q k` for all `k`, and is strictly increasing (`t_k < t_{k + 1}`). -/
theorem one_le_liangLuoTaoT {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (p ^ 2) ((2 - p) ^ 2)) :
    ∀ k : ℕ, 1 ≤ liangLuoTaoT p q k ∧ liangLuoTaoT p q k < liangLuoTaoT p q (k + 1) := by
  have hstep : ∀ t : ℝ, 1 ≤ t → t < (p + Real.sqrt (q + 4 * t ^ 2)) / 2 := fun t ht ↦ by
    have hsq_lt : (2 * t - p) ^ 2 < q + 4 * t ^ 2 := by
      have hp0 : 0 < p := hp.1
      nlinarith [hq.1]
    have hlt_sqrt : 2 * t - p < Real.sqrt (q + 4 * t ^ 2) := by
      have h2tp : 0 ≤ 2 * t - p := by linarith [hp.2]
      have := Real.sqrt_lt_sqrt (sq_nonneg (2 * t - p)) hsq_lt
      rwa [Real.sqrt_sq h2tp] at this
    linarith
  intro k
  induction k with
  | zero =>
    rw [liangLuoTaoT_zero, liangLuoTaoT_succ, liangLuoTaoT_zero]
    exact ⟨le_rfl, hstep 1 le_rfl⟩
  | succ k ih =>
    have hge : 1 ≤ liangLuoTaoT p q (k + 1) := ih.1.trans ih.2.le
    exact ⟨hge, by rw [liangLuoTaoT_succ]; exact hstep _ hge⟩

/-- For `p ∈ (0, 1)` and `q ∈ [p², (2 - p)²]`, the Liang–Luo–Tao extrapolation parameters satisfy
`liangLuoTaoBeta p q (k + 1) ∈ Set.Ico 0 1` for all `k` and lie strictly in `Set.Ioo 0 1`
(hence in `Set.Ioc 0 1`) for all `k ≥ 1`. -/
theorem liangLuoTaoBeta_mem_Ioc {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (p ^ 2) ((2 - p) ^ 2)) :
    (∀ k : ℕ, liangLuoTaoBeta p q (k + 1) ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ k : ℕ, 1 ≤ k → liangLuoTaoBeta p q (k + 1) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hT := one_le_liangLuoTaoT hp hq
  have hlt1 : ∀ k : ℕ, liangLuoTaoBeta p q (k + 1) < 1 := fun k ↦ by
    rw [liangLuoTaoBeta_succ, div_lt_one (by linarith [(hT (k + 1)).1])]
    linarith [(hT k).2]
  refine ⟨fun k ↦ ⟨?_, hlt1 k⟩, fun k hk ↦ ⟨?_, (hlt1 k).le⟩⟩
  · rw [liangLuoTaoBeta_succ]
    exact div_nonneg (sub_nonneg.2 (hT k).1) (by linarith [(hT (k + 1)).1])
  · rw [liangLuoTaoBeta_succ]
    have hgt1 : 1 < liangLuoTaoT p q k := by
      cases k with
      | zero => omega
      | succ m => exact lt_of_le_of_lt (hT m).1 (hT m).2
    exact div_pos (sub_pos.2 hgt1) (by linarith [(hT (k + 1)).1])

/-- Chambolle–Dossal inertia sequence `t_k = (k + d) / d` (with `d > 2`). -/
noncomputable def chambolleDossalT (d : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + d) / d

/-- Definitional unfolding of `chambolleDossalT`. -/
theorem chambolleDossalT_def (d : ℝ) :
    chambolleDossalT d = fun k : ℕ ↦ ((k : ℝ) + d) / d := by
  ext k; rw [chambolleDossalT]

/-- Pointwise evaluation of `chambolleDossalT`. -/
@[simp]
theorem chambolleDossalT_apply (d : ℝ) (k : ℕ) :
    chambolleDossalT d k = ((k : ℝ) + d) / d := by
  rw [chambolleDossalT]

/-- Chambolle–Dossal extrapolation sequence `β_k = (k - 1) / (k + d)` (matching
`β_k = (t_{k-1} - 1) / t_k` for `k ≥ 1`). -/
noncomputable def chambolleDossalBeta (d : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / ((k : ℝ) + d)

/-- Definitional unfolding of `chambolleDossalBeta`. -/
theorem chambolleDossalBeta_def (d : ℝ) :
    chambolleDossalBeta d = fun k : ℕ ↦ ((k : ℝ) - 1) / ((k : ℝ) + d) := by
  ext k; rw [chambolleDossalBeta]

/-- Pointwise evaluation of `chambolleDossalBeta`. -/
@[simp]
theorem chambolleDossalBeta_apply (d : ℝ) (k : ℕ) :
    chambolleDossalBeta d k = ((k : ℝ) - 1) / ((k : ℝ) + d) := by
  rw [chambolleDossalBeta]

/-- Algebraic consistency between `chambolleDossalBeta` and `chambolleDossalT`: for `d > 0` and
all `k : ℕ`, `chambolleDossalBeta d (k + 1)` equals the ratio
`(chambolleDossalT d k - 1) / chambolleDossalT d (k + 1)`. -/
theorem chambolleDossalBeta_eq_ratio {d : ℝ} (hd : 0 < d) (k : ℕ) :
    chambolleDossalBeta d (k + 1) =
      (chambolleDossalT d k - 1) / chambolleDossalT d (k + 1) := by
  simp only [chambolleDossalBeta_apply, chambolleDossalT_apply, Nat.cast_add, Nat.cast_one]
  have hden : (k : ℝ) + 1 + d ≠ 0 := by positivity
  field_simp [hd.ne', hden]
  ring

/-- For `d > 2`, the Chambolle–Dossal extrapolation sequence satisfies `β_k ∈ Set.Ico 0 1` for all
`k ≥ 1` and `β_k ∈ Set.Ioc 0 1` (in fact `Set.Ioo 0 1`) for all `k ≥ 2`. -/
theorem chambolleDossalBeta_mem_Ioc {d : ℝ} (hd : 2 < d) :
    (∀ k : ℕ, 1 ≤ k → chambolleDossalBeta d k ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ k : ℕ, 2 ≤ k → chambolleDossalBeta d k ∈ Set.Ioc (0 : ℝ) 1 := by
  have hden_pos : ∀ k : ℕ, 0 < (k : ℝ) + d := fun k ↦ by positivity
  have hlt1 : ∀ k : ℕ, chambolleDossalBeta d k < 1 := fun k ↦ by
    rw [chambolleDossalBeta_apply, div_lt_one (hden_pos k)]
    linarith
  refine ⟨fun k hk ↦ ⟨?_, hlt1 k⟩, fun k hk ↦ ⟨?_, (hlt1 k).le⟩⟩
  · rw [chambolleDossalBeta_apply]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_nonneg (by linarith) (hden_pos k).le
  · rw [chambolleDossalBeta_apply]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by linarith) (hden_pos k)

end Remark37

/-! ### 3. Unconditional Joint-Hypothesis Witnesses on `ℝ²` -/

section JointWitnesses

/-- Unconditional joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)`: `nondegExampleF`,
`nondegExampleG`, and `nondegExampleXBar` jointly satisfy every standing assumption of
Theorem 3.1 (with `η = 6 = istaErrorModulus 1 1`), Corollary 3.3 (with `α = 1`), and
Corollary 3.9 (with `α = 1` and shifted Chambolle–Dossal extrapolation
`β k = chambolleDossalBeta 3 (k + 2)`). -/
theorem witness_nondegExample_joint_hyps :
    ConvexOn ℝ Set.univ nondegExampleF ∧
      ContDiff ℝ 2 nondegExampleF ∧
      VariationalAnalysis.IsPolyhedralConvexFun nondegExampleG ∧
      VariationalAnalysis.IsTiltStableMin
        (fun x ↦ (nondegExampleF x : EReal) + nondegExampleG x) nondegExampleXBar ∧
      (∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
        LipschitzOnWith L (hessianOp nondegExampleF)
          (Metric.closedBall nondegExampleXBar r₀)) ∧
      (0 : ℝ) < 6 ∧
      (0 : ℝ≥0) < 1 ∧
      ∀ k : ℕ, chambolleDossalBeta 3 (k + 2) ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨convexOn_and_contDiff_nondegExampleF.1, convexOn_and_contDiff_nondegExampleF.2,
    isPolyhedralConvexFun_nondegExampleG, isTiltStableMin_nondegExample,
    lipschitzOnWith_hessianOp_nondegExampleF, by norm_num, zero_lt_one, fun k ↦ ?_⟩
  exact (chambolleDossalBeta_mem_Ioc (d := 3) (by norm_num)).2 (k + 2) (by omega)

/-- Unconditional non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)` for
Theorem 3.1 and Corollary 3.3: constructs a non-constant sequence `x` (with
`x 0 ≠ nondegExampleXBar`), modulus `C > 0`, and iterates `y, z` simultaneously satisfying
`IsIstaNewtonSeq`, `ConvergesQuadraticallyWith`, `IsEffectiveSubspaceNewtonSeq` (with modulus
`6 = istaErrorModulus 1 1`), and unique effective-subspace Newton directions at every step. -/
theorem witness_nondegExample_ista_and_effectiveSubspaceNewtonSeq :
    ∃ (x y z : ℕ → EuclideanSpace ℝ (Fin 2)) (C : ℝ),
      x 0 ≠ nondegExampleXBar ∧
      (∃ k : ℕ, x k ≠ x 0) ∧
      0 < C ∧
      IsIstaNewtonSeq nondegExampleF nondegExampleG 1 x ∧
      ConvergesQuadraticallyWith x nondegExampleXBar C ∧
      IsEffectiveSubspaceNewtonSeq nondegExampleF nondegExampleG nondegExampleXBar 6 x y z ∧
      (∀ k : ℕ, ∃! d : EuclideanSpace ℝ (Fin 2),
        IsEffectiveSubspaceNewtonDir nondegExampleF nondegExampleG (y k) (z k) d) := by
  obtain ⟨hf_conv, hf_c2, hg, htilt, hhess_lip, hη, hα, _⟩ := witness_nondegExample_joint_hyps
  obtain ⟨C, hC_pos, ε, hε_pos, hcoro⟩ :=
    coro_ista_newton_quad_convergence hf_conv hf_c2 hg htilt hhess_lip hα
  obtain ⟨_, _, ε₂, hε₂_pos, htheo⟩ :=
    theo_quad_poly hf_conv hf_c2 hg htilt hhess_lip hη
  set δ : ℝ := min (min ε ε₂) (min 1 (1 / (4 * C)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hε_pos hε₂_pos) (lt_min one_pos (by positivity))
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  set x₀ : EuclideanSpace ℝ (Fin 2) := nondegExampleXBar + δ • e₀
  have hnorm_x₀ : ‖x₀ - nondegExampleXBar‖ = δ := by
    rw [show x₀ - nondegExampleXBar = δ • e₀ by dsimp [x₀]; abel,
      norm_smul, Real.norm_of_nonneg hδ_pos.le, he₀_norm, mul_one]
  have hx₀_ne : x₀ ≠ nondegExampleXBar := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm_x₀
    linarith
  have hx₀_ε : x₀ ∈ Metric.closedBall nondegExampleXBar ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_x₀]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hx₀_ε₂ : x₀ ∈ Metric.closedBall nondegExampleXBar ε₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_x₀]
    exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨⟨x, ⟨hx0_eq, hx_ista⟩, _⟩, hquad_all⟩ := hcoro x₀ hx₀_ε
  have hconv : ConvergesQuadraticallyWith x nondegExampleXBar C := hquad_all x hx0_eq hx_ista
  obtain ⟨_, htend, hquad_rec⟩ := convergesQuadraticallyWith_iff.1 hconv
  have hx0_ne : x 0 ≠ nondegExampleXBar := by rwa [hx0_eq]
  have hnonconst : ∃ k : ℕ, x k ≠ x 0 := by
    by_contra h
    have hconst : ∀ k : ℕ, x k = x 0 := fun k ↦ not_ne_iff.1 fun hne ↦ h ⟨k, hne⟩
    have hlim : Tendsto x atTop (𝓝 (x 0)) := tendsto_const_nhds.congr fun k ↦ (hconst k).symm
    exact hx0_ne (tendsto_nhds_unique hlim htend)
  have hx_bound : ∀ k : ℕ, ‖x k - nondegExampleXBar‖ ≤ min 1 (1 / (4 * C)) := by
    intro k
    induction k with
    | zero =>
      rw [hx0_eq, hnorm_x₀]
      exact min_le_right _ _
    | succ k ih =>
      have hk_inv : C * ‖x k - nondegExampleXBar‖ ≤ 1 / 4 := by
        have h1 : ‖x k - nondegExampleXBar‖ ≤ 1 / (4 * C) := ih.trans (min_le_right _ _)
        have h2 : C * ‖x k - nondegExampleXBar‖ ≤ C * (1 / (4 * C)) :=
          mul_le_mul_of_nonneg_left h1 hC_pos.le
        have h3 : C * (1 / (4 * C)) = 1 / 4 := by field_simp [hC_pos.ne']
        linarith
      have hrec := hquad_rec k
      have hstep_le : ‖x (k + 1) - nondegExampleXBar‖ ≤ ‖x k - nondegExampleXBar‖ := by
        calc
          ‖x (k + 1) - nondegExampleXBar‖ ≤ C * ‖x k - nondegExampleXBar‖ ^ 2 := hrec
          _ = (C * ‖x k - nondegExampleXBar‖) * ‖x k - nondegExampleXBar‖ := by ring
          _ ≤ (1 / 4 : ℝ) * ‖x k - nondegExampleXBar‖ :=
            mul_le_mul_of_nonneg_right hk_inv (norm_nonneg _)
          _ ≤ 1 * ‖x k - nondegExampleXBar‖ :=
            mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
          _ = ‖x k - nondegExampleXBar‖ := one_mul _
      exact hstep_le.trans ih
  have hx_ball1 : ∀ k : ℕ, x k ∈ Metric.closedBall nondegExampleXBar 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hx_bound k).trans (min_le_left _ _)
  have hzBar : -gradient nondegExampleF nondegExampleXBar ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        nondegExampleG nondegExampleXBar :=
    ((composite_tiltStable_iff_effectiveSubspace hf_conv hf_c2.contDiffAt hg).1 htilt).1
  have hlip_grad : ∀ u ∈ Metric.closedBall nondegExampleXBar 1,
      ∀ v ∈ Metric.closedBall nondegExampleXBar 1,
      ‖gradient nondegExampleF u - gradient nondegExampleF v‖ ≤ 1 * ‖u - v‖ := by
    intro u _ v _
    rw [gradient_nondegExampleF, gradient_nondegExampleF, sub_sub_sub_cancel_right, one_mul]
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ istaPrimal nondegExampleF nondegExampleG 1 (x k)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ istaDual nondegExampleF nondegExampleG 1 (x k)
  have hη_eq : istaErrorModulus 1 1 = 6 := by
    rw [istaErrorModulus_def]
    norm_num
  have hseq :
      IsEffectiveSubspaceNewtonSeq nondegExampleF nondegExampleG nondegExampleXBar 6 x y z :=
    isEffectiveSubspaceNewtonSeq_iff.2 fun k ↦ by
      have happrox := isApproxStep_ista_of_lipschitzOn hg hα one_pos zero_le_one hzBar
        hlip_grad (hx_ball1 k)
      rw [hη_eq] at happrox
      exact ⟨happrox, (isIstaNewtonSeq_iff.1 hx_ista) k⟩
  have hx0_ball_ε₂ : x 0 ∈ Metric.closedBall nondegExampleXBar ε₂ := by rwa [hx0_eq]
  have huniq : ∀ k : ℕ, ∃! d : EuclideanSpace ℝ (Fin 2),
      IsEffectiveSubspaceNewtonDir nondegExampleF nondegExampleG (y k) (z k) d :=
    (htheo x y z hx0_ball_ε₂ hseq).1
  exact ⟨x, y, z, C, hx0_ne, hnonconst, hC_pos, hx_ista, hconv, hseq, huniq⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)` for
Corollary 3.9 and Remark 3.10: with the shifted Chambolle–Dossal extrapolation sequence
`β k = chambolleDossalBeta 3 (k + 2)`, constructs a non-constant sequence `x` (with
`x 0 ≠ nondegExampleXBar`) and `C_tilde > 0` satisfying `β k ∈ Set.Ioc 0 1`, `IsFistaNewtonSeq`,
the two-step quadratic error bound on `fistaErrorSeq`, and `x k → nondegExampleXBar`. -/
theorem witness_nondegExample_fistaNewtonSeq :
    let β : ℕ → ℝ := fun k ↦ chambolleDossalBeta 3 (k + 2)
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (C_tilde : ℝ),
      x 0 ≠ nondegExampleXBar ∧
      (∃ k : ℕ, x k ≠ x 0) ∧
      0 < C_tilde ∧
      (∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsFistaNewtonSeq nondegExampleF nondegExampleG 1 β x ∧
      (∀ k : ℕ,
        fistaErrorSeq x nondegExampleXBar (k + 2) ≤
          C_tilde * (fistaErrorSeq x nondegExampleXBar k) ^ 2) ∧
      Filter.Tendsto x Filter.atTop (𝓝 nondegExampleXBar) := by
  intro β
  obtain ⟨hf_conv, hf_c2, hg, htilt, hhess_lip, _, hα, hβ⟩ := witness_nondegExample_joint_hyps
  obtain ⟨C_tilde, hC_pos, ε, hε_pos, hcoro⟩ :=
    coro_fista_newton_quad_convergence hf_conv hf_c2 hg htilt hhess_lip hα hβ
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  set x₀ : EuclideanSpace ℝ (Fin 2) := nondegExampleXBar + ε • e₀
  have hnorm_x₀ : ‖x₀ - nondegExampleXBar‖ = ε := by
    rw [show x₀ - nondegExampleXBar = ε • e₀ by dsimp [x₀]; abel,
      norm_smul, Real.norm_of_nonneg hε_pos.le, he₀_norm, mul_one]
  have hx₀_ne : x₀ ≠ nondegExampleXBar := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm_x₀
    linarith
  have hx₀_ε : x₀ ∈ Metric.closedBall nondegExampleXBar ε := by
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_x₀]
  obtain ⟨⟨x, ⟨hx0_eq, hx_fista⟩, _⟩, hquad_all⟩ := hcoro x₀ hx₀_ε
  obtain ⟨_, _, hrec, htend⟩ := hquad_all x hx0_eq hx_fista
  have hx0_ne : x 0 ≠ nondegExampleXBar := by rwa [hx0_eq]
  have hnonconst : ∃ k : ℕ, x k ≠ x 0 := by
    by_contra h
    have hconst : ∀ k : ℕ, x k = x 0 := fun k ↦ not_ne_iff.1 fun hne ↦ h ⟨k, hne⟩
    have hlim : Tendsto x atTop (𝓝 (x 0)) := tendsto_const_nhds.congr fun k ↦ (hconst k).symm
    exact hx0_ne (tendsto_nhds_unique hlim htend)
  exact ⟨x, C_tilde, hx0_ne, hnonconst, hC_pos, hβ, hx_fista, hrec, htend⟩

end JointWitnesses

end Papers.arxiv_2511_16514
